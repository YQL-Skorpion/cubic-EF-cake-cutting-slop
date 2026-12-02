import Cake.SingleLog.MarketSteps
import Cake.SingleLog.RoundingReturn

/-! Translate a checked division in the original physical units into the
individual child markets of the recursive protocol. Fibers are indexed by
final label group. Buyer names follow the actual matching. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.Matching NearCubic.Rounding
open Market Preparation Finset Classical
noncomputable section
variable {n t : ℕ} {s : Market n}

structure Parcels (s : Market n) (t : ℕ) where
  matching : Equiv.Perm (Fin s.k)
  group : Fin s.k → Fin t
  occupied : Function.Surjective group
  grant : Fin s.k → Stock s.k
  bank : Fin t → Stock s.k

namespace Parcels
variable (p : Parcels s t)

abbrev Fiber (b : Fin t) := {j : Fin s.k // p.group j = b}
def size (b : Fin t) := Fintype.card (p.Fiber b)

def labels : (Σ b, Fin (p.size b)) ≃ Fin s.k :=
  (Equiv.sigmaCongrRight (fun b => (Fintype.equivFin (p.Fiber b)).symm)).trans (Equiv.sigmaFiberEquiv p.group)

theorem label_group (b : Fin t) (i : Fin (p.size b)) : p.group (p.labels ⟨b,i⟩) = b :=
  ((Fintype.equivFin (p.Fiber b)).symm i).property

def division : Market.Division s where
  t := t
  size := p.size
  positive b := by obtain ⟨i,hi⟩ := p.occupied b; exact @Fintype.card_pos _ _ ⟨⟨i,hi⟩⟩
  labels := p.labels
  buyers := p.labels.trans p.matching.symm
  grants := p.grant
  banks := p.bank
  graph b i j := s.graph (p.matching.symm (p.labels ⟨b,i⟩)) (p.labels ⟨b,j⟩)
  incumbent _ := Equiv.refl _

theorem matched (b : Fin t) (i : Fin (p.size b)) :
    p.matching (p.division.row b i) = p.division.lab b i := p.matching.apply_symm_apply _

theorem lab_group (b : Fin t) (i : Fin (p.size b)) : p.group (p.division.lab b i) = b :=
  p.label_group b i

theorem bankCode (j : Fin s.k) : (p.division.labels.symm j).1 = p.group j := by
  obtain ⟨⟨b,i⟩,rfl⟩ := p.labels.surjective j
  change (p.labels.symm (p.labels ⟨b,i⟩)).1 = _
  rw [p.labels.symm_apply_apply,p.label_group]

/-- The reported pointwise conservation covers arbitrary external observers. -/
theorem observer_flow (points : ∀ x, p.division.Flow (atPoint x)) (w : Valuation) :
    p.division.Flow (byValue w) := by
  let whole := (List.ofFn p.grant).flatten ++ (List.ofFn p.bank).flatten
  have sum {A : Type} [AddCommMonoid A] (v : Content A) :
      v.cells whole = (∑ j,v.cells (p.grant j)) + ∑ b,v.cells (p.bank b) := by
    rw [show whole=_ from rfl,Content.cells_append,Content.cells_collect,Content.cells_collect]
  exact (sum (byValue w)).symm.trans (same_points_value whole s.bank
    (fun x => (sum (atPoint x)).trans (points x)) w)

theorem defends {a : ℕ} (D : Fin a → Cell s.k) (v : Fin n → Valuation)
    (old : Recorded v s) (feasible : Feasible s.graph p.matching)
    (gs : ∀ j, Sound (s.localValues v) (p.grant j)) (bs : ∀ b, Sound (s.localValues v) (p.bank b))
    (actual : OriginalDivision D (fun i j => total i (s.fixed j)) s.graph p.matching p.group
      p.grant p.bank (Stage.tolerance s.k)) : p.division.Defends v := by
  intro i j edge gone
  obtain ⟨⟨b,x⟩,rfl⟩ := p.division.buyers.surjective i
  obtain ⟨⟨c,y⟩,rfl⟩ := p.division.labels.surjective j
  have live : p.division.kept (p.division.row b x) (p.division.lab b x) :=
    ⟨b,x,x,rfl,rfl,by
      change s.graph (p.division.row b x) (p.division.lab b x)
      rw [←p.matched]; exact feasible _⟩
  have diff : b ≠ c := by rintro rfl; exact gone ⟨b,x,y,rfl,rfl,edge⟩
  let row := p.division.row b x
  have diff' : p.group (p.matching row) ≠ p.group (p.division.lab c y) := by
    change p.group (p.matching (p.division.row b x)) ≠ _
    rwa [p.matched,p.lab_group,p.lab_group]
  have protect := actual.outside row (p.division.lab c y) edge diff'
  refine ⟨p.division.lab b x,live,?_⟩
  change p.division.newFixed (s.localValues v row) (p.division.lab c y) +
    p.division.newBank (s.localValues v row) (p.division.lab c y) ≤
    p.division.newFixed (s.localValues v row) (p.division.lab b x)
  simp only [Market.Division.newFixed,Market.Division.newBank,
    show p.division.grants = p.grant from rfl,show p.division.banks = p.bank from rfl,p.bankCode,
    fun j => cells_actual (old.fixedSound j) row,fun j => cells_actual (gs j) row,
    fun j => cells_actual (bs j) row]
  simpa only [row,p.matched] using protect

theorem child_eligible {a : ℕ} (D : Fin a → Cell s.k) (v : Fin n → Valuation) (old : Recorded v s)
    (feasible : Feasible s.graph p.matching)
    (gs : ∀ j, Sound (s.localValues v) (p.grant j)) (bs : ∀ b, Sound (s.localValues v) (p.bank b))
    (points : ∀ x, p.division.Flow (atPoint x))
    (actual : OriginalDivision D (fun i j => total i (s.fixed j)) s.graph p.matching p.group
      p.grant p.bank (Stage.tolerance s.k)) (b : Fin t) : Eligible v (p.division.child b) := by
  let d := p.division
  have fixed (i j : Fin (p.size b)) : total i ((d.child b).fixed j) =
      total (d.row b i) (s.fixed (d.lab b j)) + total (d.row b i) (p.grant (d.lab b j)) := by
    change total i (restrictStock (d.row b) (s.fixed (d.lab b j) ++ p.grant (d.lab b j))) = _
    rw [restrict_total]; simp [total]
  have bank (i : Fin (p.size b)) : total i ((d.child b).bank) = total (d.row b i) (p.bank b) :=
    restrict_total .. 
  have short (i j : Fin (p.size b)) (e : (d.child b).graph i j) :
      total i ((d.child b).fixed j) ≤ total i ((d.child b).fixed i) +
      Stage.tolerance s.k * total i (d.child b).bank := by
    have f := p.matched b i
    have eq : p.group (p.matching (d.row b i)) = p.group (d.lab b j) :=
      f ▸ (p.label_group b i).trans (p.label_group b j).symm
    have h := actual.internal (d.row b i) (d.lab b j) e eq
    rw [fixed, fixed, bank]
    rw [f, p.lab_group] at h
    exact h
  constructor
  · intro j; apply restrict_sound _ _ (s.localValues v)
    exact fun c hc => (List.mem_append.mp hc).elim (old.fixedSound _ c) (gs _ c)
  · exact restrict_sound _ _ _ (bs b)
  · intro i
    change s.graph (p.division.row b i) (p.division.lab b i)
    rw [←p.matched]; exact feasible _
  · intro i j e
    have h := short i j e
    change total i ((d.child b).fixed j) / total i ((d.child b).bank) ≤
      total i ((d.child b).fixed i) / total i ((d.child b).bank) + Stage.tolerance (p.size b)
    have kpos := d.positive b
    have small : p.size b ≤ s.k := by
      simpa only [size,Fintype.card_fin] using Fintype.card_le_of_injective (fun j : p.Fiber b => j.val) Subtype.val_injective
    have τ : Stage.tolerance s.k ≤ Stage.tolerance (p.size b) := by
      unfold Stage.tolerance; apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast small) (by norm_num)) _
    have z0 : 0 ≤ total i ((d.child b).bank) := (bank i) ▸ total_nonneg _ _ (bs b) _
    rcases z0.eq_or_lt with z|z
    · rw [←z]; simp [Stage.tolerance]
    · apply (div_le_iff₀ z).mpr
      rw [add_mul,div_mul_cancel₀ _ z.ne']
      exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right τ z.le))
  · intro i zero j edge
    change total i (d.child b).bank = 0 at zero
    change total i ((d.child b).fixed j) ≤ total i ((d.child b).fixed i)
    have eq := congrArg (fun r : ℝ => total i ((d.child b).fixed i) + Stage.tolerance s.k * r) zero
    simp only [mul_zero,add_zero] at eq
    exact (short i j edge).trans_eq eq
  · intro x
    have part := single_le_sum (s:=univ) (f:=fun b => (d.child b).sheet (atPoint x)) (fun _ _ => Nat.zero_le _) (mem_univ b)
    exact part.trans ((d.sheet_sum _ (points x)).le.trans (old.disjoint x))

/-- A successful division into ordinary children supplies the exact split step,
its child certification and all-observer allocation assembly. -/
theorem ordinary_split {a : ℕ} (D : Fin a → Cell s.k) (v : Fin n → Valuation)
    (b : ℕ) (program : Program n) (old : Eligible v s) (feasible : Feasible s.graph p.matching)
    (gs : ∀ j, Sound (s.localValues v) (p.grant j)) (bs : ∀ c, Sound (s.localValues v) (p.bank c))
    (points : ∀ x, p.division.Flow (atPoint x))
    (actual : OriginalDivision D (fun i j => total i (s.fixed j)) s.graph p.matching p.group
      p.grant p.bank (Stage.tolerance s.k)) (two : 2≤t) {q base fee : ℕ} {ρ : ℝ}
    (bill : q ≤ base*s.k^2 + fee*logFactor s.k*decrease s.k p.size) :
    Checks b program v ρ base fee (ordinary s) (.split t (fun j => ordinary (p.division.child j)) p.division.join) q := by
  apply Markets.division b program v (ordinary s) p.division (fun _ => none) two
    (ordinary_ready old) (fun j => ordinary_ready (p.child_eligible D v old.recorded feasible gs bs points actual j))
    points (p.observer_flow points) (fun _ _ _ edge => edge) (p.defends D v old.recorded feasible gs bs actual)
    (Nat.zero_le _)
  simpa [Node.debt,ordinary,division] using bill

end Parcels
end
end Cake.SingleLog.Markets
