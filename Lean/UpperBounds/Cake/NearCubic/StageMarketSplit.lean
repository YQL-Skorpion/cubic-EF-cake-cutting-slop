import Cake.NearCubic.StageMarketRetire
import Cake.NearCubic.SpatialHistory

/-! Child markets inherit global interval coordinates and the names of their
own rows. A split distributes only the former bank. All old fixed stocks
remain attached to their labels, even when the matching changes. -/
namespace Cake.NearCubic.Stage.Market
open Classical Finset Physical Matching Certificates Spatial
open scoped BigOperators
noncomputable section
variable {n : ℕ}

def restrictStock {k a : ℕ} (row : Fin a → Fin k) (C : Stock k) : Stock a :=
  C.map fun c => ⟨c.interval,c.mass ∘ row⟩

theorem restrict_sound {k a : ℕ} (row : Fin a → Fin k) (C : Stock k) (v : Fin k → Valuation)
    (sound : Sound v C) : Sound (v ∘ row) (restrictStock row C) := by
  intro z hz i
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp hz
  exact sound _ h _

theorem restrict_content {k a : ℕ} (row : Fin a → Fin k) (C : Stock k) {A : Type*}
    [AddCommMonoid A] (w : Content A) : w.cells (restrictStock row C) = w.cells C := by
  simp [restrictStock,Content.cells,Function.comp_def]

theorem restrict_total {k a : ℕ} (row : Fin a → Fin k) (C : Stock k) (i : Fin a) :
    total i (restrictStock row C) = total (row i) C := by simp [total,restrictStock,Function.comp_def]

structure Division (s : Market n) where
  t : ℕ
  size : Fin t → ℕ
  positive : ∀ b, 0 < size b
  buyers : (Σ b, Fin (size b)) ≃ Fin s.k
  labels : (Σ b, Fin (size b)) ≃ Fin s.k
  grants : Fin s.k → Stock s.k
  banks : Fin t → Stock s.k
  graph : ∀ b, Fin (size b) → Fin (size b) → Prop
  incumbent : ∀ b, Equiv.Perm (Fin (size b))

namespace Division
variable {s : Market n} (d : Division s)

def row (b : Fin d.t) (i : Fin (d.size b)) := d.buyers ⟨b,i⟩
def lab (b : Fin d.t) (i : Fin (d.size b)) := d.labels ⟨b,i⟩

abbrev child (b : Fin d.t) : Market n where
  k := d.size b
  positive := d.positive b
  buyer := ⟨fun i => s.buyer (d.row b i),fun i j h => eq_of_heq (Sigma.mk.inj ((d.buyers.injective (s.buyer.injective h)))).2⟩
  label := ⟨fun i => s.label (d.lab b i),fun i j h => eq_of_heq (Sigma.mk.inj ((d.labels.injective (s.label.injective h)))).2⟩
  fixed j := restrictStock (d.row b) (s.fixed (d.lab b j) ++ d.grants (d.lab b j))
  bank := restrictStock (d.row b) (d.banks b)
  graph := d.graph b
  incumbent := d.incumbent b

/-- Query-free assembly. Every global name active at the parent belongs to
exactly one child. Other coordinates of a partial allocation are ignored. -/
def join (X : Fin d.t → Allocation (Fin n)) : Allocation (Fin n) := fun g =>
  if h : ∃ i, s.buyer i=g then X (d.buyers.symm (Classical.choose h)).1 g else ∅

theorem join_row (X : Fin d.t → Allocation (Fin n)) (b : Fin d.t) (i : Fin (d.size b)) :
    d.join X (s.buyer (d.row b i)) = X b ((d.child b).buyer i) := by
  have has : ∃ j, s.buyer j = s.buyer (d.row b i) := ⟨_,rfl⟩
  have uniq := s.buyer.injective (Classical.choose_spec has)
  unfold join; rw [dif_pos has,uniq]
  change X (d.buyers.symm (d.buyers ⟨b,i⟩)).1 _ = X b _
  rw [d.buyers.symm_apply_apply]; rfl

def Flow {A : Type*} [AddCommMonoid A] (w : Content A) :=
  (∑ j, w.cells (d.grants j)) + ∑ b, w.cells (d.banks b) = w.cells s.bank

theorem sheet_sum {A : Type*} [AddCommMonoid A] (w : Content A) (flow : d.Flow w) :
    (∑ b, (d.child b).sheet w) = s.sheet w := by
  let f := fun j => w.cells (s.fixed j) + w.cells (d.grants j)
  have each (b) : (d.child b).sheet w = (∑ j, f (d.lab b j)) + w.cells (d.banks b) := by
    change (∑ j : Fin (d.size b), w.cells (restrictStock (d.row b) (s.fixed (d.lab b j) ++ d.grants (d.lab b j)))) + w.cells (restrictStock (d.row b) (d.banks b)) = _
    simp only [restrict_content,Content.cells_append,f]
  have labels : (∑ b, ∑ j, f (d.lab b j)) = ∑ j, f j := by
    simpa only [Fintype.sum_sigma,lab] using d.labels.sum_comp f
  calc _ = ∑ b, ((∑ j, f (d.lab b j)) + w.cells (d.banks b)) := sum_congr rfl (fun b _ => each b)
       _ = _ := by rw [sum_add_distrib,labels]; simp only [f,sum_add_distrib,add_assoc,sheet]; exact congrArg ((∑ j, w.cells (s.fixed j))+·) flow

theorem count_le (share : Finset (ℝ×ℝ)) {t : ℝ×ℝ} {x : ℝ}
    (mem : t ∈ share) (hit : x ∈ Set.Ico t.1 t.2) : 1≤pointCount share x :=
  card_pos.mpr ⟨t,mem_filter.mpr ⟨mem,hit⟩⟩

theorem geometry (disjoint : ∀ x, s.sheet (atPoint x) ≤ 1) (X : Fin d.t → Allocation (Fin n))
    (flow : ∀ x, d.Flow (atPoint x)) (ok : ∀ b, Geometry (d.child b) (X b)) : Geometry s (d.join X) := by
  have rows (x : ℝ) : (∑ i,pointCount (d.join X (s.buyer i)) x) = s.sheet (atPoint x) := by
    rw [←d.buyers.sum_comp (fun i => pointCount (d.join X (s.buyer i)) x),Fintype.sum_sigma]
    change (∑ b, ∑ i, pointCount (d.join X (s.buyer (d.row b i))) x) = _
    calc _ = ∑ b, (d.child b).sheet (atPoint x) := by
               apply sum_congr rfl; intro b _; simp_rw [d.join_row]; exact (ok b).conserves x
         _ = _ := d.sheet_sum _ (flow x)
  refine ⟨?_,?_,?_,rows⟩
  · rintro i; obtain ⟨⟨b,i'⟩,rfl⟩ := d.buyers.surjective i
    change ∀ t, t ∈ d.join X (s.buyer (d.row b i')) → _
    rw [d.join_row]; exact (ok b).bounded i'
  · rintro i; obtain ⟨⟨b,i'⟩,rfl⟩ := d.buyers.surjective i
    change ∀ t u, t ∈ d.join X (s.buyer (d.row b i')) → u ∈ d.join X (s.buyer (d.row b i')) → _
    rw [d.join_row]; exact (ok b).merged i'
  · intro i t j u ht hu diff
    by_cases eq : i=j
    · subst j; obtain ⟨⟨b,z⟩,rfl⟩ := d.buyers.surjective i
      change t ∈ d.join X (s.buyer (d.row b z)) at ht
      change u ∈ d.join X (s.buyer (d.row b z)) at hu
      rw [d.join_row] at ht hu
      exact (ok b).separate _ _ _ _ ht hu (Or.inr (diff.resolve_left (not_not_intro rfl)))
    · apply Set.disjoint_left.mpr
      intro x xt xu
      let f := fun i => pointCount (d.join X (s.buyer i)) x
      have sum := sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t := univ) (f := f) (subset_univ _)
          (fun k _ _ => Nat.zero_le _)
      have little := (rows x).trans_le (disjoint x)
      have a : 1≤f i := count_le _ ht xt
      have b : 1≤f j := count_le _ hu xu
      simp [eq] at sum
      change (∑ i,f i)≤1 at little
      omega

end Division
end
end Cake.NearCubic.Stage.Market
