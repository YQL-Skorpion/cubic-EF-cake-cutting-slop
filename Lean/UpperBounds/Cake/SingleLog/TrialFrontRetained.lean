import Cake.SingleLog.TrialFrontParking

/-! The observed post-payment table really is the allocation of the physical
parents with the reserve withheld. The proof conserves all additive contents. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Trial Cake.NearCubic.Parking
open Cake.NearCubic.TrialAudit Cake.NearCubic.Invoices Cake.NearCubic.Matching
open Classical Finset
noncomputable section
variable {n : ℕ} [NeZero n]

private theorem split_sum {X : Type} [AddCommMonoid X] (f : Fin 1000 → X) (t : Bool) :
    (∑ a, f a) = (∑ a ∈ univ.erase (cash t), f a)+f (cash t) :=
  (sum_erase_add _ _ (mem_univ _)).symm

private theorem sum_after {X : Type} [AddCommMonoid X] (f : Parent n → X) (D : ParkingData n)
    (t : Bool) (cuts : CutTable n) (j : Fin n) :
    (∑ a : Fin 1000, f (after D t cuts (a,j))) =
      (∑ a ∈ univ.erase (cash t), f (keptAt D (a,j))) + f (paidParents cuts j) := by
  rw [split_sum (fun a => f (after D t cuts (a,j))) t]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl; intro a h
    simp [after,(mem_erase.mp h).1]
  · simp [after]

omit [NeZero n] in
private theorem kept_cash (D : ParkingData n) (v : Fin n → Valuation) (ok : PhysicalReady D v) (t : Bool) (j : Fin n) :
    keptAt D (cash t,j)=D.stock (cash t,j) := by
  have ne := (ok.privateSafe t).1.symm
  simp [keptAt,Prod.ext_iff,ne]

omit [NeZero n] in
private theorem cyclic_content {A : Type} [AddCommMonoid A] (w : Content A)
    (v : Fin n → Valuation) (r : Fin n) (money : Fin n → Parent n) (price : Fin n → ℝ) (cuts : CutTable n)
    (divide : ∀ j, spec v r (flow price (j.val+1)) (money j) (cuts j)) :
    (∑ j, w.cells (paidParents cuts j))=∑ j, w.cells (money j) := by
  simp only [paidParents,Content.cells_append,sum_add_distrib]
  rw [Equiv.sum_comp (predecessor n) (fun j => w.cells (cuts j).1),add_comm,←sum_add_distrib]
  exact sum_congr rfl fun j _ => (divide j).2.2.1.conserves w

/-- The complete physical interpretation of one real payment trial. -/
structure Retained (D : ParkingData n) (v : Fin n → Valuation) (t : Bool) (r : Fin n)
    {m : ℕ} (p : Paid n m) : Prop where
  sound : ∀ a, Sound v (after D t p.cuts a)
  value : ∀ i j, p.values i j=D.base i j+∑ a : Fin 1000, total i (after D t p.cuts (a,j))
  conserved : ∀ (A : Type) (_ : AddCommMonoid A) (w : Content A),
    (∑ j, ∑ a : Fin 1000, w.cells (after D t p.cuts (a,j))) + w.cells D.reserve =
    ∑ j, ∑ a : Fin 1000, w.cells (D.stock (a,j))
  opposite : ∀ s : PrivateParent n, after D t p.cuts (name (!t) r s)=
    charts (D.stock (name (!t) r none)) (fun j => D.stock (name (!t) r (.some j))) s

theorem retained (D : ParkingData n) (v : Fin n → Valuation) (good : PhysicalReady D v)
    (t : Bool) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) (F : ℝ)
    (p : Paid n (Fintype.card (Request (Address n) n 1)))
    (pass : OnePaid (arrangement D t G B r) v G r F p) : Retained D v t r p := by
  let money := fun j : Fin n => D.stock (cash t,j)
  have divide (j : Fin n) : spec v r (flow p.price (j.val+1)) (money j) (p.cuts j) := by
    have eq : p.money j=money j := congrArg (fun q => q.money j) pass.1
    rw [←eq]; exact pass.2.cuts j
  have base (i j : Fin n) : p.fixed i j=D.base i j + ∑ a : Fin 1000, total i (keptAt D (a,j)) :=
    congrArg (fun q => q.fixed i j) pass.1
  have layout := paid_layout v r money p.price p.cuts p.fixed divide
  constructor
  · intro a
    unfold after
    split
    · exact layout.1 _
    · exact kept_sound D v good _
  · intro i j
    change actualTable p.fixed p.cuts i j = _
    rw [layout.2.1 i j,base,split_sum (fun a => total i (keptAt D (a,j))) t,
      kept_cash D v good,sum_after]
    dsimp only [money]
    ring
  · intro A _ w
    have transferred := cyclic_content w v r money p.price p.cuts divide
    have each (j : Fin n) := before_content D w v good j
    simp_rw [split_sum (fun a => w.cells (keptAt D (a,_))) t,kept_cash D v good] at each
    have all := sum_congr (s₁:=univ) rfl fun j _ => each j
    simp only [sum_add_distrib] at all
    simp only [sum_after,sum_add_distrib,transferred]
    have reserve : (∑ j, w.cells (cropAt D j))=w.cells D.reserve := by
      simp [cropAt,apply_ite]
    rw [←reserve]
    exact all
  · intro s
    simpa using opposite_intact D (!t) r v good p.cuts s

/-- The same physical input supports either completed trial. Thus both
alternatives can be reconstructed without counting their cake twice. -/
theorem both_retained (D : ParkingData n) (v : Fin n → Valuation) (good : PhysicalReady D v)
    (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (feas : Feasible G B)
    (r : Fin n) (F : ℝ) (hk : 2≤n) (F0 : 0<F)
    (stock : ∀ i a, 0≤F-total i (D.stock a) ∧ F-total i (D.stock a)≤F/(1000*(n:ℝ))^10)
    (smallReserve : ∀ i, total i D.reserve≤F/(1000*(n:ℝ))^10)
    (old : NearFavorite G D.base B (F/(1000*(n:ℝ))^8)) :
    let s := fun t => arrangement D t G B r
    let cost := trialCost n (Fintype.card (Request (Address n) n 1))
    Dialogue.Checked v (fun out => match out with
      | Verdict.difference t i a pos => Difference (s t) v r F i a pos
      | .pass p => ∀ t, OnePaid (s t) v G r F (p t) ∧ Retained D v t r (p t)
      | .malformed => False) (cost+cost) (both s G B r F) := by
  intro s cost
  apply (both_checked s v G B r F (ready_of_stock D v good G B feas r F hk F0 stock smallReserve old)).post
  intro result obs
  cases result with
  | difference => exact obs
  | malformed => exact obs
  | pass p => exact fun t => ⟨obs t,retained D v good t G B r F (p t) (obs t)⟩

end
end Cake.SingleLog.TrialFront
