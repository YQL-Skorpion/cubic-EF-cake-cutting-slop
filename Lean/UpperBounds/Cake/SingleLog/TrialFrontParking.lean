import Cake.SingleLog.TrialFrontTwo
import Cake.SingleLog.TrialFrontMint
import Cake.NearCubic.PhysicalMedian

/-! The base parking used by the ordinary and calibration trials. A slot
may contribute a reserve, and the cyclic payment replaces exactly one layer.
Rows in this module are measured in the active bank's units. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Trial Cake.NearCubic.Parking
open Cake.NearCubic.TrialAudit Cake.NearCubic.Invoices Cake.NearCubic.Matching
open Classical Finset
noncomputable section
variable {n : ℕ} [NeZero n]

abbrev Address (n : ℕ) := Fin 1000 × Fin n

def cash (b : Bool) : Fin 1000 := if b then 2 else 0
def templateLayer (b : Bool) : Fin 1000 := if b then 3 else 1

/-- Name the template and each payment parent by distinct physical slots. -/
def name (t : Bool) (r : Fin n) : PrivateParent n ↪ Address n where
  toFun
    | none => (templateLayer t,r)
    | some j => (cash t,j)
  inj' := by
    rintro ( _ | j) ( _ | l) eq <;> cases t <;> simp_all [cash,templateLayer]

omit [NeZero n] in
theorem trials_disjoint (t : Bool) (r : Fin n) (s u : PrivateParent n) :
    name t r s ≠ name (!t) r u := by cases t <;> cases s <;> cases u <;> simp [name,cash,templateLayer]

/-- The component lists at the distinguished slot are the reserve prefix
and its remainder. An empty reserve also fits this representation. -/
structure ParkingData (n : ℕ) where
  stock : Address n → Parent n
  anchor : Address n
  reserve : Parent n
  remainder : Parent n
  base : Fin n → Fin n → ℝ

variable (D : ParkingData n)

def keptAt (a : Address n) := if a=D.anchor then D.remainder else D.stock a

def cropAt (j : Fin n) : Parent n := if j=D.anchor.2 then D.reserve else []

def rowMaximum (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (i : Fin n) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n => if G i j then D.base i j else D.base i (B i))

def arrangement (t : Bool) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) :
    Setup (Address n) n 1000 1 where
  baseline := D.base
  rowMax := rowMaximum D G B
  slots := D.stock
  crop _ := cropAt D
  template := D.stock (name t r none)
  money j := D.stock (name t r (.some j))
  parking _ := Equiv.refl _
  kept _ a j := keptAt D (a,j)

/-- After payment, changing the arrangement by retaining the other trial
leaves both witness parents at their original coordinates. -/
def after (t : Bool) (cuts : CutTable n) (a : Address n) : Parent n :=
  if a.1=cash t then paidParents cuts a.2 else keptAt D a

structure PhysicalReady (v : Fin n → Valuation) : Prop where
  ledger : ∀ a, Sound v (D.stock a)
  withdraw : Split ((D.stock D.anchor).map Cell.interval) (D.reserve.map Cell.interval) (D.remainder.map Cell.interval)
  reserveSound : Sound v D.reserve
  remainderSound : Sound v D.remainder
  privateSafe : ∀ t, D.anchor.1≠cash t ∧ D.anchor.1≠templateLayer t

omit [NeZero n] in
private theorem away (t : Bool) (r : Fin n) (v : Fin n → Valuation) (good : PhysicalReady D v) (s : PrivateParent n) :
    name t r s ≠ D.anchor := by
  intro eq
  have coord := congrArg Prod.fst eq
  cases s with
  | none => exact (good.privateSafe t).2 coord.symm
  | some j => exact (good.privateSafe t).1 coord.symm

omit [NeZero n] in
theorem opposite_intact (t : Bool) (r : Fin n) (v : Fin n → Valuation)
    (good : PhysicalReady D v) (cuts : CutTable n) (s : PrivateParent n) :
    after D (!t) cuts (name t r s) = charts (D.stock (name t r none)) (fun j => D.stock (name t r (.some j))) s := by
  have fresh := away D t r v good s
  have other : (name t r s).1 ≠ cash (!t) := by cases s <;> cases t <;> simp [name,cash,templateLayer]
  rw [after,if_neg other,keptAt,if_neg fresh]
  cases s <;> rfl

omit [NeZero n] in
theorem kept_sound (v : Fin n → Valuation) (good : PhysicalReady D v) (a : Address n) :
    Sound v (keptAt D a) := by
  unfold keptAt
  split
  · exact good.remainderSound
  · exact good.ledger _

omit [NeZero n] in
private theorem crop_sound (v : Fin n → Valuation) (good : PhysicalReady D v) (j : Fin n) :
    Sound v (cropAt D j) := by
  unfold cropAt
  split
  · exact good.reserveSound
  · simp [Sound]

omit [NeZero n] in
/-- Every additive measurement is conserved at each label before transfer. -/
theorem before_content {A : Type} [AddCommMonoid A] (w : Content A)
    (v : Fin n → Valuation) (good : PhysicalReady D v) (j : Fin n) :
    (∑ a : Fin 1000, w.cells (keptAt D (a,j))) + w.cells (cropAt D j) =
      ∑ a : Fin 1000, w.cells (D.stock (a,j)) := by
  have pointwise (a : Fin 1000) :
      w.cells (keptAt D (a,j))+(if a=D.anchor.1 then w.cells (cropAt D j) else 0)=w.cells (D.stock (a,j)) := by
    by_cases la : a=D.anchor.1 <;> by_cases lj : j=D.anchor.2
    · subst a; subst j
      simpa [keptAt,cropAt,add_comm,Content.cells] using good.withdraw.conserves w
    all_goals simp [keptAt,cropAt,Prod.ext_iff,la,lj]
  simpa [sum_add_distrib] using Finset.sum_congr (s₁:=univ) rfl (fun a _ => pointwise a)

theorem ready_of_stock (v : Fin n → Valuation) (good : PhysicalReady D v)
    (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (feas : Feasible G B)
    (r : Fin n) (F : ℝ) (hk : 2≤n) (F0 : 0<F)
    (stock : ∀ i a, 0≤F-total i (D.stock a) ∧ F-total i (D.stock a)≤F/(1000*(n:ℝ))^10)
    (smallReserve : ∀ i, total i D.reserve≤F/(1000*(n:ℝ))^10)
    (old : NearFavorite G D.base B (F/(1000*(n:ℝ))^8)) (t : Bool) :
    Ready (arrangement D t G B r) v G B r F := by
  have k1 : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have big : 2≤1000*(n:ℝ) := by linarith
  have power : 2≤(1000*(n:ℝ))^10 := by
    apply big.trans
    simpa using pow_le_pow_right₀ (show 1≤1000*(n:ℝ) by linarith) (by decide : 1≤10)
  have room (i a) : F/2≤total i (D.stock a) := by
    linarith only [(stock i a).2,div_le_div_of_nonneg_left F0.le (by norm_num : (0:ℝ)<2) power]
  refine ⟨F0,stock,?_,?_,?_,feas,by omega,good.ledger _,fun _ => good.ledger _,fun i => room i _,fun j => room r _,?_⟩
  · intro i a j
    change 0≤total i (cropAt D j) ∧ total i (cropAt D j)≤_
    unfold cropAt
    split
    · exact ⟨Physical.total_nonneg v D.reserve good.reserveSound i,smallReserve i⟩
    · simp [total]; positivity
  · intro i
    change rowMaximum D G B i-D.base i (B i) ≤ _
    apply sub_le_iff_le_add.mpr
    apply Finset.sup'_le
    intro j _
    split
    next e => linarith only [old i j e]
    next => have : 0≤F/(1000*(n:ℝ))^8 := by positivity
            linarith
  · intro i j e
    apply sub_nonneg.mpr
    change D.base i j ≤ rowMaximum D G B i
    unfold rowMaximum
    apply Finset.le_sup'_of_le _ (Finset.mem_univ j)
    simp [e]
  · intro tab i j
    change (∑ a : Fin 1000, total i (keptAt D (a,j))) + (∑ _a : Fin 1, total i (cropAt D j)) = _
    have physical := before_content D (byValue (v i)) v good j
    simp only [cells_actual (kept_sound D v good _),cells_actual (crop_sound D v good _),cells_actual (good.ledger _)] at physical
    simpa [arrangement] using physical

end
end Cake.SingleLog.TrialFront
