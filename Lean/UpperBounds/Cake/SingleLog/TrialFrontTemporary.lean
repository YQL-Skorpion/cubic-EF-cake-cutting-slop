import Cake.SingleLog.TrialFrontRun
import Cake.NearCubic.CalibrationBranch

/-! The calibration withdrawals and the four independent private layers
used to survey the temporary reserve. Their combined debits are computed
from the true physical remainders of the two shaved layers. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Parking Cake.NearCubic.Slots
open Cake.NearCubic.Trial Cake.NearCubic.Calibration Cake.NearCubic.Matching
open Classical Finset
noncomputable section
variable {n : ℕ}

def calibrationParents (D : ParkingData n) (t : Bool) (j : Fin n) := D.stock (templateLayer t,j)

private def switch (l : Fin 1000) : Fin 1000 :=
  ⟨if l.val<4 then l.val+4 else if l.val<8 then l.val-4 else l.val,by split_ifs <;> omega⟩

private theorem twice (l : Fin 1000) : switch (switch l)=l := by
  apply Fin.ext
  simp only [switch]
  split_ifs <;> omega

def calibrationOrder : Equiv.Perm (Fin 1000) := ⟨switch,switch,twice,twice⟩

def shaved (D : ParkingData n) (L : Bool → Layer n) (a : Address n) : Parent n :=
  if a.1=1 then ((L false).piece a.2).right else
    if a.1=3 then ((L true).piece a.2).right else D.stock a

def temporaryData (D : ParkingData n) (L : Bool → Layer n) : ParkingData n where
  stock a := shaved D L (calibrationOrder a.1,a.2)
  anchor := D.anchor
  reserve := D.reserve
  remainder := D.remainder
  base := D.base

def coupons (L : Bool → Layer n) (t : Bool) := (List.ofFn (fun j => ((L t).piece j).left)).flatten

def temporaryBank (D : ParkingData n) (L : Bool → Layer n) := D.reserve ++ coupons L false ++ coupons L true

theorem anchor_outside [NeZero n] {m : ℕ} {C : Parent n} {ss : List (Slots.Slice n)} {plan : StockResult n (Fin m)}
    {old : Fin n → Fin n → ℝ} {who : Fin n} {D : ParkingData n} (s : Started C ss plan old who D) :
    9≤D.anchor.1.val := by
  obtain ⟨e,rules,rfl⟩ := s.names
  change 9≤(e.symm 0).1.val
  by_contra! low
  obtain ⟨j,eq,_⟩ := rules.1 (e.symm 0) low
  simp [eq_comm] at eq

private theorem sum_shaved {A : Type} [AddCommMonoid A] (w : Content A) (v : Fin n → Valuation)
    (D : ParkingData n) (L : Bool → Layer n) {home : Fin n} {b : Fin n → ℝ}
    (cut : ∀ t, ValidLayer v (calibrationParents D t) home b (L t)) (j : Fin n) :
    (∑ a : Fin 1000, w.cells (shaved D L (a,j))) + w.cells ((L false).piece j).left + w.cells ((L true).piece j).left
      = ∑ a : Fin 1000, w.cells (D.stock (a,j)) := by
  have row (a : Fin 1000) : w.cells (shaved D L (a,j)) +
      (if a=1 then w.cells ((L false).piece j).left else 0) +
      (if a=3 then w.cells ((L true).piece j).left else 0) = w.cells (D.stock (a,j)) := by
    by_cases one : a=1
    · subst a
      simpa [shaved,add_comm,Content.cells,calibrationParents,templateLayer] using ((cut false).charts j).conserves w
    · by_cases three : a=3
      · subst a
        simpa [shaved,add_comm,Content.cells,calibrationParents,templateLayer] using ((cut true).charts j).conserves w
      · simp [shaved,one,three]
  simpa [sum_add_distrib] using sum_congr (s₁:=univ) rfl (fun a _ => row a)

/-- The provisional payment stocks plus the withdrawn prefixes are exactly
the original slot supply, for each label before payment. -/
theorem temporary_content {A : Type} [AddCommMonoid A] (w : Content A) (v : Fin n → Valuation)
    (D : ParkingData n) (L : Bool → Layer n) {home : Fin n} {b : Fin n → ℝ}
    (cut : ∀ t, ValidLayer v (calibrationParents D t) home b (L t)) (j : Fin n) :
    (∑ a : Fin 1000, w.cells ((temporaryData D L).stock (a,j))) +
      w.cells ((L false).piece j).left + w.cells ((L true).piece j).left =
      ∑ a : Fin 1000, w.cells (D.stock (a,j)) := by
  change (∑ a : Fin 1000, w.cells (shaved D L (calibrationOrder a,j)))+_+_ = _
  rw [Equiv.sum_comp calibrationOrder (fun a => w.cells (shaved D L (a,j)))]
  exact sum_shaved w v D L cut j

theorem temporary_physical (v : Fin n → Valuation) (D : ParkingData n) (L : Bool → Layer n)
    {home : Fin n} {b : Fin n → ℝ} (cut : ∀ t, ValidLayer v (calibrationParents D t) home b (L t))
    (sound : PhysicalReady D v) (away : 9≤D.anchor.1.val) : PhysicalReady (temporaryData D L) v := by
  have fixed : calibrationOrder D.anchor.1 = D.anchor.1 := by
    apply Fin.ext; dsimp [calibrationOrder,switch]; split_ifs <;> omega
  have one : D.anchor.1≠1 := fun eq => by rw [eq] at away; contradiction
  have three : D.anchor.1≠3 := fun eq => by rw [eq] at away; contradiction
  refine ⟨?_,?_,sound.reserveSound,sound.remainderSound,sound.privateSafe⟩
  · intro a
    change Sound v (shaved D L _)
    unfold shaved
    split
    · exact ((cut false).charts _).2.1
    split
    · exact ((cut true).charts _).2.1
    · exact sound.ledger _
  · simpa [temporaryData,shaved,fixed,one,three] using sound.withdraw

theorem bank_amount (v : Fin n → Valuation) (D : ParkingData n) (L : Bool → Layer n)
    {home : Fin n} {b : Fin n → ℝ} (cut : ∀ t, ValidLayer v (calibrationParents D t) home b (L t))
    (i : Fin n) :
    total i (temporaryBank D L)=Calibration.reserve (fun j => total j D.reserve) L i := by
  have collect (t) : total i (coupons L t) = ∑ j, total i ((L t).piece j).left := by
    have ledger : Sound v (coupons L t) := by
      intro c h
      obtain ⟨piece,hpiece,hc⟩ := List.mem_flatten.mp h
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hpiece
      exact ((cut t).charts j).1 _ hc
    rw [←cells_actual ledger, coupons,Content.cells_collect]
    simp only [cells_actual ((cut t).charts _).1]
  simp only [temporaryBank,Calibration.reserve,total,List.map_append,List.sum_append] at *
  rw [collect,collect]

theorem temporary_bank_content {A : Type} [AddCommMonoid A] (w : Content A)
    (D : ParkingData n) (L : Bool → Layer n) :
    w.cells (temporaryBank D L) = w.cells D.reserve + (∑ j, w.cells ((L false).piece j).left) +
      ∑ j, w.cells ((L true).piece j).left := by simp [temporaryBank,coupons,Content.cells_collect,add_assoc]

/-- Witnesses obtained in the calibration pricing trials use layers 4–7,
outside the shaved and final pricing layers. -/
theorem temporary_private (D : ParkingData n) (L : Bool → Layer n) (t : Bool) (r : Fin n)
    (j : Invoices.PrivateParent n) :
    (temporaryData D L).stock (name t r j) = D.stock (calibrationOrder (name t r j).1,(name t r j).2) := by
  cases t <;> cases j <;> simp [temporaryData,name,templateLayer,cash,shaved,calibrationOrder,switch]

end
end Cake.SingleLog.TrialFront
