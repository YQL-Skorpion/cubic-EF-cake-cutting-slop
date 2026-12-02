import Cake.SingleLog.TrialFrontTemporarySurvey
import Cake.SingleLog.TrialFrontCalibrationAlarm
import Cake.SingleLog.SimultaneousMixed

/-! Inspect the calibration charts in units of the actual temporary bank.
A quiet cross-read makes the paid matching a valid incumbent in this market. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Parking Cake.NearCubic.Calibration
open Classical Finset
noncomputable section
variable {n : ℕ}

def chartStock (D : ParkingData n) (L : Bool → Layer n) : ID n → Parent n
  | none => D.reserve
  | some (t,j) => ((L t).piece j).left

def keepChart (D : ParkingData n) (L : Bool → Layer n) (chosen c : ID n) : Parent n :=
  if c=chosen then [] else chartStock D L c

def relativePart (D : ParkingData n) (L : Bool → Layer n) (chosen : ID n) : Parent n × Parent n :=
  (chartStock D L chosen, (List.ofFn (fun j => keepChart D L chosen ((Fintype.equivFin (ID n)).symm j))).flatten)

theorem relative_parts (v : Fin n → Valuation) (D : ParkingData n) (L : Bool → Layer n)
    {r : Fin n} {b : Fin n → ℝ} (given : ∀ t, ValidLayer v (calibrationParents D t) r b (L t))
    (eqReserve : ∀ i, total i D.reserve=b i) (bank : Sound v D.reserve) (c : ID n) :
    let pair := relativePart D L c
    Sound v pair.1 ∧ Sound v pair.2 ∧ (∀ i, total i pair.1=chart b L i c) ∧
    ∀ (A : Type) (_ : AddCommMonoid A) (w : Content A), w.cells pair.1+w.cells pair.2=w.cells (temporaryBank D L) := by
  intro pair
  have sound (d : ID n) : Sound v (chartStock D L d) := by
    cases d with
    | none => exact bank
    | some d => exact ((given d.1).charts d.2).1
  refine ⟨sound c,?_,?_,?_⟩
  · intro a ha
    obtain ⟨P,mem,use⟩ := List.mem_flatten.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    unfold keepChart at use
    split at use
    · exact (List.not_mem_nil use).elim
    · exact sound _ a use
  · intro i; cases c with | none => exact eqReserve i | some c => rfl
  · intro A _ w
    change w.cells (chartStock D L c)+w.cells (List.ofFn _).flatten=_
    rw [w.cells_collect,Equiv.sum_comp (Fintype.equivFin (ID n)).symm (fun d => w.cells (keepChart D L c d))]
    have pointwise (d : ID n) : (if d=c then w.cells (chartStock D L c) else 0)+w.cells (keepChart D L c d)=w.cells (chartStock D L d) := by
      by_cases eq : d=c <;> simp [keepChart,eq]
    have sum := sum_congr (s₁:=univ) rfl (fun d _ => pointwise d)
    simp only [sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true] at sum
    rw [sum,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,temporary_bank_content]
    simp only [chartStock]
    ac_rfl

def rate (n : ℕ) : ℝ := 1/(scale n)^1500

theorem relative_tolerance {n : ℕ} (pos : 0<n) : 8*scale n*rate n ≤ Stage.tolerance n := by
  let N := scale n
  have k1 : 1≤(n:ℝ) := by exact_mod_cast pos
  have large : 8≤N := by dsimp [N,scale]; linarith
  have N0 : 0<N := by linarith
  change 8*N*(1/N^1500)≤1/N^12
  rw [←mul_div_assoc,div_le_div_iff₀ (pow_pos N0 _) (pow_pos N0 _),one_mul]
  calc
    _ = 8*N^13 := by ring
    _ ≤ N*N^13 := mul_le_mul_of_nonneg_right large (by positivity)
    _ = N^14 := by ring
    _ ≤ N^1500 := pow_le_pow_right₀ (by linarith) (by decide)

def ratioAlarm (D : ParkingData n) (L : Bool → Layer n) : Option (ID n × Fin n × Fin n) :=
  let C := fun i => total i (temporaryBank D L)
  if h : ∃ z : ID n × Fin n × Fin n, 1/(scale n)^30 ≤ total z.2.2 (chartStock D L z.1)/C z.2.2-
      total z.2.1 (chartStock D L z.1)/C z.2.1 then some h.choose else none

theorem ratio_checked (D : ParkingData n) (L : Bool → Layer n) :
    let C := fun i => total i (temporaryBank D L)
    let span := fun z : ID n × Fin n × Fin n => 1/(scale n)^30 ≤ total z.2.2 (chartStock D L z.1)/C z.2.2-
      total z.2.1 (chartStock D L z.1)/C z.2.1
    match ratioAlarm D L with
    | some z => span z
    | none => ∀ z, ¬span z := by
  intro C span
  by_cases high : ∃ z, span z
  · have code : ratioAlarm D L = some high.choose := by
      unfold ratioAlarm; exact dif_pos high
    rw [code]; exact high.choose_spec
  · have code : ratioAlarm D L=none := by
      unfold ratioAlarm; exact dif_neg high
    rw [code]; exact fun z h => high ⟨z,h⟩

end
end Cake.SingleLog.TrialFront
