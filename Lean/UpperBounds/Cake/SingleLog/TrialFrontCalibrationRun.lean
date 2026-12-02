import Cake.SingleLog.TrialFrontCalibration

/-! The two physical, disjoint provisional payment trials on the temporary
reserve, and the calibrated coupons for the final fine placement. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Parking Cake.NearCubic.Slots Cake.NearCubic.Stage
open Cake.NearCubic.Calibration Cake.NearCubic.Matching Cake.NearCubic.TrialAudit Cake.NearCubic.Invoices
open Cake.NearCubic.Witness Classical Finset
noncomputable section
variable {n : ℕ} [NeZero n]

inductive TemporaryReport (n : ℕ) where
  | discrepancy (L : Bool → Layer n) (chart : ID n) (hi lo : Fin n)
  | surveyed (L : Bool → Layer n) (reports : Verdict n (requestCount n) (Bool → Paid n (requestCount n)))
  | malformed

def surveyTemp (D : ParkingData n) (b : Fin n → ℝ) (G : Fin n → Fin n → Prop)
    (B : Equiv.Perm (Fin n)) (r : Fin n) : Dialogue (Fin n) (TemporaryReport n) :=
  (calibration D r b).bind fun out =>
    match out with
    | .malformed => .ret .malformed
    | .discrepancy L c i j => .ret (.discrepancy L c i j)
    | .proceed L =>
      (both (fun t => arrangement (temporaryData D L) t G B r) G B r (1/scale n)).bind fun p =>
        .ret (.surveyed L p)

def TempSpec (v : Fin n → Valuation) (D : ParkingData n) (b : Fin n → ℝ)
    (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) : TemporaryReport n → Prop
  | .malformed => False
  | .discrepancy L c hi lo => (∀ t, ValidLayer v (calibrationParents D t) r b (L t)) ∧
      tiny n < chart b L hi c-chart b L lo c
  | .surveyed L reports =>
    let P := temporaryData D L
    Calibrated v D b r L G B ∧
      match reports with
      | .malformed => False
      | .difference t i a mark => Difference (arrangement P t G B r) v r (1/scale n) i a mark
      | .pass p => ∀ t, OnePaid (arrangement P t G B r) v G r (1/scale n) (p t) ∧ Retained P v t r (p t)

set_option maxRecDepth 4096 in
theorem surveyTemp_checked (v : Fin n → Valuation) (D : ParkingData n) (b : Fin n → ℝ)
    (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n)
    (inputs : CalibrationInputs v D b) (ready : Equipped v D G B) (two : 2≤n) (feas : Feasible G B) :
    Dialogue.Checked v (TempSpec v D b G B r) (4020*n^2) (surveyTemp D b G B r) := by
  have bill := two_cost (n:=n)
  have within : 2*((n+n)+n*(n+n))+(trialCost n (requestCount n)+trialCost n (requestCount n))≤4020*n^2 := by
    nlinarith only [bill,Nat.mul_le_mul_left n (show 1≤n by omega)]
  apply Dialogue.Checked.larger _ within
  unfold surveyTemp
  apply (calibration_checked v D b G B r inputs ready).bind
  rintro out valid
  cases out with
  | malformed => exact valid.elim
  | discrepancy => exact .ret valid
  | proceed L =>
    have positive : 0<scale n := by unfold scale; exact mul_pos (by norm_num) (by exact_mod_cast NeZero.pos n)
    have pay := both_retained _ v valid.temporary.physical G B feas r _ two (one_div_pos.mpr positive)
      valid.temporary.small valid.temporary.reserve valid.temporary.old
    let report (x : Verdict n (requestCount n) (Bool → Paid n (requestCount n))) := TemporaryReport.surveyed L x
    have post := pay.post (Q:=fun x => TempSpec v D b G B r (report x)) (by
      intro x good
      cases x with
      | malformed => exact ⟨valid,good⟩
      | pass => exact ⟨valid,good⟩
      | difference => exact ⟨valid,good⟩)
    have wrap := post.bind (fun x => Dialogue.ret (report x)) (n:=0) (p':=TempSpec v D b G B r)
      (fun _ hx => .ret hx)
    simpa only [Nat.add_zero,report,requestCount] using wrap

/-- For either surveyed trial, adding the one physical temporary bank back
to its paid grants recovers the original unwithdrawn slot family. -/
theorem temporary_retained_conservation (v : Fin n → Valuation) (D : ParkingData n) {b : Fin n → ℝ}
    {r : Fin n} (L : Bool → Layer n) (cuts : ∀ t, ValidLayer v (calibrationParents D t) r b (L t))
    (t : Bool) (p : Paid n (requestCount n)) (paid : Retained (temporaryData D L) v t r p)
    (A : Type) [AddCommMonoid A] (w : Content A) :
    (∑ j, ∑ l : Fin 1000, w.cells (after (temporaryData D L) t p.cuts (l,j)))+
      w.cells (temporaryBank D L) = ∑ j, ∑ l : Fin 1000, w.cells (D.stock (l,j)) := by
  have labels := Finset.sum_congr (s₁:=univ) rfl (fun j _ => temporary_content w v D L cuts j)
  simp only [sum_add_distrib] at labels
  have old := paid.conserved A _ w
  change _+w.cells D.reserve=_ at old
  rw [temporary_bank_content]
  generalize (∑ j, ∑ l : Fin 1000, w.cells (after (temporaryData D L) t p.cuts (l,j)))=P at old ⊢
  rw [←add_assoc,←add_assoc,old,labels]

/-- The quiet successful calibration branch supplies one physical template
coupon, with a common observed reference length and the required row bounds. -/
theorem final_coupon (v : Fin n → Valuation) (D : ParkingData n) (b : Fin n → ℝ)
    (r : Fin n) (L : Bool → Layer n) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n))
    (cal : Calibrated v D b r L G B)
    (relative : ∀ i, 0<b i ∧ Calibration.reserve b L i ≤ 4*(n:ℝ)*b i ∧
      ∀ t, b i ≤ total i (L t).anchor.left ∧ total i (L t).anchor.left ≤ Calibration.reserve b L i)
    (t : Bool) (i : Fin n) :
    Good v r i (charts (D.stock (name t r none)) (fun j => D.stock (name t r (.some j)))) (coupon r i (L t)) ∧
    0<ref (coupon r i (L t)) ∧ ref (coupon r i (L t))=total r (L t).anchor.left ∧
    ref (coupon r i (L t)) ≤ (1/scale n)/2 ∧
    b i≤val (coupon r i (L t)) ∧ val (coupon r i (L t)) ≤ 4*(n:ℝ)*b i := by
  have H := (relative r).1.trans_le ((relative r).2.2 t).1
  obtain ⟨piece,hr,hv⟩ := coupon_valid v (calibrationParents D t) r r i b (L t) (cal.cuts t)
    (fun j => D.stock (name t r (.some j))) H
  have k1 : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have huge : 6≤scale n := by unfold scale; linarith
  have N0 : 0<scale n := by linarith
  have h6 : 6≤(scale n)^1000 := by
    apply huge.trans
    simpa using pow_le_pow_right₀ (show 1≤scale n by linarith) (by decide : 1≤1000)
  have small : 3*tiny n≤(1/scale n)/2 := by
    unfold tiny
    rw [←mul_div_assoc,div_le_div_iff₀ (pow_pos N0 _) (by norm_num : (0:ℝ)<2)]
    nlinarith only [mul_le_mul_of_nonneg_left h6 (show 0≤1/scale n by positivity)]
  exact ⟨piece,hr ▸ H,hr,hr ▸ (cal.anchorSmall t r).trans small,hv ▸ ((relative i).2.2 t).1,
    hv ▸ ((relative i).2.2 t).2.trans (relative i).2.1⟩

end
end Cake.SingleLog.TrialFront
