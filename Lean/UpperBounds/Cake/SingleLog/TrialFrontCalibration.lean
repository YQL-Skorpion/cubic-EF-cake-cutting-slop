import Cake.SingleLog.TrialFrontTemporary

/-! The actual simultaneous calibration operation, including the original
bank discrepancy test and the payment setup for the temporary reserve. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Parking Cake.NearCubic.Slots Cake.NearCubic.Stage
open Cake.NearCubic.Calibration Cake.NearCubic.Matching Cake.NearCubic.TrialAudit
open Classical Finset
noncomputable section
variable {n m : ℕ} [NeZero n]

def tiny (n : ℕ) : ℝ := (1/scale n)/(scale n)^1000

structure CalibrationInputs (v : Fin n → Valuation) (D : ParkingData n) (b : Fin n → ℝ) : Prop where
  trueReserve : ∀ i, total i D.reserve=b i
  present : ∃ i, 0<b i
  small : ∀ i, b i≤2*tiny n
  untouched : 9≤D.anchor.1.val
  deficit : ∀ i a, 0≤1/scale n-total i (D.stock a) ∧ 1/scale n-total i (D.stock a)≤tiny n

/-- The measured scalar search already found a positive reserve and a
uniformly small cap. Replaying its original prefix gives its exact values. -/
theorem calibration_inputs (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    (unit : ∀ i, total i C=1) (ss : List (Slots.Slice n)) (x : ℝ) (b : Fin n → ℝ) (p : PrivatePlan (Fin m))
    (old : Fin n → Fin n → ℝ) (recipient : Fin n) (D : ParkingData n)
    (start : Started C ss (.measured x b p) old recipient D) (size : m+1=1000*n)
    (valid : PrepareSpec v C m (coarseRate (scale n)) (fineRate (scale n)) (mintTolerance (scale n)) n (20*n)
      (ss,.planned (.measured x b p))) (quiet : inspect C (scale n) (.planned (.measured x b p))=none) :
    CalibrationInputs v D b := by
  have away := anchor_outside start
  obtain ⟨e,rules,rfl⟩ := start.names
  let N := scale n
  have k1 : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have N2 : 2≤N := by dsimp [N,scale]; linarith
  have N0 : 0<N := by linarith
  have id : ((m+1:ℕ):ℝ)=N := by rw [size]; simp [N,scale]
  have quotaEq (i) : quota C m i=1/N := by simp only [quota,unit,id]
  have alt := measured_reserve_alternative v C (fun i => by rw [unit]; norm_num) N2 id.symm valid
  have observed := valid.2.2.2.2
  have cut := first_prefix v C ledger valid.1 valid.2.1 x b observed.2.1.le observed.2.2.1
  obtain ⟨i,positive,_⟩ := alt.1
  have cap (j) : b j≤2*quota C m j/N^1000 := by
    by_contra! big
    have yes : ∃ j, 2*quota C m j/(scale n)^1000<b j := ⟨j,big⟩
    simp [inspect,yes] at quiet
  refine ⟨?_,⟨i,positive⟩,?_,away,?_⟩
  · intro j
    exact ((cut.2.2.2 j).1.trans (first_prefix_value v C valid.1 valid.2.1 x observed.2.1.le j).symm).trans (observed.2.2.1 j).symm
  · intro j
    have small := cap j
    rw [quotaEq] at small
    change b j≤2*((1/N)/N^1000)
    simpa only [mul_div_assoc] using small
  · intro j a
    have raw := (planned_stock v C ledger (.measured x b p) valid).1 j (e a)
    rw [quotaEq] at raw
    have lim : (1/N)*mintTolerance N ≤ tiny n := by
      change (1/N)*(1/N^5000) ≤ (1/N)/N^1000
      rw [←div_eq_mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith : 1≤N) (by decide))
    exact ⟨raw.1,raw.2.trans lim⟩

private theorem accumulated (n : ℕ) [NeZero n] : 5*tiny n ≤ (1/scale n)/(scale n)^10 := by
  let N := scale n
  have hp : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have large : 5≤N := by dsimp [N,scale]; linarith
  have N1 : 1≤N := by linarith
  have N0 : 0<N := by linarith
  have power : 5≤N^990 := large.trans (by simpa using pow_le_pow_right₀ N1 (by decide : 1≤990))
  change 5*((1/N)/N^1000) ≤ (1/N)/N^10
  rw [←mul_div_assoc,show N^1000=N^10*N^990 by ring,div_mul_eq_div_div,div_le_iff₀ (pow_pos N0 _),div_mul_eq_mul_div]
  exact (div_le_div_iff_of_pos_right (by positivity)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left power (show 0≤1/N by positivity)])

structure Calibrated (v : Fin n → Valuation) (D : ParkingData n) (b : Fin n → ℝ) (r : Fin n)
    (L : Bool → Layer n) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) : Prop where
  cuts : ∀ t, ValidLayer v (calibrationParents D t) r b (L t)
  anchorSmall : ∀ t i, total i (L t).anchor.left≤3*tiny n
  pieceSmall : ∀ t i j, total i ((L t).piece j).left≤4*tiny n
  temporary : Equipped v (temporaryData D L) G B

private theorem make_temporary (v : Fin n → Valuation) (D : ParkingData n) (b : Fin n → ℝ)
    (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) (L : Bool → Layer n)
    (facts : CalibrationInputs v D b) (ok : Equipped v D G B)
    (cuts : ∀ t, ValidLayer v (calibrationParents D t) r b (L t))
    (small : ∀ t i j, total i ((L t).piece j).left≤4*tiny n) : Equipped v (temporaryData D L) G B := by
  have budget := accumulated n
  have k0 : 0<scale n := by dsimp [scale]; exact mul_pos (by norm_num) (by exact_mod_cast NeZero.pos n)
  have tiny0 : 0≤tiny n := by unfold tiny; positivity
  refine ⟨temporary_physical v D L cuts ok.physical facts.untouched,?_,ok.reserve,ok.old⟩
  intro i a
  have part (t : Bool) (j) : 0≤1/scale n-total i ((L t).piece j).right ∧
      1/scale n-total i ((L t).piece j).right≤(1/scale n)/(scale n)^10 := by
    have add := ((cuts t).charts j).2.2.2 i |>.2
    have bound := facts.deficit i (templateLayer t,j)
    change total i ((L t).piece j).left + total i ((L t).piece j).right = total i (D.stock (templateLayer t,j)) at add
    have positive := Physical.total_nonneg v _ (((cuts t).charts j).1) i
    constructor
    · linarith only [add,bound.1,positive]
    · linarith only [add,bound.2,small t i j,budget]
  change 0≤1/scale n-total i (shaved D L (calibrationOrder a.1,a.2)) ∧ 1/scale n-total i (shaved D L (calibrationOrder a.1,a.2))≤_
  unfold shaved
  split
  · exact part false _
  split
  · exact part true _
  · exact ⟨(facts.deficit ..).1,(facts.deficit ..).2.trans (by linarith only [tiny0,budget])⟩

inductive CalibrationReport (n : ℕ) where
  | discrepancy (L : Bool → Layer n) (c : ID n) (hi lo : Fin n)
  | proceed (L : Bool → Layer n)
  | malformed

def calibration (D : ParkingData n) (r : Fin n) (b : Fin n → ℝ) : Dialogue (Fin n) (CalibrationReport n) :=
  (Calibration.double (calibrationParents D) r b).bind fun out =>
    match out with
    | (some l,some u) =>
      let L := fun t : Bool => if t then u else l
      if high : ∃ z : ID n × Fin n × Fin n, tiny n < chart b L z.2.1 z.1-chart b L z.2.2 z.1 then
        .ret (.discrepancy L high.choose.1 high.choose.2.1 high.choose.2.2)
      else .ret (.proceed L)
    | _ => .ret .malformed

theorem calibration_checked (v : Fin n → Valuation) (D : ParkingData n) (b : Fin n → ℝ)
    (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n)
    (inputs : CalibrationInputs v D b) (ready : Equipped v D G B) :
    Dialogue.Checked v (fun out => match out with
      | CalibrationReport.malformed => False
      | .discrepancy L c hi lo => (∀ t, ValidLayer v (calibrationParents D t) r b (L t)) ∧
        tiny n < chart b L hi c-chart b L lo c
      | .proceed L => Calibrated v D b r L G B)
      (2*((n+n)+n*(n+n))) (calibration D r b) := by
  let K := (n+n)+n*(n+n)
  rw [show 2*K=K+K by omega]
  have n1 : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have N2 : 2≤scale n := by unfold scale; linarith
  have N0 : 0<scale n := by linarith
  have big : 4≤(scale n)^1000 := by
    calc (4:ℝ) ≤ (scale n)^2 := by nlinarith
         _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have cap : 4*(tiny n) ≤ 1/scale n := by
    unfold tiny
    rw [←mul_div_assoc,div_le_iff₀ (pow_pos N0 _)]
    nlinarith only [mul_le_mul_of_nonneg_left big (show 0≤1/scale n by positivity)]
  have tiny0 : 0≤tiny n := by unfold tiny; positivity
  have fits (t i j) : b i≤total i (calibrationParents D t j) := by
    have stock := (inputs.deficit i (templateLayer t,j)).2
    change b i≤total i (D.stock (templateLayer t,j))
    linarith only [stock,inputs.small i,cap,tiny0]
  apply (double_checked v (calibrationParents D) r b (fun t j => ready.physical.ledger _) inputs.present fits).bind (n:=0)
  rintro out ⟨L,rfl,cut⟩
  have recover : (fun t : Bool => if t then L true else L false)=L := by funext t; cases t <;> rfl
  dsimp only
  rw [recover]
  split
  next h => exact .ret ⟨cut,h.choose_spec⟩
  next h =>
    rcases Calibration.coarse v (calibrationParents D) r b L cut tiny0 inputs.small with ⟨c,i,j,large⟩|⟨anchor,all⟩
    · exact (h ⟨(c,i,j),large⟩).elim
    · exact .ret ⟨cut,anchor,all,make_temporary v D b G B r L inputs ready cut all⟩

end
end Cake.SingleLog.TrialFront
