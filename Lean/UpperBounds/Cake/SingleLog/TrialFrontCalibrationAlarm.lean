import Cake.SingleLog.TrialFrontCalibrationRun
import Cake.SingleLog.TrialFrontAlarm

/-! Realize either kind of original-bank alarm during the temporary
calibration. A calibration coupon was already read on every row. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Slots NearCubic.Stage NearCubic.Dialogue NearCubic.Recursion
open NearCubic.Calibration NearCubic.Parking TrialFront Preparation Classical Finset
noncomputable section
variable {n b : ℕ} {s : Market n}

/-- Convert a measured pair of charts from current-bank units to the
physical market's original rows and run its binary division. -/
def normalizedBinary (s : Market n) (pos : PositiveBank s) (b : ℕ) (pair : Parent s.k × Parent s.k) : StageProgram s :=
  let u := bankUnits s pos
  useChart s b (binaryPart (s:=s) (pair.1.map (fromRowUnits u),pair.2.map (fromRowUnits u))) Bool

theorem normalizedBinary_checked (f : Program n) (v : Fin n → Valuation) (old : Eligible v s)
    (pos : PositiveBank s) (pair : Parent s.k × Parent s.k)
    (sound : ∀ c, Sound ((bankUnits s pos).local s.buyer v) (binaryPart (s:=s) pair c))
    (total : ∀ (A : Type) (_ : AddCommMonoid A) (w : Content A), w.cells pair.1+w.cells pair.2=w.cells (supplyBank s pos))
    {d : ℕ} (level : d+2≤b) (range : ∃ low high, 1/(1000*(s.k:ℝ))^d≤NearCubic.Physical.total high pair.1-NearCubic.Physical.total low pair.1)
    {ρ : ℝ} {base fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q}
    (run : Completes v (normalizedBinary s pos b pair) o q) : Checks b f v ρ base fee (ordinary s) o q := by
  let u := bankUnits s pos
  let original := (pair.1.map (fromRowUnits u),pair.2.map (fromRowUnits u))
  have ledgers : ∀ c, Sound (s.localValues v) (binaryPart (s:=s) original c) := by
    intro c; cases c
    · exact fromRowUnits_sound u (s.localValues v) _ (sound false)
    · exact fromRowUnits_sound u (s.localValues v) _ (sound true)
  have cover {A : Type} [AddCommMonoid A] (w : Content A) : w.cells original.1+w.cells original.2=w.cells s.bank := by
    change w.cells (pair.1.map (fromRowUnits u))+w.cells (pair.2.map (fromRowUnits u))=_
    rw [fromRowUnits_content,fromRowUnits_content,total A _ w]
    exact inRowUnits_content w u s.bank
  have add (i) := cover (byValue (s.localValues v i))
  simp only [←show binaryPart (s:=s) original true=original.1 from rfl,
    ←show binaryPart (s:=s) original false=original.2 from rfl,cells_actual (ledgers _),cells_actual old.recorded.bankSound] at add
  have eq (i : Fin s.k) : Physical.total i original.1/Physical.total i s.bank = Physical.total i pair.1 := by
    change Physical.total i (pair.1.map (fromRowUnits u))/_=_
    rw [fromRowUnits_total]
    exact mul_div_cancel_right₀ _ (pos i).ne'
  obtain ⟨l,h,lo⟩ := range
  have has := measured_chart v old pos original ledgers add level _ le_rfl
    ⟨l,h,by rw [eq,eq]; exact lo⟩
  exact useChart_checked s _ has f v old.recorded ledgers
    (fun x => by simpa [binaryPart,Fintype.sum_bool] using cover (atPoint x)) large run

def calibrationPart (D : ParkingData s.k) (L : Bool → Layer s.k) : ID s.k → Address s.k × (Parent s.k × Parent s.k)
  | none => (D.anchor,D.reserve,D.remainder)
  | some (t,j) => ((templateLayer t,j),((L t).piece j).left,((L t).piece j).right)

def calibrationAlarm (s : Market n) (pos : PositiveBank s) (b : ℕ) (ss : List (Slots.Slice s.k))
    (D : ParkingData s.k) (L : Bool → Layer s.k) (c : ID s.k) : StageProgram s :=
  let part := calibrationPart (s:=s) D L c
  normalizedBinary s pos b (completeCut D (residue (supplyBank s pos) ss) part.1 part.2)

theorem calibrationAlarm_checked [NeZero s.k] (f : Program n) (v : Fin n → Valuation)
    (old : Eligible v s) (pos : PositiveBank s) (ss : List (Slots.Slice s.k)) (x : ℝ)
    (bval : Fin s.k → ℝ) (plan : PrivatePlan (Fin (slotCount s))) (r recipient : Fin s.k)
    (facts : SupplyFacts s pos v (ss,.planned (.measured x bval plan))) (D : ParkingData s.k)
    (started : Started (supplyBank s pos) ss (.measured x bval plan) s.fixedAmount recipient D)
    (equipped : Equipped ((bankUnits s pos).local s.buyer v) D s.graph s.incumbent)
    (L : Bool → Layer s.k) (cut : ∀ t, ValidLayer ((bankUnits s pos).local s.buyer v) (calibrationParents D t) r bval (L t))
    (c : ID s.k) (hi lo : Fin s.k) (hit : tiny s.k < chart bval L hi c-chart bval L lo c)
    (level : 1003≤b) {ρ : ℝ} {base fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q}
    (path : Completes v (calibrationAlarm s pos b ss D L c) o q) : Checks b f v ρ base fee (ordinary s) o q := by
  let u := bankUnits s pos
  let w := u.local s.buyer v
  let bank := supplyBank s pos
  let entry := calibrationPart (s:=s) D L c
  have component : ∃ z, Boundary w (D.stock entry.1) z entry.2 ∧
      ∀ i, Physical.total i entry.2.1=chart bval L i c := by
    cases c with
    | some pair =>
      obtain ⟨t,j⟩ := pair
      exact ⟨((L t).piece j).position,(cut t).charts j,fun _ => rfl⟩
    | none =>
      have observed := facts.2.2.2.2
      have measured :=  first_prefix w bank (supply_sound s pos v old.recorded) facts.1 facts.2.1 x bval observed.2.1.le observed.2.2.1
      obtain ⟨e,_,rfl⟩ := started.names
      refine ⟨x,?_,?_⟩
      · simpa [entry,calibrationPart,mintData,reserveCut] using measured
      · intro i
        exact ((measured.2.2.2 i).1.trans (first_prefix_value w bank facts.1 facts.2.1 x observed.2.1.le i).symm).trans (observed.2.2.1 i).symm
  obtain ⟨z,valid,values⟩ := component
  have complete := completeCut_checked w bank (supply_sound s pos v old.recorded) D equipped.physical.ledger
    (.measured x bval plan) started facts.1 facts.2.1 entry.1 z entry.2 valid
  apply normalizedBinary_checked f v old pos _ _ complete.2.2.2 (d:=1001) level _ large path
  · intro t; cases t with | false => exact complete.2.1 | true => exact complete.1
  · refine ⟨lo,hi,?_⟩
    change 1/(1000*(s.k:ℝ))^1001 ≤ Physical.total hi entry.2.1-Physical.total lo entry.2.1
    rw [values,values,show 1/(1000*(s.k:ℝ))^1001=tiny s.k by unfold tiny scale; rw [div_div,←pow_succ']]
    exact hit.le

end
end Cake.SingleLog.Markets
