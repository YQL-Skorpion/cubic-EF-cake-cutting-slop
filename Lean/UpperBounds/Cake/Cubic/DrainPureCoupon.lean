import Cake.Cubic.DrainCouponNumeric
import Cake.Cubic.DrainTrialPure

/-! Connect the proof-independent drain snapshot to the joint Borel coupon
continuation and its universally checked physical guarantees. -/

namespace Cake.Cubic.DrainTrialInput

open Cake.NearCubic Cake.NearCubic.Dialogue MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {n r : ℕ} {A : Fin n → Type*} (D : DrainTrialInput n) (S : D.SampleInput A)
  (start : ∀ h, Fin r → D.PureStart S h)

def pureCouponData (pivot : Fin n) : DrainCouponData n r where
  candidate h j := (((D.pureCandidate S start h j).headD [], (D.pureCandidate S start h j).tail),
    D.pureUntouched S start h j)
  amount h := D.pureTarget S start pivot h / D.scale h
  comparison h := (D.scale, fun i => D.pureTrainingThreshold S i h)
  before := D.pureBeforeCoupon S start pivot

variable {v : Fin n → Valuation} (V : D.Valid v) (sv : S.Valid (v := v))

theorem pureCouponData_eq : D.pureCouponData S start (D.firstBuyer V) =
    checkedCouponData V S sv (D.checkedStarts S V sv start) := by
  unfold pureCouponData checkedCouponData
  congr 1
  · funext h j
    simp only [firstGroup, nextGroups, pureCandidate_eq, pureUntouched_eq]
  · funext h
    rw [pureTarget_eq]
  · simp only [pureTrainingThreshold_eq]
  · funext h
    rw [pureBeforeCoupon_eq]

theorem pureCouponContinuation_eq [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    (D.pureCouponData S start (D.firstBuyer V)).continuation m seed =
      couponContinuation V S sv (D.checkedStarts S V sv start) m seed := by
  rw [pureCouponData_eq D S start V sv, checkedCouponData_continuation]

include sv in
theorem pureCouponContinuation_checked [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    Checked v (fun result => ∀ out, result = some out → DrainOutputCertified (D := D) (v := v) out)
      (n*(m*(2*(n+1)))) ((D.pureCouponData S start (D.firstBuyer V)).continuation m seed) := by
  rw [pureCouponContinuation_eq D S start V sv]
  exact couponContinuation_checked V S sv (D.checkedStarts S V sv start) m seed

include sv in
theorem pureCouponContinuation_feasible [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    Feasible v ((D.pureCouponData S start (D.firstBuyer V)).continuation m seed) := by
  rw [pureCouponContinuation_eq D S start V sv]
  exact couponContinuation_feasible V S sv (D.checkedStarts S V sv start) m seed

end
end Cake.Cubic.DrainTrialInput
