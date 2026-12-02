import Cake.Cubic.SegmentedCouponMeasurable
import Cake.Cubic.DrainTrialProposal

/-! The reserved drain candidates are finitely indexed. A named candidate
and its supplied seed give the recorded physical proposal measurably. -/

namespace Cake.Cubic.DrainTrialInput

open Cake.NearCubic Cake.NearCubic.Dialogue MeasureTheory
open scoped Classical
noncomputable section

variable {n r : ℕ} {A : Fin n → Type*}
variable {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))
  (start : ∀ h, Fin r → DrainReserve.Start (survivors V S sv) h)

theorem borel_proposal (h : Fin n) :
    BorelFamily (fun p : Fin r × UnitPoint => proposal V S sv start h p.1 p.2) := by
  have first : Measurable (firstGroup V S sv start h) := measurable_of_countable _
  have next : Measurable (nextGroups V S sv start h) := measurable_of_countable _
  exact (borel_segmentedCoupon h).comp (((first.prodMk next).comp measurable_fst).prodMk
    (measurable_snd.prodMk (measurable_const (a := target V S sv start h / D.scale h))))

theorem borel_testedProposal (h : Fin n) :
    BorelFamily (fun p : Fin r × UnitPoint => testedProposal V S sv start h p.1 p.2) := by
  have decideOutcome : Measurable (fun p : (Fin r × UnitPoint) × Option (SegmentedCoupon n) =>
      p.2.filter (fun out => decide (ProposalPasses V S sv h out))) :=
    (measurable_filterSegmentedCoupon h).comp
      ((measurable_const (a := (D.scale, fun i => (trained V S sv).threshold i h))).prodMk measurable_snd)
  exact (borel_proposal V S sv start h).bind
    (f := fun _ result => Dialogue.ret (result.filter (fun out => decide (ProposalPasses V S sv h out))))
    (BorelFamily.ret decideOutcome)

end
end Cake.Cubic.DrainTrialInput
