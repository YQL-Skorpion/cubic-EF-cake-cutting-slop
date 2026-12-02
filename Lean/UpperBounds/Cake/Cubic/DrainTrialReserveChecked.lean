import Cake.Cubic.DrainCompleteMachine
import Cake.Cubic.DrainTrialReserveSeedLaw

/-! At the reserve boundary the compiled stage uses precisely the selected
physical charts and the certified comparison table. -/

namespace Cake.Cubic.DrainTrialInput

open NearCubic NearCubic.Physical
open scoped Classical
noncomputable section

variable {n r : ℕ} {A : Fin n → Type*} {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))

private theorem cast_drawStarts {L M : ∀ h, Finset (D.Index h)} (e : L = M)
    (hl : ∀ h, 0 < (L h).card) (hm : ∀ h, 0 < (M h).card) (seed : DrainReserve.ReserveSeeds n r) :
    (e.symm ▸ DrainReserve.drawStarts M hm seed) = DrainReserve.drawStarts L hl seed := by
  subst M
  rfl

theorem checkedStarts_drawStarts (seed : DrainReserve.ReserveSeeds n r) :
    D.checkedStarts S V sv (DrainReserve.drawStarts (D.pureSurvivors S) (D.pureSurvivors_positive S V sv) seed) =
      DrainReserve.drawStarts (survivors V S sv)
        (fun h => by have := (survivor_count_and_value V S sv h).2.2.2; omega) seed :=
  cast_drawStarts (pureSurvivors_eq D S V sv) _ _ seed

theorem checkedReservation_fromTape (tape : RandomTape) (normalize : Fin n → ℝ) (cap : ℝ)
    (reg : SeedMachine.Register) (seeds : decodeReserveSeeds (n := n) (r := r) reg = reserveSeedsOfTape tape) :
    let start := fun h j => reserveStartsOfTape (r := r) V S sv tape (h,j)
    checkedReservation (D.firstBuyer V) (normalize,cap) (D.pureBeforeReserve S,reg) =
      if reserveAccept V S sv start normalize cap then some (checkedCouponData V S sv start) else none := by
  let pureStart := DrainReserve.drawStarts (D.pureSurvivors S) (D.pureSurvivors_positive S V sv)
    (reserveSeedsOfTape (r := r) tape)
  let start := fun h j => reserveStartsOfTape (r := r) V S sv tape (h,j)
  have startEq : D.checkedStarts S V sv pureStart = start := by
    exact (checkedStarts_drawStarts V S sv (reserveSeedsOfTape tape)).trans
      (draws_eq_reserveStartsOfTape (r := r) V S sv tape)
  have physical : storedReservation (r := r) (D.pureBeforeReserve S,reg) =
      DrainReserve.charts (D.pureSurvivors S) (fun h => (S.table h).stock) pureStart := by
    unfold storedReservation pureBeforeReserve
    dsimp only
    rw [seeds, DrainReserve.seededChartsFromLists_encoded, DrainReserve.seededCharts,
      dif_pos (D.pureSurvivors_positive S V sv)]
    congr 2
    funext h g
    exact (sv.stock h g).symm
  have acceptEq : DrainCouponSetup.reserveWithin normalize cap
      (DrainReserve.charts (D.pureSurvivors S) (fun h => (S.table h).stock) pureStart) ↔
      reserveAccept V S sv start normalize cap := by
    unfold DrainCouponSetup.reserveWithin reserveAccept
    change (∀ i, normalize i * total i (D.pureReserveBank S pureStart) ≤ cap) ↔ _
    rw [← pureReserveBank_eq D S V sv, startEq]
  change checkedReservation (D.firstBuyer V) (normalize,cap) (D.pureBeforeReserve S,reg) =
    if reserveAccept V S sv start normalize cap then _ else _
  unfold checkedReservation
  dsimp only
  rw [physical]
  by_cases pass : reserveAccept V S sv start normalize cap
  · rw [if_pos pass, if_pos (acceptEq.mpr pass)]
    change some ((D.pureCouponSetup S).couponData
      (DrainReserve.charts (D.pureSurvivors S) (fun h => (S.table h).stock) pureStart) (D.firstBuyer V)) =
      some (checkedCouponData V S sv start)
    rw [pureCouponSetup_eq, pureCouponData_eq, startEq]
  · rw [if_neg pass, if_neg (fun h => pass (acceptEq.mp h))]

end

end Cake.Cubic.DrainTrialInput
