import Cake.Cubic.CompactExitCertified

/-! The fixed compact parameters turn the actual recorded preparation
and successful coupon batch into the certificate consumed by the exit. -/
namespace Cake.Cubic

open NearCubic NearCubic.Physical Market
open scoped Classical BigOperators
noncomputable section

variable {n m : ℕ} [NeZero n] {v : Fin n → Valuation} {bank : List (Cell n)}
variable {H : ChartTable n (Fin (CompactParameters.parentCount n))} {S : CompactStock H}

theorem CompactMenuRun.find_reference_snapshot {q rounds : ℕ} {H : ChartTable n (Fin q)} {S : CompactStock H}
    (menu : CompactMenuRun H S m rounds) (R : menu.Run) (ref : Fin n) :
    ∃ c, (R.snapshots.find? (fun s => decide (s.center = ref))) = some c := by
  have listed : ref ∈ R.snapshots.map CenterSnapshot.center := by rw [R.snapshots_centers]; simp
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp listed
  exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨c,hc,decide_eq_true eq⟩)

theorem CompactExitCertificate.ofFromRun (menu : CompactMenuRun H S m CompactParameters.rounds) (R : menu.Run)
    (irregular : List (PricedGroup n))
    (cleanup : CleanupSelection S.physicalScale (menu.cleanupItems R irregular) (4 / (CompactParameters.parentCount n : ℝ)))
    (hn : 2 ≤ n) (valid : (compactTrainingTable H menu.samples).Valid v)
    (histogram : ∀ i, (∑ g, |H.numeric.raw i g - 1 / (CompactParameters.parentCount n : ℝ)|) / 2 ≤
      CompactParameters.histogramTolerance / (n : ℝ))
    (bankContent : ∀ x, (∑ j, (atPoint x).cells (H.cells j)) = (atPoint x).cells bank)
    {out : CompactCouponBatch n}
    (prepared : CompactPreparedPost H v S CompactParameters.touched
      (CompactPreparedCoupons.fromRun H S menu R irregular cleanup))
    (bought : CompactCouponBatchPost v S.physicalScale (menu.couponThreshold R) CompactParameters.touched
      (menu.compactCouponTarget R irregular cleanup) (List.finRange n) (menu.couponStock R) out) :
    CompactExitCertificate menu R v bank CompactParameters.touched
      (CompactPreparedCoupons.fromRun H S menu R irregular cleanup,out) := by
  have limits := CompactParameters.size_bounds hn
  refine ⟨prepared,bought,valid,bankContent,fun i => ?_,rfl,rfl,rfl⟩
  exact menu.couponResidue_scaled_mass R valid bought hn limits.2.1 CompactParameters.basic.2.2.1
    limits.2.2.1 limits.2.2.2.1 histogram i

theorem CompactExitCertificate.ofRecordedPreparation (observed : CompactSamples n (CompactParameters.parentCount n) m)
    (irregular : List (PricedGroup n)) (pivot : Fin n)
    (hn : 2 ≤ n) (valid : (compactTrainingTable H observed).Valid v)
    (histogram : ∀ i, (∑ g, |H.numeric.raw i g - 1 / (CompactParameters.parentCount n : ℝ)|) / 2 ≤
      CompactParameters.histogramTolerance / (n : ℝ))
    (bankContent : ∀ x, (∑ j, (atPoint x).cells (H.cells j)) = (atPoint x).cells bank)
    {p : CompactExitData n (CompactParameters.parentCount n)}
    (found : prepareCompactCoupons H S CompactParameters.rounds observed irregular pivot = some p.1)
    (prepared : CompactPreparedPost H v S CompactParameters.touched p.1)
    (bought : CompactCouponBatchPost v p.1.scale p.1.threshold CompactParameters.touched p.1.target
      (List.finRange n) (p.1.live.toList.map H.cells) p.2) :
    let menu : CompactMenuRun H S m CompactParameters.rounds := ⟨observed,
      (compactTrainingTable H observed).tryCompactRun S.physicalScale compactCenterSamples
        (4 / (CompactParameters.parentCount n : ℝ)) CompactParameters.rounds (List.finRange n) S.eligibleParents⟩
    ∃ R : menu.Run, menu.result = some R ∧ CompactExitCertificate menu R v bank CompactParameters.touched p := by
  obtain ⟨R,cleanup,hR,_,same⟩ := prepareCompactCoupons_readout observed irregular pivot found
  rcases p with ⟨p,out⟩
  change p = _ at same
  subst p
  exact ⟨R,hR,CompactExitCertificate.ofFromRun _ R irregular cleanup hn valid histogram bankContent prepared bought⟩

end
end Cake.Cubic
