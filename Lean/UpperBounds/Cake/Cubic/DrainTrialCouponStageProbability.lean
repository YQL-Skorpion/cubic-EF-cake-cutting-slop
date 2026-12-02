import Cake.Cubic.DrainCouponStageExecution
import Cake.Cubic.DrainTrialProbabilityBudget
import Cake.Cubic.DrainTrialHandoffProbability

/-! The actual coupon-stage replay, under any legal prefixed policy, fails
only when one owner's fresh bounded list consists entirely of bad seeds. -/

namespace Cake.Cubic.DrainTrialInput

open MeasureTheory ProbabilityTheory NearCubic NearCubic.Dialogue Set Finset
open scoped ENNReal BigOperators Classical
noncomputable section

private theorem allCouponBadProbability (n m r : ℕ) [NeZero r] {failed : Set RandomTape}
    (bad : Fin n → Set (CouponAttempt r)) (measurable : ∀ h, MeasurableSet (bad h)) (p : ℝ≥0∞)
    (small : ∀ h, ((uniformOn (Set.univ : Set (Fin r))).prod uniformUnit) (bad h) ≤ p)
    (path : ∀ tape ∈ failed, ∃ h, ∀ seed ∈ couponSeedLists n m r (SeedMachine.tapePrefix (n*m+n*m) tape) h,
      seed ∈ bad h) : tapeLaw failed ≤ (n : ℝ≥0∞) * p^m := by
  let μ := (uniformOn (Set.univ : Set (Fin r))).prod uniformUnit
  let draws := couponSeedPairs n m r ∘ SeedMachine.tapePrefix (n*m+n*m)
  let indices (h : Fin n) : Fin m ↪ Fin (n*m) :=
    ⟨fun j => finProdFinEquiv (h, j), fun i j same => congrArg Prod.snd (finProdFinEquiv.injective same)⟩
  let row (h : Fin n) : Finset (Fin (n*m)) := Finset.univ.map (indices h)
  let allBad (h : Fin n) : Set (Fin (n*m) → CouponAttempt r) :=
    (row h : Set (Fin (n*m))).pi (fun _ => bad h)
  have drawMeas : Measurable draws :=
    (measurable_couponSeedPairs n m r).comp (SeedMachine.measurable_tapePrefix _)
  have contained : failed ⊆ ⋃ h, draws ⁻¹' allBad h := by
    intro tape ht
    obtain ⟨h, fail⟩ := path tape ht
    refine Set.mem_iUnion.mpr ⟨h, ?_⟩
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact fail _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have rejectBound (h : Fin n) : tapeLaw (draws ⁻¹' allBad h) ≤ p ^ m := by
    have mh : MeasurableSet (allBad h) := MeasurableSet.pi (row h).finite_toSet.countable
      (fun _ _ => measurable h)
    calc
      tapeLaw (draws ⁻¹' allBad h) = (tapeLaw.map draws) (allBad h) := (Measure.map_apply drawMeas mh).symm
      _ = (μ (bad h)) ^ m := by
        change (tapeLaw.map (couponSeedPairs n m r ∘ SeedMachine.tapePrefix (n*m+n*m))) (allBad h) = _
        rw [couponSeedPairs_law]
        change (Measure.pi (fun _ : Fin (n*m) => μ))
          ((row h : Set (Fin (n*m))).pi (fun _ => bad h)) = _
        rw [Measure.pi_pi_finset, Finset.prod_const]
        simp [row]
      _ ≤ p ^ m := pow_le_pow_left' (small h) m
  calc
    _ ≤ tapeLaw (⋃ h, draws ⁻¹' allBad h) := measure_mono contained
    _ ≤ ∑' h, tapeLaw (draws ⁻¹' allBad h) := measure_iUnion_le _
    _ = ∑ h, tapeLaw (draws ⁻¹' allBad h) := tsum_fintype _
    _ ≤ ∑ _h : Fin n, p ^ m := Finset.sum_le_sum (fun h _ => rejectBound h)
    _ = _ := by simp [nsmul_eq_mul]

variable {n r : ℕ} [NeZero r] {A : Fin n → Type*} {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))
  (start : ∀ h, Fin r → BlockStart V S sv h)

abbrev couponHorizon (n m : ℕ) := n*m+n*m + n*(m*(2*(n+1)))

theorem couponStage_goodTags_failure_le (m : ℕ)
    (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n))
    (δ : ℝ) (nonneg : 0 ≤ δ) (cap : 2 * δ ≤ 1)
    (good : ∀ h, (3 / 4 : ℝ) * r ≤ (goodTags V S sv start h δ).card)
    (π : ReplyPolicy v) {j : ℕ} (late : couponHorizon n m ≤ j) :
    let next := (couponStageMachine (r := r) m render fallback).withInitial
      (.inl (some (checkedCouponData V S sv start), SeedMachine.start))
    tapeLaw {tape | couponStageOutput m (next.decode (next.compile.state π tape j)) = none} ≤
      (n : ℝ≥0∞) * (ENNReal.ofReal (1 - (3 / 4) * (1 - 2 * δ))) ^ m := by
  let p := ENNReal.ofReal (1 - (3 / 4) * (1 - 2 * δ))
  choose E em es eall using fun h => proposal_failure_cover V S sv start h δ nonneg cap (good h)
  apply allCouponBadProbability n m r E em p es
  intro tape failure
  have cert (seed : CouponSeed n m) : Checked v
      (fun result => ∃ out, result = finalizeCoupons V S sv start out ∧
        ∀ h, FirstCouponPost V S sv start h (couponSeedLists n m r seed h) (out h))
      (n*(m*(2*(n+1)))) (couponRead m (some (checkedCouponData V S sv start),seed)) := by
    unfold couponRead
    simp only [Option.elim_some, checkedCouponData_continuation]
    exact couponContinuation_checked_collection V S sv start m seed
  have chosen := couponStage_checked m render fallback (some (checkedCouponData V S sv start))
    rfl π tape cert
  let next := (couponStageMachine (r := r) m render fallback).withInitial
    (.inl (some (checkedCouponData V S sv start), SeedMachine.start))
  have stop : next.compile.stopped π tape (couponHorizon n m) := chosen.2
  obtain ⟨collection, final, post⟩ := chosen.1
  change couponStageOutput m (next.decode (next.compile.state π tape j)) = none at failure
  rw [next.compile.state_freeze π tape late stop] at failure
  have f : finalizeCoupons V S sv start collection = none := final.symm.trans failure
  obtain ⟨h, exhausted⟩ := finalizeCoupons_failed V S sv start collection f
  refine ⟨h, ?_⟩
  intro seed hs
  obtain ⟨out, priced, fails⟩ := FirstCouponPost.all_rejected V S sv start (post h) exhausted hs
  exact eall h seed out priced fails

theorem couponStage_default_failure_le (m : ℕ)
    (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n))
    (good : ∀ h, (3 / 4 : ℝ) * r ≤ (goodTags V S sv start h DrainParameters.endpointTolerance).card)
    (π : ReplyPolicy v) {j : ℕ} (late : couponHorizon n (DrainParameters.couponCount n) ≤ j)
    (same : m = DrainParameters.couponCount n) :
    let next := (couponStageMachine (r := r) m render fallback).withInitial
      (.inl (some (checkedCouponData V S sv start), SeedMachine.start))
    tapeLaw {tape | couponStageOutput m (next.decode (next.compile.state π tape j)) = none} ≤
      ENNReal.ofReal (1 / 100) := by
  subst m
  have small : (1 - (3 / 4) * (1 - 2 * DrainParameters.endpointTolerance) : ℝ) ≤ 2⁻¹ := by
    norm_num [DrainParameters.endpointTolerance]
  have bound := couponStage_goodTags_failure_le V S sv start _ render fallback
    DrainParameters.endpointTolerance (by norm_num [DrainParameters.endpointTolerance])
    (by norm_num [DrainParameters.endpointTolerance]) good π late
  apply bound.trans
  have pow := pow_le_pow_left' (ENNReal.ofReal_le_ofReal small) (DrainParameters.couponCount n)
  calc
    _ ≤ (n : ℝ≥0∞) * (ENNReal.ofReal (2⁻¹ : ℝ)) ^ (DrainParameters.couponCount n) := by gcongr
    _ = ENNReal.ofReal ((n : ℝ) * (2⁻¹ : ℝ) ^ DrainParameters.couponCount n) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (DrainParameters.linear_trials_error V.population)

end

end Cake.Cubic.DrainTrialInput
