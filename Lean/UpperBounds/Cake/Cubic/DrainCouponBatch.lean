import Cake.Cubic.DrainCouponMeasurable
import Cake.Cubic.GroupedTraining
import Cake.Cubic.SeededDialogueSafety
import Cake.Cubic.SeedPairs

/-! A bounded coupon search tries the fresh candidate/offset pairs in
order and returns the first one passing the measured endpoint tests. -/

namespace Cake.Cubic.DrainTrialInput

open Cake.NearCubic Cake.NearCubic.Dialogue MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
noncomputable section

variable {n r m : ℕ} {A : Fin n → Type*}
variable {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))
  (start : ∀ h, Fin r → DrainReserve.Start (survivors V S sv) h)

abbrev CouponAttempt (r : ℕ) := Fin r × UnitPoint
abbrev AcceptedCoupon (n r : ℕ) := CouponAttempt r × SegmentedCoupon n

def firstTestedCoupon (h : Fin n) : List (CouponAttempt r) → Dialogue (Fin n) (Option (AcceptedCoupon n r))
  | [] => .ret none
  | seed :: rest => (testedProposal V S sv start h seed.1 seed.2).bind fun result =>
      result.elim (firstTestedCoupon h rest) (fun out => .ret (some (seed, out)))

inductive FirstCouponPost (h : Fin n) : List (CouponAttempt r) → Option (AcceptedCoupon n r) → Prop
  | empty : FirstCouponPost h [] none
  | accept {u : CouponAttempt r} {rest : List (CouponAttempt r)} {out : SegmentedCoupon n}
      (priced : ProposalPriced V S sv start h u.1 u.2 out) (passes : ProposalPasses V S sv h out) :
      FirstCouponPost h (u :: rest) (some (u, out))
  | reject {u : CouponAttempt r} {rest : List (CouponAttempt r)} {out : SegmentedCoupon n}
      {result : Option (AcceptedCoupon n r)}
      (priced : ProposalPriced V S sv start h u.1 u.2 out) (fails : ¬ ProposalPasses V S sv h out)
      (remaining : FirstCouponPost h rest result) : FirstCouponPost h (u :: rest) result

theorem firstTestedCoupon_checked (h : Fin n) (seeds : List (CouponAttempt r)) :
    Checked v (FirstCouponPost V S sv start h seeds) (seeds.length * (2 * (n + 1)))
      (firstTestedCoupon V S sv start h seeds) := by
  induction seeds with
  | nil => exact Checked.ret FirstCouponPost.empty
  | cons seed seeds ih =>
    have head := testedProposal_checked V S sv start h seed.1 seed.2
    have charge : (seed :: seeds).length * (2 * (n + 1)) =
        2 * (n + 1) + seeds.length * (2 * (n + 1)) := by
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [firstTestedCoupon, charge]
    apply head.bind (n := seeds.length * (2 * (n + 1)))
    rintro reply ⟨out, priced, eq⟩
    by_cases passes : ProposalPasses V S sv h out
    · rw [if_pos passes] at eq
      subst reply
      exact Checked.ret (FirstCouponPost.accept priced passes)
    · rw [if_neg passes] at eq
      subst reply
      exact ih.post fun _ tail => FirstCouponPost.reject priced passes tail

theorem FirstCouponPost.accepted {h : Fin n} {draws : List (CouponAttempt r)}
    {result : Option (AcceptedCoupon n r)} (cert : FirstCouponPost V S sv start h draws result)
    {u : CouponAttempt r} {out : SegmentedCoupon n} (found : result = some (u, out)) :
    u ∈ draws ∧ ProposalPriced V S sv start h u.1 u.2 out ∧ ProposalPasses V S sv h out := by
  induction cert with
  | empty => simp at found
  | accept priced passes =>
    cases found
    exact ⟨by simp, priced, passes⟩
  | reject _ _ _ ih =>
    obtain ⟨source, priced, passes⟩ := ih found
    exact ⟨List.mem_cons_of_mem _ source, priced, passes⟩

theorem FirstCouponPost.all_rejected {h : Fin n} {draws : List (CouponAttempt r)}
    {result : Option (AcceptedCoupon n r)} (cert : FirstCouponPost V S sv start h draws result)
    (failed : result = none) {u : CouponAttempt r} (drawn : u ∈ draws) :
    ∃ out, ProposalPriced V S sv start h u.1 u.2 out ∧ ¬ ProposalPasses V S sv h out := by
  induction cert with
  | empty => simp at drawn
  | accept _ _ => simp at failed
  | reject priced fails _ ih =>
    rcases List.mem_cons.mp drawn with eq | rest
    · cases eq
      exact ⟨_, priced, fails⟩
    · exact ih failed rest

theorem borel_firstTestedCoupon (h : Fin n) : BorelFamily (firstTestedCoupon V S sv start h) := by
  let Entry := CouponAttempt r
  have fixed : ∀ k, BorelFamily (fun xs : Fin k → Entry => firstTestedCoupon V S sv start h (List.ofFn xs)) := by
    intro k
    induction k with
    | zero => simpa only [List.ofFn_zero, firstTestedCoupon] using BorelFamily.ret measurable_const
    | succ k ih =>
      let Input := Fin (k + 1) → Entry
      have head : Measurable (fun p : Input => p 0) := measurable_pi_apply _
      have tail : Measurable (fun p : Input => fun j : Fin k => p j.succ) :=
        measurable_pi_lambda _ fun j => measurable_pi_apply j.succ
      have here : BorelFamily (fun p : Input => testedProposal V S sv start h (p 0).1 (p 0).2) :=
        (borel_testedProposal V S sv start h).comp head
      have next : BorelFamily (fun p : Input => firstTestedCoupon V S sv start h (List.ofFn fun j => p j.succ)) :=
        ih.comp tail
      have found : BorelFamily (fun p : Input × SegmentedCoupon n =>
          Dialogue.ret (ι := Fin n) (some (p.1 0, p.2))) :=
        BorelFamily.ret (measurable_option_some.comp ((head.comp measurable_fst).prodMk measurable_snd))
      simpa only [List.ofFn_succ, firstTestedCoupon] using here.bind (borel_option_cases found next)
  intro s k
  exact measurable_from_list_prod fun j => fixed j s k

def collectCoupons (seeds : Fin n → List (CouponAttempt r)) :
    Dialogue (Fin n) (Fin n → Option (AcceptedCoupon n r)) :=
  Dialogue.gather n fun h => firstTestedCoupon V S sv start h (seeds h)

theorem borel_collectCoupons : BorelFamily (collectCoupons V S sv start) :=
  borel_gather n _ (fun h => (borel_firstTestedCoupon V S sv start h).comp (measurable_pi_apply h))

theorem collectCoupons_checked (seeds : Fin n → List (CouponAttempt r)) (length : ∀ h, (seeds h).length = m) :
    Checked v (fun out => ∀ h, FirstCouponPost V S sv start h (seeds h) (out h)) (n * (m * (2 * (n + 1))))
      (collectCoupons V S sv start seeds) := by
  apply Dialogue.gather_checked
  intro h
  simpa only [length h] using firstTestedCoupon_checked V S sv start h (seeds h)

def couponSeedPairs (n m r : ℕ) [NeZero r] (seed : Fin (n*m+n*m) → UnitPoint)
    (i : Fin (n*m)) : CouponAttempt r :=
  (uniformTag r (trainingPair seed i).1, (trainingPair seed i).2)

theorem measurable_couponSeedPairs (n m r : ℕ) [NeZero r] : Measurable (couponSeedPairs n m r) :=
  measurable_pi_lambda _ fun i => ((uniformTag_measurable r).comp (measurable_trainingPair i).fst).prodMk
    (measurable_trainingPair i).snd

theorem couponSeedPairs_law (n m r : ℕ) [NeZero r] :
    tapeLaw.map (couponSeedPairs n m r ∘ SeedMachine.tapePrefix (n*m+n*m)) =
      Measure.pi (fun _ : Fin (n*m) => (uniformOn (Set.univ : Set (Fin r))).prod uniformUnit) := by
  let read : UnitPoint × UnitPoint → CouponAttempt r := Prod.map (uniformTag r) id
  have hread : Measurable read := (uniformTag_measurable r).prodMap measurable_id
  have productMeas : Measurable (fun q : Fin (n*m) → UnitPoint × UnitPoint => fun i => read (q i)) :=
    measurable_pi_lambda _ fun i => hread.comp (measurable_pi_apply i)
  have eq : couponSeedPairs n m r ∘ SeedMachine.tapePrefix (n*m+n*m) =
      (fun q i => read (q i)) ∘ SeedMachine.tapePairs (n*m) := by
    funext tape i
    rfl
  have readLaw : (uniformUnit.prod uniformUnit).map read =
      (uniformOn (Set.univ : Set (Fin r))).prod uniformUnit := by
    rw [show read = Prod.map (uniformTag r) id from rfl,
      ← Measure.map_prod_map _ _ (uniformTag_measurable r) measurable_id,
      uniformTag_law, Measure.map_id]
  rw [eq, ← Measure.map_map productMeas (SeedMachine.measurable_tapePairs _),
    SeedMachine.tapePairs_law]
  haveI : IsProbabilityMeasure ((uniformUnit.prod uniformUnit).map read) :=
    Measure.isProbabilityMeasure_map hread.aemeasurable
  rw [Measure.pi_map_pi (μ := fun _ : Fin (n*m) => uniformUnit.prod uniformUnit)
    (fun _ => hread.aemeasurable), readLaw]

def couponSeedLists (n m r : ℕ) [NeZero r] (seed : Fin (n*m+n*m) → UnitPoint)
    (h : Fin n) : List (CouponAttempt r) :=
  List.ofFn (fun j : Fin m => couponSeedPairs n m r seed (finProdFinEquiv (h,j)))

theorem measurable_couponSeedLists (n m r : ℕ) [NeZero r] : Measurable (couponSeedLists n m r) :=
  measurable_pi_lambda _ fun h => (measurable_list_ofFn m).comp (measurable_pi_lambda _ fun j =>
    (measurable_pi_apply (finProdFinEquiv (h, j))).comp (measurable_couponSeedPairs n m r))

abbrev CouponCollection (n r : ℕ) := Fin n → Option (AcceptedCoupon n r)

def couponBatchDialogue [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    Dialogue (Fin n) (CouponCollection n r) :=
  collectCoupons V S sv start (couponSeedLists n m r seed)

theorem borel_couponBatchDialogue [NeZero r] (m : ℕ) :
    BorelFamily (fun p : Unit × (Fin (n*m+n*m) → UnitPoint) => couponBatchDialogue V S sv start m p.2) :=
  (borel_collectCoupons V S sv start).comp ((measurable_couponSeedLists n m r).comp measurable_snd)

theorem couponBatchDialogue_checked [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    Checked v (fun out => ∀ h, FirstCouponPost V S sv start h (couponSeedLists n m r seed h) (out h))
      (n * (m * (2*(n+1)))) (couponBatchDialogue V S sv start m seed) :=
  collectCoupons_checked V S sv start _ (fun _ => List.length_ofFn)

def couponBatchMachine [NeZero r] (m : ℕ) (render : CouponCollection n r → Allocation (Fin n))
    (fallback : Allocation (Fin n)) : TranscriptMachine (Fin n) (SeededState (n*m+n*m) Unit) :=
  seededMachine (borel_couponBatchDialogue V S sv start m) () render fallback

def couponBatchOutput [NeZero r] (m : ℕ) (render : CouponCollection n r → Allocation (Fin n))
    (fallback : Allocation (Fin n)) (π : ReplyPolicy v) : RandomTape → CouponCollection n r :=
  seededOutput (borel_couponBatchDialogue V S sv start m) () render fallback π (fun _ => none) (n*(m*(2*(n+1))))

theorem measurable_couponBatchOutput [NeZero r] (m : ℕ) (render : CouponCollection n r → Allocation (Fin n))
    (fallback : Allocation (Fin n)) (π : ReplyPolicy v) :
    Measurable (couponBatchOutput V S sv start m render fallback π) :=
  measurable_seededOutput (borel_couponBatchDialogue V S sv start m) () render fallback π _ _

theorem couponBatchOutput_checked [NeZero r] (m : ℕ) (render : CouponCollection n r → Allocation (Fin n))
    (fallback : Allocation (Fin n)) (π : ReplyPolicy v) (tape : RandomTape) :
    (∀ h, FirstCouponPost V S sv start h (couponSeedLists n m r (SeedMachine.tapePrefix (n*m+n*m) tape) h)
      (couponBatchOutput V S sv start m render fallback π tape h)) ∧
    (couponBatchMachine V S sv start m render fallback).compile.stopped π tape (n*m+n*m+n*(m*(2*(n+1)))) :=
  seededOutput_checked (borel_couponBatchDialogue V S sv start m) () render fallback π _ tape
    (post := fun seed out => ∀ h, FirstCouponPost V S sv start h (couponSeedLists n m r seed h) (out h))
    (couponBatchDialogue_checked V S sv start m)

theorem couponBatchMachine_queryBound [NeZero r] (m : ℕ) (render : CouponCollection n r → Allocation (Fin n))
    (fallback : Allocation (Fin n)) (π : ReplyPolicy v) (tape : RandomTape) :
    (couponBatchMachine V S sv start m render fallback).compile.totalQueries π tape ≤
      ((n*(m*(2*(n+1))) : ℕ) : ℝ≥0∞) :=
  seededMachine_totalQueries_le (borel_couponBatchDialogue V S sv start m) () render fallback π tape
    (couponBatchOutput_checked V S sv start m render fallback π tape).2

def commitCouponCollection (out : CouponCollection n r) : Option (CouponResult n) :=
  if ready : ∀ h, (out h).isSome then
    let get h := (out h).get (ready h)
    some (couponResult V S sv start (fun h => (get h).1.1) (fun h => (get h).2))
  else none

theorem commitCouponCollection_certified (out : CouponCollection n r) (seeds : Fin n → List (CouponAttempt r))
    (cert : ∀ h, FirstCouponPost V S sv start h (seeds h) (out h))
    {P : CouponResult n} (committed : commitCouponCollection V S sv start out = some P) :
    P.Certified V S sv start := by
  by_cases ready : ∀ h, (out h).isSome
  · let get h := (out h).get (ready h)
    have accepted (h : Fin n) := FirstCouponPost.accepted V S sv start (cert h)
      (show out h = some ((get h).1, (get h).2) by
      exact (Option.some_get (ready h)).symm)
    have result := couponResult_certified V S sv start (fun h => (get h).1.1)
      (fun h => (get h).1.2) (fun h => (get h).2) (fun h => (accepted h).2.1) (fun h => (accepted h).2.2)
    simp only [commitCouponCollection, dif_pos ready, Option.some.injEq] at committed
    rw [← committed]
    exact result
  · simp [commitCouponCollection, ready] at committed

theorem commitCouponCollection_isSome (out : CouponCollection n r) :
    (commitCouponCollection V S sv start out).isSome ↔ ∀ h, (out h).isSome := by
  by_cases ready : ∀ h, (out h).isSome <;> simp [commitCouponCollection, ready]

/-- A measurable set that contains every possible failed legal reply
gives a pathwise inclusion in the fresh all-bad event for that owner. -/
theorem couponBatch_failure_le [NeZero r] (m : ℕ) (render : CouponCollection n r → Allocation (Fin n))
    (fallback : Allocation (Fin n)) (π : ReplyPolicy v) (bad : Fin n → Set (CouponAttempt r))
    (badMeasurable : ∀ h, MeasurableSet (bad h)) (p : Fin n → ℝ≥0∞)
    (small : ∀ h, ((uniformOn (Set.univ : Set (Fin r))).prod uniformUnit) (bad h) ≤ p h)
    (rejection : ∀ (h : Fin n) (u : CouponAttempt r) out,
      ProposalPriced V S sv start h u.1 u.2 out → ¬ ProposalPasses V S sv h out → u ∈ bad h) :
    tapeLaw {tape | ∃ h, couponBatchOutput V S sv start m render fallback π tape h = none} ≤ ∑ h, p h ^ m := by
  let μ := (uniformOn (Set.univ : Set (Fin r))).prod uniformUnit
  let draws := couponSeedPairs n m r ∘ SeedMachine.tapePrefix (n*m+n*m)
  let indices (h : Fin n) : Fin m ↪ Fin (n*m) :=
    ⟨fun j => finProdFinEquiv (h, j), fun i j same => congrArg Prod.snd (finProdFinEquiv.injective same)⟩
  let row (h : Fin n) : Finset (Fin (n*m)) := Finset.univ.map (indices h)
  let allBad (h : Fin n) : Set (Fin (n*m) → CouponAttempt r) :=
    (row h : Set (Fin (n*m))).pi (fun _ => bad h)
  have drawMeas : Measurable draws :=
    (measurable_couponSeedPairs n m r).comp (SeedMachine.measurable_tapePrefix _)
  have contained : {tape | ∃ h, couponBatchOutput V S sv start m render fallback π tape h = none} ⊆
      ⋃ h, draws ⁻¹' allBad h := by
    rintro tape ⟨h, failed⟩
    refine Set.mem_iUnion.mpr ⟨h, ?_⟩
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    have cert := (couponBatchOutput_checked V S sv start m render fallback π tape).1 h
    have drawn : draws tape (indices h i) ∈ couponSeedLists n m r (SeedMachine.tapePrefix (n*m+n*m) tape) h :=
      List.mem_ofFn.mpr ⟨i, rfl⟩
    obtain ⟨out, priced, fails⟩ := FirstCouponPost.all_rejected V S sv start cert failed drawn
    exact rejection h _ out priced fails
  have rejectBound (h : Fin n) : tapeLaw (draws ⁻¹' allBad h) ≤ p h ^ m := by
    have mh : MeasurableSet (allBad h) := MeasurableSet.pi (row h).finite_toSet.countable
      (fun _ _ => badMeasurable h)
    calc
      tapeLaw (draws ⁻¹' allBad h) = (tapeLaw.map draws) (allBad h) := (Measure.map_apply drawMeas mh).symm
      _ = (μ (bad h)) ^ m := by
        change (tapeLaw.map (couponSeedPairs n m r ∘ SeedMachine.tapePrefix (n*m+n*m))) (allBad h) = _
        rw [couponSeedPairs_law]
        change (Measure.pi (fun _ : Fin (n*m) => μ))
          ((row h : Set (Fin (n*m))).pi (fun _ => bad h)) = (μ (bad h)) ^ m
        rw [Measure.pi_pi_finset, Finset.prod_const]
        simp [row]
      _ ≤ p h ^ m := pow_le_pow_left' (small h) m
  calc
    tapeLaw _ ≤ tapeLaw (⋃ h, draws ⁻¹' allBad h) := measure_mono contained
    _ ≤ ∑' h, tapeLaw (draws ⁻¹' allBad h) := measure_iUnion_le _
    _ = ∑ h, tapeLaw (draws ⁻¹' allBad h) := tsum_fintype _
    _ ≤ ∑ h, p h ^ m := Finset.sum_le_sum (fun h _ => rejectBound h)

end
end Cake.Cubic.DrainTrialInput
