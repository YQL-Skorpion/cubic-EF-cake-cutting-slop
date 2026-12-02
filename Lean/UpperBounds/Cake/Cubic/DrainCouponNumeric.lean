import Cake.Cubic.DrainCouponContinuation

/-! Proof-independent coupon parameters for a drain continuation whose
preceding randomized phases supply the numeric and physical state. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory
open scoped Classical
noncomputable section

variable {n r : ℕ}

/-- A retained candidate records its first group, later groups, and the
other reserved charts that remain untouched if this candidate is used. -/
abbrev CouponCandidate (n : ℕ) := (PricedGroup n × List (PricedGroup n)) × PricedGroup n

abbrev CouponComparison (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

structure DrainCouponData (n r : ℕ) where
  candidate : Fin n → Fin r → CouponCandidate n
  amount : Fin n → ℝ
  comparison : Fin n → CouponComparison n
  before : Fin n → PricedGroup n

namespace DrainCouponData

private def dataCoordinates (d : DrainCouponData n r) :
    (Fin n → Fin r → CouponCandidate n) × ((Fin n → ℝ) × ((Fin n → CouponComparison n) × (Fin n → PricedGroup n))) :=
  (d.candidate, d.amount, d.comparison, d.before)

instance : MeasurableSpace (DrainCouponData n r) := MeasurableSpace.comap dataCoordinates inferInstance

theorem measurable_candidate : Measurable (DrainCouponData.candidate : DrainCouponData n r → _) :=
  measurable_fst.comp (comap_measurable dataCoordinates)

theorem measurable_amount : Measurable (DrainCouponData.amount : DrainCouponData n r → _) :=
  measurable_snd.fst.comp (comap_measurable dataCoordinates)

theorem measurable_comparison : Measurable (DrainCouponData.comparison : DrainCouponData n r → _) :=
  measurable_snd.snd.fst.comp (comap_measurable dataCoordinates)

theorem measurable_before : Measurable (DrainCouponData.before : DrainCouponData n r → _) :=
  measurable_snd.snd.snd.comp (comap_measurable dataCoordinates)

theorem measurable_mk {P : Type*} [MeasurableSpace P]
    {candidate : P → Fin n → Fin r → CouponCandidate n} {amount : P → Fin n → ℝ}
    {comparison : P → Fin n → CouponComparison n} {before : P → Fin n → PricedGroup n}
    (hc : Measurable candidate) (ha : Measurable amount) (ht : Measurable comparison) (hb : Measurable before) :
    Measurable (fun p => DrainCouponData.mk (candidate p) (amount p) (comparison p) (before p)) :=
  measurable_comap_iff.mpr (hc.prodMk (ha.prodMk (ht.prodMk hb)))

theorem measurable_candidate_lookup (h : Fin n) :
    Measurable (fun p : DrainCouponData n r × Fin r => p.1.candidate h p.2) :=
  measurable_from_prod_countable_left (fun j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply h).comp measurable_candidate))

def tested (d : DrainCouponData n r) (h : Fin n) (attempt : DrainTrialInput.CouponAttempt r) :
    Dialogue (Fin n) (Option (SegmentedCoupon n)) :=
  let cs := d.candidate h attempt.1
  (segmentedCoupon h cs.1.1 cs.1.2 attempt.2 (d.amount h)).bind fun out =>
    .ret (out.filter fun c => decide (c.passes (d.comparison h).1 h (d.comparison h).2))

theorem borel_tested (h : Fin n) :
    BorelFamily (fun p : DrainCouponData n r × DrainTrialInput.CouponAttempt r => p.1.tested h p.2) := by
  let Input := DrainCouponData n r × DrainTrialInput.CouponAttempt r
  have candidate : Measurable (fun p : Input => p.1.candidate h p.2.1) :=
    (measurable_candidate_lookup h).comp (measurable_fst.prodMk measurable_snd.fst)
  have size : Measurable (fun p : Input => p.1.amount h) :=
    (measurable_pi_apply h).comp (measurable_amount.comp measurable_fst)
  have propose : BorelFamily (fun p : Input => segmentedCoupon h
      (p.1.candidate h p.2.1).1.1 (p.1.candidate h p.2.1).1.2 p.2.2 (p.1.amount h)) :=
    (borel_segmentedCoupon h).comp (candidate.fst.prodMk (measurable_snd.snd.prodMk size))
  have compare : Measurable (fun p : Input × Option (SegmentedCoupon n) => p.1.1.comparison h) :=
    (measurable_pi_apply h).comp (measurable_comparison.comp measurable_fst.fst)
  have done : BorelFamily (fun p : Input × Option (SegmentedCoupon n) => Dialogue.ret (ι := Fin n)
      (p.2.filter fun c => decide (c.passes (p.1.1.comparison h).1 h (p.1.1.comparison h).2))) :=
    BorelFamily.ret ((measurable_filterSegmentedCoupon h).comp (compare.prodMk measurable_snd))
  exact propose.bind done

end DrainCouponData

section FirstAccepted

variable {P A X : Type*}

def firstAccepted (d : P → A → Dialogue (Fin n) (Option X)) (p : P) :
    List A → Dialogue (Fin n) (Option (A × X))
  | [] => .ret none
  | x :: rest => (d p x).bind fun out => out.elim (firstAccepted d p rest) (fun hit => .ret (some (x, hit)))

theorem borel_firstAccepted [MeasurableSpace P] [MeasurableSpace A] [MeasurableSpace X]
    {d : P → A → Dialogue (Fin n) (Option X)} (h : BorelFamily (fun p : P × A => d p.1 p.2)) :
    BorelFamily (fun p : P × List A => firstAccepted d p.1 p.2) := by
  have swap : BorelFamily (fun p : List A × P => firstAccepted d p.2 p.1) := by
    apply borel_from_list_prod
    intro k
    induction k with
    | zero => simpa only [List.ofFn_zero, firstAccepted] using BorelFamily.ret measurable_const
    | succ k ih =>
      let Input := (Fin (k + 1) → A) × P
      have head : Measurable (fun p : Input => p.1 0) := (measurable_pi_apply _).comp measurable_fst
      have tail : Measurable (fun p : Input => fun j : Fin k => p.1 j.succ) :=
        measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
      have here : BorelFamily (fun p : Input => d p.2 (p.1 0)) := h.comp (measurable_snd.prodMk head)
      have later : BorelFamily (fun p : Input => firstAccepted d p.2 (List.ofFn fun j => p.1 j.succ)) :=
        ih.comp (tail.prodMk measurable_snd)
      have found : BorelFamily (fun p : Input × X => Dialogue.ret (ι := Fin n) (some (p.1.1 0, p.2))) :=
        BorelFamily.ret (measurable_option_some.comp ((head.comp measurable_fst).prodMk measurable_snd))
      simpa only [List.ofFn_succ, firstAccepted] using here.bind (borel_option_cases found later)
  exact swap.comp (measurable_snd.prodMk measurable_fst)

end FirstAccepted

namespace DrainCouponData

open DrainTrialInput

def collect (d : DrainCouponData n r) (seeds : Fin n → List (CouponAttempt r)) :
    Dialogue (Fin n) (CouponCollection n r) :=
  Dialogue.gather n fun h => firstAccepted (fun data attempt => data.tested h attempt) d (seeds h)

theorem borel_collect : BorelFamily (fun p : DrainCouponData n r × (Fin n → List (CouponAttempt r)) => p.1.collect p.2) :=
  borel_gather n _ fun h => (borel_firstAccepted (borel_tested h)).comp
    (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))

def seeded [NeZero r] (d : DrainCouponData n r) (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    Dialogue (Fin n) (CouponCollection n r) :=
  d.collect (couponSeedLists n m r seed)

theorem borel_seeded [NeZero r] (m : ℕ) :
    BorelFamily (fun p : DrainCouponData n r × (Fin (n*m+n*m) → UnitPoint) => p.1.seeded m p.2) :=
  borel_collect.comp (measurable_fst.prodMk ((measurable_couponSeedLists n m r).comp measurable_snd))

def assemble (d : DrainCouponData n r) (found : Fin n → AcceptedCoupon n r) : DrainOutput n :=
  (fun h => d.before h ++ (found h).2.taken,
    (List.ofFn fun h => (found h).2.left ++ (d.candidate h (found h).1.1).2).flatten)

theorem measurable_assemble : Measurable (fun p : DrainCouponData n r × (Fin n → AcceptedCoupon n r) =>
    p.1.assemble p.2) := by
  let Input := DrainCouponData n r × (Fin n → AcceptedCoupon n r)
  have hit (h : Fin n) : Measurable (fun p : Input => p.2 h) := (measurable_pi_apply h).comp measurable_snd
  have taken : Measurable (SegmentedCoupon.taken : SegmentedCoupon n → PricedGroup n) :=
    measurable_list_append.comp ((measurable_list_append.comp (measurable_coupon_startSuffix.prodMk
      (measurable_list_flatten.comp measurable_coupon_whole))).prodMk measurable_coupon_lastPrefix)
  have left : Measurable (SegmentedCoupon.left : SegmentedCoupon n → PricedGroup n) :=
    measurable_list_append.comp ((measurable_list_append.comp
      (measurable_coupon_startPrefix.prodMk measurable_coupon_lastSuffix)).prodMk
      (measurable_list_flatten.comp measurable_coupon_trailing))
  have awards : Measurable (fun p : Input => fun h => p.1.before h ++ (p.2 h).2.taken) := by
    apply measurable_pi_lambda
    intro h
    exact measurable_list_append.comp (((measurable_pi_apply h).comp
      (measurable_before.comp measurable_fst)).prodMk (taken.comp (hit h).snd))
  have residue : Measurable (fun p : Input => fun h => (p.2 h).2.left ++ (p.1.candidate h (p.2 h).1.1).2) := by
    apply measurable_pi_lambda
    intro h
    have untouched := (measurable_candidate_lookup h).comp (measurable_fst.prodMk (hit h).fst.fst)
    exact measurable_list_append.comp ((left.comp (hit h).snd).prodMk untouched.snd)
  exact awards.prodMk (measurable_list_flatten.comp ((measurable_list_ofFn n).comp residue))

def finish (d : DrainCouponData n r) (out : CouponCollection n r) : Option (DrainOutput n) :=
  if ready : ∀ h, (out h).isSome then some (d.assemble (fun h => (out h).get (ready h))) else none

theorem measurable_finish [NeZero r] : Measurable (fun p : DrainCouponData n r × CouponCollection n r =>
    p.1.finish p.2) := by
  classical
  let Input := DrainCouponData n r × CouponCollection n r
  let dummy : AcceptedCoupon n r :=
    ((⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩, ⟨0, by simp⟩), ⟨[], [], [], [], [], []⟩)
  have response (h : Fin n) : Measurable (fun p : Input => p.2 h) := (measurable_pi_apply h).comp measurable_snd
  have lookup : Measurable (fun p : Input => fun h => (p.2 h).getD dummy) :=
    measurable_pi_lambda _ fun h => (measurable_option_getD dummy).comp (response h)
  have gate : MeasurableSet {p : Input | ∀ h, (p.2 h).isSome} := by
    have eq : {p : Input | ∀ h, (p.2 h).isSome} = ⋂ h : Fin n, {p : Input | (p.2 h).isSome = true} := by
      ext p; simp
    rw [eq]
    exact MeasurableSet.iInter fun h => measurableSet_eq_fun
      (measurable_option_isSome.comp (response h)) measurable_const
  have both := @Measurable.ite _ _ _ _ _ _ (fun p : Input => ∀ h, (p.2 h).isSome)
    (fun _ => inferInstance) gate (measurable_option_some.comp (measurable_assemble.comp
      (measurable_fst.prodMk lookup))) (measurable_const (a := (none : Option (DrainOutput n))))
  convert both using 1
  funext p
  by_cases ready : ∀ h, (p.2 h).isSome
  · simp only [finish, dif_pos ready, if_pos ready, Function.comp_apply]
    congr 2
    funext h
    rw [Option.get_eq_getD]
  · simp [finish, ready]

def continuation [NeZero r] (d : DrainCouponData n r) (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    Dialogue (Fin n) (Option (DrainOutput n)) :=
  (d.seeded m seed).bind fun out => .ret (d.finish out)

theorem borel_continuation [NeZero r] (m : ℕ) :
    BorelFamily (fun p : DrainCouponData n r × (Fin (n*m+n*m) → UnitPoint) => p.1.continuation m p.2) :=
  (borel_seeded m).bind (f := fun p out => Dialogue.ret (p.1.finish out))
    (BorelFamily.ret (measurable_finish.comp (measurable_fst.fst.prodMk measurable_snd)))

def continuationMachine [NeZero r] (d : DrainCouponData n r) (m : ℕ)
    (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n)) :
    TranscriptMachine (Fin n) (SeededState (n*m+n*m) (DrainCouponData n r)) :=
  seededMachine (borel_continuation m) d render fallback

end DrainCouponData

namespace DrainTrialInput

variable {A : Fin n → Type*} {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))
  (start : ∀ h, Fin r → DrainReserve.Start (survivors V S sv) h)

def checkedCouponData : DrainCouponData n r where
  candidate h j := ((firstGroup V S sv start h j, nextGroups V S sv start h j), untouched V S sv start h j)
  amount h := target V S sv start h / D.scale h
  comparison h := (D.scale, fun i => (trained V S sv).threshold i h)
  before := beforeCoupon V S sv start

theorem checkedCouponData_tested (h : Fin n) (u : CouponAttempt r) :
    (checkedCouponData V S sv start).tested h u = testedProposal V S sv start h u.1 u.2 := rfl

theorem checkedCouponData_collect (seeds : Fin n → List (CouponAttempt r)) :
    (checkedCouponData V S sv start).collect seeds = collectCoupons V S sv start seeds := by
  unfold DrainCouponData.collect collectCoupons
  congr 1
  funext h
  generalize seeds h = xs
  induction xs with
  | nil => rfl
  | cons seed rest ih =>
    simp only [firstAccepted, firstTestedCoupon, checkedCouponData_tested, ih]

theorem checkedCouponData_finish (out : CouponCollection n r) :
    (checkedCouponData V S sv start).finish out = finalizeCoupons V S sv start out := by
  by_cases ready : ∀ h, (out h).isSome
  · simp only [DrainCouponData.finish, finalizeCoupons, commitCouponCollection, dif_pos ready, Option.map_some]
    rfl
  · simp only [DrainCouponData.finish, finalizeCoupons, commitCouponCollection, dif_neg ready, Option.map_none]

theorem checkedCouponData_continuation [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    (checkedCouponData V S sv start).continuation m seed = couponContinuation V S sv start m seed := by
  simp only [DrainCouponData.continuation, DrainCouponData.seeded, couponContinuation, couponBatchDialogue,
    checkedCouponData_collect, checkedCouponData_finish]

end DrainTrialInput

end
end Cake.Cubic
