import Cake.Cubic.DrainCouponFeasible

/-! A successful coupon batch is committed simultaneously and returns the
final physical partial allocation together with its unspent residue. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

variable {n r : ℕ}

theorem measurable_list_flatten {X : Type*} [MeasurableSpace X] : Measurable (List.flatten : List (List X) → List X) := by
  apply measurable_from_list
  intro k
  induction k with
  | zero => simpa only [List.ofFn_zero, List.flatten_nil] using measurable_const
  | succ k ih =>
    have tail : Measurable (fun xs : Fin (k + 1) → List X => fun j : Fin k => xs j.succ) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply j.succ
    simpa only [List.ofFn_succ, List.flatten_cons, Function.comp_def] using
      measurable_list_append.comp ((measurable_pi_apply (0 : Fin (k + 1))).prodMk (ih.comp tail))

theorem measurable_option_getD {X : Type*} [MeasurableSpace X] (fallback : X) :
    Measurable (fun x : Option X => x.getD fallback) := by
  have read := (measurable_id.sumElim (measurable_const (a := fallback) :
    Measurable fun _ : Unit => fallback)).comp measurable_optionCoordinates
  convert read using 1
  funext x
  cases x <;> rfl

theorem measurable_option_isSome {X : Type*} [MeasurableSpace X] :
    Measurable (Option.isSome : Option X → Bool) := by
  have read := ((measurable_const : Measurable fun _ : X => true).sumElim
    (measurable_const : Measurable fun _ : Unit => false)).comp measurable_optionCoordinates
  convert read using 1
  funext x
  cases x <;> rfl

abbrev DrainOutput (n : ℕ) := (Fin n → PricedGroup n) × PricedGroup n

namespace DrainTrialInput

variable {A : Fin n → Type*} {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))
  (start : ∀ h, Fin r → DrainReserve.Start (survivors V S sv) h)

private def couponResultCoordinates (P : CouponResult n) : (Fin n → PricedGroup n) × (Fin n → PricedGroup n) :=
  (P.coupon, P.unspent)

instance : MeasurableSpace (CouponResult n) := MeasurableSpace.comap couponResultCoordinates inferInstance

theorem measurable_summary : Measurable (fun P : CouponResult n =>
    (finish V S sv start P, residue P) : CouponResult n → DrainOutput n) := by
  have bought : Measurable (CouponResult.coupon : CouponResult n → Fin n → PricedGroup n) :=
    measurable_fst.comp (comap_measurable couponResultCoordinates)
  have free : Measurable (CouponResult.unspent : CouponResult n → Fin n → PricedGroup n) :=
    measurable_snd.comp (comap_measurable couponResultCoordinates)
  have awards : Measurable (fun P : CouponResult n => finish V S sv start P) := by
    apply measurable_pi_lambda
    intro h
    exact measurable_list_append.comp
      ((measurable_const (a := beforeCoupon V S sv start h)).prodMk ((measurable_pi_apply h).comp bought))
  exact awards.prodMk (measurable_list_flatten.comp ((measurable_list_ofFn n).comp free))

theorem measurable_couponResult : Measurable (fun p : (Fin n → Fin r) × (Fin n → SegmentedCoupon n) =>
    couponResult V S sv start p.1 p.2) := by
  have taken : Measurable (SegmentedCoupon.taken : SegmentedCoupon n → PricedGroup n) :=
    measurable_list_append.comp ((measurable_list_append.comp (measurable_coupon_startSuffix.prodMk
      (measurable_list_flatten.comp measurable_coupon_whole))).prodMk measurable_coupon_lastPrefix)
  have left : Measurable (SegmentedCoupon.left : SegmentedCoupon n → PricedGroup n) :=
    measurable_list_append.comp ((measurable_list_append.comp
      (measurable_coupon_startPrefix.prodMk measurable_coupon_lastSuffix)).prodMk
      (measurable_list_flatten.comp measurable_coupon_trailing))
  have picked (h : Fin n) : Measurable (fun p : (Fin n → Fin r) × (Fin n → SegmentedCoupon n) => p.2 h) :=
    (measurable_pi_apply h).comp measurable_snd
  have untouchedm (h : Fin n) : Measurable (untouched V S sv start h) := measurable_of_countable _
  apply measurable_comap_iff.mpr
  exact (measurable_pi_lambda _ fun h => taken.comp (picked h)).prodMk (measurable_pi_lambda _ fun h =>
    measurable_list_append.comp ((left.comp (picked h)).prodMk
      ((untouchedm h).comp ((measurable_pi_apply h).comp measurable_fst))))

theorem measurable_commitCouponCollection [NeZero r] : Measurable (commitCouponCollection V S sv start) := by
  classical
  let dummy : AcceptedCoupon n r :=
    ((⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩, ⟨0, by simp⟩), ⟨[], [], [], [], [], []⟩)
  have get (h : Fin n) : Measurable (fun out : CouponCollection n r => (out h).getD dummy) :=
    (measurable_option_getD dummy).comp (measurable_pi_apply h)
  have select : Measurable (fun out : CouponCollection n r =>
      couponResult V S sv start (fun h => ((out h).getD dummy).1.1) (fun h => ((out h).getD dummy).2)) :=
    (measurable_couponResult V S sv start).comp
      ((measurable_pi_lambda _ fun h => (get h).fst.fst).prodMk (measurable_pi_lambda _ fun h => (get h).snd))
  have gate : MeasurableSet {out : CouponCollection n r | ∀ h, (out h).isSome} := by
    have eq : {out : CouponCollection n r | ∀ h, (out h).isSome} = ⋂ h : Fin n,
        {out : CouponCollection n r | (out h).isSome = true} := by ext out; simp
    rw [eq]
    exact MeasurableSet.iInter fun h => measurableSet_eq_fun
      (measurable_option_isSome.comp (measurable_pi_apply h)) measurable_const
  have both := @Measurable.ite _ _ _ _ _ _
    (fun out : CouponCollection n r => ∀ h, (out h).isSome)
    (fun _ => inferInstance) gate (measurable_option_some.comp select)
    (measurable_const (a := (none : Option (CouponResult n))))
  convert both using 1
  funext out
  by_cases ready : ∀ h, (out h).isSome
  · simp only [commitCouponCollection, dif_pos ready, if_pos ready, Function.comp_apply]
    congr 2 <;> funext h <;> rw [Option.get_eq_getD]
  · simp only [commitCouponCollection, dif_neg ready, if_neg ready]

def finalizeCoupons (out : CouponCollection n r) : Option (DrainOutput n) :=
  (commitCouponCollection V S sv start out).map (fun P => (finish V S sv start P, residue P))

theorem measurable_finalizeCoupons [NeZero r] : Measurable (finalizeCoupons V S sv start) := by
  have read := ((measurable_option_some.comp (measurable_summary V S sv start)).sumElim
    (measurable_const (a := (none : Option (DrainOutput n))) : Measurable fun _ : Unit => none)).comp
      (measurable_optionCoordinates.comp (measurable_commitCouponCollection V S sv start))
  convert read using 1
  funext x
  unfold finalizeCoupons
  simp only [Function.comp_apply]
  cases commitCouponCollection V S sv start x <;> rfl

structure DrainOutputCertified (out : DrainOutput n) : Prop where
  awardsSound : ∀ h, Sound v (out.1 h)
  residueSound : Sound v out.2
  margin : Supports (fun i j => pricedRowValue D.scale i (out.1 j)) (fun _ => 0) D.baseMargin
  residuePositive : ∀ i, 0 < total i out.2
  conserve : ∀ {B : Type} [AddCommMonoid B] (w : Content B),
    (∑ h, w.cells (out.1 h)) + w.cells out.2 = D.entryContent w

theorem finalizeCoupons_certified [NeZero r] (out : CouponCollection n r) (seeds : Fin n → List (CouponAttempt r))
    (cert : ∀ h, FirstCouponPost V S sv start h (seeds h) (out h)) {result : DrainOutput n}
    (success : finalizeCoupons V S sv start out = some result) :
    DrainOutputCertified (D := D) (v := v) result := by
  cases commit : commitCouponCollection V S sv start out with
  | none => simp [finalizeCoupons, commit] at success
  | some paid =>
    simp [finalizeCoupons, commit] at success
    subst result
    have checked := commitCouponCollection_certified V S sv start out seeds cert commit
    exact ⟨finish_sound V S sv start paid checked, residue_sound V S sv start paid checked,
      finish_support V S sv start paid checked,
      residue_positive V S sv start paid checked (Nat.pos_of_ne_zero (NeZero.ne r)),
      fun w => finish_conserves V S sv start paid checked w⟩

theorem finalizeCoupons_residue_cap (out : CouponCollection n r) (seeds : Fin n → List (CouponAttempt r))
    (cert : ∀ h, FirstCouponPost V S sv start h (seeds h) (out h)) {result : DrainOutput n}
    (success : finalizeCoupons V S sv start out = some result) (normalize : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ normalize i) (cap : ℝ) (test : reserveAccept V S sv start normalize cap) (i : Fin n) :
    normalize i * total i result.2 ≤ cap := by
  cases commit : commitCouponCollection V S sv start out with
  | none => simp [finalizeCoupons, commit] at success
  | some paid =>
    simp [finalizeCoupons, commit] at success
    subst result
    exact residue_cap V S sv start paid (commitCouponCollection_certified V S sv start out seeds cert commit)
      normalize nonneg cap test i

theorem finalizeCoupons_failed (out : CouponCollection n r) (failed : finalizeCoupons V S sv start out = none) :
    ∃ h, out h = none := by
  classical
  by_contra! every
  have ready (h : Fin n) : (out h).isSome := by
    cases eq : out h with
    | none => exact (every h eq).elim
    | some _ => rfl
  simp [finalizeCoupons, commitCouponCollection, ready] at failed

def couponContinuation [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    Dialogue (Fin n) (Option (DrainOutput n)) :=
  (couponBatchDialogue V S sv start m seed).bind fun out => .ret (finalizeCoupons V S sv start out)

theorem borel_couponContinuation [NeZero r] (m : ℕ) :
    BorelFamily (fun p : Unit × (Fin (n*m+n*m) → UnitPoint) => couponContinuation V S sv start m p.2) :=
  (borel_couponBatchDialogue V S sv start m).bind (f := fun _ out => Dialogue.ret (finalizeCoupons V S sv start out))
    (BorelFamily.ret ((measurable_finalizeCoupons V S sv start).comp measurable_snd))

theorem couponContinuation_checked [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    Checked v (fun result => ∀ out, result = some out → DrainOutputCertified (D := D) (v := v) out)
      (n*(m*(2*(n+1)))) (couponContinuation V S sv start m seed) := by
  simpa only [couponContinuation, Nat.add_zero] using (couponBatchDialogue_checked V S sv start m seed).bind
    (n := 0) (p' := fun result => ∀ out, result = some out → DrainOutputCertified (D := D) (v := v) out)
    (fun out => .ret (finalizeCoupons V S sv start out)) (fun collection cert =>
      .ret (fun _ eq => finalizeCoupons_certified V S sv start collection _ cert eq))

theorem couponContinuation_checked_collection [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    Checked v (fun result => ∃ out, result = finalizeCoupons V S sv start out ∧
      ∀ h, FirstCouponPost V S sv start h (couponSeedLists n m r seed h) (out h))
      (n*(m*(2*(n+1)))) (couponContinuation V S sv start m seed) := by
  simpa only [couponContinuation, Nat.add_zero] using (couponBatchDialogue_checked V S sv start m seed).bind
    (n := 0) (p' := fun result => ∃ out, result = finalizeCoupons V S sv start out ∧
      ∀ h, FirstCouponPost V S sv start h (couponSeedLists n m r seed h) (out h))
    (fun out => .ret (finalizeCoupons V S sv start out)) (fun out cert => .ret ⟨out,rfl,cert⟩)

theorem couponContinuation_feasible [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint) :
    Feasible v (couponContinuation V S sv start m seed) :=
  (couponBatchDialogue_feasible V S sv start m seed).bind_all _ (fun _ => .ret _)

def couponContinuationMachine [NeZero r] (m : ℕ) (render : Option (DrainOutput n) → Allocation (Fin n))
    (fallback : Allocation (Fin n)) : TranscriptMachine (Fin n) (SeededState (n*m+n*m) Unit) :=
  couponBatchMachine V S sv start m (render ∘ finalizeCoupons V S sv start) fallback

def couponContinuationOutput [NeZero r] (m : ℕ) (render : Option (DrainOutput n) → Allocation (Fin n))
    (fallback : Allocation (Fin n)) (π : ReplyPolicy v) : RandomTape → Option (DrainOutput n) :=
  finalizeCoupons V S sv start ∘
    couponBatchOutput V S sv start m (render ∘ finalizeCoupons V S sv start) fallback π

theorem measurable_couponContinuationOutput [NeZero r] (m : ℕ)
    (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n)) (π : ReplyPolicy v) :
    Measurable (couponContinuationOutput V S sv start m render fallback π) :=
  (measurable_finalizeCoupons V S sv start).comp (measurable_couponBatchOutput V S sv start m _ _ π)

theorem couponContinuationOutput_certified [NeZero r] (m : ℕ)
    (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n)) (π : ReplyPolicy v)
    (tape : RandomTape) {out : DrainOutput n} (success : couponContinuationOutput V S sv start m render fallback π tape = some out) :
    DrainOutputCertified (D := D) (v := v) out :=
  finalizeCoupons_certified V S sv start _ _ (couponBatchOutput_checked V S sv start m _ _ π tape).1 success

theorem couponContinuationMachine_queryBound [NeZero r] (m : ℕ)
    (render : Option (DrainOutput n) → Allocation (Fin n)) (fallback : Allocation (Fin n)) (π : ReplyPolicy v)
    (tape : RandomTape) :
    (couponContinuationMachine V S sv start m render fallback).compile.totalQueries π tape ≤
      ((n*(m*(2*(n+1))) : ℕ) : ℝ≥0∞) :=
  couponBatchMachine_queryBound V S sv start m _ _ π tape

end DrainTrialInput
end
end Cake.Cubic
