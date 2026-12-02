import Cake.Cubic.DrainReserveBorel
import Cake.Cubic.DrainTrialCleanupBorel

/-! Once whole-group payments are made and the reserved charts are known,
the all-row cleanup and exact coupon targets are Borel arithmetic. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {n r : ℕ}

structure DrainCouponSetup (n : ℕ) where
  scale : Fin n → ℝ
  u : ℝ
  paid : Fin n → PricedGroup n
  unpaid : Fin n → ℝ
  threshold : Fin n → Fin n → ℝ
  pending : List (PricedGroup n)

namespace DrainCouponSetup

private def setupCoordinates (x : DrainCouponSetup n) :
    ((Fin n → ℝ) × ℝ) × ((Fin n → PricedGroup n) × ((Fin n → ℝ) × ((Fin n → Fin n → ℝ) × List (PricedGroup n)))) :=
  ((x.scale, x.u), (x.paid, x.unpaid, x.threshold, x.pending))

instance : MeasurableSpace (DrainCouponSetup n) := MeasurableSpace.comap setupCoordinates inferInstance

theorem measurable_scale : Measurable (DrainCouponSetup.scale : DrainCouponSetup n → _) :=
  measurable_fst.fst.comp (comap_measurable setupCoordinates)

theorem measurable_u : Measurable (DrainCouponSetup.u : DrainCouponSetup n → _) :=
  measurable_fst.snd.comp (comap_measurable setupCoordinates)

theorem measurable_paid : Measurable (DrainCouponSetup.paid : DrainCouponSetup n → _) :=
  measurable_snd.fst.comp (comap_measurable setupCoordinates)

theorem measurable_unpaid : Measurable (DrainCouponSetup.unpaid : DrainCouponSetup n → _) :=
  measurable_snd.snd.fst.comp (comap_measurable setupCoordinates)

theorem measurable_threshold : Measurable (DrainCouponSetup.threshold : DrainCouponSetup n → _) :=
  measurable_snd.snd.snd.fst.comp (comap_measurable setupCoordinates)

theorem measurable_pending : Measurable (DrainCouponSetup.pending : DrainCouponSetup n → _) :=
  measurable_snd.snd.snd.snd.comp (comap_measurable setupCoordinates)

theorem measurable_mk {P : Type*} [MeasurableSpace P] {scale : P → Fin n → ℝ} {u : P → ℝ}
    {paid : P → Fin n → PricedGroup n} {unpaid : P → Fin n → ℝ}
    {threshold : P → Fin n → Fin n → ℝ} {pending : P → List (PricedGroup n)}
    (hs : Measurable scale) (hu : Measurable u) (hp : Measurable paid) (ha : Measurable unpaid)
    (ht : Measurable threshold) (hr : Measurable pending) :
    Measurable (fun p => DrainCouponSetup.mk (scale p) (u p) (paid p) (unpaid p) (threshold p) (pending p)) :=
  measurable_comap_iff.mpr ((hs.prodMk hu).prodMk (hp.prodMk (ha.prodMk (ht.prodMk hr))))

def cleanup (x : DrainCouponSetup n) (reserved : DrainReserve.ReserveCharts n r) : CleanupData n :=
  (x.pending ++ reserved.cleanup, x.scale)

def couponData (x : DrainCouponSetup n) (reserved : DrainReserve.ReserveCharts n r) (pivot : Fin n) :
    DrainCouponData n r where
  candidate := reserved.candidate
  amount h := (x.unpaid h + cleanupDataCredit pivot h (x.cleanup reserved) + 4 * x.u) / x.scale h
  comparison h := (x.scale, fun i => x.threshold i h)
  before h := x.paid h ++ cleanupDataAwards pivot h (x.cleanup reserved)

theorem measurable_couponData (pivot : Fin n) :
    Measurable (fun p : DrainCouponSetup n × DrainReserve.ReserveCharts n r => p.1.couponData p.2 pivot) := by
  let Input := DrainCouponSetup n × DrainReserve.ReserveCharts n r
  have scale : Measurable (fun p : Input => p.1.scale) := measurable_scale.comp measurable_fst
  have u : Measurable (fun p : Input => p.1.u) := measurable_u.comp measurable_fst
  have items : Measurable (fun p : Input => p.1.cleanup p.2) :=
    (measurable_list_append.comp ((measurable_pending.comp measurable_fst).prodMk
      (DrainReserve.measurable_charts_cleanup.comp measurable_snd))).prodMk scale
  apply DrainCouponData.measurable_mk (DrainReserve.measurable_charts_candidate.comp measurable_snd)
  · apply measurable_pi_lambda
    intro h
    have unpaid := (measurable_pi_apply h).comp (measurable_unpaid.comp
      (measurable_fst : Measurable (Prod.fst : Input → DrainCouponSetup n)))
    have cleanupCredit := (measurable_cleanupDataCredit pivot h).comp items
    exact ((unpaid.add cleanupCredit).add (measurable_const.mul u)).div ((measurable_pi_apply h).comp scale)
  · apply measurable_pi_lambda
    intro h
    exact scale.prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply h).comp
      ((measurable_pi_apply i).comp (measurable_threshold.comp measurable_fst)))
  · apply measurable_pi_lambda
    intro h
    have paid := (measurable_pi_apply h).comp (measurable_paid.comp
      (measurable_fst : Measurable (Prod.fst : Input → DrainCouponSetup n)))
    exact measurable_list_append.comp (paid.prodMk ((measurable_cleanupDataAwards pivot h).comp items))

def reserveWithin (normalize : Fin n → ℝ) (cap : ℝ) (reserved : DrainReserve.ReserveCharts n r) : Prop :=
  ∀ i, normalize i * total i reserved.bank ≤ cap

theorem measurableSet_reserveWithin : MeasurableSet
    {p : ((Fin n → ℝ) × ℝ) × DrainReserve.ReserveCharts n r | reserveWithin p.1.1 p.1.2 p.2} := by
  let Input := ((Fin n → ℝ) × ℝ) × DrainReserve.ReserveCharts n r
  have scaled (i : Fin n) : Measurable (fun p : Input => p.1.1 i * total i p.2.bank) :=
    ((measurable_pi_apply i).comp measurable_fst.fst).mul ((measurable_chart_total i).comp
      (DrainReserve.measurable_charts_bank.comp measurable_snd))
  have cut : {p : Input | reserveWithin p.1.1 p.1.2 p.2} = ⋂ i : Fin n,
      {p : Input | p.1.1 i * total i p.2.bank ≤ p.1.2} := by ext p; simp [reserveWithin]
  rw [cut]
  exact MeasurableSet.iInter (fun i => measurableSet_le (scaled i) measurable_fst.snd)

def guardedCoupon [NeZero r] (pivot : Fin n) (m : ℕ) (x : DrainCouponSetup n)
    (reserved : DrainReserve.ReserveCharts n r) (normalize : Fin n → ℝ) (cap : ℝ)
    (seed : Fin (n*m+n*m) → UnitPoint) : Dialogue (Fin n) (Option (DrainOutput n)) :=
  if reserveWithin normalize cap reserved then (x.couponData reserved pivot).continuation m seed
  else .ret none

theorem borel_guardedCoupon [NeZero r] (pivot : Fin n) (m : ℕ) :
    BorelFamily (fun p : (DrainCouponSetup n × DrainReserve.ReserveCharts n r) ×
      (((Fin n → ℝ) × ℝ) × (Fin (n*m+n*m) → UnitPoint)) =>
        guardedCoupon pivot m p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) := by
  let Input := (DrainCouponSetup n × DrainReserve.ReserveCharts n r) ×
    (((Fin n → ℝ) × ℝ) × (Fin (n*m+n*m) → UnitPoint))
  let pass : Set Input := {p | reserveWithin p.2.1.1 p.2.1.2 p.1.2}
  have measurablePass : MeasurableSet pass :=
    measurableSet_reserveWithin.preimage (measurable_snd.fst.prodMk measurable_fst.snd)
  have pay : BorelFamily (fun p : Input => (p.1.1.couponData p.1.2 pivot).continuation m p.2.2) :=
    (DrainCouponData.borel_continuation m).comp (((measurable_couponData pivot).comp measurable_fst).prodMk
      measurable_snd.snd)
  exact BorelFamily.ite measurablePass pay (BorelFamily.ret (measurable_const (a := (none : Option (DrainOutput n)))))

abbrev BeforeReserve (n : ℕ) :=
  DrainCouponSetup n × ((Fin n → List (PricedGroup n)) × (Fin n → Finset ℕ))

def seededGuardedCoupon [NeZero r] (pivot : Fin n) (m : ℕ) (p : BeforeReserve n)
    (reserveSeed : DrainReserve.ReserveSeeds n r) (normalization : (Fin n → ℝ) × ℝ)
    (couponSeed : Fin (n*m+n*m) → UnitPoint) : Dialogue (Fin n) (Option (DrainOutput n)) :=
  guardedCoupon pivot m p.1 (DrainReserve.seededChartsFromLists p.2.1 p.2.2 reserveSeed)
    normalization.1 normalization.2 couponSeed

local instance natTags : MeasurableSpace (Finset ℕ) := ⊤

theorem borel_seededGuardedCoupon [NeZero r] (pivot : Fin n) (m : ℕ) :
    BorelFamily (fun p : (BeforeReserve n × (((Fin n → ℝ) × ℝ) × DrainReserve.ReserveSeeds n r)) ×
      (Fin (n*m+n*m) → UnitPoint) => seededGuardedCoupon pivot m p.1.1 p.1.2.2 p.1.2.1 p.2) := by
  let Input := (BeforeReserve n × (((Fin n → ℝ) × ℝ) × DrainReserve.ReserveSeeds n r)) ×
    (Fin (n*m+n*m) → UnitPoint)
  have reserve : Measurable (fun p : Input => DrainReserve.seededChartsFromLists p.1.1.2.1 p.1.1.2.2 p.1.2.2) :=
    DrainReserve.measurable_seededChartsFromLists.comp
      (measurable_fst.fst.snd.fst.prodMk (measurable_fst.fst.snd.snd.prodMk measurable_fst.snd.snd))
  exact (borel_guardedCoupon pivot m).comp ((measurable_fst.fst.fst.prodMk reserve).prodMk
    (measurable_fst.snd.fst.prodMk measurable_snd))

end DrainCouponSetup

namespace DrainTrialInput

variable {A : Fin n → Type*} (D : DrainTrialInput n) (S : D.SampleInput A)
  (start : ∀ h, Fin r → D.PureStart S h)

def pureCouponSetup : DrainCouponSetup n where
  scale := D.scale
  u := D.u
  paid := D.pureAfterWhole S
  unpaid := D.pureUnpaid S
  threshold := D.pureTrainingThreshold S
  pending := D.baseCleanup ++ D.pureTrainingCleanup S ++ (List.ofFn (D.pureWholeCleanup S)).flatten

theorem pureCouponSetup_eq (pivot : Fin n) :
    (D.pureCouponSetup S).couponData
      (DrainReserve.charts (D.pureSurvivors S) (fun h => (S.table h).stock) start) pivot =
        D.pureCouponData S start pivot := by
  unfold DrainCouponSetup.couponData pureCouponData
  congr 1

variable {v : Fin n → Valuation} (V : D.Valid v) (sv : S.Valid (v := v))

include sv in
theorem pureGuardedCoupon_checked [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint)
    (normalize : Fin n → ℝ) (nonnegative : ∀ i, 0 ≤ normalize i) (cap : ℝ) :
    Checked v (fun result => ∀ out, result = some out →
      DrainOutputCertified (D := D) (v := v) out ∧ ∀ i, normalize i * total i out.2 ≤ cap)
      (n*(m*(2*(n+1)))) (DrainCouponSetup.guardedCoupon (D.firstBuyer V) m (D.pureCouponSetup S)
        (DrainReserve.charts (D.pureSurvivors S) (fun h => (S.table h).stock) start) normalize cap seed) := by
  unfold DrainCouponSetup.guardedCoupon
  split
  next fits =>
    rw [pureCouponSetup_eq, pureCouponContinuation_eq D S start V sv]
    have pass : reserveAccept V S sv (D.checkedStarts S V sv start) normalize cap := by
      intro i
      rw [pureReserveBank_eq D S V sv start]
      exact fits i
    let post (result : Option (DrainOutput n)) := ∀ out, result = some out →
      DrainOutputCertified (D := D) (v := v) out ∧ ∀ i, normalize i * total i out.2 ≤ cap
    unfold couponContinuation
    simpa only [Nat.add_zero] using
      (couponBatchDialogue_checked V S sv (D.checkedStarts S V sv start) m seed).bind (n := 0)
        (p' := post) (fun out => .ret (finalizeCoupons V S sv (D.checkedStarts S V sv start) out))
        (fun collection cert => .ret (fun _ success =>
          ⟨finalizeCoupons_certified V S sv (D.checkedStarts S V sv start) collection _ cert success,
            finalizeCoupons_residue_cap V S sv (D.checkedStarts S V sv start) collection _ cert success
              normalize nonnegative cap pass⟩))
  · exact .ret (fun _ impossible => by cases impossible)

include sv in
theorem pureGuardedCoupon_feasible [NeZero r] (m : ℕ) (seed : Fin (n*m+n*m) → UnitPoint)
    (normalize : Fin n → ℝ) (cap : ℝ) :
    Feasible v (DrainCouponSetup.guardedCoupon (D.firstBuyer V) m (D.pureCouponSetup S)
      (DrainReserve.charts (D.pureSurvivors S) (fun h => (S.table h).stock) start) normalize cap seed) := by
  unfold DrainCouponSetup.guardedCoupon
  split
  · rw [pureCouponSetup_eq]
    exact pureCouponContinuation_feasible D S start V sv m seed
  · exact .ret _

omit start in
def pureBeforeReserve : DrainCouponSetup.BeforeReserve n :=
  (D.pureCouponSetup S, DrainStock.training D.scale D.groups,
    fun h => (D.pureSurvivors S h).image Fin.val)

omit start in
include V sv in
theorem pureSurvivors_positive (h : Fin n) : 0 < (D.pureSurvivors S h).card := by
  rw [← pureSurvivors_eq D S V sv]
  have enough := (survivor_count_and_value V S sv h).2.2.2
  omega

omit start in
include sv in
theorem pureSeededGuardedCoupon_eq [NeZero r] (m : ℕ) (reserveSeed : DrainReserve.ReserveSeeds n r)
    (normalization : (Fin n → ℝ) × ℝ) (seed : Fin (n*m+n*m) → UnitPoint) :
    DrainCouponSetup.seededGuardedCoupon (D.firstBuyer V) m (D.pureBeforeReserve S) reserveSeed normalization seed =
      DrainCouponSetup.guardedCoupon (D.firstBuyer V) m (D.pureCouponSetup S)
        (DrainReserve.charts (D.pureSurvivors S) (fun h => (S.table h).stock)
          (DrainReserve.drawStarts (D.pureSurvivors S) (D.pureSurvivors_positive S V sv) reserveSeed))
        normalization.1 normalization.2 seed := by
  unfold DrainCouponSetup.seededGuardedCoupon pureBeforeReserve
  dsimp only
  rw [DrainReserve.seededChartsFromLists_encoded, DrainReserve.seededCharts,
    dif_pos (D.pureSurvivors_positive S V sv)]
  congr 2
  funext h g
  exact (sv.stock h g).symm

omit start in
include sv in
theorem pureSeededGuardedCoupon_checked [NeZero r] (m : ℕ) (reserveSeed : DrainReserve.ReserveSeeds n r)
    (normalize : Fin n → ℝ) (nonnegative : ∀ i, 0 ≤ normalize i) (cap : ℝ)
    (seed : Fin (n*m+n*m) → UnitPoint) :
    Checked v (fun result => ∀ out, result = some out →
      DrainOutputCertified (D := D) (v := v) out ∧ ∀ i, normalize i * total i out.2 ≤ cap)
      (n*(m*(2*(n+1)))) (DrainCouponSetup.seededGuardedCoupon (D.firstBuyer V) m (D.pureBeforeReserve S)
        reserveSeed (normalize, cap) seed) := by
  rw [pureSeededGuardedCoupon_eq D S V sv]
  exact pureGuardedCoupon_checked D S _ V sv m seed normalize nonnegative cap

omit start in
include sv in
theorem pureSeededGuardedCoupon_feasible [NeZero r] (m : ℕ) (reserveSeed : DrainReserve.ReserveSeeds n r)
    (normalization : (Fin n → ℝ) × ℝ) (seed : Fin (n*m+n*m) → UnitPoint) :
    Feasible v (DrainCouponSetup.seededGuardedCoupon (D.firstBuyer V) m (D.pureBeforeReserve S)
      reserveSeed normalization seed) := by
  rw [pureSeededGuardedCoupon_eq D S V sv]
  exact pureGuardedCoupon_feasible D S _ V sv m seed normalization.1 normalization.2

end DrainTrialInput
end
end Cake.Cubic
