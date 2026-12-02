import Cake.Cubic.DrainTrialSnapshot
import Cake.Cubic.DrainTrialProposal

/-! Proof-free recorded charts and numerical selectors at each planning
boundary. Under the physical certificates these are the checked planner's
actual outputs. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Finset
open scoped BigOperators Classical

noncomputable section

namespace TrainingFeatureTable

variable {n : ℕ} {A G : Type*} (T : TrainingFeatureTable A G n)
  (sample : Finset A) (scale : Fin n → ℝ) (h : Fin n) (u : ℝ) (live : Finset G)

def pureRemaining : Finset G :=
  DrainMenuSnapshot.survivors (T.offers sample false) h live (T.featureValue scale)

def pureAwards (i : Fin n) : List (G × TrainingFeature A G) :=
  DrainMenuSnapshot.awards (T.offers sample false) h live (T.featureValue scale) i

def pureCredits (i : Fin n) : ℝ :=
  DrainMenuSnapshot.credits (T.offers sample false) h live (2 * u) (T.featureValue scale) i

def pureThreshold (i : Fin n) : ℝ :=
  DrainMenuSnapshot.threshold (T.offers sample false) h live (T.featureValue scale) i

def collectedClaims {I F G : Type*} [Fintype I] (awards : I → List (G × F)) : Finset (G × F) :=
  Finset.univ.biUnion fun i => (awards i).toFinset

def pureClaims : Finset (G × TrainingFeature A G) :=
  collectedClaims (T.pureAwards sample scale h live)

def pureClaim (g : G) : Option (TrainingFeature A G) :=
  ((T.pureClaims sample scale h live).toList.find? (fun c => decide (c.1 = g))).map Prod.snd

def pureMenuChart (i : Fin n) : PricedGroup n :=
  (T.pureAwards sample scale h live i).flatMap fun p => T.piece p.2

def pureMenuCleanup : List (PricedGroup n) :=
  (live \ T.pureRemaining sample scale h live).toList.map
    (T.unassignedHalf (T.pureClaim sample scale h live))

variable {v : Fin n → Valuation} (valid : T.Valid v) (hu : 0 ≤ u)
  (hs : ∀ i, 0 ≤ scale i) (inside : ∀ a ∈ sample, T.group a ∈ live)
  (stockBound : ∀ i g, g ∈ live → pricedRowValue scale i (T.stock g) ≤ 2 * u)

theorem pureFields_eq :
    let run := T.chooseDrainRun scale sample h u live valid hu hs inside stockBound
    run.remaining = T.pureRemaining sample scale h live ∧
      (∀ i, run.credits i = T.pureCredits sample scale h u live i) ∧
      ∀ i, run.awards i = T.pureAwards sample scale h live i :=
  DrainMenuSnapshot.ordinary_eq _ h (2 * u) live _ (by positivity)
    (T.feature_value_bounds scale sample u live valid hs inside stockBound)

theorem pureMenuChart_eq (i : Fin n) :
    T.drainAwards scale sample h u live (T.chooseDrainRun scale sample h u live valid hu hs inside stockBound) i =
      T.pureMenuChart sample scale h live i := by
  rw [drainAwards, pureMenuChart, (T.pureFields_eq sample scale h u live valid hu hs inside stockBound).2.2]

theorem pureMenuCleanup_eq :
    T.drainCleanupItems scale sample h u live (T.chooseDrainRun scale sample h u live valid hu hs inside stockBound) =
      T.pureMenuCleanup sample scale h live := by
  have fields := T.pureFields_eq sample scale h u live valid hu hs inside stockBound
  unfold drainCleanupItems pureMenuCleanup
  rw [fields.1]
  apply congrArg (fun f => List.map f _)
  funext g
  unfold drainGroupCleanup TrainingRun.claimedFeature TrainingRun.claims pureClaim pureClaims collectedClaims
  simp_rw [fields.2.2]

end TrainingFeatureTable

namespace DrainTrialInput

variable {n r : ℕ} {A : Fin n → Type*} (D : DrainTrialInput n) (S : D.SampleInput A)

def pureSurvivors (h : Fin n) : Finset (D.Index h) :=
  (S.table h).pureRemaining (S.draws h) D.scale h Finset.univ

def pureTrainingAwards (i : Fin n) : PricedGroup n :=
  (List.ofFn fun h => (S.table h).pureMenuChart (S.draws h) D.scale h Finset.univ i).flatten

def pureTrainingCleanup : List (PricedGroup n) :=
  (List.ofFn fun h => (S.table h).pureMenuCleanup (S.draws h) D.scale h Finset.univ).flatten

def pureTrainingCredits (i : Fin n) : ℝ :=
  ∑ h, (S.table h).pureCredits (S.draws h) D.scale h D.u Finset.univ i

def pureTrainingThreshold (i h : Fin n) : ℝ :=
  (S.table h).pureThreshold (S.draws h) D.scale h Finset.univ i

def pureCredit (i : Fin n) : ℝ := D.baseCredit i + D.pureTrainingCredits S i

def pureBeforeWhole (i : Fin n) : PricedGroup n := D.baseAwards i ++ D.pureTrainingAwards S i

def pureAfterWhole : Fin n → PricedGroup n :=
  DrainWholePay.awards D.scale (D.pureCredit S) (DrainStock.payment D.scale D.groups) (D.pureBeforeWhole S)

def pureUnpaid : Fin n → ℝ :=
  DrainWholePay.unpaid D.scale (D.pureCredit S) (DrainStock.payment D.scale D.groups)

def pureWholeCleanup (i : Fin n) : List (PricedGroup n) :=
  DrainWholePay.unused D.scale (D.pureCredit S) (DrainStock.payment D.scale D.groups) i

def pureExcess (i j : Fin n) : ℝ := 2 * D.pureTrainingThreshold S i j

variable {v : Fin n → Valuation} (V : D.Valid v) (sv : S.Valid (v := v))

theorem pureSurvivors_eq : survivors V S sv = D.pureSurvivors S := by
  funext h
  exact ((S.table h).pureFields_eq (S.draws h) D.scale h D.u Finset.univ
    (sv.priced h) V.unitPositive.le (fun i => (V.scalePositive i).le) (by simp)
    (fun i g _ => stockBound V S sv h i g)).1

theorem pureTrainingAwards_eq : (trained V S sv).awards = D.pureTrainingAwards S := by
  funext i
  unfold DrainTrainingLedger.awards pureTrainingAwards
  congr 1
  apply congrArg List.ofFn
  funext h
  exact (S.table h).pureMenuChart_eq (S.draws h) D.scale h D.u Finset.univ
    (sv.priced h) V.unitPositive.le (fun i => (V.scalePositive i).le) (by simp)
    (fun j p _ => stockBound V S sv h j p) i

theorem pureTrainingCleanup_eq : (trained V S sv).cleanup = D.pureTrainingCleanup S := by
  unfold DrainTrainingLedger.cleanup pureTrainingCleanup
  congr 1
  apply congrArg List.ofFn
  funext h
  exact (S.table h).pureMenuCleanup_eq (S.draws h) D.scale h D.u Finset.univ
    (sv.priced h) V.unitPositive.le (fun i => (V.scalePositive i).le) (by simp)
    (fun j p _ => stockBound V S sv h j p)

theorem pureTrainingCredits_eq : (trained V S sv).credits = D.pureTrainingCredits S := by
  funext i
  unfold DrainTrainingLedger.credits pureTrainingCredits
  apply Finset.sum_congr rfl
  intro h _
  exact ((S.table h).pureFields_eq (S.draws h) D.scale h D.u Finset.univ
    (sv.priced h) V.unitPositive.le (fun i => (V.scalePositive i).le) (by simp)
    (fun j p _ => stockBound V S sv h j p)).2.1 i

theorem pureTrainingThreshold_eq : (trained V S sv).threshold = D.pureTrainingThreshold S := by
  funext i h
  change learnedThreshold ((S.table h).featureValue D.scale) ((S.table h).offers (S.draws h) false)
    h (survivors V S sv h) i = _
  rw [pureSurvivors_eq]
  rfl

theorem pureExcess_eq : excess V S sv = D.pureExcess S := by
  funext i j
  simp only [excess, pureExcess, pureTrainingThreshold_eq D S V sv]

theorem pureCredit_eq : credit V S sv = D.pureCredit S := by
  funext i
  simp only [credit, pureCredit, pureTrainingCredits_eq D S V sv]

theorem pureBeforeWhole_eq : beforeWhole V S sv = D.pureBeforeWhole S := by
  funext i
  simp only [beforeWhole, pureBeforeWhole, pureTrainingAwards_eq D S V sv]

theorem pureAfterWhole_eq : afterWhole V S sv = D.pureAfterWhole S := by
  rw [afterWhole, pureAfterWhole, pureCredit_eq, pureBeforeWhole_eq]

theorem pureUnpaid_eq : unpaid V S sv = D.pureUnpaid S := by
  rw [unpaid, pureUnpaid, pureCredit_eq]

theorem pureWholeCleanup_eq : wholeCleanup V S sv = D.pureWholeCleanup S := by
  funext i
  rw [wholeCleanup, pureWholeCleanup, pureCredit_eq]

/-- The recorded survivor count determines the finite tag space. This
type depends on the observed samples and has no valuation argument. -/
abbrev PureStart (h : Fin n) := DrainReserve.Start (D.pureSurvivors S) h

variable (start : ∀ h, Fin r → D.PureStart S h)

def pureReserve (h : Fin n) : PricedGroup n :=
  DrainReserve.reserveChart (D.pureSurvivors S) (fun j => (S.table j).stock) start h

def pureReserveBank : PricedGroup n := (List.ofFn (pureReserve D S start)).flatten

def pureCandidate (h : Fin n) (j : Fin r) : List (PricedGroup n) :=
  (DrainReserve.candidate (D.pureSurvivors S) start h j).map (S.table h).stock

def pureCleanupItems : List (PricedGroup n) :=
  D.baseCleanup ++ D.pureTrainingCleanup S ++
    (List.ofFn (D.pureWholeCleanup S)).flatten ++
    DrainReserve.cleanup (D.pureSurvivors S) (fun h => (S.table h).stock) start

def pureCleanupAssignment (first : Fin n) (x : Fin (D.pureCleanupItems S start).length) : Fin n :=
  DrainCleanupRule.assignment first (cleanupValues D.scale (D.pureCleanupItems S start)) x

def pureCleanupCredit (first i : Fin n) : ℝ :=
  DrainCleanupRule.credit first (cleanupValues D.scale (D.pureCleanupItems S start)) i

def pureCleanupAwards (first i : Fin n) : PricedGroup n :=
  (Finset.univ.filter fun p => D.pureCleanupAssignment S start first p = i).toList.flatMap
    (D.pureCleanupItems S start).get

def pureBeforeCoupon (first i : Fin n) : PricedGroup n := D.pureAfterWhole S i ++ D.pureCleanupAwards S start first i

def pureTarget (first i : Fin n) : ℝ := D.pureUnpaid S i + D.pureCleanupCredit S start first i + 4 * D.u

def pureUntouched (h : Fin n) (j : Fin r) : PricedGroup n :=
  DrainReserve.remainingOutsideChart (D.pureSurvivors S) (fun h => (S.table h).stock) start h j

def pureProposal (pivot h : Fin n) (j : Fin r) (seed : UnitPoint) : Dialogue (Fin n) (Option (SegmentedCoupon n)) :=
  segmentedCoupon h ((D.pureCandidate S start h j).headD []) (D.pureCandidate S start h j).tail seed
    (D.pureTarget S start pivot h / D.scale h)

def pureTestedProposal (pivot h : Fin n) (j : Fin r) (seed : UnitPoint) : Dialogue (Fin n) (Option (SegmentedCoupon n)) :=
  (D.pureProposal S start pivot h j seed).bind fun ans =>
    .ret (ans.filter (fun out => decide (out.passes D.scale h (fun i => D.pureTrainingThreshold S i h))))


def checkedStarts : ∀ h, Fin r → DrainReserve.Start (survivors V S sv) h :=
  (pureSurvivors_eq D S V sv).symm ▸ start

private theorem compareStarts {L M : ∀ h, Finset (D.Index h)} (eq : L = M)
    (st : ∀ h, Fin r → DrainReserve.Start M h) {X : Type*}
    (f : (K : ∀ h, Finset (D.Index h)) → (∀ h, Fin r → DrainReserve.Start K h) → X) :
    f L (eq.symm ▸ st) = f M st := by
  subst L
  rfl

theorem pureReserve_eq :
    reserveChart V S sv (D.checkedStarts S V sv start) = D.pureReserve S start :=
  compareStarts D (pureSurvivors_eq D S V sv) start
    (fun live st => DrainReserve.reserveChart live (fun j => (S.table j).stock) st)

theorem pureReserveBank_eq :
    reserveBank V S sv (D.checkedStarts S V sv start) = D.pureReserveBank S start := by
  simp only [reserveBank, pureReserveBank, pureReserve_eq]

theorem pureCandidate_eq (h : Fin n) (j : Fin r) :
    candidateGroups V S sv (D.checkedStarts S V sv start) h j = D.pureCandidate S start h j :=
  compareStarts D (pureSurvivors_eq D S V sv) start
    (fun live st => (DrainReserve.candidate live st h j).map (S.table h).stock)

theorem pureCleanupItems_eq :
    cleanupItems V S sv (D.checkedStarts S V sv start) = D.pureCleanupItems S start := by
  unfold cleanupItems pureCleanupItems
  rw [pureTrainingCleanup_eq, pureWholeCleanup_eq]
  congr 1
  exact compareStarts D (pureSurvivors_eq D S V sv) start
    (fun live st => DrainReserve.cleanup live (fun j => (S.table j).stock) st)

def firstBuyer : Fin n := ⟨0, by have := V.population; omega⟩

theorem pureCleanupCredit_eq (i : Fin n) :
    (cleaned V S sv (D.checkedStarts S V sv start)).credit i = D.pureCleanupCredit S start (D.firstBuyer V) i := by
  change DrainCleanupRule.credit (D.firstBuyer V)
    (cleanupValues D.scale (cleanupItems V S sv (D.checkedStarts S V sv start))) i = _
  exact congrArg (fun items => DrainCleanupRule.credit (D.firstBuyer V) (cleanupValues D.scale items) i)
    (pureCleanupItems_eq D S V sv start)

theorem pureCleanupAwards_eq (i : Fin n) :
    (cleaned V S sv (D.checkedStarts S V sv start)).awards i = D.pureCleanupAwards S start (D.firstBuyer V) i := by
  change ((Finset.univ.filter fun p => DrainCleanupRule.assignment (D.firstBuyer V)
      (cleanupValues D.scale (cleanupItems V S sv (D.checkedStarts S V sv start))) p = i).toList.flatMap
        (cleanupItems V S sv (D.checkedStarts S V sv start)).get) = _
  exact congrArg (fun items => (Finset.univ.filter fun p =>
    DrainCleanupRule.assignment (D.firstBuyer V) (cleanupValues D.scale items) p = i).toList.flatMap items.get)
      (pureCleanupItems_eq D S V sv start)

theorem pureBeforeCoupon_eq (i : Fin n) :
    beforeCoupon V S sv (D.checkedStarts S V sv start) i = D.pureBeforeCoupon S start (D.firstBuyer V) i := by
  simp only [beforeCoupon, CleanupSelection.appendAwards, pureBeforeCoupon, pureAfterWhole_eq D S V sv,
    pureCleanupAwards_eq]

theorem pureTarget_eq (i : Fin n) :
    target V S sv (D.checkedStarts S V sv start) i = D.pureTarget S start (D.firstBuyer V) i := by
  simp only [target, CleanupSelection.couponTarget, pureTarget, pureUnpaid_eq D S V sv, pureCleanupCredit_eq]

theorem pureUntouched_eq (h : Fin n) (j : Fin r) :
    untouched V S sv (D.checkedStarts S V sv start) h j = D.pureUntouched S start h j :=
  compareStarts D (pureSurvivors_eq D S V sv) start
    (fun live st => DrainReserve.remainingOutsideChart live (fun k => (S.table k).stock) st h j)

theorem pureProposal_eq (h : Fin n) (j : Fin r) (seed : UnitPoint) :
    proposal V S sv (D.checkedStarts S V sv start) h j seed =
      D.pureProposal S start (D.firstBuyer V) h j seed := by
  simp only [proposal, pureProposal, firstGroup, nextGroups, pureCandidate_eq, pureTarget_eq]

theorem pureTestedProposal_eq (h : Fin n) (j : Fin r) (seed : UnitPoint) :
    testedProposal V S sv (D.checkedStarts S V sv start) h j seed =
      D.pureTestedProposal S start (D.firstBuyer V) h j seed := by
  simp only [testedProposal, pureTestedProposal, ProposalPasses, pureProposal_eq, pureTrainingThreshold_eq]

end DrainTrialInput

end

end Cake.Cubic
