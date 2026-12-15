import LeanCubic.UpperBound.OracleDenseLoop
import LeanCubic.UpperBound.OracleLastStep1
import LeanCubic.UpperBound.OracleLastStep2
import LeanCubic.UpperBound.OracleLastStep2b
import LeanCubic.UpperBound.OracleLastStep2c

/-!
# The trial below the population cutoff (Section 3.5, small populations)

Below the cutoff `K < K_0 = K_0_cutoff C_star_trial`, a genuine trial goes directly to the last
scale (Lemma C.5 with stock size `m = 1`), and its only charge is a query count `q_small` that
depends on `K_0` alone. This module assembles that trial from the last-scale steps:

1. `OracleLastStep1.runLastPrep` runs the cheap exits and, if none applies, tightens the entrance
   shortfall and prepares the calibrated Section F.4 state on the remaining chart, with the
   reference buyer `0` and a minimum-degree depot.
2. A non-fine state goes to `OracleLastStep2b.runNonFineCalibrated`, and a fine state to the
   fine-branch runner.
3. `OracleLastStep2c.liftUnitOutcome` records the physical tail or unspent bank and prepends the
   pre-grants of the tightened state, which gives `OutcomeSem` on the original bank.

Since `k ≤ K < K_0` and `|G| ≤ k²`, every run makes at most `smallBound` queries, a number fixed by
`K_0` and the two constants below. Above the cutoff, the charge conjuncts of `TrialOutcome.Valid`
are vacuous here, because `K < K_0`.

Two steps of Lemma C.5 are not yet verified query trees, so they enter as parameters:

* `FillerFamily`: the completion step `OracleLastStep2b.CalibratedFiller` at `m = 1`, for every
  graph, reference buyer and minimum-degree depot, with one query constant;
* `FineRunner`: the `.fine` branch of the Section F.4 state at `m = 1`.

`mkSmallSubtreeRunner F R` is the `OracleDenseLoop.SmallSubtreeRunner` built from them, with
`q_small = smallBound F R`.
-/

namespace LeanCubic.UpperBound.OracleSmallSubtree

open LeanCubic LeanCubic.UpperBound
open TrialToolkit OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory

/-! ## Part 1: The two missing steps of Lemma C.5, as interfaces -/

/-- The last-scale stock parameters with stock size `m = 1`. -/
noncomputable abbrev P1 {k : ℕ} (hk2 : 2 ≤ k) (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) :
    StockParams (Fin k) (Fin k) :=
  lastStockParams k 1 le_rfl (Nat.le_of_succ_le hk2) G r d

/-- The completion step (Section F.4 placements and the Section F.5 audit) at `m = 1`, for every
graph, reference buyer and minimum-degree depot, with a query constant that does not depend on
them. -/
structure FillerFamily where
  C_fill : ℕ
  filler : ∀ {k : ℕ} (hk2 : 2 ≤ k) (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k),
    (∀ l, G.titleDeg d ≤ G.titleDeg l) → CalibratedFiller k (P1 hk2 G r d)
  C_fill_le : ∀ {k : ℕ} (hk2 : 2 ≤ k) (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k)
    (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l), (filler hk2 G r d hd).C_fill ≤ C_fill

/-- The `.fine` branch of the Section F.4 state at `m = 1`, on the remaining chart of a valid
tightened state. It returns a valid unit outcome within `C_fine (|G| + k + k)` queries. -/
structure FineRunner where
  C_fine : ℕ
  run : ∀ {n k : ℕ} (hk2 : 2 ≤ k), (Fin k ↪ Fin n) → (G : BipOpenGraph (Fin k) (Fin k)) →
    (r d : Fin k) → TightState k → CalibratedLastState (P1 hk2 G r d) →
    RWTree n (UnitLastOutcome k)
  spec : ∀ {n k : ℕ} (V : Fin n → CakeValuation) (hk2 : 2 ≤ k) (buyers : Fin k ↪ Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (scores : Fin k → Fin k → ℝ)
    (r d : Fin k), (∀ l, G.titleDeg d ≤ G.titleDeg l) → G.IsElementary →
    ∀ (st : TightState k), st.Valid V buyers G bank scores →
    (∀ a, 0 < (V (buyers a)).val bank.toSet) →
    ∀ (cs : CalibratedLastState (P1 hk2 G r d)),
    CalibratedPost (remEntrance st.remVals) (remProfile V buyers st.rem) (P1 hk2 G r d) cs →
    IsFineState cs →
    RWTree.Spec V
      (fun out => UnitLastOutcome.Valid (remProfile V buyers st.rem) id (Set.Ioc 0 1) G st.table out)
      (C_fine * (G.numEdges + k * 1 + k)) (run hk2 buyers G r d st cs)

/-! ## Part 2: The protocol -/

/-- The reference buyer `0`. -/
def refBuyer {k : ℕ} (hk2 : 2 ≤ k) : Fin k := ⟨0, by omega⟩

/-- The minimum-degree depot of `G`. -/
noncomputable def depot {k : ℕ} (hk2 : 2 ≤ k) (G : BipOpenGraph (Fin k) (Fin k)) : Fin k :=
  minDegTitle G (refBuyer hk2)

/-- The stock parameters of a small trial: `m = 1`, reference buyer `0`, minimum-degree depot. -/
noncomputable abbrev smallParams {k : ℕ} (hk2 : 2 ≤ k) (G : BipOpenGraph (Fin k) (Fin k)) :
    StockParams (Fin k) (Fin k) :=
  P1 hk2 G (refBuyer hk2) (depot hk2 G)

open scoped Classical in
/-- Dispatch the Section F.4 state: the fine runner for a fine state, and the non-fine branches of
`OracleLastStep2b` with the filler otherwise. -/
noncomputable def runBranch (F : FillerFamily) (R : FineRunner) {n k : ℕ} (hk2 : 2 ≤ k)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (st : TightState k)
    (cs : CalibratedLastState (smallParams hk2 G)) : RWTree n (UnitLastOutcome k) :=
  if IsFineState cs then R.run hk2 buyers G (refBuyer hk2) (depot hk2 G) st cs
  else runNonFineCalibrated buyers st
    (F.filler hk2 G (refBuyer hk2) (depot hk2 G) (minDegTitle_spec G _)) cs

/-- After the preparation: an exit is returned as it is, and a prepared state runs its branch and
is lifted to the original bank. -/
noncomputable def afterPrep (F : FillerFamily) (R : FineRunner) {n k : ℕ} (hk2 : 2 ≤ k)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) :
    LastPrepResult (smallParams hk2 G) → RWTree n (TrialOutcome k)
  | .exit out => .pure out
  | .ready st cs => (runBranch F R hk2 buyers G st cs).bind (liftUnitOutcome buyers st)

/-- **The trial below the population cutoff.** For `k < 2` there is nothing to run, and the tree
returns a placeholder that the specification never reaches. -/
noncomputable def runSmall (F : FillerFamily) (R : FineRunner) {n K k : ℕ}
    (buyers : Fin k ↪ Fin n) (_inPB _inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k))
    (bank : Chart) (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) :
    RWTree n (TrialOutcome k) :=
  if hk2 : 2 ≤ k then
    (runLastPrep bank bankVals buyers G scores M₀ (refBuyer hk2) 1 (smallParams hk2 G)).bind
      (afterPrep F R hk2 buyers G)
  else .pure (.completion (fun _ => bank) (Equiv.refl _))

/-! ## Part 3: The query bound -/

/-- The constant in front of `|G| + 2k` for either branch. -/
def branchConst (F : FillerFamily) (R : FineRunner) : ℕ := 3 * F.C_fill + 60 + R.C_fine

/-- Queries of one run at population `k` on a graph with `e` incidences: the cheap exits, the
stock preparation, the branch, and the recorded values of a tail or of at most
`(1000 (k + 2))^{10}` unspent slots. -/
def runBound (C k e : ℕ) : ℕ :=
  step1Bound k e + (12015 * (k * 1) + 36 * e) + C * (e + k * 1 + k) +
    2 * k * (1000 * (k + 2)) ^ 10

lemma runBound_mono {C k e k' e' : ℕ} (hk : k ≤ k') (he : e ≤ e') :
    runBound C k e ≤ runBound C k' e' := by
  unfold runBound step1Bound
  gcongr

/-- The query budget `q_small` of a small trial: the bound of one run at `k = K_0` with `K_0²`
incidences. -/
noncomputable def smallBound (F : FillerFamily) (R : FineRunner) : ℕ :=
  runBound (branchConst F R) (K_0_cutoff TK.C_star_trial)
    (K_0_cutoff TK.C_star_trial * K_0_cutoff TK.C_star_trial)

lemma numEdges_le_sq {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) : G.numEdges ≤ k * k := by
  unfold BipOpenGraph.numEdges
  simpa using Finset.card_le_univ G.edges

/-- A unit outcome valid on `(0, 1]` records at most `(1000 (k + 2))^{10}` slots. -/
lemma readLen_le {k : ℕ} {W : Fin k → CakeValuation} {G : BipOpenGraph (Fin k) (Fin k)}
    {table : Fin k → Fin k → ℝ} {u : UnitLastOutcome k}
    (hu : UnitLastOutcome.Valid W id (Set.Ioc 0 1) G table u) :
    readLen u ≤ (1000 * (k + 2)) ^ 10 := by
  cases u with
  | completion => exact Nat.zero_le _
  | continuation => exact Nat.one_le_pow _ _ (by omega)
  | division =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hu
      exact h

/-! ## Part 4: Specification -/

/-- The branch returns a valid unit outcome on the remaining chart. -/
theorem runBranch_spec (F : FillerFamily) (R : FineRunner) {n k : ℕ} (V : Fin n → CakeValuation)
    (hk2 : 2 ≤ k) (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (scores : Fin k → Fin k → ℝ) (hG : G.IsElementary) (st : TightState k)
    (hst : st.Valid V buyers G bank scores) (hpos : ∀ a, 0 < (V (buyers a)).val bank.toSet)
    (cs : CalibratedLastState (smallParams hk2 G))
    (hcs : CalibratedPost (remEntrance st.remVals) (remProfile V buyers st.rem)
      (smallParams hk2 G) cs) :
    RWTree.Spec V
      (fun out => UnitLastOutcome.Valid (remProfile V buyers st.rem) id (Set.Ioc 0 1) G st.table out)
      (branchConst F R * (G.numEdges + k * 1 + k)) (runBranch F R hk2 buyers G st cs) := by
  classical
  have hd := minDegTitle_spec G (refBuyer hk2)
  unfold runBranch
  by_cases hf : IsFineState cs
  · rw [ite_eq_left hf]
    refine (R.spec V hk2 buyers G bank scores _ _ hd hG st hst hpos cs hcs hf).mono_budget ?_
    unfold branchConst
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [ite_eq_right hf]
    have h := runNonFineCalibrated_spec V buyers G bank scores le_rfl (Nat.le_of_succ_le hk2)
      (refBuyer hk2) (depot hk2 G) (F.filler hk2 G (refBuyer hk2) (depot hk2 G) hd) st hst hpos
      cs hcs hf
    refine (h.mono_post fun _ h => h.1).mono_budget ?_
    have hC := F.C_fill_le hk2 G (refBuyer hk2) (depot hk2 G) hd
    unfold C_2b branchConst
    exact Nat.mul_le_mul_right _ (by omega)

/-- The query-charge conjuncts below the cutoff only ask for the small budget. -/
lemma outcomeCharge_of_small {C_w c_ord c_sp : ℝ} {q : ℕ} {K k : ℕ} {inPB inPT : Fin k ↪ Fin K}
    {G : BipOpenGraph (Fin k) (Fin k)} (hK : K < K_0_cutoff TK.C_star_trial) (out : TrialOutcome k)
    {m : ℕ} (hm : m ≤ q) :
    OutcomeCharge TK.C_star_trial C_w c_ord c_sp q inPB inPT G out m := by
  have hnot : ¬ K_0_cutoff TK.C_star_trial ≤ K := not_le.mpr hK
  cases out with
  | completion => exact ⟨fun _ => hm, fun h => absurd h hnot⟩
  | continuation => exact ⟨fun _ => hm, fun h => absurd h hnot⟩
  | division => exact ⟨fun _ => hm, fun h => absurd h hnot⟩

/-- **Specification of the small trial.** Every run returns an outcome satisfying `OutcomeSem` on
the original bank and scores, within `runBound (branchConst F R) k |G|` queries. -/
theorem runSmall_sem (F : FillerFamily) (R : FineRunner) {n K k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k))
    (bank : Chart) (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k)
    (hk2 : 2 ≤ k) (hE : OracleDenseLoop.TrialEntrance V buyers G bank bankVals scores M₀) :
    RWTree.Spec V
      (OutcomeSem TK.c_r_trial TK.c_gap_trial TK.C_ref_trial 10 V buyers G bank scores)
      (runBound (branchConst F R) k G.numEdges)
      (runSmall F R buyers inPB inPT G bank bankVals scores M₀) := by
  obtain ⟨hbank, hbvals, hpos, hG, hM₀, hshort⟩ := hE
  have hk : 1 ≤ k := Nat.le_of_succ_le hk2
  unfold runSmall
  rw [dite_eq_left hk2]
  have hprep := runLastPrep_spec V bank bankVals buyers G scores M₀ (refBuyer hk2) 1
    (smallParams hk2 G) hk hbank hbvals hpos hM₀ hshort
  have hcal : calibratedBound (smallParams hk2 G) ≤ 12015 * (k * 1) + 36 * G.numEdges :=
    calibratedBound_le_of_minDegree (smallParams hk2 G) (minDegTitle_spec G _)
  refine (hprep.bind (q₂ := branchConst F R * (G.numEdges + k * 1 + k) +
      2 * k * (1000 * (k + 2)) ^ 10) fun res hres => ?_).mono_budget ?_
  · cases res with
    | exit out => exact .pure hres.1
    | ready st cs =>
        obtain ⟨hst, -, hcs⟩ := hres
        refine (runBranch_spec F R V hk2 buyers G bank scores hG st hst hpos cs hcs).bind
          fun u hu => ?_
        exact ((liftUnitOutcome_spec V buyers G bank scores st hst u hu).mono_post
          fun _ h => h.1).mono_budget (Nat.mul_le_mul_left _ (readLen_le hu))
  · unfold runBound
    omega

/-- **The small-population trial runner**, built from a filler family and a fine-branch runner,
with `q_small = smallBound F R`. -/
noncomputable def mkSmallSubtreeRunner (F : FillerFamily) (R : FineRunner) :
    OracleDenseLoop.SmallSubtreeRunner where
  q_small := smallBound F R
  run := runSmall F R
  spec := by
    intro C_w n K k V buyers inPB inPT G bank bankVals scores M₀ hK hk2 hkK hE
    have hsem := SpecDep.of_spec
      (runSmall_sem F R V buyers inPB inPT G bank bankVals scores M₀ hk2 hE)
    refine hsem.mono fun out m ⟨hout, hm⟩ => valid_of_outcomeSem hout
      (outcomeCharge_of_small hK out (hm.trans ?_))
    have hkK0 : k ≤ K_0_cutoff TK.C_star_trial := by omega
    exact runBound_mono hkK0 ((numEdges_le_sq G).trans (Nat.mul_le_mul hkK0 hkK0))

end LeanCubic.UpperBound.OracleSmallSubtree
