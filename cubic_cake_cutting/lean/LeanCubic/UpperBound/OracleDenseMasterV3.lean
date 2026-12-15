import LeanCubic.UpperBound.OracleDenseMasterV2
import LeanCubic.UpperBound.OracleDenseFineRootComplete
import LeanCubic.UpperBound.OracleDenseSmallEPay
import LeanCubic.UpperBound.OracleDenseFineNeutralComplete

/-!
# The depth recursion with `heavyBuyer` as the root reference buyer

`OracleDenseMasterV2` chooses the reference buyer of the dense root entrance as a buyer of largest
heavy degree (`heavyArgmax`). The root nonneutral regime of `OracleDenseFineRootComplete` wants
more, namely that the reference buyer is the buyer `heavyBuyer inp` on whose component the
calibration runs (`runRootFineNonNeutral_spec_heavyBuyer`). So, this module chooses the root
reference buyer the way `heavyBuyer` does, and hands this third root fact to the dense level. We
also collect what the fine preliminary stage guarantees at its ready leaves, for any site rule,
since a dense level needs these facts before it runs its children.

## What the module proves

1. *`heavyBuyer` survives the renaming of titles* (Part 1). Renaming keeps every buyer's heavy
   degree (`heavyDeg_relG`), the level and the reference buyer, so it keeps the choice of
   `heavyBuyer` (`heavyBuyer_relabelTitlesInp`).
2. *The callback and the recursion* (Parts 2 and 3). `DenseLevelStepRunnerV3` is
   `DenseLevelStepRunner` whose specification may also assume `r_ref = heavyBuyer inp` at the
   root. Below the root this holds vacuously, as the other two root facts do
   (`runDepthMasterV3_spec`). Every runner of version 2 is one of version 3
   (`DenseLevelStepRunnerV3.ofV2`).
3. *The root, the trial oracle and the cubic bound* (Parts 4 and 5). The root reference buyer
   `rootHeavyBuyer K j₀ G hk` is the choice of `heavyBuyer` on the root entrance
   (`rootInput_r_ref_eq_heavyBuyer`), so it has room for the candidate heads
   (`rootHeavyBuyer_deg`). This gives `cubic_upper_bound_of_v3_callbacks`.
4. *The ready leaves of the fine preliminary stage* (Parts 6 to 8). `runDenseFinePrelimR inp rule`
   is `runDenseFinePrelim` with any site rule. Besides `FinePrelimReady.Valid`, every ready
   hand-off records the rule's sites (`RuleSiteFact`), meets `ZeroMErrHyp`, and has children with
   the class-size invariant and `ActivePublicNotRetained` (`runDenseFinePrelim_ready_extra`).
   The refinement `zeroMErrStage` changes only the children's tables, so its children keep both
   invariants (`leaves_zeroMErrStage_children`).

## Notes

* `runDenseFinePrelim` takes no site rule (it uses `appESites`). Parts 6 to 8 work with
  `runDenseFinePrelimR`, which is `runDenseFinePrelim` at `appESites` and `runFineNeutralPrelim` at
  `neutralSites` (`runDenseFinePrelimR_appESites`, `runDenseFinePrelimR_neutralSites`).
* A `SiteRule` reads stock with the parameters `stockP inp hk`, while a ready hand-off keeps its
  stock with the parameters `r.v2.P`. So, `RuleSiteFact` records `r.v2.P = stockP inp hk`, and
  compares the sites with the rule extended to any parameters (`ruleExt`), which is the rule
  itself on `stockP inp hk` (`ruleExt_eq`).
* The lower parent bound of `ZeroMErrHyp` needs the layout records of the stage, which
  `PrelimV2Ready.Valid` does not keep. We follow the legal replies to every ready leaf
  (`LeavesV`), where `layoutTree_spec` gives the records, and we prove the bound with the fit error
  alone (`parent_ge_fit`), since it concerns only titles other than the matched one.
* The children satisfy `ActivePublicNotRetained` whatever the call
  (`activePublicNotRetained_childInput`), so `runDenseFinePrelim_ready_extra` does not assume it of
  the call.
-/

namespace LeanCubic.UpperBound.OracleDenseMasterV3

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseLoop
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseMaster
open LeanCubic.UpperBound.OracleDenseMasterV2
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: `heavyBuyer` under the renaming of titles -/

section HeavyBuyer

variable {n K k : ℕ}

/-- The heavy degree of `GlobalComplexity` is the heavy degree of `BipOpenGraph`. -/
lemma heavyDeg_eq_heavyBuyerDeg (G : BipOpenGraph (Fin k) (Fin k)) (d : ℕ) (i : Fin k) :
    GlobalComplexity.heavyDeg G d i = G.heavyBuyerDeg d i := by
  unfold GlobalComplexity.heavyDeg BipOpenGraph.heavyBuyerDeg
  congr 1
  ext l
  rw [GlobalComplexity.mem_heavyNbrs, BipOpenGraph.mem_heavyNbrs]

/-- **Renaming the titles keeps every buyer's heavy degree.** -/
lemma heavyDeg_relG (σ : Fin k ≃ Fin k) (G : BipOpenGraph (Fin k) (Fin k)) (d : ℕ) (i : Fin k) :
    GlobalComplexity.heavyDeg (relG σ G) d i = GlobalComplexity.heavyDeg G d i := by
  rw [heavyDeg_eq_heavyBuyerDeg, heavyDeg_eq_heavyBuyerDeg, heavyBuyerDeg_relG]

/-- Two witnesses of one predicate are chosen alike. -/
lemma choose_congr {α : Type*} {P Q : α → Prop} (e : P = Q) (hp : ∃ x, P x) (hq : ∃ x, Q x) :
    hp.choose = hq.choose := by
  subst e; rfl

/-- **Renaming the titles keeps `heavyBuyer`.** The renamed call has the same level, so the same
cutoff and threshold, the same heavy degree at every buyer, and the same reference buyer. So, the
predicate that `heavyBuyer` chooses from is the same, and so is the choice. -/
theorem heavyBuyer_relabelTitlesInp (π : Fin k ≃ Fin k) (inp : EnclosedLevelInput n K k) :
    OracleDensePrelim.heavyBuyer (relabelTitlesInp π inp) = OracleDensePrelim.heavyBuyer inp := by
  have hP : (fun i => OracleDensePrelim.θLev (relabelTitlesInp π inp) <
        GlobalComplexity.heavyDeg (relabelTitlesInp π inp).G
          (OracleDensePrelim.dLev (relabelTitlesInp π inp)) i) =
      fun i => OracleDensePrelim.θLev inp <
        GlobalComplexity.heavyDeg inp.G (OracleDensePrelim.dLev inp) i := by
    funext i
    show (OracleDensePrelim.θLev inp < GlobalComplexity.heavyDeg (relG π.symm inp.G)
      (OracleDensePrelim.dLev inp) i) = _
    rw [heavyDeg_relG]
  unfold OracleDensePrelim.heavyBuyer
  by_cases h : ∃ i, OracleDensePrelim.θLev inp <
      GlobalComplexity.heavyDeg inp.G (OracleDensePrelim.dLev inp) i
  · have h' : ∃ i, OracleDensePrelim.θLev (relabelTitlesInp π inp) <
        GlobalComplexity.heavyDeg (relabelTitlesInp π inp).G
          (OracleDensePrelim.dLev (relabelTitlesInp π inp)) i := by
      rw [hP]; exact h
    rw [dite_eq_left h, dite_eq_left h']
    exact choose_congr hP h' h
  · have h' : ¬ ∃ i, OracleDensePrelim.θLev (relabelTitlesInp π inp) <
        GlobalComplexity.heavyDeg (relabelTitlesInp π inp).G
          (OracleDensePrelim.dLev (relabelTitlesInp π inp)) i := by
      rw [hP]; exact h
    rw [dite_eq_right h, dite_eq_right h']
    rfl

end HeavyBuyer

/-! ## Part 2: The callback of a dense level -/

/-- **One dense level `1 ≤ j ≤ H` on sorted titles**, as `DenseLevelStepRunner`, whose
specification may also assume at the root (`j₀ = j`) that the reference buyer is
`heavyBuyer inp`. -/
structure DenseLevelStepRunnerV3 where
  C_w_step : ℝ
  C_w_step_pos : 0 < C_w_step
  run : ∀ {n K k : ℕ} {β : Type} [DecidableEq β],
    ((Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k)) →
    (Fin k → β) → EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_step ≤ C_w →
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.Valid j₀ V → inp.j ≤ GlobalComplexity.levelsH K →
      ClassSizeInv K inp →
      (j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp) →
      (j₀ = inp.j → (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) →
      (j₀ = inp.j → 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
        inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref) →
      (j₀ = inp.j → inp.r_ref = OracleDensePrelim.heavyBuyer inp) →
      ∀ {β : Type} [DecidableEq β] (blk : Fin k → β) {b : ℕ},
        (Finset.univ.image blk).card ≤
          (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b →
        b ≤ GlobalComplexity.levelsH K + 1 →
        ContigBlk (blk ∘ (stockOrder k).symm) →
        ∀ (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
            RWTree n (EnclosedLevelOutcome k)),
          (∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
            c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
            OracleEncBotFull.ActivePublicNotRetained K c →
            (Finset.univ.image blk').card ≤
              (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
            SpecDep V (MasterPost C_w V c blk') (rec blk' c)) →
          SpecDep V (MasterPost C_w V inp blk) (run rec blk inp)

/-- A runner of version 2 is a runner of version 3 that ignores the third root fact. -/
def DenseLevelStepRunnerV3.ofV2 (step : DenseLevelStepRunner) : DenseLevelStepRunnerV3 where
  C_w_step := step.C_w_step
  C_w_step_pos := step.C_w_step_pos
  run := step.run
  spec := by
    intro C_w hC n K k V j₀ inp hinp hdense hcs hpub hsp hhv _
    exact step.spec C_w hC V j₀ inp hinp hdense hcs hpub hsp hhv

/-! ## Part 3: The depth recursion

As in `OracleDenseMasterV2`, with the third root fact. A dense level runs on titles renamed by
`π_blk blk`, which keeps `heavyBuyer` (Part 1), and a child sits below the root. -/

section Depth

variable {n K k : ℕ}

/-- **A dense level**: the callback on titles relabelled by `π_blk blk`, with the return renamed
back. -/
noncomputable def levelStepMasterV3 (step : DenseLevelStepRunnerV3) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (step.run rec (blk ∘ π_blk blk) (relabelTitlesInp (π_blk blk) inp)).map
    (relabelTitlesOut (π_blk blk))

/-- **The enclosed call at depth `d = H + 1 - j`**: the last-scale runner at `d = 0`, and otherwise
one dense level whose children run at depth `d - 1`. -/
noncomputable def runDepthMasterV3 (bot : EncBotCompleteRunner) (step : DenseLevelStepRunnerV3) :
    ℕ → ∀ {n K k : ℕ} {β : Type} [DecidableEq β], (Fin k → β) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)
  | 0 => fun blk inp => bot.run blk inp
  | d + 1 => fun blk inp =>
      levelStepMasterV3 step (fun blk' c => runDepthMasterV3 bot step d blk' c) blk inp

/-- **The depth recursion.** A valid call at depth `d` meets `MasterPost` under the hypotheses of
`runDepthMasterV2_spec` and, at the root, `r_ref = heavyBuyer inp`. -/
theorem runDepthMasterV3_spec (bot : EncBotCompleteRunner) (step : DenseLevelStepRunnerV3)
    {C_w : ℝ} (hCb : bot.C_w_bot ≤ C_w) (hCs : step.C_w_step ≤ C_w) :
    ∀ (d : ℕ) {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.Valid j₀ V → GlobalComplexity.levelsH K + 1 - inp.j = d →
      j₀ ≤ GlobalComplexity.levelsH K → ClassSizeInv K inp →
      (j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp) →
      (j₀ = inp.j → (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) →
      (j₀ = inp.j → 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
        inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref) →
      (j₀ = inp.j → inp.r_ref = OracleDensePrelim.heavyBuyer inp) →
      ∀ {β : Type} [DecidableEq β] (blk : Fin k → β),
        (Finset.univ.image blk).card ≤
          (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (inp.j - j₀) →
        SpecDep V (MasterPost C_w V inp blk) (runDepthMasterV3 bot step d blk inp) := by
  intro d
  induction d with
  | zero =>
      intro n K k V j₀ inp hinp hd hj₀ hcs hpub _ _ _ β _ blk hB
      have hj : inp.j = GlobalComplexity.levelsH K + 1 := by have := hinp.j_le; omega
      have hlt : j₀ < inp.j := by omega
      exact bot.spec C_w hCb V j₀ inp hinp hj hlt (hpub hlt) hcs blk
        (hB.trans (pow_le_Bmax (by omega)))
  | succ d ih =>
      intro n K k V j₀ inp hinp hd hj₀ hcs hpub hsp hhv href β _ blk hB
      have hdense : inp.j ≤ GlobalComplexity.levelsH K := by omega
      have hj₀j := hinp.j₀_le
      have hunfold : runDepthMasterV3 bot step (d + 1) blk inp =
          (step.run (fun blk' c => runDepthMasterV3 bot step d blk' c) (blk ∘ π_blk blk)
            (relabelTitlesInp (π_blk blk) inp)).map (relabelTitlesOut (π_blk blk)) := rfl
      rw [hunfold]
      refine (step.spec C_w hCs V j₀ (relabelTitlesInp (π_blk blk) inp) (valid_relabel hinp)
        hdense (classSizeInv_relabel_iff.mpr hcs)
        (fun h => activePublicNotRetained_relabel_iff.mpr (hpub h))
        (fun h => by rw [numEdges_relabelTitlesInp]; exact hsp h)
        (fun h => by rw [heavyBuyerDeg_relabelTitlesInp]; exact hhv h)
        (fun h => by rw [heavyBuyer_relabelTitlesInp]; exact href h)
        (blk ∘ π_blk blk) (b := inp.j - j₀) (by rw [card_image_comp_equiv]; exact hB)
        (by omega) (contigBlk_π_blk blk) (fun blk' c => runDepthMasterV3 bot step d blk' c)
        ?_).map fun out q h => masterPost_relabel (π_blk blk) h
      intro blk' c hcj hcv hccs hcpub hcard
      have hcj' : c.j = inp.j + 1 := hcj
      -- A child sits below the root, so the root facts hold vacuously for it.
      have hne : j₀ ≠ c.j := by omega
      refine ih V j₀ c hcv (by omega) hj₀ hccs (fun _ => hcpub) (fun h => absurd h hne)
        (fun h => absurd h hne) (fun h => absurd h hne) blk' ?_
      have he : c.j - j₀ = inp.j - j₀ + 1 := by omega
      rw [he]
      exact hcard

/-- **The genuine root entrance** at level `j₀ = inp.j`, with one block. -/
noncomputable def runRootMasterV3 (bot : EncBotCompleteRunner) (step : DenseLevelStepRunnerV3)
    (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  runDepthMasterV3 bot step (GlobalComplexity.levelsH K + 1 - inp.j) (fun _ : Fin k => ()) inp

/-- **The root call** returns a verified outcome with `HeldBound`, given the three root facts. -/
theorem runRootMasterV3_spec (bot : EncBotCompleteRunner) (step : DenseLevelStepRunnerV3)
    {C_w : ℝ} (hCb : bot.C_w_bot ≤ C_w) (hCs : step.C_w_step ≤ C_w) (hCh : C_w_h1_ext ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hroot : inp.j = j₀) (hj₀H : j₀ ≤ GlobalComplexity.levelsH K)
    (hsparse : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hheavy : 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref)
    (href : inp.r_ref = OracleDensePrelim.heavyBuyer inp) :
    SpecDep V (fun out q => out.Valid C_w V inp q ∧ HeldBound C_w inp out)
      (runRootMasterV3 bot step inp) := by
  have hB : (Finset.univ.image (fun _ : Fin k => ())).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (inp.j - j₀) := by
    rw [hroot, Nat.sub_self, pow_zero]
    exact (Finset.card_le_univ _).trans (by simp)
  refine (runDepthMasterV3_spec bot step hCb hCs _ V j₀ inp hinp rfl hj₀H
    (classSizeInv_root hinp hroot) (fun h => absurd h (by omega)) (fun _ => hsparse)
    (fun _ => hheavy) (fun _ => href) (fun _ : Fin k => ()) hB).mono fun out q ⟨hv, hfrag, hE⟩ =>
      ⟨hv, ?_⟩
  cases out with
  | earlyDivision acct kind =>
      exact heldBound_of_denseOutFrag2_root hCh hinp hroot kind hv.2.1.G_div_sub hfrag
        (hE acct kind rfl)
  | completed g M => trivial
  | continued g T G' M' A => trivial
  | discrepancy D i₁ i₂ => trivial

end Depth

/-! ## Part 4: The dense root entrance with `heavyBuyer` as the reference buyer

We want the reference buyer of the root entrance to be `heavyBuyer` of the entrance itself. The
entrance's reference buyer is an argument of `rootInput`, while `heavyBuyer` falls back to the
reference buyer when no buyer is heavy enough. So, we choose the reference buyer by the same
predicate with any fallback (`rootHeavyBuyer`), and the two choices agree on the entrance
(`r_ref_eq_heavyBuyer_of`). -/

section DenseRoot

variable {n K k : ℕ}

open Classical in
/-- **The reference buyer of the dense root entrance** at level `j₀`: a buyer with more than
`θ_{j₀}` heavy neighbors at the cutoff `d_{j₀}`, chosen as `heavyBuyer` chooses it. -/
noncomputable def rootHeavyBuyer (K j₀ : ℕ) (G : BipOpenGraph (Fin k) (Fin k)) (hk : 0 < k) :
    Fin k :=
  if h : ∃ i, 100 * K / GlobalComplexity.scaleT j₀ <
      GlobalComplexity.heavyDeg G (GlobalComplexity.cutoffD K j₀) i then h.choose
  else ⟨0, hk⟩

/-- An entrance whose reference buyer is `rootHeavyBuyer` of its own level and graph has
`heavyBuyer` as its reference buyer. -/
lemma r_ref_eq_heavyBuyer_of {inp : EnclosedLevelInput n K k} (hk : 0 < k)
    (h : inp.r_ref = rootHeavyBuyer K inp.j inp.G hk) :
    inp.r_ref = OracleDensePrelim.heavyBuyer inp := by
  unfold OracleDensePrelim.heavyBuyer
  by_cases hex : ∃ i, OracleDensePrelim.θLev inp <
      GlobalComplexity.heavyDeg inp.G (OracleDensePrelim.dLev inp) i
  · have hex' : ∃ i, 100 * K / GlobalComplexity.scaleT inp.j <
        GlobalComplexity.heavyDeg inp.G (GlobalComplexity.cutoffD K inp.j) i := hex
    rw [dite_eq_left hex, h]
    unfold rootHeavyBuyer
    rw [dite_eq_left hex']
    rfl
  · rw [dite_eq_right hex]

/-- **The root entrance has `heavyBuyer` as its reference buyer.** -/
theorem rootInput_r_ref_eq_heavyBuyer (j₀ : ℕ) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (hk : 0 < k) (remBankVals₀ : Fin k → List ℝ)
    (scores₀ : Fin k → Fin k → ℝ) (M_opt : Fin k ≃ Fin k) :
    (rootInput j₀ inPB inPT G (rootHeavyBuyer K j₀ G hk) remBankVals₀ scores₀ M_opt).r_ref =
      OracleDensePrelim.heavyBuyer
        (rootInput j₀ inPB inPT G (rootHeavyBuyer K j₀ G hk) remBankVals₀ scores₀ M_opt) :=
  r_ref_eq_heavyBuyer_of hk rfl

/-- **The reference buyer has room for the candidate heads** when it is `heavyBuyer inp`
(`rootHeavyDeg_of_heavyBuyer`). -/
theorem rootHeavyBuyer_deg {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (href : inp.r_ref = OracleDensePrelim.heavyBuyer inp) :
    12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref := by
  rw [href]
  exact OracleDenseFineRootComplete.rootHeavyDeg_of_heavyBuyer hinp hdense

/-- The constants that every callback accepts, the root constant, and `128^4`. -/
noncomputable def innerCwV3 (bot : EncBotCompleteRunner) (step : DenseLevelStepRunnerV3)
    (ds : DirectSparseRunner) : ℝ :=
  max (max bot.C_w_bot step.C_w_step) (max ds.C_w_ds (max C_w_h1_ext (128 ^ 4)))

variable (bot : EncBotCompleteRunner) (step : DenseLevelStepRunnerV3) (ds : DirectSparseRunner)

lemma le_innerCwV3_bot : bot.C_w_bot ≤ innerCwV3 bot step ds :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma le_innerCwV3_step : step.C_w_step ≤ innerCwV3 bot step ds :=
  (le_max_right _ _).trans (le_max_left _ _)

lemma le_innerCwV3_ds : ds.C_w_ds ≤ innerCwV3 bot step ds :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma le_innerCwV3_h1 : C_w_h1_ext ≤ innerCwV3 bot step ds :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma le_innerCwV3_const : (128 : ℝ) ^ 4 ≤ innerCwV3 bot step ds :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **The dense root entrance** at level `j₀`, as `denseRootMasterV2`, with the reference buyer
`rootHeavyBuyer K j₀ G hk` and the root call of Part 3. -/
noncomputable def denseRootMasterV3 (j₀ : ℕ) (hk : 0 < k) (buyers : Fin k ↪ Fin n)
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) :
    RWTree n (TrialOutcome k) :=
  (OracleBridge.tightenEntranceShortfall TK.c_gap_trial (rootHeavyBuyer K j₀ G hk) buyers G bank
    bankVals scores M₀).bind fun r =>
  match r with
  | .early o => .pure o
  | .tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt =>
      (OracleDenseLoop.relabel (fun a => buyers a) (TK.liftToChart remBank₀ remBankVals₀
        (runRootMasterV3 bot step
          (rootInput j₀ inPB inPT G (rootHeavyBuyer K j₀ G hk) remBankVals₀ scores₀ M_opt)))).bind
        fun out =>
        (convertRoot buyers G (rootHeavyBuyer K j₀ G hk) remBank₀ remBankVals₀ scores₀ M_opt
          out).map (OracleBridge.prependOutcome x₀ preGrants₀)

/-- **The dense root entrance is a genuine trial** with `C_w = 8 C_in`, as
`denseRootMasterV2_spec`. The root call receives the sparsity fact from the choice of `j₀`, and
the other two root facts from the choice of the reference buyer. -/
theorem denseRootMasterV3_spec (q_small : ℕ)
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {inPB inPT : Fin k ↪ Fin K}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart} {bankVals : Fin k → List ℝ}
    {scores : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k} {j₀ : ℕ} (hk0 : 0 < k)
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k) (hk : k ≤ K) (hj₀ : 1 ≤ j₀)
    (hj₀H : j₀ ≤ GlobalComplexity.levelsH K)
    (hdense : 500 * GlobalComplexity.budgetA K j₀ < (G.numEdges : ℝ))
    (hsparse : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (j₀ - 1))
    (hent : TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (TrialValid (8 * innerCwV3 bot step ds) q_small V buyers inPB inPT G bank scores)
      (denseRootMasterV3 bot step j₀ hk0 buyers inPB inPT G bank bankVals scores M₀) := by
  set C := innerCwV3 bot step ds with hCdef
  have hC4 := le_innerCwV3_const bot step ds
  rw [← hCdef] at hC4
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC4
  have hC8000 : 8000 ≤ C := le_trans (by norm_num) hC4
  have hk2 : 2 ≤ k := by have := two_le_K_0_cutoff TK.C_star_trial; omega
  have hGK := numEdges_le_sq (G := G) hk
  have hkG : (k : ℝ) ≤ (G.numEdges : ℝ) := by
    exact_mod_cast OracleBridge.card_le_numEdges_of_perfectMatching hent.matching
  have hK2pos : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have hnotsmall : ¬ K < K_0_cutoff TK.C_star_trial := not_lt.mpr hK
  have hW1 : GlobalComplexity.trialW (8 * C) K 1 = 8 * C * (K : ℝ) ^ 2 :=
    GlobalComplexity.trialW_one _ K
  have hL := levelWorkBudget_le_sq hC0 K j₀
  have hLW := levelWorkBudget_le_trialW hC0 K j₀
  have h16 := sixteen_mul_le_trialW hC8000 hsparse
  have hLnn := levelWorkBudget_nonneg hC0 K j₀
  unfold denseRootMasterV3
  refine (SpecDep.of_spec (OracleBridge.tightenEntranceShortfall_spec (c_r := TK.c_r_trial)
    (C_ref := TK.C_ref_trial) (C_atom := 10) V (rootHeavyBuyer K j₀ G hk0) buyers G bank bankVals
    scores M₀ (by unfold TK.c_gap_trial; norm_num) (by norm_num) hent.bank_valid hent.bankVals_eq
    hent.bank_pos hent.matching hent.shortfall)).bind ?_
  rintro r m₁ ⟨hr, hm₁⟩
  have hm₁' : (m₁ : ℝ) ≤ 12 * (G.numEdges : ℝ) := by exact_mod_cast hm₁
  cases r with
  | early o =>
      obtain ⟨hsem, hnc⟩ := hr
      refine .pure ?_
      rw [TrialValid, OracleBridge.TrialOutcome.valid_iff]
      refine ⟨hsem, OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ o hnc
        (fun h => absurd h hnotsmall) fun _ => ?_⟩
      rw [hW1]
      push_cast
      nlinarith
  | tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt =>
      obtain ⟨hS, hrv, hM, hpos, hshort⟩ := hr
      have hB := hS.rem_valid
      have hinpV := rootInput_valid (V := V) (buyers := buyers) (inPB := inPB) (inPT := inPT)
        (r₀ := rootHeavyBuyer K j₀ G hk0) hK hK2 hk hj₀ hj₀H hdense hsparse hent.elementary hM hB
        hrv hpos hshort
      have href := rootInput_r_ref_eq_heavyBuyer (K := K) j₀ inPB inPT G hk0 remBankVals₀ scores₀
        M_opt
      have hheavy := rootHeavyBuyer_deg hinpV hj₀H href
      have henc := runRootMasterV3_spec bot step (le_innerCwV3_bot bot step ds)
        (le_innerCwV3_step bot step ds) (le_innerCwV3_h1 bot step ds)
        (rootVals V buyers remBank₀) j₀ _ hinpV rfl hj₀H hsparse hheavy href
      have hspec := henc.to_spec (P := fun out => out.Sem C (rootVals V buyers remBank₀)
          (rootInput j₀ inPB inPT G (rootHeavyBuyer K j₀ G hk0) remBankVals₀ scores₀ M_opt) ∧
          HeldBound C (rootInput j₀ inPB inPT G (rootHeavyBuyer K j₀ G hk0) remBankVals₀ scores₀
            M_opt) out)
        (Q := ⌊levelWorkBudget C K j₀⌋₊) fun out q h =>
          ⟨⟨h.1.2, h.2⟩, Nat.le_floor h.1.1⟩
      have hlift := TK.liftToChart_spec (fun a => V (buyers a)) remBank₀ remBankVals₀ hB hrv hspec
      have hrel := OracleDenseLoop.relabel_spec (V := V) (fun a => buyers a) hlift
      refine (SpecDep.of_spec hrel).bind ?_
      rintro out m₂ ⟨⟨hsem, hheld⟩, hm₂⟩
      have hm₂' : (m₂ : ℝ) ≤ 3 * levelWorkBudget C K j₀ := by
        have h1 : (m₂ : ℝ) ≤ ((3 * ⌊levelWorkBudget C K j₀⌋₊ : ℕ) : ℝ) := by exact_mod_cast hm₂
        have h2 : (⌊levelWorkBudget C K j₀⌋₊ : ℝ) ≤ levelWorkBudget C K j₀ := Nat.floor_le hLnn
        push_cast at h1
        linarith
      have hshortτ : ∀ a, G.rowShortfall scores₀ M_opt a ≤
          tauParam k * (V (buyers a)).val remBank₀.toSet := fun a =>
        (hshort a).trans (mul_le_mul_of_nonneg_right
          (OracleBridge.tau_0_tol_le_tauParam (by omega)) ((V (buyers a)).val_nonneg _))
      cases out with
      | completed grants M_fin =>
          refine SpecDep.map
            (postA := fun o m => o = .completion (completionCharts remBank₀
              (rootHeavyBuyer K j₀ G hk0) grants) M_fin ∧ m = 0)
            (.pure ⟨rfl, rfl⟩) fun o m₃ ⟨ho, hm₃⟩ => ?_
          subst hm₃ ho
          refine finish_root hS (convert_completed_spec hB hsem)
            (OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ _
              (fun _ _ _ _ _ _ h => by simp at h) (fun h => absurd h hnotsmall) fun _ => ?_)
          rw [hW1]
          push_cast
          nlinarith
      | continued grants tail G' M' newA =>
          have hchain := hsem.2.2.2.2.2.2.2.2
          refine (convert_continued_spec hK hK2 hk hj₀ (by omega) hB hrv hsem).map
            fun o m₃ ⟨ho, ⟨grs, tl, tv, hoeq⟩, hm₃⟩ => ?_
          refine finish_root hS ho ?_
          rw [hoeq]
          refine ⟨fun h => absurd h hnotsmall, fun _ => ?_⟩
          obtain ⟨charge, hcharge, hch⟩ := hchain
          refine ⟨8 * charge, ?_, chain_scale 8 hch⟩
          have hm₃' : (m₃ : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hm₃
          push_cast
          have hWc : GlobalComplexity.trialW C K j₀ ≤ charge := hcharge
          nlinarith
      | earlyDivision acct kind =>
          obtain ⟨hcost, hatoms⟩ := hheld
          refine (convert_division_spec hk2 hK2 hj₀ hB hrv hsem hatoms).map
            fun o m₃ ⟨ho, hnc, hm₃⟩ => ?_
          refine finish_root hS ho (OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ _
            hnc (fun h => absurd h hnotsmall) fun _ => ?_)
          have hm₃' : (m₃ : ℝ) ≤ (accountReadCost acct : ℝ) := by exact_mod_cast hm₃
          have hcost' : (accountReadCost acct : ℝ) ≤ levelWorkBudget C K j₀ := hcost
          rw [hW1]
          push_cast
          nlinarith
      | discrepancy D i₁ i₂ =>
          refine (convert_discrepancy_spec hB hrv hM hpos hshortτ hsem).map
            fun o m₃ ⟨ho, hnc, hm₃⟩ => ?_
          refine finish_root hS ho (OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ _
            hnc (fun h => absurd h hnotsmall) fun _ => ?_)
          have hm₃' : (m₃ : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hm₃
          rw [hW1]
          push_cast
          nlinarith

end DenseRoot

/-! ## Part 5: The trial oracle and the cubic upper bound -/

section Master

variable (bot : EncBotCompleteRunner) (step : DenseLevelStepRunnerV3)

open Classical in
/-- The genuine trial, as `oracleRunMasterV2`, with the dense root of Part 4. -/
noncomputable def oracleRunMasterV3 (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    {n K k : ℕ} (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) : RWTree n (TrialOutcome k) :=
  if K < K_0_cutoff TK.C_star_trial then sm.run buyers inPB inPT G bank bankVals scores M₀
  else if hsp : (G.numEdges : ℝ) ≤
      500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) then
    ds.run buyers inPB inPT G bank bankVals scores M₀
  else if hk : 0 < k then
    denseRootMasterV3 bot step
      (Nat.find (⟨_, not_le.mp hsp⟩ :
        ∃ j, 500 * GlobalComplexity.budgetA K j < (G.numEdges : ℝ)))
      hk buyers inPB inPT G bank bankVals scores M₀
  else .pure (.completion (fun _ => Chart.empty) (Equiv.refl _))

theorem oracleRunMasterV3_spec (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    {n K k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) (hk2 : 2 ≤ k) (hkK : k ≤ K)
    (hK2 : K_0_cutoff TK.C_star_trial ≤ K → K < 2 * k)
    (hent : TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (TrialValid (8 * innerCwV3 bot step ds) sm.q_small V buyers inPB inPT G bank scores)
      (oracleRunMasterV3 bot step sm ds buyers inPB inPT G bank bankVals scores M₀) := by
  classical
  unfold oracleRunMasterV3
  by_cases hK : K < K_0_cutoff TK.C_star_trial
  · simp only [hK, ↓reduceIte]
    exact sm.spec _ V buyers inPB inPT G bank bankVals scores M₀ hK hk2 hkK hent
  · simp only [hK, ↓reduceIte]
    have hK' : K_0_cutoff TK.C_star_trial ≤ K := not_lt.mp hK
    by_cases hsp : (G.numEdges : ℝ) ≤
        500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)
    · simp only [hsp, ↓reduceDIte]
      have hC : ds.C_w_ds ≤ 8 * innerCwV3 bot step ds := by
        have h1 := le_innerCwV3_ds bot step ds
        have h2 := le_innerCwV3_const bot step ds
        linarith
      exact ds.spec _ hC sm.q_small V buyers inPB inPT G bank bankVals scores M₀ hK' (hK2 hK')
        hkK hsp hent
    · simp only [hsp, ↓reduceDIte]
      have hk0 : 0 < k := by omega
      simp only [hk0, ↓reduceDIte]
      set h : ∃ j, 500 * GlobalComplexity.budgetA K j < (G.numEdges : ℝ) := ⟨_, not_le.mp hsp⟩
      have hspec := Nat.find_spec h
      have hle : Nat.find h ≤ GlobalComplexity.levelsH K := Nat.find_min' h (not_le.mp hsp)
      have hGK := numEdges_le_sq (G := G) hkK
      have hpos : 1 ≤ Nat.find h := by
        by_contra h0
        have h0' : Nat.find h = 0 := by omega
        rw [h0'] at hspec
        have hA0 : GlobalComplexity.budgetA K 0 = (K : ℝ) ^ 2 := by
          simp [GlobalComplexity.budgetA, GlobalComplexity.scaleT_zero]
        rw [hA0] at hspec
        have : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
        linarith
      have hprev : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (Nat.find h - 1) :=
        not_lt.mp (Nat.find_min h (by omega))
      exact denseRootMasterV3_spec bot step ds sm.q_small hk0 hK' (hK2 hK') hkK hpos hle
        hspec hprev hent

/-- **The genuine trial oracle** from given last-scale runners and the two callbacks, with the
constants of `assembleMasterTrialOracleWithV2`. -/
noncomputable def assembleMasterTrialOracleWithV3 (sm : SmallSubtreeRunner)
    (ds : DirectSparseRunner) : GenuineTrialOracle where
  C_star := TK.C_star_trial
  C_w := 8 * innerCwV3 bot step ds
  c_ord := TK.c_ord_trial
  c_sp := TK.c_sp_trial
  q_small := sm.q_small
  c_r := TK.c_r_trial
  c_gap := TK.c_gap_trial
  C_ref := TK.C_ref_trial
  C_atom := 10
  C_star_pos := by unfold TK.C_star_trial; norm_num
  C_w_pos := by
    have := le_innerCwV3_const bot step ds
    linarith
  c_ord_pos := TK.c_ord_trial_pos
  c_sp_pos := TK.c_sp_trial_pos
  c_sp_le_one := by unfold TK.c_sp_trial; norm_num
  run := fun buyers inPB inPT G bank bankVals scores M₀ =>
    oracleRunMasterV3 bot step sm ds buyers inPB inPT G bank bankVals scores M₀
  spec := fun V buyers inPB inPT G bank bankVals scores M₀ hk2 hkK hK2 hbank hbvals hpos helem
      hM hshort =>
    oracleRunMasterV3_spec bot step sm ds V buyers inPB inPT G bank bankVals scores M₀ hk2 hkK
      hK2 ⟨hbank, hbvals, hpos, helem, hM, hshort⟩

/-- **The genuine trial oracle** from the two callbacks, with the last-scale runners of
`OracleLastRunners`. -/
noncomputable def assembleMasterTrialOracleV3 : GenuineTrialOracle :=
  assembleMasterTrialOracleWithV3 bot step OracleLastRunners.smallSubtreeRunner
    OracleLastRunners.directSparseRunner

@[simp]
lemma c_r_assembleMasterTrialOracleV3 : (assembleMasterTrialOracleV3 bot step).c_r = 84 := by
  show TrialToolkit.TK.c_r_trial = 84
  unfold TrialToolkit.TK.c_r_trial
  rfl

@[simp]
lemma c_gap_assembleMasterTrialOracleV3 :
    (assembleMasterTrialOracleV3 bot step).c_gap = 19000 := by
  show TrialToolkit.TK.c_gap_trial = 19000
  unfold TrialToolkit.TK.c_gap_trial
  rfl

@[simp]
lemma C_ref_assembleMasterTrialOracleV3 : (assembleMasterTrialOracleV3 bot step).C_ref = 4 := rfl

@[simp]
lemma C_atom_assembleMasterTrialOracleV3 :
    (assembleMasterTrialOracleV3 bot step).C_atom = 10 := rfl

@[simp]
lemma planBetaExp_assembleMasterTrialOracleV3 :
    planBetaExp (assembleMasterTrialOracleV3 bot step) = 19104 := by
  rw [planBetaExp, c_r_assembleMasterTrialOracleV3, c_gap_assembleMasterTrialOracleV3]

/-- `OracleDivision.physicalDivisionOracle`, retyped with the parameters that
`cubic_upper_bound_from_oracles` expects for the assembled trial oracle. -/
noncomputable def masterDivisionOracleV3 :
    PhysicalDivisionOracle (assembleMasterTrialOracleV3 bot step).c_r
      (planBetaExp (assembleMasterTrialOracleV3 bot step))
      (assembleMasterTrialOracleV3 bot step).C_ref
      (assembleMasterTrialOracleV3 bot step).C_atom :=
  OracleMasterGlue.PhysicalDivisionOracle.congr (c_r_assembleMasterTrialOracleV3 bot step).symm
    (planBetaExp_assembleMasterTrialOracleV3 bot step).symm
    (C_ref_assembleMasterTrialOracleV3 bot step).symm
    (C_atom_assembleMasterTrialOracleV3 bot step).symm OracleDivision.physicalDivisionOracle

end Master

/-- **The `O(n^3)` upper bound from the two callbacks of version 3.** Given the enclosed call at
the last scale and one dense level that may use `r_ref = heavyBuyer inp` at the root, there is a
constant `C` such that for every `n ≥ 1` some Robertson–Webb protocol on `n` buyers runs within
`C n^3` queries. -/
theorem cubic_upper_bound_of_v3_callbacks
    (bot : EncBotCompleteRunner) (step : DenseLevelStepRunnerV3) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ U : RWProtocol n, RunsWithinQueries U (C * n ^ 3) :=
  cubic_upper_bound_from_oracles (assembleMasterTrialOracleV3 bot step)
    (masterDivisionOracleV3 bot step)

/-! ## Part 6: Leaves reached by legal replies, and the lower parent bound with the fit error

A ready hand-off of the preliminary stage holds two layout records, read by `layoutTree`. Their
validity comes from `layoutTree_spec`, so it holds only along legal replies, and
`PrelimV2Ready.Valid` does not keep it. We want it at every ready leaf, so we follow the legal
replies (`LeavesV`), and combine the result with a specification of the same tree
(`specDep_and_leavesV`). -/

section LeavesSem

variable {n : ℕ}

/-- Every leaf reached by legal replies on the profile `V` satisfies `P`: an evaluation returns
the true value, and a cut returns a legal cut point. -/
inductive LeavesV (V : Fin n → CakeValuation) {α : Type} (P : α → Prop) : RWTree n α → Prop
  | pure {x : α} : P x → LeavesV V P (.pure x)
  | eval {i : Fin n} {a b : ℝ} {k : ℝ → RWTree n α} :
      LeavesV V P (k ((V i).val (Set.Icc a b))) → LeavesV V P (.eval i a b k)
  | cut {i : Fin n} {a t : ℝ} {k : ℝ → RWTree n α} :
      (∀ b : ℝ, a ≤ b → b ≤ 1 → (V i).val (Set.Icc a b) = t → LeavesV V P (k b)) →
      LeavesV V P (.cut i a t k)

namespace LeavesV

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

variable {V : Fin n → CakeValuation} {α β : Type}

lemma of_leaves {P : α → Prop} {t : RWTree n α} (h : Leaves P t) : LeavesV V P t := by
  induction h with
  | pure hp => exact .pure hp
  | eval _ ih => exact .eval (ih _)
  | cut _ ih => exact .cut fun b _ _ _ => ih b

lemma triv (t : RWTree n α) : LeavesV V (fun _ => True) t := of_leaves (Leaves.triv t)

lemma mono {P Q : α → Prop} {t : RWTree n α} (h : LeavesV V P t) (himp : ∀ x, P x → Q x) :
    LeavesV V Q t := by
  induction h with
  | pure hp => exact .pure (himp _ hp)
  | eval _ ih => exact .eval ih
  | cut _ ih => exact .cut fun b h1 h2 h3 => ih b h1 h2 h3

lemma bind {P : α → Prop} {Q : β → Prop} {t : RWTree n α} {f : α → RWTree n β}
    (h : LeavesV V P t) (hf : ∀ x, P x → LeavesV V Q (f x)) : LeavesV V Q (t.bind f) := by
  induction h with
  | pure hp => exact hf _ hp
  | eval _ ih => exact .eval ih
  | cut _ ih => exact .cut fun b h1 h2 h3 => ih b h1 h2 h3

lemma map {P : α → Prop} {Q : β → Prop} {t : RWTree n α} {f : α → β}
    (h : LeavesV V P t) (hf : ∀ x, P x → Q (f x)) : LeavesV V Q (t.map f) :=
  h.bind fun x hx => .pure (hf x hx)

/-- A specification holds at every leaf reached by legal replies. -/
lemma of_spec {P : α → Prop} {q : ℕ} {t : RWTree n α} (hs : RWTree.Spec V P q t) :
    LeavesV V P t := by
  induction hs with
  | pure hp => exact .pure hp
  | eval _ _ _ _ ih => exact .eval ih
  | cut _ _ _ _ _ ih => exact .cut ih

end LeavesV

/-- A specification and a property of the leaves reached by legal replies combine. -/
lemma specDep_and_leavesV {α : Type} {V : Fin n → CakeValuation} {P : α → ℕ → Prop}
    {Q : α → Prop} {t : RWTree n α} (hs : SpecDep V P t) (hl : LeavesV V Q t) :
    SpecDep V (fun x m => P x m ∧ Q x) t := by
  induction hs with
  | pure hp =>
    cases hl with
    | pure hq => exact .pure ⟨hp, hq⟩
  | eval ha0 hab hb1 _ ih =>
    cases hl with
    | eval hk => exact .eval ha0 hab hb1 (ih hk)
  | cut ha0 ha1 ht0 ht1 _ ih =>
    cases hl with
    | cut hk => exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (hk b h1 h2 h3)

end LeavesSem

section ParentFit

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ} {M : Fin k ≃ Fin k} {W : CakeSlot} {placedOf : Fin k → List CakeSlot}
  {R : LayRec k}

/-- **The lower parent bound with the fit error alone**, at a title other than the matched one.
This is the second half of `LayRec.parent_table` with `b` the fit error. Only the matched title
needs the matched-entry error, since its debit is empty. -/
theorem parent_ge_fit (hinp : inp.Valid j₀ V) (hR : LayRec.Valid inp V sv M W placedOf R)
    (hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) (hne : l ≠ M i) :
    listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l) <
        4 * (V (inp.reader i)).val W.toSet →
      LayRec.cap inp R i - (fitC inp sv (inp.cls i)).b * sv i ≤
        LayRec.sc inp R i l + listVal (V (inp.reader i)) (LayRec.debits inp sv M W R i l) := by
  classical
  have hw := LayRec.wA_pos hR hW i
  have hb0 : 0 ≤ (fitC inp sv (inp.cls i)).b * sv i :=
    mul_nonneg (fitC inp sv (inp.cls i)).b_nonneg (by rw [hsv]; exact (hinp.mval_pos i).le)
  rw [← hR.wA_eq]
  unfold LayRec.debits
  split_ifs with h1 h2 h3 h4
  · rcases h1 with h1 | h1
    · exact absurd hil h1
    · exact absurd h1 hne
  · obtain ⟨hlo, -⟩ := LayRec.fitted_bounds hinp R hsv h2
    intro _
    simp only [listVal_nil, add_zero]
    linarith
  · rw [listVal_replicate, ← hR.wA_eq]
    intro hlt
    push_cast at hlt
    linarith
  · obtain ⟨hlo, -⟩ := LayRec.fitted_bounds hinp R hsv h2
    rw [LayRec.listVal_fitted_self hinp hR hW h2 (lt_of_not_ge h3) (lt_of_not_ge h4)]
    intro _
    linarith
  · have hex : (i, l) ∈ exactList inp sv M := by
      refine (mem_exactList inp).mpr ⟨hil, ?_, h2⟩
      intro hn; exact h1 (Or.inr hn)
    obtain ⟨-, -, hsum, -⟩ := LayRec.tEx_bounds inp R hil hw
    rw [listVal_exactPieces, ← hR.wA_eq, hR.Pe_val _ hex, hsum]
    have hD : LayRec.sc inp R i l + LayRec.dEx inp R i l = LayRec.cap inp R i := by
      unfold LayRec.dEx; ring
    intro hlt
    have : min (LayRec.dEx inp R i l) (4 * R.wA i) = LayRec.dEx inp R i l := by
      rcases le_total (LayRec.dEx inp R i l) (4 * R.wA i) with h | h
      · exact min_eq_left h
      · rw [min_eq_right h] at hlt; exact absurd hlt (lt_irrefl _)
    rw [this]; linarith

/-- **`ZeroMErrHyp` of a state assembled from valid layout records.** The children keep the
entrance matching of the core, and the lower parent bound with the fit error alone is
`parent_ge_fit`. -/
theorem zeroMErrHyp_mk (hinp : inp.Valid j₀ V) {r : PrelimV2Ready n K k} {c : ℝ}
    (hcore : C2Core j₀ V inp r.full c) {R : Fin 2 → LayRec k} (hR : LaysValid V inp r.full R)
    (hst : r.st = mkStockState inp r.full R) {kind : OracleDenseAuditG3.StockKind}
    {faces : List (CakeSlot × CakeSlot)} {calib : Option CakeSlot} {d : Fin k}
    (hext : r.ext = mkExtV2 inp r.full R kind faces calib d) :
    OracleDenseSmallEPay.ZeroMErrHyp V inp r := by
  obtain ⟨st, ext, mt, P, lay, fs, lays, fgRead, zHost, cal⟩ := r
  dsimp only at hcore hR hst hext ⊢
  subst hst hext
  refine ⟨fun a => hcore.child_M a, fun a i l hil hne hlt => ?_⟩
  have key := parent_ge_fit hinp (hR a) (fun i => c2_W_pos hinp hcore a i) hcore.sv_eq hil hne hlt
  have hsc : LayRec.sc inp (R a) i l = inp.A_mod i l + (R a).PV (rep inp i) l := rfl
  show LayRec.cap inp (R a) i - listVal (V (inp.reader i))
      (LayRec.debits inp fs.sv fs.M (fs.st.layout a).child.W_slot (R a) i l) -
      (fitC inp fs.sv (inp.cls i)).b * fs.sv i ≤ inp.A_mod i l + (R a).PV (rep inp i) l
  linarith

end ParentFit

/-! ## Part 7: The fine preliminary stage with any site rule

`runDenseFinePrelimR inp rule` is `OracleDenseFinePrelim.runDenseFinePrelim` with the site rule
`rule`. We walk its tree to every ready leaf three times: for the rule's sites (`Leaves`), for the
children's invariants (`OracleDenseFineNeutralComplete.leaves_stockStageV2_child`), and, along
legal replies, for `ZeroMErrHyp` (`LeavesV`). -/

section AnyRule

open OracleDenseC2Prelim OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
open OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)

variable {n K k : ℕ}

open Classical in
/-- **The preliminary stage of a dense call with the site rule `rule`**: `runDenseFinePrelim`,
whose sites are chosen by `rule`. -/
noncomputable def runDenseFinePrelimR (inp : EnclosedLevelInput n K k) (rule : SiteRule n K k) :
    RWTree n (FinePrelimOutcome n K k) :=
  if hk : 1 ≤ k then
    (readW inp).bind fun sv =>
      if FitV2 inp sv then (stockStageV2 inp rule hk sv).map (finePost inp)
      else (payTreeF inp sv).map .done
  else .pure (.done (.completed (fun _ => []) (Equiv.refl _)))

lemma runDenseFinePrelimR_appESites (inp : EnclosedLevelInput n K k) :
    runDenseFinePrelimR inp appESites = runDenseFinePrelim inp := rfl

lemma runDenseFinePrelimR_neutralSites (inp : EnclosedLevelInput n K k) :
    runDenseFinePrelimR inp OracleDenseFineNeutral.neutralSites =
      OracleDenseFineNeutral.runFineNeutralPrelim inp := rfl

open Classical in
/-- The site rule `rule`, read on stock of any parameters: the rule itself on the parameters
`stockP inp hk`, and the depot otherwise. -/
noncomputable def ruleExt (rule : SiteRule n K k) (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    Fin S.numForeground → Fin 2 → Fin k :=
  if h : P = stockP inp hk then by subst h; exact rule inp hk S sv fg zc
  else fun _ _ => depot₀ inp

lemma ruleExt_eq (rule : SiteRule n K k) (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    (S : PreparedStock (stockP inp hk)) (sv : Fin k → ℝ)
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    ruleExt rule inp hk S sv fg zc = rule inp hk S sv fg zc := by
  unfold ruleExt
  rw [dite_eq_left rfl]

/-- **The sites of a ready hand-off are the rule's**, on its own readings. The stock has the
parameters that the rule reads, so `ruleExt` is the rule itself there (`ruleExt_eq`). -/
def RuleSiteFact (rule : SiteRule n K k) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) : Prop :=
  ∀ hk : 1 ≤ k, r.v2.P = stockP inp hk ∧
    r.v2.lay.site = ruleExt rule inp hk r.v2.lay.S r.v2.full.sv r.v2.fgRead (r.v2.zHost, r.v2.cal)

/-- `RuleSiteFact` on a ready hand-off of version 2. -/
def RuleSiteV2 (rule : SiteRule n K k) (inp : EnclosedLevelInput n K k) :
    V2Outcome n K k → Prop
  | .ready r => ∀ hk : 1 ≤ k, r.P = stockP inp hk ∧
      r.lay.site = ruleExt rule inp hk r.lay.S r.full.sv r.fgRead (r.zHost, r.cal)
  | .done _ => True

/-- `RuleSiteFact` on the ready hand-off of an outcome. -/
def RuleSiteF (rule : SiteRule n K k) (inp : EnclosedLevelInput n K k) :
    FinePrelimOutcome n K k → Prop
  | .ready r => RuleSiteFact rule inp r
  | .done _ => True

/-- The leaf fact for `ZeroMErrHyp`: a valid ready hand-off of version 2 meets it. -/
def ZLeafV2 (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    V2Outcome n K k → Prop
  | .ready r => r.Valid j₀ V inp → OracleDenseSmallEPay.ZeroMErrHyp V inp r
  | .done _ => True

/-- The leaf fact for `ZeroMErrHyp` on the outcomes of the stage. -/
def ZLeafF (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    FinePrelimOutcome n K k → Prop
  | .ready r => r.v2.Valid j₀ V inp → OracleDenseSmallEPay.ZeroMErrHyp V inp r.v2
  | .done _ => True

variable (inp : EnclosedLevelInput n K k) (rule : SiteRule n K k)

/-! ### The sites -/

lemma leaves_afterTestsV2_rsite (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (depT : List (CakeSlot × ℝ))
    (vWs : Fin 2 → ℝ) :
    Leaves (RuleSiteV2 rule inp)
      (afterTestsV2 inp hk sv S fg zc (rule inp hk S sv fg zc) sg base depT vWs) := by
  classical
  unfold afterTestsV2
  split_ifs
  · exact .pure trivial
  · exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).map fun _ _ => fun hk' =>
      ⟨rfl, (ruleExt_eq rule inp hk' S sv fg zc).symm⟩

lemma leaves_layoutStageV2_rsite (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    Leaves (RuleSiteV2 rule inp) (layoutStageV2 inp hk sv S fg zc (rule inp hk S sv fg zc)) := by
  unfold layoutStageV2
  refine (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
    (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | some τ => exact .pure trivial
  | none => exact (Leaves.triv _).bind fun _ _ =>
      leaves_afterTestsV2_rsite inp rule hk sv S fg zc _ _ _ _

lemma leaves_stockStageV2_rsite (hk : 1 ≤ k) (sv : Fin k → ℝ) :
    Leaves (RuleSiteV2 rule inp) (stockStageV2 inp rule hk sv) := by
  classical
  unfold stockStageV2
  refine (Leaves.triv _).bind fun out _ => ?_
  cases out with
  | inl Wd => exact .pure trivial
  | inr S =>
      show Leaves (RuleSiteV2 rule inp) (reserveStageV2 inp rule hk sv S)
      unfold reserveStageV2
      split_ifs
      · exact .pure trivial
      · exact (Leaves.triv _).bind fun _ _ => (Leaves.triv _).bind fun _ _ =>
          leaves_layoutStageV2_rsite inp rule hk sv S _ _

omit rule in
lemma finePost_rsite {rule : SiteRule n K k} {o : V2Outcome n K k} (h : RuleSiteV2 rule inp o) :
    RuleSiteF rule inp (finePost inp o) := by
  classical
  cases o with
  | done out => trivial
  | ready r =>
      unfold finePost
      dsimp only
      split_ifs
      · trivial
      · trivial
      · exact h

/-- **Every ready leaf of the stage records the rule's sites.** -/
lemma leaves_runDenseFinePrelimR_site : Leaves (RuleSiteF rule inp) (runDenseFinePrelimR inp rule) := by
  classical
  unfold runDenseFinePrelimR
  split_ifs with hk
  · refine (Leaves.triv _).bind fun sv _ => ?_
    split_ifs
    · exact (leaves_stockStageV2_rsite inp rule hk sv).map fun o ho => finePost_rsite inp ho
    · exact (Leaves.triv _).map fun _ _ => trivial
  · exact .pure trivial

/-! ### The children -/

variable {V : Fin n → CakeValuation} {j₀ : ℕ} {inp}

/-- **The children of every ready leaf of the stage satisfy the loop invariant**, when the call
satisfies the class-size invariant. -/
lemma leaves_runDenseFinePrelimR_child (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hcs : ClassSizeInv K inp) :
    Leaves (OracleDenseFineNeutralComplete.ChildFactF K) (runDenseFinePrelimR inp rule) := by
  classical
  unfold runDenseFinePrelimR
  split_ifs with hk
  · refine (Leaves.triv _).bind fun sv _ => ?_
    split_ifs
    · exact (OracleDenseFineNeutralComplete.leaves_stockStageV2_child hinp hdense hcs rule hk
        sv).map fun o ho => OracleDenseFineNeutralComplete.finePost_child ho
    · exact (Leaves.triv _).map fun _ _ => trivial
  · exact .pure trivial

/-! ### The lower parent bound -/

/-- Along legal replies, a layout record is valid whenever its working slot is positive in every
reader. -/
lemma leavesV_layoutTree (sv : Fin k → ℝ) (M : Fin k ≃ Fin k) (W : CakeSlot)
    (placedOf : Fin k → List CakeSlot) :
    LeavesV V (fun R => (∀ i, 0 < (V (inp.reader i)).val W.toSet) →
        LayRec.Valid inp V sv M W placedOf R)
      (layoutTree inp sv M W placedOf) := by
  by_cases hW : ∀ i, 0 < (V (inp.reader i)).val W.toSet
  · exact (LeavesV.of_spec (layoutTree_spec inp V sv M W placedOf hW)).mono fun R h _ => h
  · exact (LeavesV.triv _).mono fun R _ h => absurd h hW

omit rule in
lemma leavesV_afterTestsV2_z (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (sv : Fin k → ℝ)
    (S : PreparedStock (stockP inp hk)) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k)
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (depT : List (CakeSlot × ℝ))
    (vWs : Fin 2 → ℝ) :
    LeavesV V (ZLeafV2 j₀ V inp) (afterTestsV2 inp hk sv S fg zc site sg base depT vWs) := by
  classical
  unfold afterTestsV2
  split_ifs
  · exact .pure trivial
  · refine (leavesV_layoutTree _ _ _ _).bind fun R0 hR0 =>
      (leavesV_layoutTree _ _ _ _).map fun R1 hR1 => ?_
    intro hr
    obtain ⟨c, hcore⟩ := hr.full_core
    have hW := c2_W_pos hinp hcore
    refine zeroMErrHyp_mk hinp hcore (R := ![R0, R1]) (fun a => ?_) rfl rfl
    fin_cases a
    · exact hR0 (hW 0)
    · exact hR1 (hW 1)

omit rule in
lemma leavesV_layoutStageV2_z (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (sv : Fin k → ℝ)
    (S : PreparedStock (stockP inp hk)) (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k) :
    LeavesV V (ZLeafV2 j₀ V inp) (layoutStageV2 inp hk sv S fg zc site) := by
  unfold layoutStageV2
  refine (LeavesV.triv _).bind fun _ _ => (LeavesV.triv _).bind fun _ _ =>
    (LeavesV.triv _).bind fun _ _ => (LeavesV.triv _).bind fun _ _ =>
    (LeavesV.triv _).bind fun res _ => ?_
  cases res with
  | some τ => exact .pure trivial
  | none => exact (LeavesV.triv _).bind fun _ _ =>
      leavesV_afterTestsV2_z hinp hk sv S fg zc site _ _ _ _

lemma leavesV_stockStageV2_z (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) (sv : Fin k → ℝ) :
    LeavesV V (ZLeafV2 j₀ V inp) (stockStageV2 inp rule hk sv) := by
  classical
  unfold stockStageV2
  refine (LeavesV.triv _).bind fun out _ => ?_
  cases out with
  | inl Wd => exact .pure trivial
  | inr S =>
      show LeavesV V (ZLeafV2 j₀ V inp) (reserveStageV2 inp rule hk sv S)
      unfold reserveStageV2
      split_ifs
      · exact .pure trivial
      · exact (LeavesV.triv _).bind fun _ _ => (LeavesV.triv _).bind fun _ _ =>
          leavesV_layoutStageV2_z hinp hk sv S _ _ _

omit rule in
lemma finePost_z {o : V2Outcome n K k} (h : ZLeafV2 j₀ V inp o) :
    ZLeafF j₀ V inp (finePost inp o) := by
  classical
  cases o with
  | done out => trivial
  | ready r =>
      unfold finePost
      dsimp only
      split_ifs
      · trivial
      · trivial
      · exact h

/-- **Every valid ready hand-off of the stage meets `ZeroMErrHyp`**, along legal replies. -/
lemma leavesV_runDenseFinePrelimR_z (hinp : inp.Valid j₀ V) :
    LeavesV V (ZLeafF j₀ V inp) (runDenseFinePrelimR inp rule) := by
  classical
  unfold runDenseFinePrelimR
  split_ifs with hk
  · refine (LeavesV.triv _).bind fun sv _ => ?_
    split_ifs
    · exact (leavesV_stockStageV2_z rule hinp hk sv).map fun o ho => finePost_z ho
    · exact (LeavesV.triv _).map fun _ _ => trivial
  · exact .pure trivial

/-! ### The specification -/

/-- **The specification of the stage with any site rule**, as `runDenseFinePrelim_spec`. -/
theorem runDenseFinePrelimR_spec {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm)) :
    SpecDep V
      (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp blk)
      (runDenseFinePrelimR inp rule) := by
  classical
  have hk2 := hinp.two_le_k
  have hk1 : 1 ≤ k := by omega
  have hCw' : C_w_prelim_v2 ≤ C_w := C_w_v2_le_fine.trans hCw
  have hCw2 : C_w_c2 ≤ C_w := C_w_c2_le_v2.trans hCw'
  suffices hs : SpecDep V (fun out q => q ≤ v2Budget inp ∧ out.Valid C_w j₀ V inp blk)
      (runDenseFinePrelimR inp rule) by
    exact hs.mono fun out q ⟨hq, hv⟩ => ⟨v2Budget_le hCw' hinp hdense hq, hv⟩
  unfold runDenseFinePrelimR
  rw [dite_eq_left hk1]
  refine (readW_spec V inp).bind fun sv q₁ ⟨hsv, hq₁⟩ => ?_
  split_ifs with hfit
  · refine (stockStageV2_spec_frag hCw2 hinp hdense rule hB hc hsv hk1 hfit).map
      fun out q ⟨⟨hq, hv⟩, hf⟩ => ⟨?_, ?_⟩
    · unfold v2Budget layStageBudgetV2 at *
      have : 4000 * k * mS inp = 4000 * (k * mS inp) := by ring
      omega
    · cases out with
      | ready r => exact finePost_valid hinp blk hv hf
      | done out =>
          obtain ⟨hsem, -⟩ := hv
          obtain ⟨hfrag, hE⟩ := hf hsem
          exact ⟨hsem, hfrag, fun acct kind h =>
            (hE acct kind h).trans (le_trans (by norm_num)
              (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j))⟩
  · refine (payTreeF_spec hinp hdense hsv hfit hB hc).map fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
    unfold v2Budget; omega

/-- **What a ready hand-off of `runDenseFinePrelimR inp rule` carries**: validity, the rule's
sites, `ZeroMErrHyp`, and children with the class-size invariant and
`ActivePublicNotRetained`. -/
structure ReadyExtra (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (rule : SiteRule n K k) (r : FinePrelimReady n K k) : Prop where
  valid : r.Valid j₀ V inp
  site : RuleSiteFact rule inp r
  zero : OracleDenseSmallEPay.ZeroMErrHyp V inp r.v2
  child_cls : ∀ a, ClassSizeInv K (r.v2.st.layout a).child
  child_pub : ∀ a, OracleEncBotFull.ActivePublicNotRetained K (r.v2.st.layout a).child

/-- What the stage guarantees: `AuditPost` on a verified outcome, and `ReadyExtra` on a ready
hand-off. -/
def FineExtraPost (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (rule : SiteRule n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) :
    FinePrelimOutcome n K k → Prop
  | .ready r => ReadyExtra j₀ V inp rule r
  | .done out => AuditPost C_w V inp blk out

/-- **The ready leaves of the fine preliminary stage, for any site rule.** For a valid dense
entrance with the class-size invariant, whose joint blocks are at most `B_*` intervals of the
stock's order, the stage asks at most `(30/64) levelWorkBudget C_w K j` queries for
`C_w ≥ C_w_fine_prelim`. Every verified outcome satisfies `AuditPost`, and every ready hand-off
satisfies `ReadyExtra`. -/
theorem runDenseFinePrelim_ready_extra {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hcs : ClassSizeInv K inp) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm)) :
    SpecDep V
      (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        FineExtraPost C_w j₀ V inp rule blk out)
      (runDenseFinePrelimR inp rule) := by
  refine (specDep_and_leavesV (OracleDenseFinePrelim.specDep_and_leaves
    (OracleDenseFinePrelim.specDep_and_leaves (runDenseFinePrelimR_spec rule hCw hinp hdense blk hB hc)
    (leaves_runDenseFinePrelimR_site inp rule))
    (leaves_runDenseFinePrelimR_child rule hinp hdense hcs))
    (leavesV_runDenseFinePrelimR_z rule hinp)).mono
    fun out q ⟨⟨⟨⟨hq, hv⟩, hs⟩, hch⟩, hz⟩ => ⟨hq, ?_⟩
  cases out with
  | ready r =>
      have hv' : r.Valid j₀ V inp := hv
      have hs' : RuleSiteFact rule inp r := hs
      have hz' : r.v2.Valid j₀ V inp → OracleDenseSmallEPay.ZeroMErrHyp V inp r.v2 := hz
      have hch' : ∀ a, OracleDenseMaster.LoopI K (r.v2.st.layout a).child := hch
      exact ⟨hv', hs', hz' hv'.v2, fun a => And.left (hch' a), fun a => And.right (hch' a)⟩
  | done out => exact hv

/-- **The ready leaves of `runDenseFinePrelim`**, whose sites are those of Appendix E
(`appESites`). -/
theorem runDenseFinePrelim_appE_ready_extra {C_w : ℝ} (hCw : C_w_fine_prelim ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hcs : ClassSizeInv K inp) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm)) :
    SpecDep V
      (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        FineExtraPost C_w j₀ V inp appESites blk out)
      (runDenseFinePrelim inp) :=
  runDenseFinePrelim_ready_extra appESites hCw hinp hdense hcs blk hB hc

end AnyRule

/-! ## Part 8: The children of the matched-debit refinement

`OracleDenseSmallEPay.zeroMErrStage` replaces only the children's tables (`zState`). The
class-size invariant reads only the readers, and `ActivePublicNotRetained` only the graph, the
classes, the level and the embeddings. So, both invariants pass to the refined children. -/

section ZeroChildren

open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseSmallEPay (zState zeroMErrStage)

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)

lemma zState_classSizeInv (rd : Fin 2 → Fin k → ℝ × ℝ × ℝ) (a : Fin 2) :
    ClassSizeInv K ((zState inp r rd).layout a).child ↔ ClassSizeInv K (r.st.layout a).child :=
  Iff.rfl

lemma zState_activePublicNotRetained (rd : Fin 2 → Fin k → ℝ × ℝ × ℝ) (a : Fin 2) :
    OracleEncBotFull.ActivePublicNotRetained K ((zState inp r rd).layout a).child ↔
      OracleEncBotFull.ActivePublicNotRetained K (r.st.layout a).child :=
  Iff.rfl

/-- **The refined children keep both invariants**: whenever `zeroMErrStage` returns a refined
state, its children satisfy the class-size invariant and `ActivePublicNotRetained` as the
children of `r` do. -/
theorem leaves_zeroMErrStage_children
    (hcls : ∀ a, ClassSizeInv K (r.st.layout a).child)
    (hpub : ∀ a, OracleEncBotFull.ActivePublicNotRetained K (r.st.layout a).child) :
    Leaves (fun o => ∀ (stZ : DensePrelimState n K k)
        (extZ : OracleDenseAuditG3.DenseAuditExtData n K k), o = Sum.inr (stZ, extZ) →
        (∀ a, ClassSizeInv K (stZ.layout a).child) ∧
          ∀ a, OracleEncBotFull.ActivePublicNotRetained K (stZ.layout a).child)
      (zeroMErrStage inp r) := by
  classical
  unfold zeroMErrStage
  refine (Leaves.triv _).map fun rd _ => ?_
  intro stZ extZ h
  -- `split_ifs` discards the discrepancy, which is not a refined state.
  split_ifs at h with hd
  cases h
  exact ⟨fun a => (zState_classSizeInv inp r rd a).mpr (hcls a),
    fun a => (zState_activePublicNotRetained inp r rd a).mpr (hpub a)⟩

/-- **`zeroMErrStage_spec` with the children's invariants.** -/
theorem zeroMErrStage_spec_children {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (hinp : inp.Valid j₀ V)
    (hr : r.Valid j₀ V inp) (hz : OracleDenseSmallEPay.ZeroMErrHyp V inp r)
    (hcls : ∀ a, ClassSizeInv K (r.st.layout a).child)
    (hpub : ∀ a, OracleEncBotFull.ActivePublicNotRetained K (r.st.layout a).child) :
    RWTree.Spec V (fun o => OracleDenseSmallEPay.ZeroMErrPost C_w j₀ V inp r blk o ∧
        ∀ (stZ : DensePrelimState n K k) (extZ : OracleDenseAuditG3.DenseAuditExtData n K k),
          o = Sum.inr (stZ, extZ) →
          (∀ a, ClassSizeInv K (stZ.layout a).child) ∧
            ∀ a, OracleEncBotFull.ActivePublicNotRetained K (stZ.layout a).child)
      (6 * k) (zeroMErrStage inp r) :=
  OracleDenseNarrowPay.spec_and_leaves (OracleDenseSmallEPay.zeroMErrStage_spec blk hinp hr hz)
    (leaves_zeroMErrStage_children inp r hcls hpub)

end ZeroChildren

end LeanCubic.UpperBound.OracleDenseMasterV3
