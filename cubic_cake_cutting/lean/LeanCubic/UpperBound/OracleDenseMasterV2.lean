import LeanCubic.UpperBound.OracleDenseMaster
import LeanCubic.UpperBound.OracleDenseFineCycleStage

/-!
# The depth recursion with a self-contained dense level, and the cubic bound

`OracleDenseMaster` builds the depth recursion from a preliminary stage that must hand every stock
regime to the audit of `OracleDenseF1Complete`. We want a dense level to be free to choose its own
route, so this module takes one callback for the whole level, `DenseLevelStepRunner`, and rebuilds
the recursion, the trial oracle and the cubic bound on it.

## The callbacks

* `EncBotCompleteRunner` (from `OracleDenseMaster`) is the enclosed call at the last scale.
* `DenseLevelStepRunner` is one dense level `1 ≤ j ≤ H` on sorted titles. It receives the child
  runner `rec` of level `j + 1` and returns an outcome with `MasterPost`. At the genuine root
  (`j₀ = j`) it may use two facts about the entrance graph: it has at most `500 A_{j-1}` edges,
  and the reference buyer has at least `12 d_j + 2 K / d_j` heavy neighbors.

## What the module proves

1. *The root facts survive the renaming of titles* (Part 1). A dense level runs on titles sorted
   by `π_blk blk`, so we need both root facts on the renamed entrance. Renaming keeps the number of
   edges (`numEdges_relabelTitlesInp`) and every buyer's heavy degree
   (`heavyBuyerDeg_relabelTitlesInp`), and it keeps the reference buyer.
2. *The two layouts* (Part 3). `runChildLoops_spec` runs both layouts of a ready preliminary state
   with the refined block maps. Together they use at most `2/64` of the level budget once
   `C_w ≥ 128^4`, and their records meet `ChildrenOK`. An implementer of `DenseLevelStepRunner`
   only has to continue from there.
3. *The depth recursion* (Part 4). `runDepthMasterV2_spec` carries the two root facts as
   implications from `j₀ = j`. Below the root they hold vacuously, since a child sits at level
   `j + 1 > j ≥ j₀`.
4. *The root, the trial oracle and the cubic bound* (Parts 5 to 7). At the dense root entrance we
   choose the reference buyer `r₀` as a buyer of largest heavy degree (`heavyArgmax`), so that the
   heavy-degree fact holds (`heavyArgmax_deg`). The sparsity fact is the choice of `j₀`. This gives
   `assembleMasterTrialOracleV2 bot step` and `cubic_upper_bound_of_v2_callbacks`.
-/

namespace LeanCubic.UpperBound.OracleDenseMasterV2

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseLoop
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseMaster
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The root facts under the renaming of titles -/

section RootInvariance

variable {n K k : ℕ}

/-- **Renaming the titles keeps the number of edges.** -/
lemma numEdges_relabelTitlesInp (π : Fin k ≃ Fin k) (inp : EnclosedLevelInput n K k) :
    (relabelTitlesInp π inp).G.numEdges = inp.G.numEdges :=
  relG_numEdges

/-- The degree of a title of the renamed graph is the degree of the title it renames. -/
lemma titleDeg_relG (σ : Fin k ≃ Fin k) (G : BipOpenGraph (Fin k) (Fin k)) (t : Fin k) :
    (relG σ G).titleDeg t = G.titleDeg (σ.symm t) := by
  have h := relG_titleDeg (σ := σ) (G := G) (σ.symm t)
  rwa [Equiv.apply_symm_apply] at h

/-- The heavy neighbors of a buyer in the renamed graph are her heavy neighbors, renamed. -/
lemma heavyNbrs_relG (σ : Fin k ≃ Fin k) (G : BipOpenGraph (Fin k) (Fin k)) (d : ℕ)
    (i : Fin k) : (relG σ G).heavyNbrs d i = (G.heavyNbrs d i).map σ.toEmbedding := by
  ext t
  rw [BipOpenGraph.mem_heavyNbrs, Finset.mem_map_equiv, BipOpenGraph.mem_heavyNbrs, mem_relG,
    titleDeg_relG]

lemma heavyBuyerDeg_relG (σ : Fin k ≃ Fin k) (G : BipOpenGraph (Fin k) (Fin k)) (d : ℕ)
    (i : Fin k) : (relG σ G).heavyBuyerDeg d i = G.heavyBuyerDeg d i := by
  unfold BipOpenGraph.heavyBuyerDeg
  rw [heavyNbrs_relG, Finset.card_map]

/-- **Renaming the titles keeps every buyer's heavy degree.** -/
lemma heavyBuyerDeg_relabelTitlesInp (π : Fin k ≃ Fin k) (inp : EnclosedLevelInput n K k)
    (d : ℕ) (i : Fin k) :
    (relabelTitlesInp π inp).G.heavyBuyerDeg d i = inp.G.heavyBuyerDeg d i :=
  heavyBuyerDeg_relG π.symm inp.G d i

end RootInvariance

/-! ## Part 2: The callback of a dense level -/

/-- **One dense level `1 ≤ j ≤ H` on sorted titles** (`ContigBlk (blk ∘ (stockOrder k).symm)`).
Given the recursive child runner `rec` for level `j + 1`, `run` executes the complete dense level
(preliminary stage, child loops on both layouts, recut-grant audit, and Section F.5 / calibrated exit)
within `levelWorkBudget C_w K inp.j` queries and returns an outcome meeting `MasterPost`. -/
structure DenseLevelStepRunner where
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

/-! ## Part 3: The two layouts of a ready preliminary state -/

section ChildLoops

variable {n K k : ℕ}

/-- **The two layouts** of a ready preliminary state `st`: the children of layout `a` run `rec`
with `blk` refined by the child partition of layout `a`. -/
noncomputable def runChildLoops {β : Type}
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k) :
    RWTree n (List (ChildStep n K k) × List (ChildStep n K k)) :=
  (runOneLayoutLoop (rec (refineBlk inp.G (st.layout 0).child.reader blk)) inp
      (st.layout 0).child).bind fun L₀ =>
    (runOneLayoutLoop (rec (refineBlk inp.G (st.layout 1).child.reader blk)) inp
      (st.layout 1).child).bind fun L₁ =>
      .pure (L₀, L₁)

/-- **The two layouts, followed by any continuation.** Suppose that the preliminary stage has
handed over a valid state `st` whose two children keep the class-size invariant and
`ActivePublicNotRetained`, and that `rec` meets `MasterPost` at level `j + 1` for block maps with one
more level of refinement. Then the two layouts use `m ≤ 2/64` of the level budget together, and
their records meet `ChildrenOK`. So, it suffices to check the continuation for every such pair of
records, counting its queries after these `m`. -/
theorem runChildLoops_spec {C_w : ℝ} (hCw : 128 ^ 4 ≤ C_w) {V : Fin n → CakeValuation}
    {j₀ : ℕ} {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    (hcls : ∀ a, ClassSizeInv K (st.layout a).child)
    (hpub : ∀ a, OracleEncBotFull.ActivePublicNotRetained K (st.layout a).child)
    {γ : Type} {Q : γ → ℕ → Prop}
    (cont : List (ChildStep n K k) → List (ChildStep n K k) → RWTree n γ)
    (hcont : ∀ (L₀ L₁ : List (ChildStep n K k)) (m : ℕ),
      (m : ℝ) ≤ (2 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ChildrenOK C_w j₀ V inp blk st (pairSteps L₀ L₁) →
      SpecDep V (fun x q => Q x (m + q)) (cont L₀ L₁)) :
    SpecDep V Q
      ((runOneLayoutLoop (rec (refineBlk inp.G (st.layout 0).child.reader blk)) inp
          (st.layout 0).child).bind fun L₀ =>
        (runOneLayoutLoop (rec (refineBlk inp.G (st.layout 1).child.reader blk)) inp
          (st.layout 1).child).bind fun L₁ =>
          cont L₀ L₁) := by
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hL1 := levelWorkBudget_nonneg hCw0 K (inp.j + 1)
  have hLge : C_w ≤ levelWorkBudget C_w K inp.j :=
    C_w_le_levelWorkBudget hCw0 (le_K_of_cutoff hinp.K_cutoff) hdense
  have hsplit := levelWorkBudget_split C_w K hj1
  have hchild : ∀ a : Fin 2, ∀ c : EnclosedLevelInput n K k, c.j = inp.j + 1 →
      c.Valid j₀ V → LoopI K c →
      SpecDep V (fun out q => out.Valid C_w V c q ∧
        ChildP K inp.j (refineBlk inp.G (st.layout a).child.reader blk) c out)
        (rec (refineBlk inp.G (st.layout a).child.reader blk) c) := by
    intro a c hcj hcv hI
    have hcard := card_image_refineBlk_le_pow hinp.K_cutoff hinp.k_le (hcls a) inp.G blk hBb
    refine (hrec _ c hcj hcv hI.1 hI.2 hcard).mono fun out q ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩
    · rw [hcj] at h2; exact h2
    · intro acct kind h
      have := h3 acct kind h
      rwa [hcj] at this
  have hloop : ∀ a : Fin 2, SpecDep V (fun L m =>
      ((LayoutRecord.Valid C_w j₀ V inp (st.layout a).child L ∧
        (m : ℝ) ≤ 128 ^ 3 * (levelWorkBudget C_w K (inp.j + 1) + 1)) ∧
        ∀ s ∈ L, ChildP K inp.j (refineBlk inp.G (st.layout a).child.reader blk) s.input s.out) ∧
      ∀ s ∈ L, (inp.G.numEdges : ℝ) - (s.input.G.numEdges : ℝ) ≤
        GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
      (runOneLayoutLoop (rec (refineBlk inp.G (st.layout a).child.reader blk)) inp
        (st.layout a).child) :=
    fun a => runOneLayoutLoop_shrink _ (hst.child_frame a).2.2.2
      (runOneLayoutLoop_spec_inv hCw0 _ hinp hdense (LoopI K)
        (ChildP K inp.j (refineBlk inp.G (st.layout a).child.reader blk)) loopI_next (hchild a)
        (loopInv_start hinp hst a) ⟨hcls a, hpub a⟩)
  refine (hloop 0).bind ?_
  rintro L₀ m₂ ⟨⟨⟨hL₀, hm₂⟩, hP₀⟩, hS₀⟩
  refine (hloop 1).bind ?_
  rintro L₁ m₃ ⟨⟨⟨hL₁, hm₃⟩, hP₁⟩, hS₁⟩
  have hch : ChildrenOK C_w j₀ V inp blk st (pairSteps L₀ L₁) :=
    { record := forall_pairSteps (Q := fun a L => LayoutRecord.Valid C_w j₀ V inp
        (st.layout a).child L) hL₀ hL₁
      frag := forall_pairSteps (Q := fun a L => ∀ t ∈ L, DenseOutFrag2 K (inp.j + 1)
        t.input.G t.input.reader (refineBlk inp.G (st.layout a).child.reader blk) t.out)
        (fun t ht => (hP₀ t ht).1) (fun t ht => (hP₁ t ht).1)
      Elen := forall_pairSteps (Q := fun a L => ∀ t ∈ L, ∀ acct kind,
        t.out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K (inp.j + 1))
        (fun t ht => (hP₀ t ht).2) (fun t ht => (hP₁ t ht).2)
      shrink := forall_pairSteps (Q := fun a L => ∀ t ∈ L,
        (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
          GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) hS₀ hS₁ }
  have hm : ((m₂ + m₃ : ℕ) : ℝ) ≤ (2 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    push_cast
    linarith
  refine (hcont L₀ L₁ (m₂ + m₃) hm hch).mono fun x q h => ?_
  simpa only [Nat.add_assoc] using h

/-- **The two layouts as a pair**: at most `2/64` of the level budget, and records meeting
`ChildrenOK`. -/
theorem runChildLoops_pair_spec {C_w : ℝ} (hCw : 128 ^ 4 ≤ C_w) {V : Fin n → CakeValuation}
    {j₀ : ℕ} {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp)
    (hcls : ∀ a, ClassSizeInv K (st.layout a).child)
    (hpub : ∀ a, OracleEncBotFull.ActivePublicNotRetained K (st.layout a).child) :
    SpecDep V (fun p m => (m : ℝ) ≤ (2 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ChildrenOK C_w j₀ V inp blk st (pairSteps p.1 p.2))
      (runChildLoops rec blk inp st) :=
  runChildLoops_spec hCw rec hinp hdense blk hBb hrec hst hcls hpub
    (fun L₀ L₁ => .pure (L₀, L₁)) fun _ _ m hm hch => .pure ⟨by simpa using hm, hch⟩

end ChildLoops

/-! ## Part 4: The depth recursion -/

section Depth

variable {n K k : ℕ}

/-- **A dense level**: the callback on titles relabelled by `π_blk blk`, with the return renamed
back. -/
noncomputable def levelStepMasterV2 (step : DenseLevelStepRunner) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (step.run rec (blk ∘ π_blk blk) (relabelTitlesInp (π_blk blk) inp)).map
    (relabelTitlesOut (π_blk blk))

/-- **The enclosed call at depth `d = H + 1 - j`**: the last-scale runner at `d = 0`, and otherwise
one dense level whose children run at depth `d - 1`. -/
noncomputable def runDepthMasterV2 (bot : EncBotCompleteRunner) (step : DenseLevelStepRunner) :
    ℕ → ∀ {n K k : ℕ} {β : Type} [DecidableEq β], (Fin k → β) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)
  | 0 => fun blk inp => bot.run blk inp
  | d + 1 => fun blk inp =>
      levelStepMasterV2 step (fun blk' c => runDepthMasterV2 bot step d blk' c) blk inp

/-- **The depth recursion.** A valid call at depth `d` meets `MasterPost`, when the class-size
invariant holds, `ActivePublicNotRetained` holds below the root, the two root facts hold at the
root, and the block map has at most `(2 T_H + 1)^{j - j₀}` blocks. -/
theorem runDepthMasterV2_spec (bot : EncBotCompleteRunner) (step : DenseLevelStepRunner)
    {C_w : ℝ} (hCb : bot.C_w_bot ≤ C_w) (hCs : step.C_w_step ≤ C_w) :
    ∀ (d : ℕ) {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.Valid j₀ V → GlobalComplexity.levelsH K + 1 - inp.j = d →
      j₀ ≤ GlobalComplexity.levelsH K → ClassSizeInv K inp →
      (j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp) →
      (j₀ = inp.j → (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) →
      (j₀ = inp.j → 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
        inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref) →
      ∀ {β : Type} [DecidableEq β] (blk : Fin k → β),
        (Finset.univ.image blk).card ≤
          (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (inp.j - j₀) →
        SpecDep V (MasterPost C_w V inp blk) (runDepthMasterV2 bot step d blk inp) := by
  intro d
  induction d with
  | zero =>
      intro n K k V j₀ inp hinp hd hj₀ hcs hpub _ _ β _ blk hB
      have hj : inp.j = GlobalComplexity.levelsH K + 1 := by have := hinp.j_le; omega
      have hlt : j₀ < inp.j := by omega
      exact bot.spec C_w hCb V j₀ inp hinp hj hlt (hpub hlt) hcs blk
        (hB.trans (pow_le_Bmax (by omega)))
  | succ d ih =>
      intro n K k V j₀ inp hinp hd hj₀ hcs hpub hsp hhv β _ blk hB
      have hdense : inp.j ≤ GlobalComplexity.levelsH K := by omega
      have hj₀j := hinp.j₀_le
      have hunfold : runDepthMasterV2 bot step (d + 1) blk inp =
          (step.run (fun blk' c => runDepthMasterV2 bot step d blk' c) (blk ∘ π_blk blk)
            (relabelTitlesInp (π_blk blk) inp)).map (relabelTitlesOut (π_blk blk)) := rfl
      rw [hunfold]
      refine (step.spec C_w hCs V j₀ (relabelTitlesInp (π_blk blk) inp) (valid_relabel hinp)
        hdense (classSizeInv_relabel_iff.mpr hcs)
        (fun h => activePublicNotRetained_relabel_iff.mpr (hpub h))
        (fun h => by rw [numEdges_relabelTitlesInp]; exact hsp h)
        (fun h => by rw [heavyBuyerDeg_relabelTitlesInp]; exact hhv h)
        (blk ∘ π_blk blk) (b := inp.j - j₀) (by rw [card_image_comp_equiv]; exact hB)
        (by omega) (contigBlk_π_blk blk) (fun blk' c => runDepthMasterV2 bot step d blk' c)
        ?_).map fun out q h => masterPost_relabel (π_blk blk) h
      intro blk' c hcj hcv hccs hcpub hcard
      have hcj' : c.j = inp.j + 1 := hcj
      -- A child sits below the root, so the root facts hold vacuously for it.
      have hne : j₀ ≠ c.j := by omega
      refine ih V j₀ c hcv (by omega) hj₀ hccs (fun _ => hcpub) (fun h => absurd h hne)
        (fun h => absurd h hne) blk' ?_
      have he : c.j - j₀ = inp.j - j₀ + 1 := by omega
      rw [he]
      exact hcard

/-- **The genuine root entrance** at level `j₀ = inp.j`, with one block. -/
noncomputable def runRootMasterV2 (bot : EncBotCompleteRunner) (step : DenseLevelStepRunner)
    (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  runDepthMasterV2 bot step (GlobalComplexity.levelsH K + 1 - inp.j) (fun _ : Fin k => ()) inp

/-- **The root call** returns a verified outcome with `HeldBound`, given the two root facts. -/
theorem runRootMasterV2_spec (bot : EncBotCompleteRunner) (step : DenseLevelStepRunner)
    {C_w : ℝ} (hCb : bot.C_w_bot ≤ C_w) (hCs : step.C_w_step ≤ C_w) (hCh : C_w_h1_ext ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hroot : inp.j = j₀) (hj₀H : j₀ ≤ GlobalComplexity.levelsH K)
    (hsparse : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hheavy : 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref) :
    SpecDep V (fun out q => out.Valid C_w V inp q ∧ HeldBound C_w inp out)
      (runRootMasterV2 bot step inp) := by
  have hB : (Finset.univ.image (fun _ : Fin k => ())).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (inp.j - j₀) := by
    rw [hroot, Nat.sub_self, pow_zero]
    exact (Finset.card_le_univ _).trans (by simp)
  refine (runDepthMasterV2_spec bot step hCb hCs _ V j₀ inp hinp rfl hj₀H
    (classSizeInv_root hinp hroot) (fun h => absurd h (by omega)) (fun _ => hsparse)
    (fun _ => hheavy) (fun _ : Fin k => ()) hB).mono fun out q ⟨hv, hfrag, hE⟩ => ⟨hv, ?_⟩
  cases out with
  | earlyDivision acct kind =>
      exact heldBound_of_denseOutFrag2_root hCh hinp hroot kind hv.2.1.G_div_sub hfrag
        (hE acct kind rfl)
  | completed g M => trivial
  | continued g T G' M' A => trivial
  | discrepancy D i₁ i₂ => trivial

end Depth

/-! ## Part 5: The dense root entrance -/

section DenseRoot

variable {n K k : ℕ}

/-- The constants that every callback accepts, the root constant, and `128^4`. -/
noncomputable def innerCwV2 (bot : EncBotCompleteRunner) (step : DenseLevelStepRunner)
    (ds : DirectSparseRunner) : ℝ :=
  max (max bot.C_w_bot step.C_w_step) (max ds.C_w_ds (max C_w_h1_ext (128 ^ 4)))

variable (bot : EncBotCompleteRunner) (step : DenseLevelStepRunner) (ds : DirectSparseRunner)

lemma le_innerCwV2_bot : bot.C_w_bot ≤ innerCwV2 bot step ds :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma le_innerCwV2_step : step.C_w_step ≤ innerCwV2 bot step ds :=
  (le_max_right _ _).trans (le_max_left _ _)

lemma le_innerCwV2_ds : ds.C_w_ds ≤ innerCwV2 bot step ds :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma le_innerCwV2_h1 : C_w_h1_ext ≤ innerCwV2 bot step ds :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma le_innerCwV2_const : (128 : ℝ) ^ 4 ≤ innerCwV2 bot step ds :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The reference buyer of the dense root entrance at level `j₀`: a buyer of largest heavy degree
at the cutoff `d_{j₀}`. -/
noncomputable def rootRef (K j₀ : ℕ) (G : BipOpenGraph (Fin k) (Fin k)) (hk : 0 < k) : Fin k :=
  OracleDenseFineCycleStage.heavyArgmax G (GlobalComplexity.cutoffD K j₀) hk

/-- **The reference buyer has room for the candidate heads** at a dense level `j₀`. -/
lemma rootRef_deg {j₀ : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} (hk : 0 < k)
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hkK : k ≤ K) (hj₀H : j₀ ≤ GlobalComplexity.levelsH K)
    (hdense : 500 * GlobalComplexity.budgetA K j₀ < (G.numEdges : ℝ)) :
    12 * GlobalComplexity.cutoffD K j₀ + 2 * K / GlobalComplexity.cutoffD K j₀ ≤
      G.heavyBuyerDeg (GlobalComplexity.cutoffD K j₀) (rootRef K j₀ G hk) :=
  OracleDenseFineCycleStage.heavyArgmax_deg G hk hK hkK hj₀H hdense

/-- **The dense root entrance** at level `j₀`, as `OracleDenseMaster.denseRootMaster`, with the
reference buyer `rootRef K j₀ G hk` of largest heavy degree and the root call of Part 4. -/
noncomputable def denseRootMasterV2 (j₀ : ℕ) (hk : 0 < k) (buyers : Fin k ↪ Fin n)
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) :
    RWTree n (TrialOutcome k) :=
  (OracleBridge.tightenEntranceShortfall TK.c_gap_trial (rootRef K j₀ G hk) buyers G bank bankVals
    scores M₀).bind fun r =>
  match r with
  | .early o => .pure o
  | .tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt =>
      (OracleDenseLoop.relabel (fun a => buyers a) (TK.liftToChart remBank₀ remBankVals₀
        (runRootMasterV2 bot step
          (rootInput j₀ inPB inPT G (rootRef K j₀ G hk) remBankVals₀ scores₀ M_opt)))).bind
        fun out =>
        (convertRoot buyers G (rootRef K j₀ G hk) remBank₀ remBankVals₀ scores₀ M_opt out).map
          (OracleBridge.prependOutcome x₀ preGrants₀)

/-- **The dense root entrance is a genuine trial** with `C_w = 8 C_in`, as
`OracleDenseMaster.denseRootMaster_spec`. The root call receives the sparsity fact from the choice
of `j₀`, and the heavy-degree fact from the choice of the reference buyer. -/
theorem denseRootMasterV2_spec (q_small : ℕ)
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {inPB inPT : Fin k ↪ Fin K}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart} {bankVals : Fin k → List ℝ}
    {scores : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k} {j₀ : ℕ} (hk0 : 0 < k)
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k) (hk : k ≤ K) (hj₀ : 1 ≤ j₀)
    (hj₀H : j₀ ≤ GlobalComplexity.levelsH K)
    (hdense : 500 * GlobalComplexity.budgetA K j₀ < (G.numEdges : ℝ))
    (hsparse : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (j₀ - 1))
    (hent : TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (TrialValid (8 * innerCwV2 bot step ds) q_small V buyers inPB inPT G bank scores)
      (denseRootMasterV2 bot step j₀ hk0 buyers inPB inPT G bank bankVals scores M₀) := by
  set C := innerCwV2 bot step ds with hCdef
  have hC4 := le_innerCwV2_const bot step ds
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
  have hheavy := rootRef_deg (G := G) hk0 hK hk hj₀H hdense
  unfold denseRootMasterV2
  refine (SpecDep.of_spec (OracleBridge.tightenEntranceShortfall_spec (c_r := TK.c_r_trial)
    (C_ref := TK.C_ref_trial) (C_atom := 10) V (rootRef K j₀ G hk0) buyers G bank bankVals scores
    M₀ (by unfold TK.c_gap_trial; norm_num) (by norm_num) hent.bank_valid hent.bankVals_eq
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
        (r₀ := rootRef K j₀ G hk0) hK hK2 hk hj₀ hj₀H hdense hsparse hent.elementary hM hB hrv
        hpos hshort
      have henc := runRootMasterV2_spec bot step (le_innerCwV2_bot bot step ds)
        (le_innerCwV2_step bot step ds) (le_innerCwV2_h1 bot step ds)
        (rootVals V buyers remBank₀) j₀ _ hinpV rfl hj₀H hsparse hheavy
      have hspec := henc.to_spec (P := fun out => out.Sem C (rootVals V buyers remBank₀)
          (rootInput j₀ inPB inPT G (rootRef K j₀ G hk0) remBankVals₀ scores₀ M_opt) ∧
          HeldBound C (rootInput j₀ inPB inPT G (rootRef K j₀ G hk0) remBankVals₀ scores₀ M_opt)
            out)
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
            (postA := fun o m => o = .completion (completionCharts remBank₀ (rootRef K j₀ G hk0)
              grants) M_fin ∧ m = 0)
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

/-! ## Part 6: The trial oracle -/

section Master

variable (bot : EncBotCompleteRunner) (step : DenseLevelStepRunner)

open Classical in
/-- The genuine trial, as `OracleDenseMaster.oracleRunMaster`: the small runner below the cutoff
`K_0`; above it, the direct sparse runner when `|G| ≤ 500 A_H`, and otherwise the dense root at the
first level `j₀` with `500 A_{j₀} < |G|`, whose reference buyer has the largest heavy degree. -/
noncomputable def oracleRunMasterV2 (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    {n K k : ℕ} (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) : RWTree n (TrialOutcome k) :=
  if K < K_0_cutoff TK.C_star_trial then sm.run buyers inPB inPT G bank bankVals scores M₀
  else if hsp : (G.numEdges : ℝ) ≤
      500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) then
    ds.run buyers inPB inPT G bank bankVals scores M₀
  else if hk : 0 < k then
    denseRootMasterV2 bot step
      (Nat.find (⟨_, not_le.mp hsp⟩ :
        ∃ j, 500 * GlobalComplexity.budgetA K j < (G.numEdges : ℝ)))
      hk buyers inPB inPT G bank bankVals scores M₀
  else .pure (.completion (fun _ => Chart.empty) (Equiv.refl _))

theorem oracleRunMasterV2_spec (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    {n K k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) (hk2 : 2 ≤ k) (hkK : k ≤ K)
    (hK2 : K_0_cutoff TK.C_star_trial ≤ K → K < 2 * k)
    (hent : TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (TrialValid (8 * innerCwV2 bot step ds) sm.q_small V buyers inPB inPT G bank scores)
      (oracleRunMasterV2 bot step sm ds buyers inPB inPT G bank bankVals scores M₀) := by
  classical
  unfold oracleRunMasterV2
  by_cases hK : K < K_0_cutoff TK.C_star_trial
  · simp only [hK, ↓reduceIte]
    exact sm.spec _ V buyers inPB inPT G bank bankVals scores M₀ hK hk2 hkK hent
  · simp only [hK, ↓reduceIte]
    have hK' : K_0_cutoff TK.C_star_trial ≤ K := not_lt.mp hK
    by_cases hsp : (G.numEdges : ℝ) ≤
        500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)
    · simp only [hsp, ↓reduceDIte]
      have hC : ds.C_w_ds ≤ 8 * innerCwV2 bot step ds := by
        have h1 := le_innerCwV2_ds bot step ds
        have h2 := le_innerCwV2_const bot step ds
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
      exact denseRootMasterV2_spec bot step ds sm.q_small hk0 hK' (hK2 hK') hkK hpos hle
        hspec hprev hent

/-- **The genuine trial oracle** from given last-scale runners and the two callbacks, with
`C_star = 100000`, `c_ord = 1/2000`, `c_sp = 1/64`, `c_r = 84`, `c_gap = 19000`, `C_ref = 4`,
`C_atom = 10` and `C_w = 8 C_in`. -/
noncomputable def assembleMasterTrialOracleWithV2 (sm : SmallSubtreeRunner)
    (ds : DirectSparseRunner) : GenuineTrialOracle where
  C_star := TK.C_star_trial
  C_w := 8 * innerCwV2 bot step ds
  c_ord := TK.c_ord_trial
  c_sp := TK.c_sp_trial
  q_small := sm.q_small
  c_r := TK.c_r_trial
  c_gap := TK.c_gap_trial
  C_ref := TK.C_ref_trial
  C_atom := 10
  C_star_pos := by unfold TK.C_star_trial; norm_num
  C_w_pos := by
    have := le_innerCwV2_const bot step ds
    linarith
  c_ord_pos := TK.c_ord_trial_pos
  c_sp_pos := TK.c_sp_trial_pos
  c_sp_le_one := by unfold TK.c_sp_trial; norm_num
  run := fun buyers inPB inPT G bank bankVals scores M₀ =>
    oracleRunMasterV2 bot step sm ds buyers inPB inPT G bank bankVals scores M₀
  spec := fun V buyers inPB inPT G bank bankVals scores M₀ hk2 hkK hK2 hbank hbvals hpos helem
      hM hshort =>
    oracleRunMasterV2_spec bot step sm ds V buyers inPB inPT G bank bankVals scores M₀ hk2 hkK
      hK2 ⟨hbank, hbvals, hpos, helem, hM, hshort⟩

/-- **The genuine trial oracle** from the two callbacks, with the last-scale runners of
`OracleLastRunners`. -/
noncomputable def assembleMasterTrialOracleV2 : GenuineTrialOracle :=
  assembleMasterTrialOracleWithV2 bot step OracleLastRunners.smallSubtreeRunner
    OracleLastRunners.directSparseRunner

end Master

/-! ## Part 7: The cubic upper bound -/

section Cubic

variable (bot : EncBotCompleteRunner) (step : DenseLevelStepRunner)

@[simp]
lemma c_r_assembleMasterTrialOracleV2 : (assembleMasterTrialOracleV2 bot step).c_r = 84 := by
  show TrialToolkit.TK.c_r_trial = 84
  unfold TrialToolkit.TK.c_r_trial
  rfl

@[simp]
lemma c_gap_assembleMasterTrialOracleV2 :
    (assembleMasterTrialOracleV2 bot step).c_gap = 19000 := by
  show TrialToolkit.TK.c_gap_trial = 19000
  unfold TrialToolkit.TK.c_gap_trial
  rfl

@[simp]
lemma C_ref_assembleMasterTrialOracleV2 : (assembleMasterTrialOracleV2 bot step).C_ref = 4 := rfl

@[simp]
lemma C_atom_assembleMasterTrialOracleV2 :
    (assembleMasterTrialOracleV2 bot step).C_atom = 10 := rfl

/-- The fractional-division margin exponent of the assembled oracle is
`b_0 = 84 + 19000 + 20 = 19104`. -/
@[simp]
lemma planBetaExp_assembleMasterTrialOracleV2 :
    planBetaExp (assembleMasterTrialOracleV2 bot step) = 19104 := by
  rw [planBetaExp, c_r_assembleMasterTrialOracleV2, c_gap_assembleMasterTrialOracleV2]

/-- `OracleDivision.physicalDivisionOracle`, retyped with the parameters that
`cubic_upper_bound_from_oracles` expects for the assembled trial oracle. -/
noncomputable def masterDivisionOracleV2 :
    PhysicalDivisionOracle (assembleMasterTrialOracleV2 bot step).c_r
      (planBetaExp (assembleMasterTrialOracleV2 bot step))
      (assembleMasterTrialOracleV2 bot step).C_ref
      (assembleMasterTrialOracleV2 bot step).C_atom :=
  OracleMasterGlue.PhysicalDivisionOracle.congr (c_r_assembleMasterTrialOracleV2 bot step).symm
    (planBetaExp_assembleMasterTrialOracleV2 bot step).symm
    (C_ref_assembleMasterTrialOracleV2 bot step).symm
    (C_atom_assembleMasterTrialOracleV2 bot step).symm OracleDivision.physicalDivisionOracle

/-- **The `O(n^3)` upper bound from the two callbacks.** Given the enclosed call at the last scale
and one dense level, there is a constant `C` such that for every `n ≥ 1` some Robertson–Webb
protocol on `n` buyers runs within `C n^3` queries. -/
theorem cubic_upper_bound_of_v2_callbacks
    (bot : EncBotCompleteRunner) (step : DenseLevelStepRunner) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ U : RWProtocol n, RunsWithinQueries U (C * n ^ 3) :=
  cubic_upper_bound_from_oracles (assembleMasterTrialOracleV2 bot step)
    (masterDivisionOracleV2 bot step)

end Cubic

end LeanCubic.UpperBound.OracleDenseMasterV2
