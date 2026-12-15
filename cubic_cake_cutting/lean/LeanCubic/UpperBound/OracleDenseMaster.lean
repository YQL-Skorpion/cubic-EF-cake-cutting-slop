import LeanCubic.UpperBound.OracleDenseF1Complete
import LeanCubic.UpperBound.OracleDensePrelimV2
import LeanCubic.UpperBound.OracleLastRunners
import LeanCubic.UpperBound.OracleDivision
import LeanCubic.UpperBound.OracleMasterGlue

/-!
# The depth recursion of the dense trial, the genuine trial oracle, and the cubic bound

This module assembles the enclosed level runner of Proposition 3.2.1 at every level
`j₀ ≤ j ≤ H + 1` from two callbacks, turns it into a `GenuineTrialOracle`, and combines that oracle
with `OracleDivision.physicalDivisionOracle` into the `O(n^3)` upper bound.

## The callbacks

* `EncBotCompleteRunner` is the enclosed call at the last scale `j = H + 1` (Lemma C.5). Besides
  a verified outcome, it returns grants with the extended fragmentation invariant
  `DenseOutFrag2` for the block map it is given, and an account with at most `divSlotCap K j`
  held slots.
* `DenseStepPrelimAndHandOff` is the preliminary stage of a dense level `1 ≤ j ≤ H` on titles
  that are already sorted, so that the joint blocks are intervals of the stock's order. It either
  returns an outcome with `AuditPost`, or the two layouts (`PrelimReady`) together with a builder
  `mkHO` of the hand-off of `OracleDenseF1Complete`. The builder receives the records of both
  layouts, since Section F.5 reads the last child of each list. Its state, its stock order and
  its validity do not depend on the records (`PrelimReady.Valid`).

## What the module proves

1. *The loop with an invariant* (Part 1). `runOneLayoutLoop_spec_inv` is
   `OracleDenseLoop.runOneLayoutLoop_spec` for children that need an invariant `I` of their
   entrance, kept by `OracleDenseLoop.nextInput`, and that return a further property `P`.
2. *Relabelling the invariant* (Part 2). `denseOutFrag2_relabelTitlesOut`: the extended invariant
   of a return of the relabelled call, for the block map `blk ∘ π`, is the extended invariant of
   the renamed return for `blk`.
3. *One dense level* (Part 4). `levelCore` runs the preliminary stage, both layouts with the
   block map refined by each child partition (`refineBlk`), and `runDenseF1Complete`. Its budget is
   `30/64 + 1/64 + 30/64` of the level budget, plus the tail readings (`levelCore_spec`).
   `levelStepMaster` runs it on titles relabelled by `π_blk blk`, and renames the return back.
4. *The depth recursion* (Part 5). `runDepthMaster_spec` carries the class-size invariant,
   `ActivePublicNotRetained` below the root, and the block count
   `(Finset.univ.image blk).card ≤ (2 T_H + 1)^{j - j₀}`, which stays below `Bmax K`. At the root
   (`blk = fun _ => ()`), `heldBound_of_denseOutFrag2_root` gives `OracleDenseLoop.HeldBound`
   (`runRootMaster_spec`).
5. *The trial oracle and the cubic bound* (Parts 6 and 7). `denseRootMaster` and
   `oracleRunMaster` follow `OracleDenseLoop.denseRoot` and `OracleDenseLoop.oracleRun` with the
   root runner of Part 5. `assembleMasterTrialOracle bot step` uses the last-scale runners of
   `OracleLastRunners`, and `cubic_upper_bound_of_callbacks` gives the cubic bound.
-/

namespace LeanCubic.UpperBound.OracleDenseMaster

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseLoop
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The loop of one layout, with an invariant of the entrances -/

section LoopInv

variable {n K k : ℕ}

/-- **The loop with an invariant.** If every child whose entrance satisfies `I` returns an outcome
with the property `P`, and `I` passes to the next entrance of a list, then every step of the loop
satisfies `P`. -/
theorem loopFrom_spec_inv {C_w : ℝ} (hCw : 0 ≤ C_w) {j₀ : ℕ} {V : Fin n → CakeValuation}
    (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (I : EnclosedLevelInput n K k → Prop)
    (P : EnclosedLevelInput n K k → EnclosedLevelOutcome k → Prop)
    (hI : ∀ (cur : EnclosedLevelInput n K k) (tail : CakeSlot)
      (G' : BipOpenGraph (Fin k) (Fin k)) (M' : Fin k ≃ Fin k) (newA : Fin k → Fin k → ℝ)
      (vW' : ℝ), I cur → G'.edges ⊆ cur.G.edges → I (nextInput cur tail G' M' newA vW'))
    (hchild : ∀ c : EnclosedLevelInput n K k, c.j = inp.j + 1 → c.Valid j₀ V → I c →
      SpecDep V (fun out q => out.Valid C_w V c q ∧ P c out) (child c)) :
    ∀ (f : ℕ) (cur : EnclosedLevelInput n K k), LoopInv j₀ V inp cur → I cur →
      SpecDep V (fun L m => (LoopPost C_w j₀ V inp cur f L ∧
        (m : ℝ) ≤ ((f : ℝ) + 1) * (levelWorkBudget C_w K (inp.j + 1) + 1)) ∧
        ∀ s ∈ L, P s.input s.out)
        (loopFrom child inp (f + 1) cur) := by
  classical
  have hw0 := levelWorkBudget_nonneg hCw K (inp.j + 1)
  intro f
  induction f with
  | zero =>
      intro cur hI0 hIc
      unfold loopFrom
      refine (withCount_specDep (hchild cur hI0.j_eq hI0.valid hIc) 0).bind ?_
      rintro ⟨out, q⟩ m₁ ⟨⟨hv, hP⟩, hq⟩
      dsimp only at hv hP hq
      subst hq
      simp only [or_true, ↓reduceIte]
      refine .pure ⟨⟨⟨⟨_, [], rfl, rfl⟩, fun i h => by simp at h, ?_, by simp, Or.inl rfl⟩, ?_⟩,
        ?_⟩
      · intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact ⟨hI0.valid, by simpa using hv⟩
      · have := hv.1
        rw [hI0.j_eq] at this
        push_cast
        linarith
      · intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact hP
  | succ f ih =>
      intro cur hI0 hIc
      unfold loopFrom
      refine (withCount_specDep (hchild cur hI0.j_eq hI0.valid hIc) 0).bind ?_
      rintro ⟨out, q⟩ m₁ ⟨⟨hv, hP⟩, hq⟩
      dsimp only at hv hP hq
      subst hq
      have hv' : out.Valid C_w V cur (0 + m₁) := by simpa using hv
      have hm₁ : (m₁ : ℝ) ≤ levelWorkBudget C_w K (inp.j + 1) := by
        have := hv.1; rw [hI0.j_eq] at this; exact this
      have hfac : (0 : ℝ) ≤ (f : ℝ) + 1 := by positivity
      by_cases hst : StopsLayout inp ⟨cur, out, 0 + m₁⟩
      · simp only [hst, true_or, ↓reduceIte]
        refine .pure ⟨⟨⟨⟨_, [], rfl, rfl⟩, fun i h => by simp at h, ?_, by simp,
          Or.inr ⟨_, by simp, hst⟩⟩, ?_⟩, ?_⟩
        · intro s hs
          simp only [List.mem_singleton] at hs
          subst hs
          exact ⟨hI0.valid, hv'⟩
        · push_cast
          nlinarith
        · intro s hs
          simp only [List.mem_singleton] at hs
          subst hs
          exact hP
      · have hf : f + 1 ≠ 0 := by omega
        simp only [hst, hf, or_self, ↓reduceIte]
        cases out with
        | continued grants tail G' M' newA =>
            dsimp only
            have hnext := loopInv_next hinp hdense hI0 hv'.2 hst
            have hsub : G'.edges ⊆ cur.G.edges := hv'.2.2.2.1
            have hInext := hI cur tail G' M' newA
              ((V (cur.buyers cur.r_ref)).val (Set.Icc tail.leftEnd tail.rightEnd)) hIc hsub
            refine SpecDep.eval tail.hLeft tail.hLe tail.hRight ?_
            refine (ih _ hnext hInext).map
              fun L m ⟨⟨⟨⟨s, rest, hL, hs⟩, hchain, hval, hlen, hstop⟩, hm⟩, hPL⟩ => ?_
            refine ⟨⟨⟨⟨_, L, rfl, rfl⟩, ?_, ?_, by simp; omega, ?_⟩, ?_⟩, ?_⟩
            · intro i hi
              rcases i with _ | i
              · subst hL
                exact feeds_nextInput hs
              · simp only [List.getElem_cons_succ]
                exact hchain i (by simpa using hi)
            · intro s' hs'
              rcases List.mem_cons.mp hs' with rfl | hs'
              · exact ⟨hI0.valid, hv'⟩
              · exact hval s' hs'
            · rcases hstop with hfull | ⟨s', hs', hst'⟩
              · left; simp [hfull]
              · right
                refine ⟨s', ?_, hst'⟩
                subst hL
                simpa [List.getLast?_cons_cons] using hs'
            · push_cast at hm ⊢
              nlinarith
            · intro s' hs'
              rcases List.mem_cons.mp hs' with rfl | hs'
              · exact hP
              · exact hPL s' hs'
        | completed grants M_fin =>
            exact absurd (Or.inl fun h => h) hst
        | earlyDivision acct kind =>
            exact absurd (Or.inl fun h => h) hst
        | discrepancy D i₁ i₂ =>
            exact absurd (Or.inl fun h => h) hst

/-- **One layout with an invariant**: the loop's list is a valid layout record of `inp` started at
`start` within `128^3 (w_{j+1} + 1)` queries, and every step satisfies `P`. -/
theorem runOneLayoutLoop_spec_inv {C_w : ℝ} (hCw : 0 ≤ C_w) {j₀ : ℕ}
    {V : Fin n → CakeValuation}
    (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (I : EnclosedLevelInput n K k → Prop)
    (P : EnclosedLevelInput n K k → EnclosedLevelOutcome k → Prop)
    (hI : ∀ (cur : EnclosedLevelInput n K k) (tail : CakeSlot)
      (G' : BipOpenGraph (Fin k) (Fin k)) (M' : Fin k ≃ Fin k) (newA : Fin k → Fin k → ℝ)
      (vW' : ℝ), I cur → G'.edges ⊆ cur.G.edges → I (nextInput cur tail G' M' newA vW'))
    (hchild : ∀ c : EnclosedLevelInput n K k, c.j = inp.j + 1 → c.Valid j₀ V → I c →
      SpecDep V (fun out q => out.Valid C_w V c q ∧ P c out) (child c))
    {start : EnclosedLevelInput n K k} (hI0 : LoopInv j₀ V inp start) (hIs : I start) :
    SpecDep V (fun L m => (LayoutRecord.Valid C_w j₀ V inp start L ∧
        (m : ℝ) ≤ 128 ^ 3 * (levelWorkBudget C_w K (inp.j + 1) + 1)) ∧
        ∀ s ∈ L, P s.input s.out)
      (runOneLayoutLoop child inp start) := by
  have h := loopFrom_spec_inv hCw child hinp hdense I P hI hchild (128 ^ 3 - 1) start hI0 hIs
  unfold runOneLayoutLoop
  refine h.mono fun L m ⟨⟨⟨hhead, hchain, hval, hlen, hstop⟩, hm⟩, hP⟩ => ⟨⟨⟨hhead, hchain,
    hval, by simpa using hlen, ?_⟩, by norm_num at hm ⊢; linarith⟩, hP⟩
  rcases hstop with hfull | ⟨s, hs, hst⟩
  · left; simpa using hfull
  · right; exact ⟨s, hs, hst⟩

end LoopInv

/-! ## Part 2: The extended invariant under relabelling -/

section RelabelFrag

variable {n k : ℕ}

/-- The block count does not change when the titles are renamed. -/
lemma card_image_comp_equiv {β : Type*} [DecidableEq β] (blk : Fin k → β) (π : Fin k ≃ Fin k) :
    (Finset.univ.image (blk ∘ π)).card = (Finset.univ.image blk).card := by
  congr 1
  ext b
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨t, ht⟩ => ⟨π t, ht⟩, fun ⟨t, ht⟩ => ⟨π.symm t, by simpa using ht⟩⟩

lemma readers_relG_symm (π : Fin k ≃ Fin k) (G : BipOpenGraph (Fin k) (Fin k)) (l : Fin k) :
    (relG π.symm G).readers l = G.readers (π l) := by
  have h := relG_readers (σ := π.symm) (G := G) (π l)
  rwa [Equiv.symm_apply_apply] at h

lemma titleDeg_relG_symm (π : Fin k ≃ Fin k) (G : BipOpenGraph (Fin k) (Fin k)) (l : Fin k) :
    (relG π.symm G).titleDeg l = G.titleDeg (π l) := by
  have h := relG_titleDeg (σ := π.symm) (G := G) (π l)
  rwa [Equiv.symm_apply_apply] at h

lemma isPrivT_relG (π : Fin k ≃ Fin k) (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n)
    (l : Fin k) : IsPrivT (relG π.symm G) rd l ↔ IsPrivT G rd (π l) := by
  unfold IsPrivT
  rw [readers_relG_symm]

lemma wt_relG (π : Fin k ≃ Fin k) (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n)
    (l : Fin k) : wt (relG π.symm G) rd l = wt G rd (π l) := by
  classical
  unfold wt
  by_cases h : IsPrivT G rd (π l)
  · rw [ite_eq_left ((isPrivT_relG π G rd l).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((isPrivT_relG π G rd l).mp h')), ite_eq_right h,
      titleDeg_relG_symm]

/-- **Renaming the grants back keeps the extended invariant.** Grants of the relabelled call, with
the relabelled graph and the block map `blk ∘ π`, renamed back by `π`, satisfy the invariant for
the original graph and `blk`. -/
theorem denseGrantsFrag2_relGr {K j : ℕ} {β : Type*} [DecidableEq β] (π : Fin k ≃ Fin k)
    {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n} {blk : Fin k → β}
    {g : Fin k → List CakeSlot} (h : DenseGrantsFrag2 K j (relG π.symm G) rd (blk ∘ π) g) :
    DenseGrantsFrag2 K j G rd blk (relGr π g) := by
  obtain ⟨o, e, hW⟩ := h
  refine ⟨fun l => o (π.symm l), fun l => e (π.symm l), fun l => hW.len_le (π.symm l),
    fun l => hW.o_le (π.symm l), fun l hl => hW.o_priv (π.symm l) ?_, ?_, ?_, ?_⟩
  · rw [isPrivT_relG, Equiv.apply_symm_apply]; exact hl
  · have hs : ∑ l, o (π.symm l) * wt G rd l = ∑ l, o l * wt (relG π.symm G) rd l := by
      rw [← Equiv.sum_comp π (fun l => o (π.symm l) * wt G rd l)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Equiv.symm_apply_apply, wt_relG]
    rw [hs]
    exact hW.wsum
  · rw [Equiv.sum_comp π.symm e]
    exact hW.esum
  · rw [blockRuns_relGr]
    exact hW.runs

/-- **The extended invariant of a renamed return.** -/
theorem denseOutFrag2_relabelTitlesOut {K j : ℕ} {β : Type*} [DecidableEq β] (π : Fin k ≃ Fin k)
    {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n} {blk : Fin k → β}
    {out : EnclosedLevelOutcome k} (h : DenseOutFrag2 K j (relG π.symm G) rd (blk ∘ π) out) :
    DenseOutFrag2 K j G rd blk (relabelTitlesOut π out) := by
  unfold DenseOutFrag2 at h ⊢
  unfold relabelTitlesOut
  rw [outGrants_relOut]
  exact denseGrantsFrag2_relGr π h

/-- A renamed account holds as many slots as the original one. -/
lemma relabelTitlesOut_earlyDivision {π : Fin k ≃ Fin k} {out : EnclosedLevelOutcome k}
    {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (h : relabelTitlesOut π out = .earlyDivision acct kind) :
    ∃ acct', out = .earlyDivision acct' kind ∧ acct.E.length = acct'.E.length := by
  cases out with
  | earlyDivision acct' kind' =>
      simp only [relabelTitlesOut, relOut, EnclosedLevelOutcome.earlyDivision.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨acct', rfl, by simp [relAcct]⟩
  | completed g M => simp [relabelTitlesOut, relOut] at h
  | continued g T G' M' A => simp [relabelTitlesOut, relOut] at h
  | discrepancy D i₁ i₂ => simp [relabelTitlesOut, relOut] at h

end RelabelFrag

/-! ## Part 3: The callbacks -/

section Callbacks

variable {n K k : ℕ}

/-- **The enclosed call at the last scale** `j = H + 1` (Lemma C.5), with the extended
fragmentation invariant for the block map it is given, and at most `divSlotCap K j` held slots in
an account. -/
structure EncBotCompleteRunner where
  C_w_bot : ℝ
  C_w_bot_pos : 0 < C_w_bot
  run : ∀ {n K k : ℕ} {β : Type} [DecidableEq β],
    (Fin k → β) → EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_bot ≤ C_w →
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.Valid j₀ V → inp.j = GlobalComplexity.levelsH K + 1 → j₀ < inp.j →
      OracleEncBotFull.ActivePublicNotRetained K inp →
      ClassSizeInv K inp →
      ∀ {β : Type} [DecidableEq β] (blk : Fin k → β),
        (Finset.univ.image blk).card ≤ Bmax K →
        SpecDep V (fun out q =>
          out.Valid C_w V inp q ∧
          DenseOutFrag2 K inp.j inp.G inp.reader blk out ∧
          ∀ acct kind, out = .earlyDivision acct kind →
            acct.E.length ≤ divSlotCap K inp.j)
          (run blk inp)

/-- What the preliminary stage of a dense level hands to the two layouts and the audit: its state,
and the hand-off of `OracleDenseF1Complete` as a function of the records of both layouts. -/
structure PrelimReady (n K k : ℕ) where
  st : DensePrelimState n K k
  /-- The hand-off, once both layouts have run. Section F.5 reads the last child of each list. -/
  mkHO : (Fin 2 → List (ChildStep n K k)) → PrelimHandOff n K k

/-- **What a ready preliminary stage guarantees.** The state is valid, the class-size invariant
and `ActivePublicNotRetained` pass to both children, and for every pair of records the hand-off
keeps the state, cuts the reserves in the stock's order, is valid, and meets `HandOffSpec`
whenever the children meet `ChildrenOK`. -/
structure PrelimReady.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type} [DecidableEq β] (blk : Fin k → β)
    (pre : PrelimReady n K k) : Prop where
  st_valid : pre.st.Valid j₀ V inp
  child_cls : ∀ a, ClassSizeInv K (pre.st.layout a).child
  child_pub : ∀ a, OracleEncBotFull.ActivePublicNotRetained K (pre.st.layout a).child
  mkHO_st : ∀ steps, (pre.mkHO steps).st = pre.st
  mkHO_stockOrd : ∀ steps, (pre.mkHO steps).stockOrd = stockOrder k
  mkHO_valid : ∀ steps, (pre.mkHO steps).Valid j₀ V inp blk
  handoff : ∀ steps, ChildrenOK C_w j₀ V inp blk pre.st steps →
    HandOffSpec C_w V inp blk (pre.mkHO steps) steps

/-- Guarantee of the preliminary stage: an outcome with `AuditPost`, or a valid ready state. -/
def DenseStepPost (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type} [DecidableEq β] (blk : Fin k → β) :
    EnclosedLevelOutcome k ⊕ PrelimReady n K k → Prop
  | .inl out => AuditPost C_w V inp blk out
  | .inr pre => pre.Valid C_w j₀ V inp blk

/-- **The preliminary stage of a dense level** `1 ≤ j ≤ H` (Sections C.2, F.2 and G.1), on titles
already sorted so that the joint blocks are intervals of the stock's order. It uses at most `30/64`
of the level budget. -/
structure DenseStepPrelimAndHandOff where
  C_w_step : ℝ
  C_w_step_pos : 0 < C_w_step
  run : ∀ {n K k : ℕ} {β : Type} [DecidableEq β],
    (Fin k → β) → EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k ⊕ PrelimReady n K k)
  spec : ∀ (C_w : ℝ), C_w_step ≤ C_w →
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.Valid j₀ V → inp.j ≤ GlobalComplexity.levelsH K →
      ClassSizeInv K inp →
      (j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp) →
      ∀ {β : Type} [DecidableEq β] (blk : Fin k → β),
        (Finset.univ.image blk).card ≤ Bmax K →
        ContigBlk (blk ∘ (stockOrder k).symm) →
        SpecDep V (fun r q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
          DenseStepPost C_w j₀ V inp blk r) (run blk inp)

/-- What every enclosed call of the recursion returns: a verified outcome within the level budget,
the extended invariant at its level, and at most `divSlotCap K j` held slots in an account. -/
def MasterPost (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type} [DecidableEq β] (blk : Fin k → β) (out : EnclosedLevelOutcome k) (q : ℕ) : Prop :=
  out.Valid C_w V inp q ∧ DenseOutFrag2 K inp.j inp.G inp.reader blk out ∧
    ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K inp.j

/-- A return of the relabelled call, renamed back, has the guarantee of the original call. -/
theorem masterPost_relabel {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {β : Type} [DecidableEq β] {blk : Fin k → β} (π : Fin k ≃ Fin k)
    {out : EnclosedLevelOutcome k} {q : ℕ}
    (h : MasterPost C_w V (relabelTitlesInp π inp) (blk ∘ π) out q) :
    MasterPost C_w V inp blk (relabelTitlesOut π out) q := by
  obtain ⟨hv, hfrag, hE⟩ := h
  refine ⟨valid_relabelTitlesOut_iff.mpr hv, denseOutFrag2_relabelTitlesOut π hfrag,
    fun acct kind h => ?_⟩
  obtain ⟨acct', hout, hlen⟩ := relabelTitlesOut_earlyDivision h
  rw [hlen]
  exact hE acct' kind hout

end Callbacks

/-! ## Part 4: One dense level -/

section Level

variable {n K k : ℕ}

/-- The block map of the children of layout `a`: `blk` refined by the private classes of the
child partition. -/
noncomputable def childBlk (inp : EnclosedLevelInput n K k) (pre : PrelimReady n K k)
    {β : Type} (blk : Fin k → β) (a : Fin 2) : Fin k → β × Option (Fin n) :=
  refineBlk inp.G (pre.st.layout a).child.reader blk

/-- The records of both layouts as a function of the layout. -/
def pairSteps (L₀ L₁ : List (ChildStep n K k)) : Fin 2 → List (ChildStep n K k) :=
  fun a => if a = 0 then L₀ else L₁

lemma forall_pairSteps {Q : Fin 2 → List (ChildStep n K k) → Prop}
    {L₀ L₁ : List (ChildStep n K k)} (h₀ : Q 0 L₀) (h₁ : Q 1 L₁) :
    ∀ a, Q a (pairSteps L₀ L₁ a) := by
  intro a
  fin_cases a
  · simpa [pairSteps] using h₀
  · simpa [pairSteps] using h₁

/-- **A dense level on sorted titles**: the preliminary stage, the two layouts, whose children run
`rec` with the refined block maps, and the audit of the stopped pair on recut grants. -/
noncomputable def levelCore (step : DenseStepPrelimAndHandOff) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (step.run blk inp).bind fun r =>
    match r with
    | .inl out => .pure out
    | .inr pre =>
        (runOneLayoutLoop (rec (childBlk inp pre blk 0)) inp (pre.st.layout 0).child).bind
          fun L₀ =>
        (runOneLayoutLoop (rec (childBlk inp pre blk 1)) inp (pre.st.layout 1).child).bind
          fun L₁ =>
        runDenseF1Complete inp (pre.mkHO (pairSteps L₀ L₁)) blk (pairSteps L₀ L₁)

/-- **A dense level**: `levelCore` on titles relabelled by `π_blk blk`, with the return renamed
back. -/
noncomputable def levelStepMaster (step : DenseStepPrelimAndHandOff) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (levelCore step rec (blk ∘ π_blk blk) (relabelTitlesInp (π_blk blk) inp)).map
    (relabelTitlesOut (π_blk blk))

/-- The invariant of a child entrance along a layout. -/
def LoopI (K : ℕ) (c : EnclosedLevelInput n K k) : Prop :=
  ClassSizeInv K c ∧ OracleEncBotFull.ActivePublicNotRetained K c

/-- What a child of a level-`j` call returns beyond validity. -/
def ChildP (K j : ℕ) {γ : Type} [DecidableEq γ] (blk : Fin k → γ)
    (c : EnclosedLevelInput n K k) (out : EnclosedLevelOutcome k) : Prop :=
  DenseOutFrag2 K (j + 1) c.G c.reader blk out ∧
    ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K (j + 1)

lemma loopI_next (cur : EnclosedLevelInput n K k) (tail : CakeSlot)
    (G' : BipOpenGraph (Fin k) (Fin k)) (M' : Fin k ≃ Fin k) (newA : Fin k → Fin k → ℝ)
    (vW' : ℝ) (h : LoopI K cur) (hsub : G'.edges ⊆ cur.G.edges) :
    LoopI K (nextInput cur tail G' M' newA vW') :=
  ⟨classSizeInv_nextInput h.1 tail G' M' newA vW',
    OracleEncBotFull.activePublicNotRetained_nextInput cur tail M' newA vW' hsub h.2⟩

/-- **One dense level on sorted titles.** If the children of every layout meet `MasterPost` at
level `j + 1` for the refined block map, the level meets it at level `j`, within the level budget:
`30/64` for the preliminary stage, `1/64` for the two layouts, `30/64` for the audit, and the tail
readings, which fit in the rest once `C_w ≥ 128^4`. -/
theorem levelCore_spec (step : DenseStepPrelimAndHandOff) {C_w : ℝ}
    (hCs : step.C_w_step ≤ C_w) (hCf : C_w_f1c ≤ C_w) (hCw : 128 ^ 4 ≤ C_w)
    {V : Fin n → CakeValuation} {j₀ : ℕ} {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hcs : ClassSizeInv K inp)
    (hpub : j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp)
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c)) :
    SpecDep V (MasterPost C_w V inp blk) (levelCore step rec blk inp) := by
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hL1 := levelWorkBudget_nonneg hCw0 K (inp.j + 1)
  have hLge : C_w ≤ levelWorkBudget C_w K inp.j :=
    C_w_le_levelWorkBudget hCw0 (le_K_of_cutoff hinp.K_cutoff) hdense
  have hsplit := levelWorkBudget_split C_w K hj1
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  unfold levelCore
  refine (step.spec C_w hCs V j₀ inp hinp hdense hcs hpub blk hBmax hcontig).bind ?_
  rintro r m₁ ⟨hm₁, hr⟩
  rcases r with out | pre
  · obtain ⟨h1, h2, h3⟩ := (hr : AuditPost C_w V inp blk out)
    refine .pure ⟨⟨?_, h1⟩, h2, h3⟩
    simp only [add_zero]
    linarith
  · have hpre : pre.Valid C_w j₀ V inp blk := hr
    have hst := hpre.st_valid
    have hchild : ∀ a : Fin 2, ∀ c : EnclosedLevelInput n K k, c.j = inp.j + 1 →
        c.Valid j₀ V → LoopI K c →
        SpecDep V (fun out q => out.Valid C_w V c q ∧ ChildP K inp.j (childBlk inp pre blk a) c out)
          (rec (childBlk inp pre blk a) c) := by
      intro a c hcj hcv hI
      have hcard := card_image_refineBlk_le_pow hinp.K_cutoff hinp.k_le (hpre.child_cls a)
        inp.G blk hBb
      refine (hrec _ c hcj hcv hI.1 hI.2 hcard).mono fun out q ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩
      · rw [hcj] at h2; exact h2
      · intro acct kind h
        have := h3 acct kind h
        rwa [hcj] at this
    have hloop : ∀ a : Fin 2, SpecDep V (fun L m =>
        ((LayoutRecord.Valid C_w j₀ V inp (pre.st.layout a).child L ∧
          (m : ℝ) ≤ 128 ^ 3 * (levelWorkBudget C_w K (inp.j + 1) + 1)) ∧
          ∀ s ∈ L, ChildP K inp.j (childBlk inp pre blk a) s.input s.out) ∧
        ∀ s ∈ L, (inp.G.numEdges : ℝ) - (s.input.G.numEdges : ℝ) ≤
          GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
        (runOneLayoutLoop (rec (childBlk inp pre blk a)) inp (pre.st.layout a).child) :=
      fun a => runOneLayoutLoop_shrink _ (hst.child_frame a).2.2.2
        (runOneLayoutLoop_spec_inv hCw0 _ hinp hdense (LoopI K)
          (ChildP K inp.j (childBlk inp pre blk a)) loopI_next (hchild a)
          (loopInv_start hinp hst a) ⟨hpre.child_cls a, hpre.child_pub a⟩)
    refine (hloop 0).bind ?_
    rintro L₀ m₂ ⟨⟨⟨hL₀, hm₂⟩, hP₀⟩, hS₀⟩
    refine (hloop 1).bind ?_
    rintro L₁ m₃ ⟨⟨⟨hL₁, hm₃⟩, hP₁⟩, hS₁⟩
    have hch : ChildrenOK C_w j₀ V inp blk pre.st (pairSteps L₀ L₁) :=
      { record := forall_pairSteps (Q := fun a L => LayoutRecord.Valid C_w j₀ V inp
          (pre.st.layout a).child L) hL₀ hL₁
        frag := forall_pairSteps (Q := fun a L => ∀ t ∈ L, DenseOutFrag2 K (inp.j + 1)
          t.input.G t.input.reader (refineBlk inp.G (pre.st.layout a).child.reader blk) t.out)
          (fun t ht => (hP₀ t ht).1) (fun t ht => (hP₁ t ht).1)
        Elen := forall_pairSteps (Q := fun a L => ∀ t ∈ L, ∀ acct kind,
          t.out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K (inp.j + 1))
          (fun t ht => (hP₀ t ht).2) (fun t ht => (hP₁ t ht).2)
        shrink := forall_pairSteps (Q := fun a L => ∀ t ∈ L,
          (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
            GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) hS₀ hS₁ }
    have hho := hpre.mkHO_valid (pairSteps L₀ L₁)
    have hch' : ChildrenOK C_w j₀ V inp blk (pre.mkHO (pairSteps L₀ L₁)).st (pairSteps L₀ L₁) := by
      rw [hpre.mkHO_st]; exact hch
    have hcontig' : ContigBlk (blk ∘ (pre.mkHO (pairSteps L₀ L₁)).stockOrd.symm) := by
      rw [hpre.mkHO_stockOrd]; exact hcontig
    refine (runDenseF1Complete_spec hCf hinp hdense hho hBmax hcontig' hch'
      (hpre.handoff _ hch)).mono ?_
    rintro out m₄ ⟨hm₄, hsem, hfrag, hE⟩
    refine ⟨⟨?_, hsem⟩, hfrag, hE⟩
    push_cast
    nlinarith

end Level

/-! ## Part 5: The depth recursion and the root -/

section Depth

/-- **The enclosed call at depth `d = H + 1 - j`**: the last-scale runner at `d = 0`, and otherwise
one dense level whose children run at depth `d - 1` with the refined block map. -/
noncomputable def runDepthMaster (bot : EncBotCompleteRunner) (step : DenseStepPrelimAndHandOff) :
    ℕ → ∀ {n K k : ℕ} {β : Type} [DecidableEq β], (Fin k → β) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)
  | 0 => fun blk inp => bot.run blk inp
  | d + 1 => fun blk inp =>
      levelStepMaster step (fun blk' c => runDepthMaster bot step d blk' c) blk inp

/-- **The depth recursion.** A valid call at depth `d` meets `MasterPost`, when the class-size
invariant holds, `ActivePublicNotRetained` holds below the root, and the block map has at most
`(2 T_H + 1)^{j - j₀}` blocks. -/
theorem runDepthMaster_spec (bot : EncBotCompleteRunner) (step : DenseStepPrelimAndHandOff)
    {C_w : ℝ} (hCb : bot.C_w_bot ≤ C_w) (hCs : step.C_w_step ≤ C_w) (hCf : C_w_f1c ≤ C_w)
    (hCw : 128 ^ 4 ≤ C_w) :
    ∀ (d : ℕ) {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.Valid j₀ V → GlobalComplexity.levelsH K + 1 - inp.j = d →
      j₀ ≤ GlobalComplexity.levelsH K → ClassSizeInv K inp →
      (j₀ < inp.j → OracleEncBotFull.ActivePublicNotRetained K inp) →
      ∀ {β : Type} [DecidableEq β] (blk : Fin k → β),
        (Finset.univ.image blk).card ≤
          (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (inp.j - j₀) →
        SpecDep V (MasterPost C_w V inp blk) (runDepthMaster bot step d blk inp) := by
  intro d
  induction d with
  | zero =>
      intro n K k V j₀ inp hinp hd hj₀ hcs hpub β _ blk hB
      have hj : inp.j = GlobalComplexity.levelsH K + 1 := by have := hinp.j_le; omega
      have hlt : j₀ < inp.j := by omega
      exact bot.spec C_w hCb V j₀ inp hinp hj hlt (hpub hlt) hcs blk
        (hB.trans (pow_le_Bmax (by omega)))
  | succ d ih =>
      intro n K k V j₀ inp hinp hd hj₀ hcs hpub β _ blk hB
      have hdense : inp.j ≤ GlobalComplexity.levelsH K := by omega
      have hj₀j := hinp.j₀_le
      have hunfold : runDepthMaster bot step (d + 1) blk inp =
          (levelCore step (fun blk' c => runDepthMaster bot step d blk' c) (blk ∘ π_blk blk)
            (relabelTitlesInp (π_blk blk) inp)).map (relabelTitlesOut (π_blk blk)) := rfl
      rw [hunfold]
      refine (levelCore_spec step hCs hCf hCw (fun blk' c => runDepthMaster bot step d blk' c)
        (valid_relabel hinp) hdense (classSizeInv_relabel_iff.mpr hcs)
        (fun h => activePublicNotRetained_relabel_iff.mpr (hpub h)) (blk ∘ π_blk blk)
        (b := inp.j - j₀) (by rw [card_image_comp_equiv]; exact hB) (by omega)
        (contigBlk_π_blk blk) ?_).map fun out q h => masterPost_relabel (π_blk blk) h
      intro blk' c hcj hcv hccs hcpub hcard
      have hcj' : c.j = inp.j + 1 := hcj
      refine ih V j₀ c hcv (by omega) hj₀ hccs (fun _ => hcpub) blk' ?_
      have he : c.j - j₀ = inp.j - j₀ + 1 := by omega
      rw [he]
      exact hcard

/-- **The genuine root entrance** at level `j₀ = inp.j`, with one block. -/
noncomputable def runRootMaster (bot : EncBotCompleteRunner) (step : DenseStepPrelimAndHandOff)
    {n K k : ℕ} (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  runDepthMaster bot step (GlobalComplexity.levelsH K + 1 - inp.j) (fun _ : Fin k => ()) inp

/-- **The root call** returns a verified outcome with `HeldBound`. -/
theorem runRootMaster_spec (bot : EncBotCompleteRunner) (step : DenseStepPrelimAndHandOff)
    {C_w : ℝ} (hCb : bot.C_w_bot ≤ C_w) (hCs : step.C_w_step ≤ C_w) (hCf : C_w_f1c ≤ C_w)
    (hCw : 128 ^ 4 ≤ C_w) (hCh : C_w_h1_ext ≤ C_w) {n K k : ℕ} (V : Fin n → CakeValuation)
    (j₀ : ℕ) (inp : EnclosedLevelInput n K k) (hinp : inp.Valid j₀ V) (hroot : inp.j = j₀)
    (hj₀H : j₀ ≤ GlobalComplexity.levelsH K) :
    SpecDep V (fun out q => out.Valid C_w V inp q ∧ HeldBound C_w inp out)
      (runRootMaster bot step inp) := by
  have hB : (Finset.univ.image (fun _ : Fin k => ())).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (inp.j - j₀) := by
    rw [hroot, Nat.sub_self, pow_zero]
    exact (Finset.card_le_univ _).trans (by simp)
  refine (runDepthMaster_spec bot step hCb hCs hCf hCw _ V j₀ inp hinp rfl hj₀H
    (classSizeInv_root hinp hroot) (fun h => absurd h (by omega)) (fun _ : Fin k => ())
    hB).mono fun out q ⟨hv, hfrag, hE⟩ => ⟨hv, ?_⟩
  cases out with
  | earlyDivision acct kind =>
      exact heldBound_of_denseOutFrag2_root hCh hinp hroot kind hv.2.1.G_div_sub hfrag
        (hE acct kind rfl)
  | completed g M => trivial
  | continued g T G' M' A => trivial
  | discrepancy D i₁ i₂ => trivial

end Depth

/-! ## Part 6: The dense root entrance and the trial oracle -/

section DenseRoot

variable {n K k : ℕ}

/-- The constants that every callback accepts, the audit constant, the root constant, and `128^4`
for the tail readings of the lists. -/
noncomputable def innerCwM (bot : EncBotCompleteRunner) (step : DenseStepPrelimAndHandOff)
    (ds : DirectSparseRunner) : ℝ :=
  max (max bot.C_w_bot step.C_w_step) (max ds.C_w_ds (max (max C_w_f1c C_w_h1_ext) (128 ^ 4)))

variable (bot : EncBotCompleteRunner) (step : DenseStepPrelimAndHandOff) (ds : DirectSparseRunner)

lemma le_innerCwM_bot : bot.C_w_bot ≤ innerCwM bot step ds :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma le_innerCwM_step : step.C_w_step ≤ innerCwM bot step ds :=
  (le_max_right _ _).trans (le_max_left _ _)

lemma le_innerCwM_ds : ds.C_w_ds ≤ innerCwM bot step ds :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma le_innerCwM_f1c : C_w_f1c ≤ innerCwM bot step ds :=
  (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

lemma le_innerCwM_h1 : C_w_h1_ext ≤ innerCwM bot step ds :=
  (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

lemma le_innerCwM_const : (128 : ℝ) ^ 4 ≤ innerCwM bot step ds :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **The dense root entrance** at level `j₀`: tighten the entrance shortfall, run the root call of
Part 5 on the remaining bank (lifted to physical charts), convert its return, and prepend the
prefix grants, as in `OracleDenseLoop.denseRoot`. -/
noncomputable def denseRootMaster (j₀ : ℕ) (r₀ : Fin k) (buyers : Fin k ↪ Fin n)
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) :
    RWTree n (TrialOutcome k) :=
  (OracleBridge.tightenEntranceShortfall TK.c_gap_trial r₀ buyers G bank bankVals scores M₀).bind
    fun r =>
  match r with
  | .early o => .pure o
  | .tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt =>
      (OracleDenseLoop.relabel (fun a => buyers a) (TK.liftToChart remBank₀ remBankVals₀
        (runRootMaster bot step
          (rootInput j₀ inPB inPT G r₀ remBankVals₀ scores₀ M_opt)))).bind fun out =>
        (convertRoot buyers G r₀ remBank₀ remBankVals₀ scores₀ M_opt out).map
          (OracleBridge.prependOutcome x₀ preGrants₀)

/-- **The dense root entrance is a genuine trial** with `C_w = 8 C_in`, as in
`OracleDenseLoop.denseRoot_spec`, with the root call of Part 5. -/
theorem denseRootMaster_spec (q_small : ℕ)
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {inPB inPT : Fin k ↪ Fin K}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart} {bankVals : Fin k → List ℝ}
    {scores : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k} {j₀ : ℕ} (r₀ : Fin k)
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k) (hk : k ≤ K) (hj₀ : 1 ≤ j₀)
    (hj₀H : j₀ ≤ GlobalComplexity.levelsH K)
    (hdense : 500 * GlobalComplexity.budgetA K j₀ < (G.numEdges : ℝ))
    (hsparse : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (j₀ - 1))
    (hent : TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (TrialValid (8 * innerCwM bot step ds) q_small V buyers inPB inPT G bank scores)
      (denseRootMaster bot step j₀ r₀ buyers inPB inPT G bank bankVals scores M₀) := by
  set C := innerCwM bot step ds with hCdef
  have hC4 := le_innerCwM_const bot step ds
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
  unfold denseRootMaster
  refine (SpecDep.of_spec (OracleBridge.tightenEntranceShortfall_spec (c_r := TK.c_r_trial)
    (C_ref := TK.C_ref_trial) (C_atom := 10) V r₀ buyers G bank bankVals scores M₀
    (by unfold TK.c_gap_trial; norm_num) (by norm_num) hent.bank_valid hent.bankVals_eq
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
        (r₀ := r₀) hK hK2 hk hj₀ hj₀H hdense hsparse hent.elementary hM hB hrv hpos hshort
      have henc := runRootMaster_spec bot step (le_innerCwM_bot bot step ds)
        (le_innerCwM_step bot step ds) (le_innerCwM_f1c bot step ds) hC4
        (le_innerCwM_h1 bot step ds) (rootVals V buyers remBank₀) j₀ _ hinpV rfl hj₀H
      have hspec := henc.to_spec (P := fun out => out.Sem C (rootVals V buyers remBank₀)
          (rootInput j₀ inPB inPT G r₀ remBankVals₀ scores₀ M_opt) ∧
          HeldBound C (rootInput j₀ inPB inPT G r₀ remBankVals₀ scores₀ M_opt) out)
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
            (postA := fun o m => o = .completion (completionCharts remBank₀ r₀ grants) M_fin ∧ m = 0)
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

section Master

variable (bot : EncBotCompleteRunner) (step : DenseStepPrelimAndHandOff)

open Classical in
/-- The genuine trial, as in `OracleDenseLoop.oracleRun`: the small runner below the cutoff `K_0`;
above it, the direct sparse runner when `|G| ≤ 500 A_H`, and otherwise the dense root at the
first level `j₀` with `500 A_{j₀} < |G|`. -/
noncomputable def oracleRunMaster (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    {n K k : ℕ} (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) : RWTree n (TrialOutcome k) :=
  if K < K_0_cutoff TK.C_star_trial then sm.run buyers inPB inPT G bank bankVals scores M₀
  else if hsp : (G.numEdges : ℝ) ≤
      500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) then
    ds.run buyers inPB inPT G bank bankVals scores M₀
  else if hk : 0 < k then
    denseRootMaster bot step
      (Nat.find (⟨_, not_le.mp hsp⟩ :
        ∃ j, 500 * GlobalComplexity.budgetA K j < (G.numEdges : ℝ)))
      ⟨0, hk⟩ buyers inPB inPT G bank bankVals scores M₀
  else .pure (.completion (fun _ => Chart.empty) (Equiv.refl _))

theorem oracleRunMaster_spec (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    {n K k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) (hk2 : 2 ≤ k) (hkK : k ≤ K)
    (hK2 : K_0_cutoff TK.C_star_trial ≤ K → K < 2 * k)
    (hent : TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (TrialValid (8 * innerCwM bot step ds) sm.q_small V buyers inPB inPT G bank scores)
      (oracleRunMaster bot step sm ds buyers inPB inPT G bank bankVals scores M₀) := by
  classical
  unfold oracleRunMaster
  by_cases hK : K < K_0_cutoff TK.C_star_trial
  · simp only [hK, ↓reduceIte]
    exact sm.spec _ V buyers inPB inPT G bank bankVals scores M₀ hK hk2 hkK hent
  · simp only [hK, ↓reduceIte]
    have hK' : K_0_cutoff TK.C_star_trial ≤ K := not_lt.mp hK
    by_cases hsp : (G.numEdges : ℝ) ≤
        500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)
    · simp only [hsp, ↓reduceDIte]
      have hC : ds.C_w_ds ≤ 8 * innerCwM bot step ds := by
        have h1 := le_innerCwM_ds bot step ds
        have h2 := le_innerCwM_const bot step ds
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
      exact denseRootMaster_spec bot step ds sm.q_small ⟨0, hk0⟩ hK' (hK2 hK') hkK hpos hle
        hspec hprev hent

/-- **The genuine trial oracle** from given last-scale runners and the two callbacks, with
`C_star = 100000`, `c_ord = 1/2000`, `c_sp = 1/64`, `c_r = 84`, `c_gap = 19000`, `C_ref = 4`,
`C_atom = 10` and `C_w = 8 C_in`. -/
noncomputable def assembleMasterTrialOracleWith (sm : SmallSubtreeRunner)
    (ds : DirectSparseRunner) : GenuineTrialOracle where
  C_star := TK.C_star_trial
  C_w := 8 * innerCwM bot step ds
  c_ord := TK.c_ord_trial
  c_sp := TK.c_sp_trial
  q_small := sm.q_small
  c_r := TK.c_r_trial
  c_gap := TK.c_gap_trial
  C_ref := TK.C_ref_trial
  C_atom := 10
  C_star_pos := by unfold TK.C_star_trial; norm_num
  C_w_pos := by
    have := le_innerCwM_const bot step ds
    linarith
  c_ord_pos := TK.c_ord_trial_pos
  c_sp_pos := TK.c_sp_trial_pos
  c_sp_le_one := by unfold TK.c_sp_trial; norm_num
  run := fun buyers inPB inPT G bank bankVals scores M₀ =>
    oracleRunMaster bot step sm ds buyers inPB inPT G bank bankVals scores M₀
  spec := fun V buyers inPB inPT G bank bankVals scores M₀ hk2 hkK hK2 hbank hbvals hpos helem
      hM hshort =>
    oracleRunMaster_spec bot step sm ds V buyers inPB inPT G bank bankVals scores M₀ hk2 hkK
      hK2 ⟨hbank, hbvals, hpos, helem, hM, hshort⟩

/-- **The genuine trial oracle** from the two callbacks, with the last-scale runners of
`OracleLastRunners`. -/
noncomputable def assembleMasterTrialOracle : GenuineTrialOracle :=
  assembleMasterTrialOracleWith bot step OracleLastRunners.smallSubtreeRunner
    OracleLastRunners.directSparseRunner

end Master

/-! ## Part 7: The cubic upper bound -/

section Cubic

variable (bot : EncBotCompleteRunner) (step : DenseStepPrelimAndHandOff)

@[simp]
lemma c_r_assembleMasterTrialOracle : (assembleMasterTrialOracle bot step).c_r = 84 := by
  show TrialToolkit.TK.c_r_trial = 84
  unfold TrialToolkit.TK.c_r_trial
  rfl

@[simp]
lemma c_gap_assembleMasterTrialOracle : (assembleMasterTrialOracle bot step).c_gap = 19000 := by
  show TrialToolkit.TK.c_gap_trial = 19000
  unfold TrialToolkit.TK.c_gap_trial
  rfl

@[simp]
lemma C_ref_assembleMasterTrialOracle : (assembleMasterTrialOracle bot step).C_ref = 4 := rfl

@[simp]
lemma C_atom_assembleMasterTrialOracle : (assembleMasterTrialOracle bot step).C_atom = 10 := rfl

/-- The fractional-division margin exponent of the assembled oracle is
`b_0 = 84 + 19000 + 20 = 19104`. -/
@[simp]
lemma planBetaExp_assembleMasterTrialOracle :
    planBetaExp (assembleMasterTrialOracle bot step) = 19104 := by
  rw [planBetaExp, c_r_assembleMasterTrialOracle, c_gap_assembleMasterTrialOracle]

/-- `OracleDivision.physicalDivisionOracle`, retyped with the parameters that
`cubic_upper_bound_from_oracles` expects for the assembled trial oracle. -/
noncomputable def masterDivisionOracle :
    PhysicalDivisionOracle (assembleMasterTrialOracle bot step).c_r
      (planBetaExp (assembleMasterTrialOracle bot step))
      (assembleMasterTrialOracle bot step).C_ref (assembleMasterTrialOracle bot step).C_atom :=
  OracleMasterGlue.PhysicalDivisionOracle.congr (c_r_assembleMasterTrialOracle bot step).symm
    (planBetaExp_assembleMasterTrialOracle bot step).symm
    (C_ref_assembleMasterTrialOracle bot step).symm
    (C_atom_assembleMasterTrialOracle bot step).symm OracleDivision.physicalDivisionOracle

/-- **The `O(n^3)` upper bound from the two callbacks.** Given the enclosed call at the last scale
and the preliminary stage of a dense level with its hand-off, there is a constant `C` such that for
every `n ≥ 1` some Robertson–Webb protocol on `n` buyers runs within `C n^3` queries. -/
theorem cubic_upper_bound_of_callbacks
    (bot : EncBotCompleteRunner) (step : DenseStepPrelimAndHandOff) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ U : RWProtocol n, RunsWithinQueries U (C * n ^ 3) :=
  cubic_upper_bound_from_oracles (assembleMasterTrialOracle bot step)
    (masterDivisionOracle bot step)

end Cubic

end LeanCubic.UpperBound.OracleDenseMaster
