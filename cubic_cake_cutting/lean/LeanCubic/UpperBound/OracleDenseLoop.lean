import LeanCubic.UpperBound.OracleBridge
import LeanCubic.UpperBound.OracleDenseTypes

/-!
# The dense trial at levels `1 ≤ j ≤ H` and the genuine trial oracle

This module assembles the genuine trial of Proposition 3.2.1 from five callbacks:
`DensePrelimRunner` (Sections F.2 and G.1), `DenseAuditRunner` (Sections F.5, G.3 and G.4),
`EnclosedBottomBuilder` (Lemma C.5 at `j = H + 1`), `DirectSparseRunner` (a large phase with
`|G| ≤ 500 A_H`) and `SmallSubtreeRunner` (`K < K_0`).

1. `runOneLayoutLoop` runs up to `128^3` children of one layout, feeding each continuation into
   the next child, and stops by the rule recorded in `LayoutRecord.Valid`
   (`runOneLayoutLoop_spec`). After each continuation the reference buyer reads the tail once to
   record `vW`, so a layout costs at most `128^3 (w_{j+1} + 1)` queries, where
   `w_j = levelWorkBudget C_w K j`.
2. `levelStep` runs the preliminary stage, both layouts and the audit, and `runEnclosedLevel`
   recurses backward over the depth `H + 1 - j` (`runEnclosedLevel_spec`). The tail readings fit
   in the level budget once `C_w ≥ 128^4`, because `w_j ≥ C_w` at dense levels.
3. `denseRoot` tightens the entrance shortfall, runs the enclosed call at the root level `j₀` on
   `(0, 1]` of the remaining bank (lifted by `liftToChart`), turns its return into a trial outcome
   (`convertRoot`) and prepends the prefix grants (`denseRoot_spec`).
4. `assembleGenuineTrialOracle` dispatches on `K` and `|G|`, with `C_w = 8 C_in`. A
   continuation's chain is charged with `C_in` and scaled by `chain_scale`.

`EnclosedAccount` carries neither recorded values of its pre-grants nor a bound on its held chart.
So the preliminary stage and the audit also guarantee `HeldBound`: reading a stopped account costs
at most the level budget (`accountReadCost`), and its held chart has fewer than
`(1000 (k + 2))^{10}` pieces, which bounds the logical atoms of its refunds.
-/

namespace LeanCubic.UpperBound.OracleDenseLoop

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Query trees with a counter, and relabelled buyers -/

section TreeTools

variable {n : ℕ} {α : Type}

/-- Run `t` and also return the number of queries it used, starting the count at `c`. -/
def withCount : ℕ → RWTree n α → RWTree n (α × ℕ)
  | c, .pure x => .pure (x, c)
  | c, .eval i a b k => .eval i a b fun r => withCount (c + 1) (k r)
  | c, .cut i a t k => .cut i a t fun r => withCount (c + 1) (k r)

lemma withCount_specDep {V : Fin n → CakeValuation} {post : α → ℕ → Prop} {t : RWTree n α}
    (h : SpecDep V post t) :
    ∀ c, SpecDep V (fun p m => post p.1 m ∧ p.2 = c + m) (withCount c t) := by
  induction h with
  | pure hp => exact fun c => .pure ⟨hp, by simp⟩
  | eval ha hab hb _ ih =>
      exact fun c => .eval ha hab hb ((ih (c + 1)).mono fun p m h => ⟨h.1, by omega⟩)
  | cut ha ha1 ht0 ht1 _ ih =>
      exact fun c => .cut ha ha1 ht0 ht1 fun b h1 h2 h3 =>
        (ih b h1 h2 h3 (c + 1)).mono fun p m h => ⟨h.1, by omega⟩

/-- Run a tree on `m` buyers through the buyer map `f : Fin m → Fin n`. -/
def relabel {m : ℕ} (f : Fin m → Fin n) : RWTree m α → RWTree n α
  | .pure x => .pure x
  | .eval i a b k => .eval (f i) a b fun r => relabel f (k r)
  | .cut i a t k => .cut (f i) a t fun r => relabel f (k r)

lemma relabel_spec {m : ℕ} {V : Fin n → CakeValuation} (f : Fin m → Fin n) {post : α → Prop}
    {q : ℕ} {t : RWTree m α} (h : RWTree.Spec (fun i => V (f i)) post q t) :
    RWTree.Spec V post q (relabel f t) := by
  induction h with
  | pure hp => exact .pure hp
  | eval ha hab hb _ ih => exact .eval ha hab hb ih
  | cut ha ha1 ht0 ht1 _ ih => exact .cut ha ha1 ht0 ht1 ih

end TreeTools

/-! ## Part 2: The callbacks -/

section Callbacks

variable {n K k : ℕ}

/-- Queries needed to read an account at the genuine entrance: each pre-grant in every row that
still compares it, and each piece of the held chart (plus the endpoint `1`) in every row. -/
def accountReadCost (acct : EnclosedAccount k) : ℕ :=
  2 * (∑ e ∈ acct.G_div.edges, (acct.grants e.2).length) + 2 * k * (acct.E.length + 1)

/-- Appendix H.2 for a stopped account: reading it again costs no more than the level budget,
and its held chart has polynomially many pieces, so its refunds have polynomially many logical
atoms. Other outcomes carry no account. -/
def HeldBound (C_w : ℝ) (inp : EnclosedLevelInput n K k) :
    EnclosedLevelOutcome k → Prop
  | .earlyDivision acct _ =>
      (accountReadCost acct : ℝ) ≤ levelWorkBudget C_w K inp.j ∧
        acct.E.length + 1 ≤ (1000 * (k + 2)) ^ 10
  | _ => True

def PrelimHeldBound (C_w : ℝ) (inp : EnclosedLevelInput n K k) :
    PrelimOutcome n K k → Prop
  | .ready _ => True
  | .done out => HeldBound C_w inp out

end Callbacks

/-- The preliminary stage of a dense level `1 ≤ j ≤ H` (Sections F.2 and G.1). It uses at most
`30/64` of the level budget, and it either returns an outcome it has already verified or hands two
layouts to the loop. -/
structure DensePrelimRunner where
  C_w_prelim : ℝ
  C_w_prelim_pos : 0 < C_w_prelim
  run : ∀ {n K k : ℕ}, EnclosedLevelInput n K k → RWTree n (PrelimOutcome n K k)
  spec : ∀ (C_w : ℝ), C_w_prelim ≤ C_w →
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.Valid j₀ V → inp.j ≤ GlobalComplexity.levelsH K →
      SpecDep V (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp ∧ PrelimHeldBound C_w inp out) (run inp)

/-- The stopping-time audit of a dense level (Sections F.5, G.3 and G.4). It reads the two
stopped layouts and uses at most `30/64` of the level budget. -/
structure DenseAuditRunner where
  C_w_audit : ℝ
  C_w_audit_pos : 0 < C_w_audit
  run : ∀ {n K k : ℕ}, (inp : EnclosedLevelInput n K k) → DensePrelimState n K k →
    (Fin 2 → List (ChildStep n K k)) → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_audit ≤ C_w →
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
      (st : DensePrelimState n K k) (records : Fin 2 → List (ChildStep n K k)),
      inp.Valid j₀ V → st.Valid j₀ V inp →
      (∀ a : Fin 2, LayoutRecord.Valid C_w j₀ V inp (st.layout a).child (records a)) →
      SpecDep V (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Sem C_w V inp ∧ HeldBound C_w inp out) (run inp st records)

/-- An enclosed call at the last scale `j = H + 1` (Lemma C.5). -/
structure EnclosedBottomBuilder where
  C_w_bot : ℝ
  C_w_bot_pos : 0 < C_w_bot
  run : ∀ {n K k : ℕ}, EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_bot ≤ C_w →
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.j = GlobalComplexity.levelsH K + 1 → inp.Valid j₀ V →
      SpecDep V (fun out q => out.Valid C_w V inp q) (run inp)

/-- Validity of a trial outcome with the trial constants of this file
(`c_r = 84`, `c_gap = 19000`, `C_ref = 4`, `C_atom = 10`). -/
abbrev TrialValid (C_w : ℝ) (q_small : ℕ) {n K k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k))
    (bank : Chart) (scores : Fin k → Fin k → ℝ) : TrialOutcome k → ℕ → Prop :=
  TrialOutcome.Valid TK.C_star_trial C_w TK.c_ord_trial TK.c_sp_trial q_small TK.c_r_trial
    TK.c_gap_trial TK.C_ref_trial 10 V buyers inPB inPT G bank scores

/-- The entrance hypotheses of `GenuineTrialOracle.spec` that concern the bank and the table. -/
structure TrialEntrance {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) : Prop where
  bank_valid : bank.Valid
  bankVals_eq : ∀ a : Fin k, bankVals a =
    bank.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))
  bank_pos : ∀ a : Fin k, 0 < (V (buyers a)).val bank.toSet
  elementary : G.IsElementary
  matching : G.IsPerfectMatching M₀
  shortfall : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤ tauParam k * (V (buyers a)).val bank.toSet

/-- A large-phase trial whose graph is already sparse, `|G| ≤ 500 A_H`, entering directly at the
last scale (Lemma C.5). -/
structure DirectSparseRunner where
  C_w_ds : ℝ
  C_w_ds_pos : 0 < C_w_ds
  run : ∀ {n K k : ℕ}, (Fin k ↪ Fin n) → (Fin k ↪ Fin K) → (Fin k ↪ Fin K) →
    BipOpenGraph (Fin k) (Fin k) → Chart → (Fin k → List ℝ) → (Fin k → Fin k → ℝ) →
    (Fin k ≃ Fin k) → RWTree n (TrialOutcome k)
  spec : ∀ (C_w : ℝ), C_w_ds ≤ C_w → ∀ (q_small : ℕ) {n K k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k))
    (bank : Chart) (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k),
    K_0_cutoff TK.C_star_trial ≤ K → K < 2 * k → k ≤ K →
    (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) →
    TrialEntrance V buyers G bank bankVals scores M₀ →
    SpecDep V (TrialValid C_w q_small V buyers inPB inPT G bank scores)
      (run buyers inPB inPT G bank bankVals scores M₀)

/-- A trial in a phase below the population cutoff `K_0`, within `q_small` queries. -/
structure SmallSubtreeRunner where
  q_small : ℕ
  run : ∀ {n K k : ℕ}, (Fin k ↪ Fin n) → (Fin k ↪ Fin K) → (Fin k ↪ Fin K) →
    BipOpenGraph (Fin k) (Fin k) → Chart → (Fin k → List ℝ) → (Fin k → Fin k → ℝ) →
    (Fin k ≃ Fin k) → RWTree n (TrialOutcome k)
  spec : ∀ (C_w : ℝ) {n K k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k))
    (bank : Chart) (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k),
    K < K_0_cutoff TK.C_star_trial → 2 ≤ k → k ≤ K →
    TrialEntrance V buyers G bank bankVals scores M₀ →
    SpecDep V (TrialValid C_w q_small V buyers inPB inPT G bank scores)
      (run buyers inPB inPT G bank bankVals scores M₀)

/-! ## Part 3: Facts about graphs and budgets used by the loop -/

section GraphFacts

lemma embedToPhase_titleDeg {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) (l : Fin u) :
    (embedToPhase inPB inPT G).titleDeg (inPT l) = G.titleDeg l := by
  unfold BipOpenGraph.titleDeg
  rw [← Finset.card_map inPB]
  congr 1
  ext i
  simp only [BipOpenGraph.mem_readers, Finset.mem_map, embedToPhase]
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    simp only [Function.Embedding.coe_prodMap, Prod.map_apply, Prod.mk.injEq] at heq
    obtain ⟨rfl, hb⟩ := heq
    rw [inPT.injective hb] at hab
    exact ⟨a, by simpa using hab, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(a, l), by simpa using ha, rfl⟩

lemma isLevelStopStep_of_titleDeg {K j : ℕ} {G₁ G₂ : BipOpenGraph (Fin K) (Fin K)} (l : Fin K)
    (h₁ : GlobalComplexity.cutoffD K j ≤ G₁.titleDeg l)
    (h₂ : G₂.titleDeg l < GlobalComplexity.cutoffD K j) : IsLevelStopStep K j G₁ G₂ :=
  Or.inl ⟨l, h₁, h₂⟩

lemma isLevelStopStep_of_numEdges {K j : ℕ} {G₁ G₂ : BipOpenGraph (Fin K) (Fin K)}
    (h₁ : 500 * GlobalComplexity.budgetA K j < (G₁.numEdges : ℝ))
    (h₂ : (G₂.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K j) : IsLevelStopStep K j G₁ G₂ :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, h₂⟩)))

lemma budgetA_succ_le (K j : ℕ) :
    GlobalComplexity.budgetA K (j + 1) ≤ GlobalComplexity.budgetA K j := by
  unfold GlobalComplexity.budgetA
  rw [GlobalComplexity.scaleT_succ]
  have h1 : (1 : ℝ) ≤ (GlobalComplexity.scaleT j : ℝ) := by
    exact_mod_cast GlobalComplexity.one_le_scaleT j
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

lemma budgetA_anti (K : ℕ) {i j : ℕ} (hij : i ≤ j) :
    GlobalComplexity.budgetA K j ≤ GlobalComplexity.budgetA K i := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (budgetA_succ_le K _).trans ih

/-- At a dense level `j ≤ H` of a large phase the level budget is at least `C_w`. -/
lemma C_w_le_levelWorkBudget {C_w : ℝ} (hCw : 0 ≤ C_w) {K j : ℕ} (hK : 25600 ^ 50 ≤ K)
    (hj : j ≤ GlobalComplexity.levelsH K) : C_w ≤ levelWorkBudget C_w K j := by
  have hTH := scaleT_levelsH_le_of_cutoff hK
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
    have : 1 ≤ K := le_trans (by norm_num) hK
    exact_mod_cast this
  have hpow : (128 : ℝ) ^ (4 * (j - 1)) ≤ (K : ℝ) ^ 2 := by
    have h1 : (128 : ℝ) ^ (4 * (j - 1)) ≤ (128 : ℝ) ^ (5 * GlobalComplexity.levelsH K) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((128 : ℝ) ^ (5 * GlobalComplexity.levelsH K)) ≤ (K : ℝ) := by
      have : (GlobalComplexity.scaleT (GlobalComplexity.levelsH K) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast hTH
      simpa [GlobalComplexity.scaleT] using this
    nlinarith
  unfold levelWorkBudget
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hpow hCw

end GraphFacts

/-! ## Part 4: The retained-list loop of one layout -/

section Loop

variable {n K k : ℕ}

/-- The local stopping rule of a layout of the level-`j` call `inp` (Section 3.2(a), step 4):
the child did not continue, the returned graph is not elementary, a level-`j` structure changed,
or the list has lost `A_H` edges since the entrance of `inp`. -/
def StopsLayout (inp : EnclosedLevelInput n K k) (s : ChildStep n K k) : Prop :=
  ¬ s.IsContinued ∨ ¬ s.retGraph.IsElementary ∨
    IsLevelStopStep K inp.j (embedToPhase inp.inPB inp.inPT inp.G)
      (embedToPhase inp.inPB inp.inPT s.retGraph) ∨
    GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) ≤
      (inp.G.numEdges : ℝ) - (s.retGraph.numEdges : ℝ)

/-- Entrance of the next child of a list: the continuation's tail, graph, matching and table, the
recorded reference value `vW'` of the tail, and a deficit bound read off the new table. -/
noncomputable def nextInput (cur : EnclosedLevelInput n K k) (tail : CakeSlot)
    (G' : BipOpenGraph (Fin k) (Fin k)) (M' : Fin k ≃ Fin k) (newA : Fin k → Fin k → ℝ)
    (vW' : ℝ) : EnclosedLevelInput n K k :=
  { cur with
    G := G'
    M₀ := M'
    W_slot := tail
    vW := vW'
    A_mod := newA
    c0_bound := fun a => ∑ b, max 0 (newA a (M' a) - newA a b) }

open Classical in
/-- Run the children of one layout from the entrance `cur`, with room for `f` more children. After
each continuation the reference buyer reads the tail once. -/
noncomputable def loopFrom (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    (inp : EnclosedLevelInput n K k) :
    ℕ → EnclosedLevelInput n K k → RWTree n (List (ChildStep n K k))
  | 0, _ => .pure []
  | f + 1, cur =>
      (withCount 0 (child cur)).bind fun p =>
        if StopsLayout inp ⟨cur, p.1, p.2⟩ ∨ f = 0 then .pure [⟨cur, p.1, p.2⟩] else
        match p.1 with
        | .continued _ tail G' M' newA =>
            (RWTree.askEval (cur.buyers cur.r_ref) tail.leftEnd tail.rightEnd).bind fun vW' =>
              (loopFrom child inp f (nextInput cur tail G' M' newA vW')).map
                fun L => ⟨cur, p.1, p.2⟩ :: L
        | _ => .pure [⟨cur, p.1, p.2⟩]

/-- One layout of the level-`j` call `inp`: up to `128^3` children starting at `start`. -/
noncomputable def runOneLayoutLoop
    (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    (inp start : EnclosedLevelInput n K k) : RWTree n (List (ChildStep n K k)) :=
  loopFrom child inp (128 ^ 3) start

/-- What every child entrance of a layout of `inp` satisfies. -/
structure LoopInv (j₀ : ℕ) (V : Fin n → CakeValuation) (inp cur : EnclosedLevelInput n K k) :
    Prop where
  valid : cur.Valid j₀ V
  j_eq : cur.j = inp.j + 1
  buyers_eq : cur.buyers = inp.buyers
  inPB_eq : cur.inPB = inp.inPB
  inPT_eq : cur.inPT = inp.inPT
  G_sub : cur.G.edges ⊆ inp.G.edges
  depot_deg : GlobalComplexity.cutoffD K inp.j ≤ inp.G.titleDeg cur.depot

lemma activeEdges_nextInput_subset (cur : EnclosedLevelInput n K k) (tail : CakeSlot)
    {G' : BipOpenGraph (Fin k) (Fin k)} (M' : Fin k ≃ Fin k) (newA : Fin k → Fin k → ℝ)
    (vW' : ℝ) (hsub : G'.edges ⊆ cur.G.edges) :
    (nextInput cur tail G' M' newA vW').activeEdges ⊆ cur.activeEdges := by
  classical
  intro e he
  unfold EnclosedLevelInput.activeEdges at he ⊢
  rw [Finset.mem_filter] at he ⊢
  refine ⟨hsub he.1, fun hpriv => he.2 fun a b ha hb => hpriv a b (hsub ha) (hsub hb)⟩

/-- The next entrance of a list is again a valid child entrance, unless the layout stopped. -/
lemma loopInv_next {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp cur : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hI : LoopInv j₀ V inp cur)
    {grants : Fin k → List CakeSlot} {tail : CakeSlot} {G' : BipOpenGraph (Fin k) (Fin k)}
    {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ} {q : ℕ}
    (hsem : (EnclosedLevelOutcome.continued grants tail G' M' newA).Sem C_w V cur)
    (hstop : ¬ StopsLayout inp ⟨cur, .continued grants tail G' M' newA, q⟩) :
    LoopInv j₀ V inp (nextInput cur tail G' M' newA
      ((V (cur.buyers cur.r_ref)).val (Set.Icc tail.leftEnd tail.rightEnd))) := by
  have hc := hI.valid
  have hsem' := hsem
  obtain ⟨-, hpos, hsub, -, hM', -, -, -, -⟩ := hsem'
  simp only [StopsLayout, not_or, not_not] at hstop
  obtain ⟨-, helem, hlvl, -⟩ := hstop
  change ¬ IsLevelStopStep K inp.j (embedToPhase inp.inPB inp.inPT inp.G)
    (embedToPhase inp.inPB inp.inPT G') at hlvl
  change G'.IsElementary at helem
  have hreader : cur.reader cur.r_ref = cur.buyers cur.r_ref := by
    simp [EnclosedLevelInput.reader, hc.ref_rep]
  have htail : (V (cur.buyers cur.r_ref)).val (Set.Icc tail.leftEnd tail.rightEnd) =
      cur.mval V cur.r_ref tail.toSet := by
    rw [EnclosedLevelInput.mval, hreader, CakeSlot.toSet,
      LastScale.val_Ioc_eq_val_Icc _ tail.hLe]
  have hG'sub : G'.edges ⊆ inp.G.edges := hsub.trans hI.G_sub
  refine ⟨?_, hI.j_eq, hI.buyers_eq, hI.inPB_eq, hI.inPT_eq, hG'sub, hI.depot_deg⟩
  exact {
    K_cutoff := hc.K_cutoff
    K_lt := hc.K_lt
    k_le := hc.k_le
    j₀_pos := hc.j₀_pos
    j₀_le := hc.j₀_le
    j_le := hc.j_le
    dense := fun _ => by
      change 500 * GlobalComplexity.budgetA K cur.j < (G'.numEdges : ℝ)
      have hN := hinp.dense hdense
      have hge : 500 * GlobalComplexity.budgetA K inp.j < (G'.numEdges : ℝ) := by
        by_contra hle
        exact hlvl (isLevelStopStep_of_numEdges (by simpa using hN)
          (by simpa using (not_lt.mp hle)))
      rw [hI.j_eq]
      linarith [budgetA_succ_le K inp.j]
    elementary := helem
    matching := hM'
    rep_cls := hc.rep_cls
    ref_rep := hc.ref_rep
    vW_pos := by
      change 0 < (V (cur.buyers cur.r_ref)).val (Set.Icc tail.leftEnd tail.rightEnd)
      rw [htail]
      exact hpos cur.r_ref
    vW_eq := by
      change (V (cur.buyers cur.r_ref)).val (Set.Icc tail.leftEnd tail.rightEnd) =
        (V (cur.buyers cur.r_ref)).val tail.toSet
      rw [CakeSlot.toSet, LastScale.val_Ioc_eq_val_Icc _ tail.hLe]
    mval_pos := hpos
    c0_nonneg := fun a => by
      change 0 ≤ ∑ b, max 0 (newA a (M' a) - newA a b)
      exact Finset.sum_nonneg fun b _ => le_max_left _ _
    c0_deficit := fun a b _ => by
      change newA a (M' a) - newA a b ≤ ∑ b', max 0 (newA a (M' a) - newA a b')
      exact (le_max_right _ _).trans (Finset.single_le_sum
        (f := fun b' => max 0 (newA a (M' a) - newA a b')) (fun _ _ => le_max_left _ _)
        (Finset.mem_univ b))
    entrance_shortfall := fun a =>
      EnclosedLevelOutcome.continued_next_entrance hc hsem a
    root_identity := hc.root_identity
    depot_private := fun hj => by
      refine ⟨fun a ha => (hc.depot_private hj).1 a (hsub ha), ?_⟩
      change GlobalComplexity.cutoffD K (cur.j - 1) ≤ G'.titleDeg cur.depot
      rw [hI.j_eq, Nat.add_sub_cancel]
      by_contra hlt
      refine hlvl (isLevelStopStep_of_titleDeg (inp.inPT cur.depot) ?_ ?_)
      · rw [embedToPhase_titleDeg]; exact hI.depot_deg
      · rw [embedToPhase_titleDeg]; exact not_le.mp hlt
    audience := by
      refine le_trans ?_ hc.audience
      exact_mod_cast Finset.card_le_card
        (activeEdges_nextInput_subset cur tail M' newA _ hsub) }

/-- What the loop returns from the entrance `cur` with room for `f + 1` children. -/
def LoopPost (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp cur : EnclosedLevelInput n K k)
    (f : ℕ) (L : List (ChildStep n K k)) : Prop :=
  (∃ s rest, L = s :: rest ∧ s.input = cur) ∧
  (∀ i (h : i + 1 < L.length), L[i].Feeds L[i + 1]) ∧
  (∀ s ∈ L, s.input.Valid j₀ V ∧ s.out.Valid C_w V s.input s.queries) ∧
  L.length ≤ f + 1 ∧
  (L.length = f + 1 ∨ ∃ s ∈ L.getLast?, StopsLayout inp s)

lemma feeds_nextInput {cur : EnclosedLevelInput n K k} {grants : Fin k → List CakeSlot}
    {tail : CakeSlot} {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k}
    {newA : Fin k → Fin k → ℝ} {q : ℕ} {vW' : ℝ} {s₂ : ChildStep n K k}
    (h : s₂.input = nextInput cur tail G' M' newA vW') :
    ChildStep.Feeds ⟨cur, .continued grants tail G' M' newA, q⟩ s₂ := by
  simp only [ChildStep.Feeds, h]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩

/-- **Loop specification.** From a valid child entrance, the loop returns a chained list of valid
child steps that stopped by the layout's rule or filled its room, using at most
`(f + 1) (w + 1)` queries, where `w` bounds each child. -/
theorem loopFrom_spec {C_w : ℝ} (hCw : 0 ≤ C_w) {j₀ : ℕ} {V : Fin n → CakeValuation}
    (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hchild : ∀ c : EnclosedLevelInput n K k, c.j = inp.j + 1 → c.Valid j₀ V →
      SpecDep V (fun out q => out.Valid C_w V c q) (child c)) :
    ∀ (f : ℕ) (cur : EnclosedLevelInput n K k), LoopInv j₀ V inp cur →
      SpecDep V (fun L m => LoopPost C_w j₀ V inp cur f L ∧
        (m : ℝ) ≤ ((f : ℝ) + 1) * (levelWorkBudget C_w K (inp.j + 1) + 1))
        (loopFrom child inp (f + 1) cur) := by
  classical
  have hw0 := levelWorkBudget_nonneg hCw K (inp.j + 1)
  intro f
  induction f with
  | zero =>
      intro cur hI
      unfold loopFrom
      refine (withCount_specDep (hchild cur hI.j_eq hI.valid) 0).bind ?_
      rintro ⟨out, q⟩ m₁ ⟨hv, hq⟩
      dsimp only at hv hq
      subst hq
      simp only [or_true, ↓reduceIte]
      refine .pure ⟨⟨⟨_, [], rfl, rfl⟩, fun i h => by simp at h, ?_, by simp, Or.inl rfl⟩, ?_⟩
      · intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact ⟨hI.valid, by simpa using hv⟩
      · have := hv.1
        rw [hI.j_eq] at this
        push_cast
        linarith
  | succ f ih =>
      intro cur hI
      unfold loopFrom
      refine (withCount_specDep (hchild cur hI.j_eq hI.valid) 0).bind ?_
      rintro ⟨out, q⟩ m₁ ⟨hv, hq⟩
      dsimp only at hv hq
      subst hq
      have hv' : out.Valid C_w V cur (0 + m₁) := by simpa using hv
      have hm₁ : (m₁ : ℝ) ≤ levelWorkBudget C_w K (inp.j + 1) := by
        have := hv.1; rw [hI.j_eq] at this; exact this
      have hfac : (0 : ℝ) ≤ (f : ℝ) + 1 := by positivity
      by_cases hst : StopsLayout inp ⟨cur, out, 0 + m₁⟩
      · simp only [hst, true_or, ↓reduceIte]
        refine .pure ⟨⟨⟨_, [], rfl, rfl⟩, fun i h => by simp at h, ?_, by simp,
          Or.inr ⟨_, by simp, hst⟩⟩, ?_⟩
        · intro s hs
          simp only [List.mem_singleton] at hs
          subst hs
          exact ⟨hI.valid, hv'⟩
        · push_cast
          nlinarith
      · have hf : f + 1 ≠ 0 := by omega
        simp only [hst, hf, or_self, ↓reduceIte]
        cases out with
        | continued grants tail G' M' newA =>
            dsimp only
            have hnext := loopInv_next hinp hdense hI hv'.2 hst
            refine SpecDep.eval tail.hLeft tail.hLe tail.hRight ?_
            refine (ih _ hnext).map fun L m ⟨⟨⟨s, rest, hL, hs⟩, hchain, hval, hlen, hstop⟩, hm⟩ => ?_
            refine ⟨⟨⟨_, L, rfl, rfl⟩, ?_, ?_, by simp; omega, ?_⟩, ?_⟩
            · intro i hi
              rcases i with _ | i
              · subst hL
                exact feeds_nextInput hs
              · simp only [List.getElem_cons_succ]
                exact hchain i (by simpa using hi)
            · intro s' hs'
              rcases List.mem_cons.mp hs' with rfl | hs'
              · exact ⟨hI.valid, hv'⟩
              · exact hval s' hs'
            · rcases hstop with hfull | ⟨s', hs', hst'⟩
              · left; simp [hfull]
              · right
                refine ⟨s', ?_, hst'⟩
                subst hL
                simpa [List.getLast?_cons_cons] using hs'
            · push_cast at hm ⊢
              nlinarith
        | completed grants M_fin =>
            exact absurd (Or.inl fun h => h) hst
        | earlyDivision acct kind =>
            exact absurd (Or.inl fun h => h) hst
        | discrepancy D i₁ i₂ =>
            exact absurd (Or.inl fun h => h) hst

/-- **Specification of one layout**: the loop's list is a valid layout record of `inp` started at
`start`, within `128^3 (w_{j+1} + 1)` queries. -/
theorem runOneLayoutLoop_spec {C_w : ℝ} (hCw : 0 ≤ C_w) {j₀ : ℕ} {V : Fin n → CakeValuation}
    (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hchild : ∀ c : EnclosedLevelInput n K k, c.j = inp.j + 1 → c.Valid j₀ V →
      SpecDep V (fun out q => out.Valid C_w V c q) (child c))
    {start : EnclosedLevelInput n K k} (hI : LoopInv j₀ V inp start) :
    SpecDep V (fun L m => LayoutRecord.Valid C_w j₀ V inp start L ∧
        (m : ℝ) ≤ 128 ^ 3 * (levelWorkBudget C_w K (inp.j + 1) + 1))
      (runOneLayoutLoop child inp start) := by
  have h := loopFrom_spec hCw child hinp hdense hchild (128 ^ 3 - 1) start hI
  unfold runOneLayoutLoop
  refine h.mono fun L m ⟨⟨hhead, hchain, hval, hlen, hstop⟩, hm⟩ => ⟨⟨hhead, hchain, hval,
    by simpa using hlen, ?_⟩, by norm_num at hm ⊢; linarith⟩
  rcases hstop with hfull | ⟨s, hs, hst⟩
  · left; simpa using hfull
  · right; exact ⟨s, hs, hst⟩

end Loop

/-! ## Part 5: One dense level, and the backward recursion over levels -/

section Level

variable {n K k : ℕ}

/-- A dense level-`j` call: the preliminary stage, the two layouts of up to `128^3` children at
level `j + 1`, and the audit. -/
noncomputable def levelStep (prelim : DensePrelimRunner) (audit : DenseAuditRunner)
    (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (prelim.run inp).bind fun po =>
    match po with
    | .done out => .pure out
    | .ready st =>
        (runOneLayoutLoop child inp (st.layout 0).child).bind fun L₀ =>
          (runOneLayoutLoop child inp (st.layout 1).child).bind fun L₁ =>
            audit.run inp st fun a => if a = 0 then L₀ else L₁

lemma loopInv_start {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hinp : inp.Valid j₀ V) {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) (a : Fin 2) :
    LoopInv j₀ V inp (st.layout a).child := by
  have hv := hst.child_valid a
  have hj := hst.child_j a
  obtain ⟨hb, hpb, hpt, hG⟩ := hst.child_frame a
  refine ⟨hv, hj, hb, hpb, hpt, by rw [hG], ?_⟩
  have h := (hv.depot_private (by rw [hj]; have := hinp.j₀_le; omega)).2
  rwa [hj, Nat.add_sub_cancel, hG] at h

lemma le_K_of_cutoff {K : ℕ} (hK : K_0_cutoff TK.C_star_trial ≤ K) : 25600 ^ 50 ≤ K :=
  le_trans TK.cutoff_25600_le_K_0_trial hK

/-- **One dense level.** With a child runner for level `j + 1`, the level-`j` call meets its
postcondition within the level budget `w_j`. Two layouts of `128^3` children use `1/64` of it,
the tail readings fit in `3/64` once `C_w ≥ 128^4`, and the preliminary stage and the audit use
`30/64` each (`levelWorkBudget_split`). -/
theorem levelStep_spec (prelim : DensePrelimRunner) (audit : DenseAuditRunner) {C_w : ℝ}
    (hCp : prelim.C_w_prelim ≤ C_w) (hCa : audit.C_w_audit ≤ C_w) (hCw : 128 ^ 4 ≤ C_w)
    {j₀ : ℕ} {V : Fin n → CakeValuation}
    (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hchild : ∀ c : EnclosedLevelInput n K k, c.j = inp.j + 1 → c.Valid j₀ V →
      SpecDep V (fun out q => out.Valid C_w V c q) (child c)) :
    SpecDep V (fun out q => out.Valid C_w V inp q ∧ HeldBound C_w inp out)
      (levelStep prelim audit child inp) := by
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) hCw
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hLge : C_w ≤ levelWorkBudget C_w K inp.j :=
    C_w_le_levelWorkBudget hCw0 (le_K_of_cutoff hinp.K_cutoff) hdense
  have hsplit := levelWorkBudget_split C_w K hj1
  unfold levelStep
  refine (prelim.spec C_w hCp V j₀ inp hinp hdense).bind ?_
  rintro po m₁ ⟨hm₁, hpo, hheld⟩
  cases po with
  | done out =>
      refine .pure ⟨⟨?_, hpo⟩, hheld⟩
      simp only [add_zero]
      linarith
  | ready st =>
      have hst : st.Valid j₀ V inp := hpo
      refine (runOneLayoutLoop_spec hCw0 child hinp hdense hchild
        (loopInv_start hinp hst 0)).bind ?_
      rintro L₀ m₂ ⟨hL₀, hm₂⟩
      refine (runOneLayoutLoop_spec hCw0 child hinp hdense hchild
        (loopInv_start hinp hst 1)).bind ?_
      rintro L₁ m₃ ⟨hL₁, hm₃⟩
      have hrec : ∀ a : Fin 2, LayoutRecord.Valid C_w j₀ V inp (st.layout a).child
          (if a = 0 then L₀ else L₁) := by
        intro a
        fin_cases a
        · simpa using hL₀
        · simpa using hL₁
      refine (audit.spec C_w hCa V j₀ inp st _ hinp hst hrec).mono ?_
      rintro out m₄ ⟨hm₄, hsem, hheld'⟩
      refine ⟨⟨?_, hsem⟩, hheld'⟩
      push_cast
      nlinarith

/-- The enclosed call at depth `d = H + 1 - j`: the bottom builder at `d = 0`, and otherwise one
dense level whose children run at depth `d - 1`. -/
noncomputable def runDepth (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) :
    ℕ → ∀ {n K k : ℕ}, EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k)
  | 0 => fun inp => bot.run inp
  | d + 1 => fun inp => levelStep prelim audit (fun c => runDepth bot prelim audit d c) inp

end Level

/-- **The enclosed level-`j` call** for `1 ≤ j ≤ H + 1`. -/
noncomputable def runEnclosedLevel (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) {n K k : ℕ} (inp : EnclosedLevelInput n K k) :
    RWTree n (EnclosedLevelOutcome k) :=
  runDepth bot prelim audit (GlobalComplexity.levelsH K + 1 - inp.j) inp

/-- The constants that every callback accepts, and `128^4` for the tail readings of the lists. -/
noncomputable def innerCw (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) (ds : DirectSparseRunner) : ℝ :=
  max (max prelim.C_w_prelim audit.C_w_audit) (max (max bot.C_w_bot ds.C_w_ds) (128 ^ 4))

theorem runDepth_spec (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) {C_w : ℝ} (hCb : bot.C_w_bot ≤ C_w)
    (hCp : prelim.C_w_prelim ≤ C_w) (hCa : audit.C_w_audit ≤ C_w) (hCw : 128 ^ 4 ≤ C_w) :
    ∀ (d : ℕ) {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k),
      inp.Valid j₀ V → GlobalComplexity.levelsH K + 1 - inp.j = d →
      SpecDep V (fun out q => out.Valid C_w V inp q ∧
          (inp.j ≤ GlobalComplexity.levelsH K → HeldBound C_w inp out))
        (runDepth bot prelim audit d inp) := by
  intro d
  induction d with
  | zero =>
      intro n K k V j₀ inp hinp hd
      have hj : inp.j = GlobalComplexity.levelsH K + 1 := by have := hinp.j_le; omega
      exact (bot.spec C_w hCb V j₀ inp hj hinp).mono fun out q h =>
        ⟨h, fun hle => absurd hle (by omega)⟩
  | succ d ih =>
      intro n K k V j₀ inp hinp hd
      have hdense : inp.j ≤ GlobalComplexity.levelsH K := by omega
      exact (levelStep_spec prelim audit hCp hCa hCw _ hinp hdense fun c hc hcv =>
        (ih V j₀ c hcv (by omega)).mono fun out q h => h.1).mono fun out q h =>
          ⟨h.1, fun _ => h.2⟩

theorem runEnclosedLevel_spec (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) {C_w : ℝ} (hCb : bot.C_w_bot ≤ C_w)
    (hCp : prelim.C_w_prelim ≤ C_w) (hCa : audit.C_w_audit ≤ C_w) (hCw : 128 ^ 4 ≤ C_w)
    {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) :
    SpecDep V (fun out q => out.Valid C_w V inp q ∧
        (inp.j ≤ GlobalComplexity.levelsH K → HeldBound C_w inp out))
      (runEnclosedLevel bot prelim audit inp) :=
  runDepth_spec bot prelim audit hCb hCp hCa hCw _ V j₀ inp hinp rfl

/-- The enclosed call packaged as a level-`j` runner, for every `j`. -/
noncomputable def enclosedLevelRunner (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) {C_w : ℝ} (hCb : bot.C_w_bot ≤ C_w)
    (hCp : prelim.C_w_prelim ≤ C_w) (hCa : audit.C_w_audit ≤ C_w) (hCw : 128 ^ 4 ≤ C_w)
    (j : ℕ) : EnclosedLevelRunner C_w j where
  run := fun inp => runEnclosedLevel bot prelim audit inp
  spec := fun V j₀ inp _ hinp =>
    (runEnclosedLevel_spec bot prelim audit hCb hCp hCa hCw V j₀ inp hinp).mono
      fun _ _ h => h.1

/-! ## Part 6: Pieces of the unit slot as physical charts -/

section UnitCharts

/-- The working slot `(0, 1]` of the genuine entrance. -/
def unitSlot : CakeSlot := ⟨0, 1, le_rfl, zero_le_one, le_rfl⟩

lemma unitSlot_toSet : unitSlot.toSet = Ioc 0 1 := rfl

/-- The half-open unit chart `⋃ [a, b)` of a list of pieces. -/
noncomputable abbrev unitChart (L : List CakeSlot) : Chart := TK.slotsToValidChart L

/-- The same chart with the endpoint `1` appended. -/
noncomputable abbrev unitChartOne (L : List CakeSlot) : Chart :=
  TK.appendPointOne (TK.slotsToValidChart L)

variable {L L₁ L₂ : List CakeSlot}

lemma unitChart_valid (hpw : L.Pairwise fun S T => Disjoint S.toSet T.toSet) :
    (unitChart L).Valid :=
  TK.slotsToValidChart_valid hpw

lemma unitChartOne_valid (hpw : L.Pairwise fun S T => Disjoint S.toSet T.toSet) :
    (unitChartOne L).Valid :=
  TK.appendPointOne_valid (TK.slotsToValidChart_valid hpw) (TK.slotsToValidChart_subset_Ico L)

lemma unitChart_segs_length (L : List CakeSlot) : (unitChart L).segs.length ≤ L.length := by
  simp only [TK.slotsToValidChart, List.length_map, (TK.perm_sortSlots _).length_eq]
  exact List.length_filter_le _ _

lemma unitChartOne_segs_length (L : List CakeSlot) :
    (unitChartOne L).segs.length = (unitChart L).segs.length + 1 := by
  simp [TK.appendPointOne]

lemma one_not_mem_unitChart (L : List CakeSlot) : (1 : ℝ) ∉ (unitChart L).toSet :=
  fun h => lt_irrefl _ (TK.slotsToValidChart_subset_Ico L h).2

lemma unitChart_disjoint (h : Disjoint (TK.slotListSet L₁) (TK.slotListSet L₂)) :
    Disjoint (unitChart L₁).toSet (unitChart L₂).toSet := by
  rw [TK.slotsToValidChart_toSet, TK.slotsToValidChart_toSet, Set.disjoint_iUnion₂_left]
  intro S hS
  rw [Set.disjoint_iUnion₂_right]
  intro T hT
  exact TK.slotToChart_disjoint (Set.disjoint_left.mpr fun x hx1 hx2 =>
    Set.disjoint_left.mp h (Set.mem_iUnion₂.mpr ⟨S, hS, hx1⟩) (Set.mem_iUnion₂.mpr ⟨T, hT, hx2⟩))

lemma unitChart_disjoint_one (h : Disjoint (TK.slotListSet L₁) (TK.slotListSet L₂)) :
    Disjoint (unitChart L₁).toSet (unitChartOne L₂).toSet := by
  rw [TK.appendPointOne_toSet]
  exact Disjoint.union_right (unitChart_disjoint h)
    (Set.disjoint_singleton_right.mpr (one_not_mem_unitChart L₁))

lemma val_unitChart (v : CakeValuation) (hpw : L.Pairwise fun S T => Disjoint S.toSet T.toSet) :
    v.val (unitChart L).toSet = v.val (TK.slotListSet L) :=
  TK.slotsToValidChart_val v hpw

lemma val_unitChartOne (v : CakeValuation)
    (hpw : L.Pairwise fun S T => Disjoint S.toSet T.toSet) :
    v.val (unitChartOne L).toSet = v.val (TK.slotListSet L) := by
  rw [TK.appendPointOne_val v (TK.slotsToValidChart_subset_Ico L)]
  exact TK.slotsToValidChart_val v hpw

lemma iUnion_slotToChart_list (h : TK.slotListSet L = Ioc 0 1) :
    (⋃ S ∈ L, (TK.slotToChart S).toSet) = Ico 0 1 := by
  have h' : (⋃ i : Fin L.length, (L.get i).toSet) = Ioc 0 1 := by
    rw [← h]
    ext x
    simp only [Set.mem_iUnion, TK.slotListSet, List.mem_iff_get, exists_prop]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨_, ⟨i, rfl⟩, hi⟩
    · rintro ⟨S, ⟨i, rfl⟩, hi⟩; exact ⟨i, hi⟩
  rw [← TK.iUnion_slotToChart_eq_Ico_of_iUnion_eq_Ioc (fun i => L.get i) h']
  ext x
  simp only [Set.mem_iUnion, List.mem_iff_get, exists_prop]
  constructor
  · rintro ⟨S, ⟨i, rfl⟩, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨_, ⟨i, rfl⟩, hi⟩

/-- The pieces of a cover of `(0, 1]`, as half-open unit charts plus the endpoint `1`, cover
`[0, 1]`. -/
lemma unit_cover {k : ℕ} {grants : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : SlotCover unitSlot grants rest) :
    (⋃ b, (unitChart (grants b)).toSet) ∪ (unitChartOne rest).toSet = Icc 0 1 := by
  set L := rest ++ (List.finRange k).flatMap grants with hLdef
  have hL : TK.slotListSet L = Ioc 0 1 := by
    rw [← unitSlot_toSet, ← h.cover]
    ext x
    simp only [L, TK.slotListSet, Set.mem_iUnion, List.mem_append, List.mem_flatMap,
      List.mem_finRange, true_and, Set.mem_union, exists_prop]
    constructor
    · rintro ⟨S, hS | ⟨b, hb⟩, hx⟩
      · exact Or.inr ⟨S, hS, hx⟩
      · exact Or.inl ⟨b, S, hb, hx⟩
    · rintro (⟨b, S, hb, hx⟩ | ⟨S, hS, hx⟩)
      · exact ⟨S, Or.inr ⟨b, hb⟩, hx⟩
      · exact ⟨S, Or.inl hS, hx⟩
  have hU := iUnion_slotToChart_list hL
  rw [TK.appendPointOne_toSet, ← Set.Ico_union_right zero_le_one, ← hU]
  ext x
  simp only [L, TK.slotsToValidChart_toSet, Set.mem_iUnion, Set.mem_union, List.mem_append,
    List.mem_flatMap, List.mem_finRange, true_and, exists_prop, Set.mem_singleton_iff]
  constructor
  · rintro (⟨b, S, hb, hx⟩ | ⟨S, hS, hx⟩ | h1)
    · exact Or.inl ⟨S, Or.inr ⟨b, hb⟩, hx⟩
    · exact Or.inl ⟨S, Or.inl hS, hx⟩
    · exact Or.inr h1
  · rintro (⟨S, hS | ⟨b, hb⟩, hx⟩ | h1)
    · exact Or.inr (Or.inl ⟨S, hS, hx⟩)
    · exact Or.inl ⟨b, S, hb, hx⟩
    · exact Or.inr (Or.inr h1)

/-- **Physical pieces.** Restricted to a valid bank `B`, a cover of `(0, 1]` by grants and a rest
becomes a partition of `B` into valid charts. -/
theorem phys_partition {k : ℕ} {B : Chart} (hB : B.Valid) {grants : Fin k → List CakeSlot}
    {rest : List CakeSlot} (h : SlotCover unitSlot grants rest) :
    (∀ b, (TK.restrictChart B (unitChart (grants b))).Valid) ∧
    (TK.restrictChart B (unitChartOne rest)).Valid ∧
    (Pairwise fun b₁ b₂ => Disjoint (TK.restrictChart B (unitChart (grants b₁))).toSet
      (TK.restrictChart B (unitChart (grants b₂))).toSet) ∧
    (∀ b, Disjoint (TK.restrictChart B (unitChart (grants b))).toSet
      (TK.restrictChart B (unitChartOne rest)).toSet) ∧
    (⋃ b, (TK.restrictChart B (unitChart (grants b))).toSet) ∪
      (TK.restrictChart B (unitChartOne rest)).toSet = B.toSet := by
  refine ⟨fun b => TK.restrictChart_valid hB (unitChart_valid (h.grants_pw b)),
    TK.restrictChart_valid hB (unitChartOne_valid h.rest_pw), fun b₁ b₂ hne => ?_,
    fun b => ?_, ?_⟩
  · dsimp only
    rw [TK.restrictChart_toSet, TK.restrictChart_toSet]
    exact (unitChart_disjoint (h.grants_disj hne)).mono Set.inter_subset_right
      Set.inter_subset_right
  · rw [TK.restrictChart_toSet, TK.restrictChart_toSet]
    exact (unitChart_disjoint_one (h.grants_rest_disj b)).mono Set.inter_subset_right
      Set.inter_subset_right
  · simp_rw [TK.restrictChart_toSet]
    rw [← Set.inter_iUnion, ← Set.inter_union_distrib_left, unit_cover h]
    exact Set.inter_eq_left.mpr hB.subset_cake

lemma val_phys (v : CakeValuation) (B : Chart)
    (hpw : L.Pairwise fun S T => Disjoint S.toSet T.toSet) :
    v.val (TK.restrictChart B (unitChart L)).toSet =
      (TK.restrictValuation v B).val (TK.slotListSet L) := by
  rw [TK.restrictChart_val, val_unitChart _ hpw]

lemma val_physOne (v : CakeValuation) (B : Chart)
    (hpw : L.Pairwise fun S T => Disjoint S.toSet T.toSet) :
    v.val (TK.restrictChart B (unitChartOne L)).toSet =
      (TK.restrictValuation v B).val (TK.slotListSet L) := by
  rw [TK.restrictChart_val, val_unitChartOne _ hpw]

lemma restrictChart_unitChartOne_toSet (B : Chart) (L : List CakeSlot) :
    (TK.restrictChart B (unitChartOne L)).toSet =
      (TK.restrictChart B (unitChart L)).toSet ∪ (TK.restrictChart B (unitChartOne [])).toSet := by
  simp only [TK.restrictChart_toSet, TK.appendPointOne_toSet, TK.slotsToValidChart_toSet,
    List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, Set.empty_union]
  rw [← Set.inter_union_distrib_left]

lemma val_inter_Ioc_eq_Icc (v : CakeValuation) (S : Set ℝ) (a b : ℝ) :
    v.val (S ∩ Ioc a b) = v.val (S ∩ Icc a b) := by
  apply le_antisymm
  · exact v.val_mono (Set.inter_subset_inter_right S Set.Ioc_subset_Icc_self)
  · calc v.val (S ∩ Icc a b) ≤ v.val (S ∩ Ioc a b ∪ {a}) := by
          apply v.val_mono
          rintro y ⟨hyS, hy1, hy2⟩
          rcases eq_or_lt_of_le hy1 with h | h
          · exact Or.inr h.symm
          · exact Or.inl ⟨hyS, h, hy2⟩
      _ ≤ v.val (S ∩ Ioc a b) + v.val {a} := MeasureTheory.measureReal_union_le _ _
      _ = v.val (S ∩ Ioc a b) := by rw [v.val_singleton, add_zero]

/-- On a valid bank, the working slot `(0, 1]` carries the whole bank. -/
lemma val_bank_unitSlot (v : CakeValuation) {B : Chart} (hB : B.Valid) :
    (TK.restrictValuation v B).val unitSlot.toSet = v.val B.toSet := by
  rw [TK.restrictValuation_val v B (CakeSlot.measurableSet _), unitSlot_toSet,
    val_inter_Ioc_eq_Icc, Set.inter_eq_left.mpr (show B.toSet ⊆ Icc 0 1 from hB.subset_cake)]

end UnitCharts

/-! ## Part 7: Reading the segments of a restricted chart -/

section Reading

/-- Read buyer `i`'s values of the segments of `restrictChart B ⟨segs⟩`, two queries per unit
segment, from the recorded values `wvals` of `B`. -/
noncomputable def readSegs {n : ℕ} (B : Chart) (i : Fin n) (wvals : List ℝ) :
    List ChartSeg → RWTree n (List ℝ)
  | [] => .pure []
  | s :: ss => (evalChartIntervalWithSegs B s i wvals).bind fun p =>
      (readSegs B i wvals ss).map fun l => p.2 ++ l

lemma restrictChart_cons_segs (B : Chart) (s : ChartSeg) (ss : List ChartSeg) :
    (TK.restrictChart B ⟨s :: ss⟩).segs = (B.restrict s).segs ++ (TK.restrictChart B ⟨ss⟩).segs := by
  simp [TK.restrictChart]

theorem readSegs_spec {n : ℕ} (V : Fin n → CakeValuation) {B : Chart} (hB : B.Valid) (i : Fin n)
    {wvals : List ℝ} (hw : wvals = B.segs.map (fun s => (V i).val (Set.Icc s.a s.b))) :
    ∀ segs : List ChartSeg, RWTree.Spec V
      (fun l => l = (TK.restrictChart B ⟨segs⟩).segs.map (fun s => (V i).val (Set.Icc s.a s.b)))
      (2 * segs.length) (readSegs B i wvals segs)
  | [] => .pure (by simp [TK.restrictChart])
  | s :: ss => by
      have h := (evalChartIntervalWithSegs_spec V B s i wvals hB hw).bind
        (q₂ := 2 * ss.length) (postB := fun l => l =
          (TK.restrictChart B ⟨s :: ss⟩).segs.map (fun s => (V i).val (Set.Icc s.a s.b)))
        (t₂ := fun p => (readSegs B i wvals ss).map fun l => p.2 ++ l) fun p hp =>
          OracleBridge.spec_map' (readSegs_spec V hB i hw ss) fun l hl => by
            rw [hl, hp.2, restrictChart_cons_segs, List.map_append]
            congr 1
            refine List.map_congr_left fun u hu => ?_
            exact u.val_toSet (V i) ((B.restrict_valid hB s).1 u hu).2.1
      refine h.mono_budget ?_
      simp only [List.length_cons]
      omega

/-- The sum of the segment values read on a valid restricted chart is its value. -/
lemma sum_read_eq_val (v : CakeValuation) {C : Chart} (hC : C.Valid) :
    (C.segs.map (fun s => v.val (Set.Icc s.a s.b))).sum = v.val C.toSet :=
  (hC.val_toSet_Icc v).symm

end Reading

/-! ## Part 8: The genuine entrance as an enclosed call -/

section Root

variable {n K k : ℕ}

/-- The genuine entrance at level `j₀`, on the working slot `(0, 1]` of the remaining bank, with
every row reading its own measure. Buyers are indexed by `Fin k`, and the tree is relabelled to
the outer buyers afterwards. The private depot is vacuous at the root. -/
noncomputable def rootInput (j₀ : ℕ) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (r₀ : Fin k) (remBankVals₀ : Fin k → List ℝ)
    (scores₀ : Fin k → Fin k → ℝ) (M_opt : Fin k ≃ Fin k) : EnclosedLevelInput k K k where
  j := j₀
  buyers := Function.Embedding.refl _
  inPB := inPB
  inPT := inPT
  G := G
  M₀ := M_opt
  W_slot := unitSlot
  r_ref := r₀
  vW := (remBankVals₀ r₀).sum
  depot := r₀
  numCls := k
  cls := id
  clsRep := id
  c0_bound := fun a => ∑ b, max 0 (scores₀ a (M_opt a) - scores₀ a b)
  A_mod := scores₀

/-- The measures of the genuine entrance: each buyer restricted to the remaining bank. -/
noncomputable def rootVals (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (B : Chart) :
    Fin k → CakeValuation :=
  fun a => TK.restrictValuation (V (buyers a)) B

lemma rootInput_mval {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {B : Chart} {j₀ : ℕ}
    {inPB inPT : Fin k ↪ Fin K} {G : BipOpenGraph (Fin k) (Fin k)} {r₀ : Fin k}
    {rv : Fin k → List ℝ} {scores₀ : Fin k → Fin k → ℝ} {M_opt : Fin k ≃ Fin k} (a : Fin k)
    (S : Set ℝ) :
    (rootInput j₀ inPB inPT G r₀ rv scores₀ M_opt).mval (rootVals V buyers B) a S =
      (TK.restrictValuation (V (buyers a)) B).val S := rfl

/-- **Validity of the genuine entrance.** The choice of `j₀` gives the density bound and the
audience bound, and the tightener gives the entrance tolerance `τ_0`. -/
theorem rootInput_valid {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {j₀ : ℕ}
    {inPB inPT : Fin k ↪ Fin K} {G : BipOpenGraph (Fin k) (Fin k)} {r₀ : Fin k} {B : Chart}
    {rv : Fin k → List ℝ} {scores₀ : Fin k → Fin k → ℝ} {M_opt : Fin k ≃ Fin k}
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k) (hk : k ≤ K)
    (hj₀ : 1 ≤ j₀) (hj₀H : j₀ ≤ GlobalComplexity.levelsH K)
    (hdense : 500 * GlobalComplexity.budgetA K j₀ < (G.numEdges : ℝ))
    (hsparse : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (j₀ - 1))
    (helem : G.IsElementary) (hM : G.IsPerfectMatching M_opt) (hB : B.Valid)
    (hrv : ∀ a, rv a = B.segs.map (fun s => (V (buyers a)).val (Icc s.a s.b)))
    (hpos : ∀ a, 0 < (V (buyers a)).val B.toSet)
    (hshort : ∀ a, G.rowShortfall scores₀ M_opt a ≤
      tau_0_tol TK.T_trial k * (V (buyers a)).val B.toSet) :
    (rootInput j₀ inPB inPT G r₀ rv scores₀ M_opt).Valid j₀ (rootVals V buyers B) where
  K_cutoff := hK
  K_lt := hK2
  k_le := hk
  j₀_pos := hj₀
  j₀_le := le_rfl
  j_le := by change j₀ ≤ _; omega
  dense := fun _ => hdense
  elementary := helem
  matching := hM
  rep_cls := fun _ => rfl
  ref_rep := rfl
  vW_pos := by
    change 0 < (rv r₀).sum
    rw [hrv, ← hB.val_toSet_Icc]
    exact hpos r₀
  vW_eq := by
    change (rv r₀).sum = (TK.restrictValuation (V (buyers r₀)) B).val unitSlot.toSet
    rw [hrv, ← hB.val_toSet_Icc, val_bank_unitSlot _ hB]
  mval_pos := fun a => by
    rw [rootInput_mval]
    change 0 < (TK.restrictValuation (V (buyers a)) B).val unitSlot.toSet
    rw [val_bank_unitSlot _ hB]
    exact hpos a
  c0_nonneg := fun a => by
    change 0 ≤ ∑ b, max 0 (scores₀ a (M_opt a) - scores₀ a b)
    exact Finset.sum_nonneg fun b _ => le_max_left _ _
  c0_deficit := fun a b _ => by
    change scores₀ a (M_opt a) - scores₀ a b ≤ ∑ b', max 0 (scores₀ a (M_opt a) - scores₀ a b')
    exact (le_max_right _ _).trans (Finset.single_le_sum
      (f := fun b' => max 0 (scores₀ a (M_opt a) - scores₀ a b')) (fun _ _ => le_max_left _ _)
      (Finset.mem_univ b))
  entrance_shortfall := fun a => by
    rw [rootInput_mval]
    change G.rowShortfall scores₀ M_opt a ≤
      tau_0_tol TK.T_trial k * (TK.restrictValuation (V (buyers a)) B).val unitSlot.toSet
    rw [val_bank_unitSlot _ hB]
    exact hshort a
  root_identity := fun _ _ => rfl
  depot_private := fun h => absurd h (lt_irrefl _)
  audience := by
    refine EnclosedLevelInput.audience_of_numEdges_le ?_
    change (G.numEdges : ℝ) ≤ C_aud * GlobalComplexity.budgetA K (j₀ - 1)
    have hA : 0 ≤ GlobalComplexity.budgetA K (j₀ - 1) := by
      unfold GlobalComplexity.budgetA; positivity
    unfold C_aud
    linarith

/-- A progress chain charged with `C_w` is one charged with `λ C_w`, with `λ` times the charge. -/
theorem chain_scale {C_w c_ord c_sp : ℝ} {K u : ℕ} {inPB inPT : Fin u ↪ Fin K}
    {G G' : BipOpenGraph (Fin u) (Fin u)} {c : ℝ} (lam : ℝ)
    (h : PhaseProgressChain C_w c_ord c_sp inPB inPT G G' c) :
    PhaseProgressChain (lam * C_w) c_ord c_sp inPB inPT G G' (lam * c) := by
  induction h with
  | refl G => rw [mul_zero]; exact .refl G
  | @step G₁ G₂ G₃ j rest hsub hev _ ih =>
      have heq : lam * (GlobalComplexity.trialW C_w K j + rest) =
          GlobalComplexity.trialW (lam * C_w) K j + lam * rest := by
        unfold GlobalComplexity.trialW; ring
      rw [heq]
      exact .step hsub hev ih

lemma rowShortfall_congr {Buyer Title : Type*} [Fintype Title] [DecidableEq Buyer]
    [DecidableEq Title] {G : BipOpenGraph Buyer Title} {A A' : Buyer → Title → ℝ}
    {M : Buyer ≃ Title} {i : Buyer} (h : ∀ l, (i, l) ∈ G.edges → A i l = A' i l)
    (hM : (i, M i) ∈ G.edges) : G.rowShortfall A M i = G.rowShortfall A' M i := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · exact Finset.sup'_congr hne rfl fun l hl => by
      rw [h l (by simpa using hl), h _ hM]
  · rfl

end Root

/-! ## Part 9: Turning the root return into a trial outcome -/

section Convert

variable {n K k : ℕ}

/-- Physical grants of a completion. The endpoint `1` goes to the reference title `r₀`. -/
noncomputable def completionCharts (B : Chart) (r₀ : Fin k) (grants : Fin k → List CakeSlot) :
    Fin k → Chart :=
  fun b => TK.restrictChart B (if b = r₀ then unitChartOne (grants b) else unitChart (grants b))

/-- The held chart `E`, with the endpoint `1`, on the remaining bank. -/
noncomputable abbrev heldChart (B : Chart) (acct : EnclosedAccount k) : Chart :=
  TK.restrictChart B (TK.wslotsChartWithOne acct.E)

/-- The measured statistic of an account, lifted to the remaining bank. -/
noncomputable def divEvidence (B : Chart) (acct : EnclosedAccount k) :
    EnclosedDivKind k → TrialDivisionEvidence k (heldChart B acct)
  | .graph => .graph
  | .null => .null
  | .measured i₁ i₂ =>
      .measured (TK.liftStepFn B _ (TK.wslotsStatWithOne acct.E))
        ((1000 * (k : ℝ)) ^ (-(TK.c_gap_trial : ℤ))) i₁ i₂

/-- The division returned for a stopped account, with the recorded values `rv` of the held chart
and the recorded values `evs` of the pre-grants on the edges of `G_div`. -/
noncomputable def accountDivision (B : Chart) (scores₀ : Fin k → Fin k → ℝ)
    (acct : EnclosedAccount k) (kind : EnclosedDivKind k) (rv : Fin k → List ℝ)
    (evs : Fin acct.G_div.edges.card → ℝ) : TrialOutcome k :=
  .division (fun b => TK.restrictChart B (unitChart (acct.grants b))) (heldChart B acct) rv
    (fun a b => scores₀ a b + OracleBridge.edgeVal acct.G_div evs a b) acct.G_div acct.M_acct
    (fun b => TK.liftStepFn B _ (TK.wslotsRefundWithOne acct.E b))
    ((N_prec k)⁻¹ ^ TK.c_r_trial) (divEvidence B acct kind)

/-- Convert the return of the root call on `(0, 1]` into a trial outcome on the remaining bank
`B`, reading only the new chart ends. -/
noncomputable def convertRoot (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k))
    (r₀ : Fin k) (B : Chart) (bvals : Fin k → List ℝ) (scores₀ : Fin k → Fin k → ℝ)
    (M_opt : Fin k ≃ Fin k) : EnclosedLevelOutcome k → RWTree n (TrialOutcome k)
  | .completed grants M_fin => .pure (.completion (completionCharts B r₀ grants) M_fin)
  | .continued grants tail G' M' newA =>
      (seqFinDep (α := fun _ : Fin k => List ℝ) fun a =>
          readSegs B (buyers a) (bvals a) (unitChartOne [tail]).segs).map fun tv =>
        .continuation (fun b => TK.restrictChart B (unitChart (grants b)))
          (TK.restrictChart B (unitChartOne [tail])) tv G' newA M'
  | .earlyDivision acct kind =>
      (seqFinDep (α := fun _ : Fin k => List ℝ) fun a =>
          readSegs B (buyers a) (bvals a) (TK.wslotsChartWithOne acct.E).segs).bind fun rv =>
        (seqFinDep (α := fun _ : Fin acct.G_div.edges.card => ℝ) fun e =>
            (readSegs B (buyers (acct.G_div.edges.equivFin.symm e).1.1)
              (bvals (acct.G_div.edges.equivFin.symm e).1.1)
              (unitChart (acct.grants (acct.G_div.edges.equivFin.symm e).1.2)).segs).map
              List.sum).map fun evs =>
          accountDivision B scores₀ acct kind rv evs
  | .discrepancy D i₁ i₂ =>
      (seqFinDep (α := fun _ : Fin k => List ℝ) fun a =>
          OracleBridge.evalThreeBlock B D.leftEnd D.rightEnd (buyers a) (bvals a)).map fun vals =>
        OracleBridge.measuredDivision TK.c_gap_trial G M_opt B D.leftEnd D.rightEnd vals scores₀
          i₁ i₂

/-- Semantic validity with the trial constants. -/
abbrev SemOK {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (G : BipOpenGraph (Fin k) (Fin k)) (B : Chart) (scores₀ : Fin k → Fin k → ℝ) :
    TrialOutcome k → Prop :=
  OracleBridge.TrialOutcome.SemValid TK.c_r_trial TK.c_gap_trial TK.C_ref_trial 10 V buyers G B
    scores₀

theorem readSegs_chart_spec {n : ℕ} (V : Fin n → CakeValuation) {B : Chart} (hB : B.Valid)
    (i : Fin n) {wvals : List ℝ} (hw : wvals = B.segs.map (fun s => (V i).val (Set.Icc s.a s.b)))
    (C : Chart) : RWTree.Spec V
      (fun l => l = (TK.restrictChart B C).segs.map (fun s => (V i).val (Set.Icc s.a s.b)))
      (2 * C.segs.length) (readSegs B i wvals C.segs) :=
  readSegs_spec V hB i hw C.segs

end Convert

/-! ## Part 10: Validity of the converted outcomes -/

section ConvertSpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
  {inPB inPT : Fin k ↪ Fin K} {G : BipOpenGraph (Fin k) (Fin k)} {r₀ : Fin k} {B : Chart}
  {bvals : Fin k → List ℝ} {scores₀ : Fin k → Fin k → ℝ} {M_opt : Fin k ≃ Fin k} {j₀ : ℕ}
  {C_w : ℝ}

/-- A completion: the grants and the endpoint `1` partition the bank, and the favorite carries
over because the modeled values are the physical ones. -/
theorem convert_completed_spec (hB : B.Valid) {grants : Fin k → List CakeSlot}
    {M_fin : Fin k ≃ Fin k}
    (hsem : (EnclosedLevelOutcome.completed grants M_fin).Sem C_w (rootVals V buyers B)
      (rootInput j₀ inPB inPT G r₀ bvals scores₀ M_opt)) :
    SemOK V buyers G B scores₀ (.completion (completionCharts B r₀ grants) M_fin) := by
  obtain ⟨hcov, hM, hfav⟩ := hsem
  have hcov' : SlotCover unitSlot grants [] := hcov
  obtain ⟨hPv, -, hPd, hPR, hPU⟩ := phys_partition hB hcov'
  set R := (TK.restrictChart B (unitChartOne [])).toSet
  have hset : ∀ b, (completionCharts B r₀ grants b).toSet =
      (TK.restrictChart B (unitChart (grants b))).toSet ∪ (if b = r₀ then R else ∅) := by
    intro b
    unfold completionCharts
    split_ifs
    · exact restrictChart_unitChartOne_toSet B (grants b)
    · rw [Set.union_empty]
  have hval : ∀ a b, (V (buyers a)).val (completionCharts B r₀ grants b).toSet =
      (TK.restrictValuation (V (buyers a)) B).val (TK.slotListSet (grants b)) := by
    intro a b
    unfold completionCharts
    split_ifs
    · exact val_physOne _ B (hcov'.grants_pw b)
    · exact val_phys _ B (hcov'.grants_pw b)
  refine ⟨fun b => ?_, fun b₁ b₂ hne => ?_, ?_, hM, fun a b hab => ?_⟩
  · unfold completionCharts
    split_ifs
    · exact TK.restrictChart_valid hB (unitChartOne_valid (hcov'.grants_pw b))
    · exact hPv b
  · dsimp only
    rw [hset, hset]
    refine Disjoint.union_left (Disjoint.union_right (hPd hne) ?_)
      (Disjoint.union_right ?_ ?_)
    · split_ifs
      · exact hPR b₁
      · exact Set.disjoint_empty _
    · split_ifs
      · exact (hPR b₂).symm
      · exact Set.empty_disjoint _
    · split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Set.disjoint_empty _
      · exact Set.empty_disjoint _
      · exact Set.empty_disjoint _
  · simp_rw [hset]
    rw [Set.iUnion_union_distrib]
    have hR : (⋃ b, if b = r₀ then R else (∅ : Set ℝ)) = R := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨b, hb⟩
        split_ifs at hb
        · exact hb
        · exact absurd hb (Set.notMem_empty x)
      · intro hx
        exact ⟨r₀, by simpa using hx⟩
    rw [hR]
    exact hPU
  · rw [hval, hval]
    exact hfav a b hab

/-- A continuation: the tail takes the endpoint `1`, its pieces are read in two queries per row
and unit segment, and the modeled tolerances fit the genuine ones. -/
theorem convert_continued_spec (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k)
    (hk : k ≤ K) (hj₀ : 1 ≤ j₀) (hj₀H : j₀ ≤ GlobalComplexity.levelsH K + 1) (hB : B.Valid)
    (hbv : ∀ a, bvals a = B.segs.map (fun s => (V (buyers a)).val (Icc s.a s.b)))
    {grants : Fin k → List CakeSlot} {tail : CakeSlot} {G' : BipOpenGraph (Fin k) (Fin k)}
    {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hsem : (EnclosedLevelOutcome.continued grants tail G' M' newA).Sem C_w
      (rootVals V buyers B) (rootInput j₀ inPB inPT G r₀ bvals scores₀ M_opt)) :
    SpecDep V (fun o m => SemOK V buyers G B scores₀ o ∧
        (∃ grs tl tv, o = .continuation grs tl tv G' newA M') ∧ m ≤ 4 * k)
      (convertRoot buyers G r₀ B bvals scores₀ M_opt (.continued grants tail G' M' newA)) := by
  obtain ⟨hcov, hpos, hsub, hlt, hM', hnewA, hshort, hlead, -⟩ := hsem
  have hcov' : SlotCover unitSlot grants [tail] := hcov
  obtain ⟨hPv, hRv, hPd, hPR, hPU⟩ := phys_partition hB hcov'
  have hvalP : ∀ a b, (V (buyers a)).val (TK.restrictChart B (unitChart (grants b))).toSet =
      (TK.restrictValuation (V (buyers a)) B).val (TK.slotListSet (grants b)) :=
    fun a b => val_phys _ B (hcov'.grants_pw b)
  have hvalR : ∀ a, (V (buyers a)).val (TK.restrictChart B (unitChartOne [tail])).toSet =
      (TK.restrictValuation (V (buyers a)) B).val tail.toSet := fun a => by
    rw [val_physOne _ B hcov'.rest_pw, TK.slotListSet_singleton]
  have hk1 : 1 ≤ k := by have := two_le_K_0_cutoff TK.C_star_trial; omega
  have hu : u_cont_tol TK.T_trial K k j₀ ≤ tauParam k :=
    (u_cont_le_tau_0 hK hK2 hk hj₀ hj₀H).trans (OracleBridge.tau_0_tol_le_tauParam hk1)
  have hlen : (unitChartOne [tail]).segs.length ≤ 2 := by
    rw [unitChartOne_segs_length]
    have := unitChart_segs_length [tail]
    simp only [List.length_singleton] at this
    omega
  simp only [convertRoot]
  refine (SpecDep.of_spec (OracleBridge.seqFinDep_spec fun a =>
    readSegs_chart_spec V hB (buyers a) (hbv a) (unitChartOne [tail]))).map ?_
  rintro tv m ⟨htv, hm⟩
  refine ⟨⟨hPv, hRv, fun a => by rw [hvalR]; exact hpos a, hPd, hPR, hPU, htv,
    fun a b hab => ?_, hsub, hlt, hM', fun a => ?_, fun a b hab hnot => ?_⟩,
    ⟨_, _, _, rfl⟩, ?_⟩
  · rw [hnewA a b hab, hvalP]
    rfl
  · rw [hvalR]
    exact (hshort a).trans (mul_le_mul_of_nonneg_right hu ((TK.restrictValuation (V (buyers a)) B).val_nonneg _))
  · rw [hvalP, hvalP, hvalR]
    have hp : 0 < (TK.restrictValuation (V (buyers a)) B).val tail.toSet := hpos a
    exact twelve_mul_lt_of_gamma hj₀ hp (hlead a b hab hnot)
  · calc m ≤ k * (2 * (unitChartOne [tail]).segs.length) := hm
      _ ≤ k * (2 * 2) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * k := by ring

/-- A discrepancy on the working slot `(0, 1]` is a measured division of the remaining bank on
the three blocks cut at the ends of `D`, with no refunds. -/
theorem convert_discrepancy_spec (hB : B.Valid)
    (hbv : ∀ a, bvals a = B.segs.map (fun s => (V (buyers a)).val (Icc s.a s.b)))
    (hM : G.IsPerfectMatching M_opt) (hpos : ∀ a, 0 < (V (buyers a)).val B.toSet)
    (hshort : ∀ a, G.rowShortfall scores₀ M_opt a ≤ tauParam k * (V (buyers a)).val B.toSet)
    {D : CakeSlot} {i₁ i₂ : Fin k}
    (hsem : (EnclosedLevelOutcome.discrepancy D i₁ i₂).Sem C_w (rootVals V buyers B)
      (rootInput j₀ inPB inPT G r₀ bvals scores₀ M_opt)) :
    SpecDep V (fun o m => SemOK V buyers G B scores₀ o ∧
        (∀ (G'' : BipOpenGraph (Fin k) (Fin k)) ns (M'' : Fin k ≃ Fin k) grs tl tv,
          o ≠ .continuation grs tl tv G'' ns M'') ∧ m ≤ 4 * k)
      (convertRoot buyers G r₀ B bvals scores₀ M_opt (.discrepancy D i₁ i₂)) := by
  obtain ⟨-, hgap⟩ := hsem
  simp only [convertRoot]
  refine (SpecDep.of_spec (OracleBridge.seqFinDep_spec fun a =>
    OracleBridge.evalThreeBlock_spec V hB D.hLe (buyers a) (hbv a))).map ?_
  rintro vals m ⟨hvals, hm⟩
  have hDval : ∀ i, (TK.restrictValuation (V (buyers i)) B).val D.toSet =
      (V (buyers i)).val (B.restrict ⟨D.leftEnd, D.rightEnd, false⟩).toSet := fun i => by
    rw [TK.restrictValuation_val _ B (CakeSlot.measurableSet _), CakeSlot.toSet,
      val_inter_Ioc_eq_Icc, OracleBridge.val_inter_Icc_eq_Ico, OracleBridge.restrict_Ico_toSet]
  have hWval : ∀ i, (TK.restrictValuation (V (buyers i)) B).val unitSlot.toSet =
      (V (buyers i)).val B.toSet := fun i => val_bank_unitSlot _ hB
  have hgap' : (1000 * (k : ℝ)) ^ (-(TK.c_gap_trial : ℤ)) ≤
      |(V (buyers i₁)).val (B.restrict ⟨D.leftEnd, D.rightEnd, false⟩).toSet /
          (V (buyers i₁)).val B.toSet -
        (V (buyers i₂)).val (B.restrict ⟨D.leftEnd, D.rightEnd, false⟩).toSet /
          (V (buyers i₂)).val B.toSet| := by
    rw [← hDval, ← hDval, ← hWval, ← hWval]
    refine le_trans ?_ hgap
    have hk1 : (1 : ℝ) ≤ 1000 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast i₁.pos
      linarith
    have hx0 : 0 ≤ (N_prec k)⁻¹ := inv_nonneg.mpr (by unfold N_prec; linarith)
    have hx1 : (N_prec k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by unfold N_prec; linarith)
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    change (N_prec k)⁻¹ ^ TK.c_gap_trial ≤ (N_prec k)⁻¹ ^ c_disc
    exact pow_le_pow_of_le_one hx0 hx1 (by unfold TK.c_gap_trial c_disc; norm_num)
  refine ⟨OracleBridge.measuredDivision_semValid (by norm_num) hB D.hLeft D.hLe D.hRight
    hvals hpos hM hshort hgap', fun _ _ _ _ _ _ h => by
      simp [OracleBridge.measuredDivision] at h, ?_⟩
  calc m ≤ k * 4 := hm
    _ = 4 * k := by ring

end ConvertSpec

/-! ## Part 11: A stopped account as a division of the remaining bank -/

section AccountDivision

variable {n K k : ℕ}

lemma sortedPos_mem {Title : Type} {E : List (TK.WeightedSlot Title)} {i : ℕ}
    (hi : i < (TK.sortedPosWSlots E).length) : (TK.sortedPosWSlots E)[i] ∈ E := by
  have h1 := List.getElem_mem hi
  unfold TK.sortedPosWSlots at h1
  exact (List.mem_filter.mp ((TK.perm_sortWSlots _).mem_iff.mp h1)).1

lemma wslotsChart_segs_length {Title : Type} (E : List (TK.WeightedSlot Title)) :
    (TK.wslotsChartWithOne E).segs.length ≤ E.length + 1 := by
  change (unitChartOne (E.map TK.WeightedSlot.slot)).segs.length ≤ E.length + 1
  rw [unitChartOne_segs_length]
  have := unitChart_segs_length (E.map TK.WeightedSlot.slot)
  rw [List.length_map] at this
  omega

lemma heldRefund_apply (B : Chart) (E : List (TK.WeightedSlot (Fin k))) (b : Fin k)
    (r : Fin (TK.restrictChart B (TK.wslotsChartWithOne E)).segs.length) :
    TK.liftStepFn B _ (TK.wslotsRefundWithOne E b) r =
      if hr : (OracleBridge.liftBlock B _ r).val < (TK.sortedPosWSlots E).length then
        ((TK.sortedPosWSlots E)[(OracleBridge.liftBlock B _ r).val]'hr).refund b
      else 0 := by
  rw [OracleBridge.liftStepFn_eq_liftBlock]
  rfl

lemma heldStat_apply (B : Chart) (E : List (TK.WeightedSlot (Fin k)))
    (r : Fin (TK.restrictChart B (TK.wslotsChartWithOne E)).segs.length) :
    TK.liftStepFn B _ (TK.wslotsStatWithOne E) r =
      if hr : (OracleBridge.liftBlock B _ r).val < (TK.sortedPosWSlots E).length then
        ((TK.sortedPosWSlots E)[(OracleBridge.liftBlock B _ r).val]'hr).stat
      else 0 := by
  rw [OracleBridge.liftStepFn_eq_liftBlock]
  rfl

/-- The residual density of the lifted refunds is the lifted residual of `E`. -/
lemma held_w_eq (B : Chart) (E : List (TK.WeightedSlot (Fin k))) :
    (fun r => 1 - ∑ b, TK.liftStepFn B (TK.wslotsChartWithOne E) (TK.wslotsRefundWithOne E b) r) =
      TK.liftStepFn B _ (fun r' => if hr : r'.val < (TK.sortedPosWSlots E).length then
        TK.wslotResidual ((TK.sortedPosWSlots E)[r'.val]'hr) else 1) := by
  funext r
  simp only [OracleBridge.liftStepFn_eq_liftBlock, TK.wslotsRefundWithOne]
  by_cases hr : (OracleBridge.liftBlock B (TK.wslotsChartWithOne E) r).val <
      (TK.sortedPosWSlots E).length
  · simp only [hr, ↓reduceDIte, TK.wslotResidual]
  · simp only [hr, ↓reduceDIte, Finset.sum_const_zero, sub_zero]

lemma held_wQ_eq (B : Chart) (E : List (TK.WeightedSlot (Fin k))) :
    (fun r => (1 - ∑ b, TK.liftStepFn B (TK.wslotsChartWithOne E) (TK.wslotsRefundWithOne E b) r) *
        TK.liftStepFn B _ (TK.wslotsStatWithOne E) r) =
      TK.liftStepFn B _ (fun r' => if hr : r'.val < (TK.sortedPosWSlots E).length then
        TK.wslotResidual ((TK.sortedPosWSlots E)[r'.val]'hr) *
          ((TK.sortedPosWSlots E)[r'.val]'hr).stat else 1 * 0) := by
  funext r
  simp only [OracleBridge.liftStepFn_eq_liftBlock, TK.wslotsRefundWithOne, TK.wslotsStatWithOne]
  by_cases hr : (OracleBridge.liftBlock B (TK.wslotsChartWithOne E) r).val <
      (TK.sortedPosWSlots E).length
  · simp only [hr, ↓reduceDIte, TK.wslotResidual]
  · simp only [hr, ↓reduceDIte, Finset.sum_const_zero, sub_zero]

variable {B : Chart} {E : List (TK.WeightedSlot (Fin k))}

lemma stepIntegral_heldRefund (v : CakeValuation) (hB : B.Valid)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet) (l : Fin k) :
    stepIntegral (TK.restrictChart B (TK.wslotsChartWithOne E))
        (TK.liftStepFn B _ (TK.wslotsRefundWithOne E l)) v =
      TK.wslotRefundVal (TK.restrictValuation v B) E l := by
  have hC : (TK.wslotsChartWithOne E).Valid := unitChartOne_valid hpw
  rw [TK.stepIntegral_liftStepFn v hB hC]
  exact TK.stepIntegral_wslotsWithOne _ E (fun e => e.refund l) 0

lemma stepIntegral_held_w (v : CakeValuation) (hB : B.Valid)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet) :
    stepIntegral (TK.restrictChart B (TK.wslotsChartWithOne E))
        (fun r => 1 - ∑ b, TK.liftStepFn B _ (TK.wslotsRefundWithOne E b) r) v =
      TK.wslotEffVal (TK.restrictValuation v B) E := by
  have hC : (TK.wslotsChartWithOne E).Valid := unitChartOne_valid hpw
  rw [held_w_eq, TK.stepIntegral_liftStepFn v hB hC]
  exact TK.stepIntegral_wslotsWithOne _ E TK.wslotResidual 1

lemma stepIntegral_held_wQ (v : CakeValuation) (hB : B.Valid)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun S T => Disjoint S.toSet T.toSet) :
    stepIntegral (TK.restrictChart B (TK.wslotsChartWithOne E))
        (fun r => (1 - ∑ b, TK.liftStepFn B _ (TK.wslotsRefundWithOne E b) r) *
          TK.liftStepFn B _ (TK.wslotsStatWithOne E) r) v =
      TK.wslotStatInt (TK.restrictValuation v B) E := by
  have hC : (TK.wslotsChartWithOne E).Valid := unitChartOne_valid hpw
  rw [held_wQ_eq, TK.stepIntegral_liftStepFn v hB hC]
  exact TK.stepIntegral_wslotsWithOne _ E (fun e => TK.wslotResidual e * e.stat) (1 * 0)

lemma a_tol_div_le_tauParam {k j : ℕ} (hk : 1 ≤ k) :
    a_tol TK.A_trial k j / k ≤ tauParam k := by
  have hN : (1 : ℝ) ≤ N_prec k := by
    unfold N_prec
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hx0 : 0 ≤ (N_prec k)⁻¹ := inv_nonneg.mpr (by linarith)
  have hx1 : (N_prec k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h8 : (8 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : (N_prec k)⁻¹ ^ TK.A_trial ≤ (N_prec k)⁻¹ ^ 12 :=
    pow_le_pow_of_le_one hx0 hx1 (by unfold TK.A_trial; norm_num)
  have htau : tauParam k = (N_prec k)⁻¹ ^ 12 := by
    unfold tauParam N_prec
    rw [inv_pow]
  rw [htau]
  unfold a_tol
  have hnum : (8 : ℝ)⁻¹ ^ j * (N_prec k)⁻¹ ^ TK.A_trial ≤ (N_prec k)⁻¹ ^ 12 :=
    calc (8 : ℝ)⁻¹ ^ j * (N_prec k)⁻¹ ^ TK.A_trial ≤ 1 * (N_prec k)⁻¹ ^ TK.A_trial :=
          mul_le_mul_of_nonneg_right h8 (pow_nonneg hx0 _)
      _ ≤ (N_prec k)⁻¹ ^ 12 := by rw [one_mul]; exact hpow
  exact (div_le_self (by positivity) hk').trans hnum

/-- **A stopped account is a genuine division.** The pre-grants and the held chart partition the
remaining bank, the lifted refunds keep the residual floor and the refund-title count, the
effective table and the shortfall are those of the account, and the evidence carries over. -/
theorem accountDivision_semValid {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {inPB inPT : Fin k ↪ Fin K} {G : BipOpenGraph (Fin k) (Fin k)} {r₀ : Fin k}
    {bvals : Fin k → List ℝ} {scores₀ : Fin k → Fin k → ℝ} {M_opt : Fin k ≃ Fin k} {j₀ : ℕ}
    {C_w : ℝ} (hk2 : 2 ≤ k) (hK2 : K < 2 * k) (hj₀ : 1 ≤ j₀) (hB : B.Valid)
    {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (hsem : (EnclosedLevelOutcome.earlyDivision acct kind).Sem C_w (rootVals V buyers B)
      (rootInput j₀ inPB inPT G r₀ bvals scores₀ M_opt))
    (hatoms : acct.E.length + 1 ≤ (1000 * (k + 2)) ^ 10)
    {rv : Fin k → List ℝ}
    (hrv : ∀ a, rv a = (heldChart B acct).segs.map (fun s => (V (buyers a)).val (Icc s.a s.b)))
    {evs : Fin acct.G_div.edges.card → ℝ}
    (hevs : ∀ e, evs e = (V (buyers (acct.G_div.edges.equivFin.symm e).1.1)).val
      (TK.restrictChart B (unitChart (acct.grants (acct.G_div.edges.equivFin.symm e).1.2))).toSet) :
    SemOK V buyers G B scores₀ (accountDivision B scores₀ acct kind rv evs) := by
  obtain ⟨hacct, hkind⟩ := hsem
  have hk1 : 1 ≤ k := by omega
  have hcov : SlotCover unitSlot acct.grants (acct.E.map TK.WeightedSlot.slot) := hacct.cover
  have hpwE := hcov.rest_pw
  obtain ⟨hPv, hRv, hPd, hPR, hPU⟩ := phys_partition hB hcov
  set rV : Fin k → CakeValuation := fun a => TK.restrictValuation (V (buyers a)) B with hrVdef
  have hvalP : ∀ a b, (V (buyers a)).val (TK.restrictChart B (unitChart (acct.grants b))).toSet =
      (rV a).val (TK.slotListSet (acct.grants b)) := fun a b => val_phys _ B (hcov.grants_pw b)
  have hvalR : ∀ a, (V (buyers a)).val (heldChart B acct).toSet = (rV a).val (TK.wslotSet acct.E) :=
    fun a => val_physOne _ B hpwE
  have hint_ref : ∀ a l, stepIntegral (heldChart B acct)
      (TK.liftStepFn B _ (TK.wslotsRefundWithOne acct.E l)) (V (buyers a)) =
      TK.wslotRefundVal (rV a) acct.E l := fun a l => stepIntegral_heldRefund _ hB hpwE l
  have hint_w : ∀ a, stepIntegral (heldChart B acct)
      (fun r => 1 - ∑ b, TK.liftStepFn B _ (TK.wslotsRefundWithOne acct.E b) r) (V (buyers a)) =
      TK.wslotEffVal (rV a) acct.E := fun a => stepIntegral_held_w _ hB hpwE
  have hpre : ∀ a b, (a, b) ∈ acct.G_div.edges →
      OracleBridge.edgeVal acct.G_div evs a b =
        (V (buyers a)).val (TK.restrictChart B (unitChart (acct.grants b))).toSet := by
    intro a b hab
    unfold OracleBridge.edgeVal
    simp only [hab, ↓reduceDIte]
    rw [hevs, Equiv.symm_apply_apply]
  have hres_nn : ∀ e ∈ acct.E, 0 ≤ TK.wslotResidual e := fun e he =>
    le_trans (pow_nonneg (inv_nonneg.mpr (by unfold N_prec; positivity)) _)
      (hacct.residual_floor e he)
  have heff_nn : ∀ a, 0 ≤ TK.wslotEffVal (rV a) acct.E := fun a => by
    unfold TK.wslotEffVal
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (hres_nn e he) ((rV a).val_nonneg _)
  have hN : (1 : ℝ) ≤ N_prec k := by
    unfold N_prec
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hfloor1 : (N_prec k)⁻¹ ^ TK.c_r_trial ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hN)
  have hClen : (TK.wslotsChartWithOne acct.E).segs.length ≤ (1000 * (k + 2)) ^ 10 :=
    (wslotsChart_segs_length acct.E).trans hatoms
  unfold accountDivision
  refine ⟨hPv, hRv, hPd, hPR, hPU, hrv, fun a b hab => ?_, hacct.G_div_sub,
    fun a b hab hnot => ?_, fun b r => ?_, ?_, fun r => ?_, ?_, hacct.matching, fun a => ?_, ?_⟩
  · dsimp only
    rw [hpre a b hab]
  · obtain ⟨w, hw, hle⟩ := hacct.guarded a b hab hnot
    refine ⟨w, hw, ?_⟩
    rw [hvalR, hvalP, hvalP]
    have hγ : (1 : ℝ) ≤ gamma_margin K j₀ := by
      unfold gamma_margin
      have : (0 : ℝ) ≤ (j₀ : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) := by positivity
      linarith
    calc (rV a).val (TK.wslotSet acct.E)
        ≤ gamma_margin K j₀ * (rV a).val (TK.wslotSet acct.E) :=
          le_mul_of_one_le_left ((rV a).val_nonneg _) hγ
      _ ≤ _ := hle
  · dsimp only
    rw [heldRefund_apply]
    split_ifs with hr
    · exact hacct.refund_nonneg _ (sortedPos_mem hr) b
    · exact le_rfl
  · apply le_of_eq
    rw [zpow_neg, zpow_natCast, N_prec, inv_pow]
  · have h := congrFun (held_w_eq B acct.E) r
    dsimp only at h ⊢
    rw [h, OracleBridge.liftStepFn_eq_liftBlock]
    split_ifs with hr
    · exact hacct.residual_floor _ (sortedPos_mem hr)
    · exact hfloor1
  · refine le_trans (Finset.card_le_card ?_) (hacct.refund_titles.trans
      (refundCap_le_genuine hk2 hK2 hj₀))
    intro b hb
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hb).2
    dsimp only at hr
    rw [heldRefund_apply] at hr
    split_ifs at hr with hlt
    · unfold EnclosedAccount.refundTitles
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, _, sortedPos_mem hlt, hr⟩
    · exact absurd rfl hr
  · have hcongr : acct.G_div.rowShortfall (fun a' b' => (scores₀ a' b' +
          OracleBridge.edgeVal acct.G_div evs a' b') + stepIntegral (heldChart B acct)
            (TK.liftStepFn B _ (TK.wslotsRefundWithOne acct.E b')) (V (buyers a'))) acct.M_acct a =
        acct.G_div.rowShortfall (acct.effScore (rootVals V buyers B)
          (rootInput j₀ inPB inPT G r₀ bvals scores₀ M_opt)) acct.M_acct a := by
      refine rowShortfall_congr (fun l hl => ?_) (hacct.matching a)
      rw [hpre a l hl, hint_ref, hvalP]
      rfl
    rw [hcongr, hint_w]
    refine (hacct.shortfall a).trans ?_
    exact mul_le_mul_of_nonneg_right (a_tol_div_le_tauParam hk1) (heff_nn a)
  · cases kind with
    | graph =>
        obtain ⟨hpos, hne⟩ := hkind
        refine ⟨fun a => by rw [hint_w]; exact hpos a, hne, ?_⟩
        exact OracleBridge.numLogicalAtoms_liftStepFn_refund_le_ten B _ _ hClen
    | null =>
        obtain ⟨⟨a₀, h0⟩, ⟨a₁, h1⟩⟩ := hkind
        refine ⟨⟨a₀, by rw [hint_w]; exact h0⟩, ⟨a₁, by rw [hint_w]; exact h1⟩, ?_⟩
        exact OracleBridge.numLogicalAtoms_liftStepFn_refund_le_ten B _ _ hClen
    | measured i₁ i₂ =>
        obtain ⟨hpos, hgap⟩ := hkind
        refine ⟨fun a => by rw [hint_w]; exact hpos a, fun r => ?_, le_rfl, ?_, ?_⟩
        · rw [heldStat_apply]
          split_ifs with hr
          · exact hacct.stat_mem _ (sortedPos_mem hr)
          · exact ⟨le_rfl, zero_le_one⟩
        · rw [stepIntegral_held_wQ _ hB hpwE, stepIntegral_held_wQ _ hB hpwE, hint_w, hint_w]
          refine le_trans (le_of_eq ?_) hgap
          rw [zpow_neg, zpow_natCast, N_prec, inv_pow]
        · exact OracleBridge.numLogicalAtoms_consStepFn_liftStepFn_le_ten B _ _ _ hClen

end AccountDivision

/-! ## Part 12: The division case with its reading cost -/

section ConvertDivision

variable {n K k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
  {inPB inPT : Fin k ↪ Fin K} {G : BipOpenGraph (Fin k) (Fin k)} {r₀ : Fin k} {B : Chart}
  {bvals : Fin k → List ℝ} {scores₀ : Fin k → Fin k → ℝ} {M_opt : Fin k ≃ Fin k} {j₀ : ℕ}
  {C_w : ℝ}

/-- A stopped account: the held chart is read in every row, and each pre-grant in every row that
still compares it, within `accountReadCost` queries. -/
theorem convert_division_spec (hk2 : 2 ≤ k) (hK2 : K < 2 * k) (hj₀ : 1 ≤ j₀) (hB : B.Valid)
    (hbv : ∀ a, bvals a = B.segs.map (fun s => (V (buyers a)).val (Icc s.a s.b)))
    {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (hsem : (EnclosedLevelOutcome.earlyDivision acct kind).Sem C_w (rootVals V buyers B)
      (rootInput j₀ inPB inPT G r₀ bvals scores₀ M_opt))
    (hatoms : acct.E.length + 1 ≤ (1000 * (k + 2)) ^ 10) :
    SpecDep V (fun o m => SemOK V buyers G B scores₀ o ∧
        (∀ (G'' : BipOpenGraph (Fin k) (Fin k)) ns (M'' : Fin k ≃ Fin k) grs tl tv,
          o ≠ .continuation grs tl tv G'' ns M'') ∧ m ≤ accountReadCost acct)
      (convertRoot buyers G r₀ B bvals scores₀ M_opt (.earlyDivision acct kind)) := by
  have hcov : SlotCover unitSlot acct.grants (acct.E.map TK.WeightedSlot.slot) := hsem.1.cover
  simp only [convertRoot]
  refine (SpecDep.of_spec (OracleBridge.seqFinDep_spec fun a =>
    readSegs_chart_spec V hB (buyers a) (hbv a) (TK.wslotsChartWithOne acct.E))).bind ?_
  rintro rv m₁ ⟨hrv, hm₁⟩
  refine (seqFinDep_specDep (post := fun e x q =>
      x = (V (buyers (acct.G_div.edges.equivFin.symm e).1.1)).val
        (TK.restrictChart B (unitChart (acct.grants (acct.G_div.edges.equivFin.symm e).1.2))).toSet ∧
      q ≤ 2 * (unitChart (acct.grants (acct.G_div.edges.equivFin.symm e).1.2)).segs.length)
      fun e => ?_).map ?_
  · exact SpecDep.of_spec (OracleBridge.spec_map' (readSegs_chart_spec V hB _ (hbv _) _)
      fun l hl => by
        rw [hl]
        exact sum_read_eq_val _ (TK.restrictChart_valid hB (unitChart_valid (hcov.grants_pw _))))
  · rintro evs m₂ ⟨qs, rfl, hqs⟩
    refine ⟨accountDivision_semValid hk2 hK2 hj₀ hB hsem hatoms hrv fun e => (hqs e).1,
      fun _ _ _ _ _ _ h => by simp [accountDivision] at h, ?_⟩
    have h1 : m₁ ≤ 2 * k * (acct.E.length + 1) := by
      have := wslotsChart_segs_length acct.E
      calc m₁ ≤ k * (2 * (TK.wslotsChartWithOne acct.E).segs.length) := hm₁
        _ ≤ k * (2 * (acct.E.length + 1)) := by gcongr
        _ = 2 * k * (acct.E.length + 1) := by ring
    have h2 : ∑ e, qs e ≤ 2 * ∑ x ∈ acct.G_div.edges, (acct.grants x.2).length := by
      calc ∑ e, qs e ≤ ∑ e : Fin acct.G_div.edges.card,
            2 * (acct.grants (acct.G_div.edges.equivFin.symm e).1.2).length :=
            Finset.sum_le_sum fun e _ =>
              (hqs e).2.trans (Nat.mul_le_mul_left 2 (unitChart_segs_length _))
        _ = 2 * ∑ x ∈ acct.G_div.edges, (acct.grants x.2).length := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Equiv.sum_comp acct.G_div.edges.equivFin.symm
              (fun x => (acct.grants x.1.2).length)]
            exact Finset.sum_coe_sort acct.G_div.edges (fun x => (acct.grants x.2).length)
    unfold accountReadCost
    omega

end ConvertDivision

/-! ## Part 13: The dense root entrance -/

section DenseRoot

variable {n K k : ℕ}

/-- The dense root entrance at level `j₀`: tighten the entrance shortfall, run the enclosed
level-`j₀` call on the remaining bank (lifted to physical charts, three queries per query),
convert its return, and prepend the prefix grants. -/
noncomputable def denseRoot (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) (j₀ : ℕ) (r₀ : Fin k) (buyers : Fin k ↪ Fin n)
    (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) :
    RWTree n (TrialOutcome k) :=
  (OracleBridge.tightenEntranceShortfall TK.c_gap_trial r₀ buyers G bank bankVals scores M₀).bind
    fun r =>
  match r with
  | .early o => .pure o
  | .tightened x₀ preGrants₀ remBank₀ remBankVals₀ scores₀ M_opt =>
      (relabel (fun a => buyers a) (TK.liftToChart remBank₀ remBankVals₀
        (runEnclosedLevel bot prelim audit
          (rootInput j₀ inPB inPT G r₀ remBankVals₀ scores₀ M_opt)))).bind fun out =>
        (convertRoot buyers G r₀ remBank₀ remBankVals₀ scores₀ M_opt out).map
          (OracleBridge.prependOutcome x₀ preGrants₀)

lemma numEdges_le_sq {G : BipOpenGraph (Fin k) (Fin k)} (hk : k ≤ K) :
    (G.numEdges : ℝ) ≤ (K : ℝ) ^ 2 := by
  have h : G.numEdges ≤ K * K := by
    unfold BipOpenGraph.numEdges
    calc G.edges.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_le_univ _
      _ = k * k := by simp
      _ ≤ K * K := Nat.mul_le_mul hk hk
  have h' : ((G.numEdges : ℕ) : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  nlinarith

lemma sixteen_mul_le_trialW {C : ℝ} (hC : 8000 ≤ C) {K j : ℕ} {e : ℝ}
    (he : e ≤ 500 * GlobalComplexity.budgetA K (j - 1)) :
    16 * e ≤ GlobalComplexity.trialW C K j := by
  unfold GlobalComplexity.budgetA GlobalComplexity.scaleT at he
  unfold GlobalComplexity.trialW
  push_cast at he
  have h2 : (128 : ℝ) ^ (3 * (j - 1)) ≤ 128 ^ (5 * (j - 1)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc 16 * e ≤ 16 * (500 * ((K : ℝ) ^ 2 / 128 ^ (5 * (j - 1)))) := by linarith
    _ = 8000 * (K : ℝ) ^ 2 / 128 ^ (5 * (j - 1)) := by ring
    _ ≤ C * (K : ℝ) ^ 2 / 128 ^ (5 * (j - 1)) := by gcongr
    _ ≤ C * (K : ℝ) ^ 2 / 128 ^ (3 * (j - 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2

lemma levelWorkBudget_le_sq {C : ℝ} (hC : 0 ≤ C) (K j : ℕ) :
    levelWorkBudget C K j ≤ C * (K : ℝ) ^ 2 :=
  (levelWorkBudget_le_trialW hC K j).trans
    ((GlobalComplexity.trialW_le_trialW_one hC K j).trans (GlobalComplexity.trialW_one C K).le)

lemma le_innerCw_prelim (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) (ds : DirectSparseRunner) :
    prelim.C_w_prelim ≤ innerCw bot prelim audit ds :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma le_innerCw_audit (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) (ds : DirectSparseRunner) :
    audit.C_w_audit ≤ innerCw bot prelim audit ds :=
  (le_max_right _ _).trans (le_max_left _ _)

lemma le_innerCw_bot (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) (ds : DirectSparseRunner) :
    bot.C_w_bot ≤ innerCw bot prelim audit ds :=
  (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

lemma le_innerCw_ds (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) (ds : DirectSparseRunner) :
    ds.C_w_ds ≤ innerCw bot prelim audit ds :=
  (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

lemma le_innerCw_const (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) (ds : DirectSparseRunner) :
    (128 : ℝ) ^ 4 ≤ innerCw bot prelim audit ds :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Finishing a root outcome: prepend the prefix grants once the converted outcome is
semantically valid on the remaining bank and its total query count is charged. -/
lemma finish_root {C_w : ℝ} {q_small : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {inPB inPT : Fin k ↪ Fin K} {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart}
    {scores : Fin k → Fin k → ℝ} {x₀ : ℝ} {preGrants₀ : Fin k → Chart} {remBank₀ : Chart}
    {scores₀ : Fin k → Fin k → ℝ}
    (hS : OracleBridge.PrefixSplit V buyers G bank scores x₀ preGrants₀ remBank₀ scores₀)
    {o : TrialOutcome k} {m : ℕ} (hsem : SemOK V buyers G remBank₀ scores₀ o)
    (hq : OracleBridge.TrialOutcome.QueryValid TK.C_star_trial C_w TK.c_ord_trial TK.c_sp_trial
      q_small inPB inPT G o m) :
    TrialValid C_w q_small V buyers inPB inPT G bank scores
      (OracleBridge.prependOutcome x₀ preGrants₀ o) m := by
  rw [TrialValid, OracleBridge.TrialOutcome.valid_iff]
  exact ⟨OracleBridge.prependOutcome_semValid hS hsem,
    (OracleBridge.prependOutcome_queryValid_iff x₀ preGrants₀ o m).mpr hq⟩

/-- **The dense root entrance is a genuine trial** with `C_w = 8 C_in`: the tightener costs
`12 |G|`, the lifted enclosed call `3 w_{j₀}`, the conversion `4k` or the account's reading cost,
and a continuation's chain is scaled from `C_in` to `8 C_in`. -/
theorem denseRoot_spec (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner)
    (audit : DenseAuditRunner) (ds : DirectSparseRunner) (q_small : ℕ)
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {inPB inPT : Fin k ↪ Fin K}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart} {bankVals : Fin k → List ℝ}
    {scores : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k} {j₀ : ℕ} (r₀ : Fin k)
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k) (hk : k ≤ K) (hj₀ : 1 ≤ j₀)
    (hj₀H : j₀ ≤ GlobalComplexity.levelsH K)
    (hdense : 500 * GlobalComplexity.budgetA K j₀ < (G.numEdges : ℝ))
    (hsparse : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (j₀ - 1))
    (hent : TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (TrialValid (8 * innerCw bot prelim audit ds) q_small V buyers inPB inPT G bank scores)
      (denseRoot bot prelim audit j₀ r₀ buyers inPB inPT G bank bankVals scores M₀) := by
  set C := innerCw bot prelim audit ds with hCdef
  have hC4 := le_innerCw_const bot prelim audit ds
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
  unfold denseRoot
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
      have henc := runEnclosedLevel_spec bot prelim audit (le_innerCw_bot bot prelim audit ds)
        (le_innerCw_prelim bot prelim audit ds) (le_innerCw_audit bot prelim audit ds) hC4
        (rootVals V buyers remBank₀) j₀ _ hinpV
      have hspec := henc.to_spec (P := fun out => out.Sem C (rootVals V buyers remBank₀)
          (rootInput j₀ inPB inPT G r₀ remBankVals₀ scores₀ M_opt) ∧
          HeldBound C (rootInput j₀ inPB inPT G r₀ remBankVals₀ scores₀ M_opt) out)
        (Q := ⌊levelWorkBudget C K j₀⌋₊) fun out q h =>
          ⟨⟨h.1.2, h.2 hj₀H⟩, Nat.le_floor h.1.1⟩
      have hlift := TK.liftToChart_spec (fun a => V (buyers a)) remBank₀ remBankVals₀ hB hrv hspec
      have hrel := relabel_spec (V := V) (fun a => buyers a) hlift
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
          refine finish_root hS (convert_completed_spec hB hsem) (OracleBridge.TrialOutcome.queryValid_of_le _ _ _ _ _ _ _ _ _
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

/-! ## Part 14: The master oracle -/

section Master

open Classical in
/-- The genuine trial: the small runner below the cutoff `K_0`; above it, the direct sparse
runner when `|G| ≤ 500 A_H`, and otherwise the dense root at the deepest level `j₀` with
`|G| ≤ 500 A_{j₀-1}`, i.e. the first `j₀` with `500 A_{j₀} < |G|`. -/
noncomputable def oracleRun (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner) (audit : DenseAuditRunner)
    {n K k : ℕ} (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) : RWTree n (TrialOutcome k) :=
  if K < K_0_cutoff TK.C_star_trial then sm.run buyers inPB inPT G bank bankVals scores M₀
  else if hsp : (G.numEdges : ℝ) ≤
      500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) then
    ds.run buyers inPB inPT G bank bankVals scores M₀
  else if hk : 0 < k then
    denseRoot bot prelim audit
      (Nat.find (⟨_, not_le.mp hsp⟩ :
        ∃ j, 500 * GlobalComplexity.budgetA K j < (G.numEdges : ℝ)))
      ⟨0, hk⟩ buyers inPB inPT G bank bankVals scores M₀
  else .pure (.completion (fun _ => Chart.empty) (Equiv.refl _))

theorem oracleRun_spec (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner) (audit : DenseAuditRunner)
    {n K k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart) (bankVals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) (hk2 : 2 ≤ k) (hkK : k ≤ K)
    (hK2 : K_0_cutoff TK.C_star_trial ≤ K → K < 2 * k)
    (hent : TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (TrialValid (8 * innerCw bot prelim audit ds) sm.q_small V buyers inPB inPT G bank
        scores) (oracleRun sm ds bot prelim audit buyers inPB inPT G bank bankVals scores M₀) := by
  classical
  unfold oracleRun
  by_cases hK : K < K_0_cutoff TK.C_star_trial
  · simp only [hK, ↓reduceIte]
    exact sm.spec _ V buyers inPB inPT G bank bankVals scores M₀ hK hk2 hkK hent
  · simp only [hK, ↓reduceIte]
    have hK' : K_0_cutoff TK.C_star_trial ≤ K := not_lt.mp hK
    by_cases hsp : (G.numEdges : ℝ) ≤
        500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)
    · simp only [hsp, ↓reduceDIte]
      have hC : ds.C_w_ds ≤ 8 * innerCw bot prelim audit ds := by
        have h1 := le_innerCw_ds bot prelim audit ds
        have h2 := le_innerCw_const bot prelim audit ds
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
      exact denseRoot_spec bot prelim audit ds sm.q_small ⟨0, hk0⟩ hK' (hK2 hK') hkK hpos hle
        hspec hprev hent

/-- **The genuine trial oracle**, assembled from the five callbacks, with `C_star = 100000`,
`c_ord = 1/2000`, `c_sp = 1/64`, `c_r = 84`, `c_gap = 19000`, `C_ref = 4`, `C_atom = 10` and
`C_w = 8 C_in`, where `C_in` dominates the callbacks' constants and `128^4`. -/
noncomputable def assembleGenuineTrialOracle (sm : SmallSubtreeRunner) (ds : DirectSparseRunner)
    (bot : EnclosedBottomBuilder) (prelim : DensePrelimRunner) (audit : DenseAuditRunner) :
    GenuineTrialOracle where
  C_star := TK.C_star_trial
  C_w := 8 * innerCw bot prelim audit ds
  c_ord := TK.c_ord_trial
  c_sp := TK.c_sp_trial
  q_small := sm.q_small
  c_r := TK.c_r_trial
  c_gap := TK.c_gap_trial
  C_ref := TK.C_ref_trial
  C_atom := 10
  C_star_pos := by unfold TK.C_star_trial; norm_num
  C_w_pos := by
    have := le_innerCw_const bot prelim audit ds
    linarith
  c_ord_pos := TK.c_ord_trial_pos
  c_sp_pos := TK.c_sp_trial_pos
  c_sp_le_one := by unfold TK.c_sp_trial; norm_num
  run := fun buyers inPB inPT G bank bankVals scores M₀ =>
    oracleRun sm ds bot prelim audit buyers inPB inPT G bank bankVals scores M₀
  spec := fun V buyers inPB inPT G bank bankVals scores M₀ hk2 hkK hK2 hbank hbvals hpos helem
      hM hshort =>
    oracleRun_spec sm ds bot prelim audit V buyers inPB inPT G bank bankVals scores M₀ hk2 hkK
      hK2 ⟨hbank, hbvals, hpos, helem, hM, hshort⟩

end Master

end LeanCubic.UpperBound.OracleDenseLoop
