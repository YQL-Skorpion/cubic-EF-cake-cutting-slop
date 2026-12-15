import LeanAlmostCubic.ProgM
import LeanAlmostCubic.ProgLinearAlgebra
import LeanAlmostCubic.Section1.MatchingProg
import LeanAlmostCubic.Section1.ChartsProg
import LeanAlmostCubic.Section2.ParametersAndBase
import LeanAlmostCubic.Section2.LinearReduction
import LeanAlmostCubic.Section2.BisectionAndSignFlip

/-!
# Section 2: the base grants and one rounding attempt as register programs

This file runs the opening of Section 2 (lines 106–128 of `good_docs/near_cubic.tex`) and one
rounding attempt of Section 2.1 (lines 129–163) inside `ProgM n`, and proves with `ProgSpec` what
they achieve and what they cost.

* **The base grants** (`prepareBaseGrantsM`, `prepareBaseGrantsM_spec`). We compute the planned
  values from registers, and rematch the positive buyers inside their groups by maximum planned
  value with `Section1.solveMaxMatchingCreditsM` on the graph `rematchGraph`. The matching and its
  least credits form a `Rematch` of the division (`rematch_of_facts`), since the shortfalls and
  credits are amplified by at most `k` (`MatchingCreditsFacts.amplification`, i.e.,
  `Section1.shortfall_credit_amplification`). We then write the base grants `baseFrac` on
  `k + numGroups + 1` colors: the labels, the group banks and the reserve for the options. By
  `Rematch.baseGrants_spec`, they are valid fractions, each positive buyer holds a planned
  favorite in her group, and her margin against every open label of another group exceeds
  `20 γ`. The reserve is `0` on a first attempt and `2 p λ` on a restart (`optionReserveM`).
* **One attempt** (`runRoundingAttemptM`, `runRoundingAttemptM_spec`,
  `runRoundingAttemptM_spec_poly`). We run `J = rounds_J k` rounds. Each round pairs and reduces
  with `attemptRoundM` and stops at once if the pairing budget overruns. Otherwise, every free
  cell of zero mass goes to its first positive color, and every other free cell is bisected at a
  weighted median of the half-value marks of the positive buyers (`bisectM`). After the last
  round, every cell goes to its first positive color and the cells of each color form one chart
  (`finalizeM`). The attempt asks at most `16 k² (s + w + 1) J` queries and uses polynomially many
  operations. On success, every color is accurate to `η` for every positive buyer and to `ε` for
  the buyers paired from the start (`AttemptPost`).

## How the proof goes

The invariant `RoundInv` of round `r` holds the facts we carry from round to round. Each
positive buyer's color values have moved by at most `r ξ`, and those of the initial pairs not at
all. Every pair disagrees by more than `ξ` in `ℓ₁` on the current cells, since bisections refine
the cells. And every free cell keeps at most `k (3/4)^r` of its value summed over the buyers.
This last fact needs no history of earlier attempts. At round `0` every cell is worth at most `k`,
since each normalized value is at most `1`. A cell that is free after a reduction was free before
it, because `attemptRound` leaves the cells that are not free alone, and every free cell after
round `r` is a child of a bisection in round `r` (`ProcPost.free`). The bisection halves the
value for half the weight on each side, so a child keeps at most `3/4` of its parent
(`BisectionAndSignFlip.three_quarters_decay`). The marks are compared in chart order through
their ranks (`rankOf_le_iff`), since `weightedMedianM` sorts registers.

At the end, at most `2 B ≤ 64 k²` cells are free, where `B = ((posB \ C_set).card + 2 w + 1) C_col`
bounds the free cells after each reduction. Assigning them changes each color by at most their
weight (`finalizeM_spec`, as in `BisectionAndSignFlip.assignCells_change`). Together with
`J ξ ≤ η / 2` and `2 B k (3/4)^J ≤ ε / 2` (`ValidDivRegime.rounds_J_mul_xi_le`,
`ValidDivRegime.bisection_decay_le_half_eps`) this gives the accuracy of
`BisectionAndSignFlip.rounding_accuracy`.

## Conventions

* The buyers of the active group are indexed by `Fin k`, and `AttemptCtx.buyer` sends them to the
  buyers of the cake. The charts record the values of a set `readers` of at most `k` buyers that
  contains the positive ones, and a split reads the new end for them.
* The pairs persist from round to round: each round starts the pairing from the pairs of the
  previous round.
* The operations of an attempt depend on the number `m₀` of initial cells and on the number `L₀`
  of their chart intervals, since the marks and the sums scan the intervals. We prove the bound
  `C_att_a (|Uc| + m₀ + L₀ + k³ J + 1)⁹` (`attemptOpsBound_le`). The exponent comes from the
  bound `20 (m + k + 1)⁴ (C_col + 1)⁴` of `attemptRoundM` over `J` rounds.
-/

namespace LeanAlmostCubic.Section2

open Finset Section1 Section1.ChartPos

variable {n : ℕ} {V : Fin n → CakeValuation}

/-! ## Tabulation with queries -/

/-- `ofFnM_spec` with a query budget for every step. -/
theorem ofFnM_specQ {β : Type} {L : ℕ} {f : Fin L → ProgM n β} {regs : List ℝ}
    (P : Fin L → β → List ℝ → Prop) {q c : ℕ}
    (hP : ∀ i b regs₁ regs₂, regs₁ <+: regs₂ → P i b regs₁ → P i b regs₂)
    (hf : ∀ i regsCur, regs <+: regsCur → ProgSpec (f i) V regsCur q c (P i)) :
    ProgSpec (ofFnM L f) V regs (L * q) (L * c) fun g regs' => ∀ i, P i (g i) regs' := by
  induction L generalizing regs with
  | zero => exact ProgSpec.pure_le fun i => i.elim0
  | succ L ih =>
    refine ProgSpec.bind_le (hf 0 regs (List.prefix_refl _)) (fun b regs₁ hp₁ hb => ?_)
      (q₂ := L * q) (op₂ := L * c) (le_of_eq (by ring)) (le_of_eq (by ring))
    refine ProgSpec.bind_le (ih (f := fun i => f i.succ) (fun i => P i.succ)
      (fun i => hP i.succ) (fun i regsCur hp => hf i.succ regsCur (hp₁.trans hp)))
      (fun bs regs₂ hp₂ hbs => ProgSpec.pure ?_) (q₂ := 0) (op₂ := 0) (by simp) (by simp)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hP 0 b _ _ hp₂ hb
    · simpa using hbs j

/-! ## The data of a rounding attempt -/

/-- The fixed data of a rounding attempt. The buyers of the active group are indexed by `Fin k`,
and `buyer i` is the buyer of the cake that `i` stands for. The positive buyers are `posB`, and
`C_set ⊆ posB` is a largest positive group. The charts record the values of the buyers in
`readers`. The registers hold `v_i(U)` (`totR i`, for `i ∈ posB`), `0`, `1`, `2` and the pairing
threshold `ξ`. -/
structure AttemptCtx (n k : ℕ) where
  buyer : Fin k → Fin n
  posB : Finset (Fin k)
  C_set : Finset (Fin k)
  readers : Finset (Fin n)
  totR : Fin k → Reg
  zR : Reg
  oneR : Reg
  twoR : Reg
  xiR : Reg

/-- A cell of the attempt: a chart of disjoint intervals, the registers `rawR i` that hold
`v_i(cell)` for the positive buyers, the registers `valR i` that hold the normalized value
`v_i(cell) / v_i(U)` (`0` for a buyer that is not positive), and the registers `fR d` that hold
the fraction of the cell that goes to color `d`. -/
structure AttemptCell (n k C : ℕ) where
  chart : Chart n
  rawR : Fin k → Reg
  valR : Fin k → Reg
  fR : Fin C → Reg

/-- The outcome of an attempt. Either the pairing budget overruns, and we return the pairs and
the current cells, or every cell is assigned to a color, and we return one chart per color. -/
inductive AttemptResult (n k C : ℕ) where
  | overrun (pairs : List (Fin k × Fin k)) (cells : List (AttemptCell n k C))
  | success (colorCharts : Fin C → Chart n)

variable {k C : ℕ}

/-- The normalized value `v_i(S) / v_i(U)` of a positive buyer, and `0` for any other buyer. -/
noncomputable def nval (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ) (i : Fin k)
    (S : Set ℝ) : ℝ :=
  if i ∈ X.posB then (V (X.buyer i)).val S / (V (X.buyer i)).val U else 0

/-- A family of fractions is free if at least two of them are positive. -/
def FreeF (f : Fin C → ℝ) : Prop := 2 ≤ (univ.filter fun d => 0 < f d).card

noncomputable instance (f : Fin C → ℝ) : Decidable (FreeF f) :=
  inferInstanceAs (Decidable (2 ≤ _))

/-- The fractions of a cell, read in `regs`. -/
noncomputable def fvals (regs : List ℝ) (c : AttemptCell n k C) : Fin C → ℝ :=
  fun d => evalReg regs (c.fR d)

/-- The cake of a cell, read in `regs`. -/
def cellSet (regs : List ℝ) (c : AttemptCell n k C) : Set ℝ := chartSet regs c.chart

/-- The value of a cell summed over the buyers, in normalized units. -/
noncomputable def cellWt (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ)
    (regs : List ℝ) (c : AttemptCell n k C) : ℝ :=
  ∑ i, nval V X U i (cellSet regs c)

/-- The value of color `d` for buyer `i`: `∑_c (v_i(c) / v_i(U)) f_c(d)`. -/
noncomputable def cvL (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ)
    (regs : List ℝ) (cells : List (AttemptCell n k C)) (i : Fin k) (d : Fin C) : ℝ :=
  (cells.map fun c => nval V X U i (cellSet regs c) * evalReg regs (c.fR d)).sum

/-- The `ℓ₁` difference of two buyers on the cells. -/
noncomputable def l1L (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ)
    (regs : List ℝ) (cells : List (AttemptCell n k C)) (a b : Fin k) : ℝ :=
  (cells.map fun c => |nval V X U a (cellSet regs c) - nval V X U b (cellSet regs c)|).sum

/-- The number of free cells. -/
noncomputable def freeCount (regs : List ℝ) (cells : List (AttemptCell n k C)) : ℕ :=
  (cells.filter fun c => decide (FreeF (fvals regs c))).length

/-- The total number of chart intervals of the cells. -/
def segCount (cells : List (AttemptCell n k C)) : ℕ := (cells.map fun c => c.chart.length).sum

/-- The facts about one cell in `regs`. -/
structure CellOK (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ) (regs : List ℝ)
    (c : AttemptCell n k C) : Prop where
  valid : ChartValid regs V X.readers c.chart
  raw : ∀ i ∈ X.posB, RegIs regs (c.rawR i) ((V (X.buyer i)).val (cellSet regs c))
  val : ∀ i, RegIs regs (c.valR i) (nval V X U i (cellSet regs c))
  frac : ∀ d, c.fR d < regs.length
  frac_nonneg : ∀ d, 0 ≤ evalReg regs (c.fR d)
  frac_sum : ∑ d, evalReg regs (c.fR d) = 1

/-- The cells are valid, pairwise disjoint and cover `U`. -/
structure CellsOK (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ) (regs : List ℝ)
    (cells : List (AttemptCell n k C)) : Prop where
  ok : ∀ c ∈ cells, CellOK V X U regs c
  disj : cells.Pairwise fun a b => Disjoint (cellSet regs a) (cellSet regs b)
  cover : (⋃ c ∈ cells, cellSet regs c) = U

/-- The facts about the fixed registers of an attempt. -/
structure CtxOK (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ) (regs : List ℝ) :
    Prop where
  z : RegIs regs X.zR 0
  one : RegIs regs X.oneR 1
  two : RegIs regs X.twoR 2
  tot : ∀ i ∈ X.posB, RegIs regs (X.totR i) ((V (X.buyer i)).val U)
  tot_pos : ∀ i ∈ X.posB, 0 < (V (X.buyer i)).val U
  readers : ∀ i ∈ X.posB, X.buyer i ∈ X.readers
  readers_card : X.readers.card ≤ k
  C_sub : X.C_set ⊆ X.posB

section Basics

variable {X : AttemptCtx n k} {U : Set ℝ} {regs regs' : List ℝ}

theorem CtxOK.mono (h : CtxOK V X U regs) (hp : regs <+: regs') : CtxOK V X U regs' :=
  ⟨h.z.mono hp, h.one.mono hp, h.two.mono hp, fun i hi => (h.tot i hi).mono hp, h.tot_pos,
    h.readers, h.readers_card, h.C_sub⟩

theorem cellSet_of_isPrefix {c : AttemptCell n k C} (hc : ChartValid regs V X.readers c.chart)
    (hp : regs <+: regs') : cellSet regs' c = cellSet regs c :=
  hc.chartSet_of_isPrefix hp

theorem CellOK.mono {c : AttemptCell n k C} (h : CellOK V X U regs c) (hp : regs <+: regs') :
    CellOK V X U regs' c := by
  have hset := cellSet_of_isPrefix h.valid hp
  refine ⟨h.valid.of_isPrefix hp, fun i hi => ?_, fun i => ?_,
    fun d => lt_length_of_isPrefix hp (h.frac d), fun d => ?_, ?_⟩
  · rw [hset]; exact (h.raw i hi).mono hp
  · rw [hset]; exact (h.val i).mono hp
  · rw [evalReg_of_isPrefix hp (h.frac d)]; exact h.frac_nonneg d
  · simp_rw [evalReg_of_isPrefix hp (h.frac _)]; exact h.frac_sum

theorem CellOK.fvals_of_isPrefix {c : AttemptCell n k C} (h : CellOK V X U regs c)
    (hp : regs <+: regs') : fvals regs' c = fvals regs c :=
  funext fun d => evalReg_of_isPrefix hp (h.frac d)

theorem CellsOK.mono {cells : List (AttemptCell n k C)} (h : CellsOK V X U regs cells)
    (hp : regs <+: regs') : CellsOK V X U regs' cells := by
  refine ⟨fun c hc => (h.ok c hc).mono hp, ?_, ?_⟩
  · refine h.disj.imp_of_mem fun {a b} ha hb hd => ?_
    rw [cellSet_of_isPrefix (h.ok a ha).valid hp, cellSet_of_isPrefix (h.ok b hb).valid hp]
    exact hd
  · rw [← h.cover]
    exact Set.iUnion₂_congr fun c hc => cellSet_of_isPrefix (h.ok c hc).valid hp

theorem cvL_of_isPrefix {cells : List (AttemptCell n k C)} (h : ∀ c ∈ cells, CellOK V X U regs c)
    (hp : regs <+: regs') (i : Fin k) (d : Fin C) :
    cvL V X U regs' cells i d = cvL V X U regs cells i d := by
  unfold cvL
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [cellSet_of_isPrefix (h c hc).valid hp, evalReg_of_isPrefix hp ((h c hc).frac d)]

theorem l1L_of_isPrefix {cells : List (AttemptCell n k C)} (h : ∀ c ∈ cells, CellOK V X U regs c)
    (hp : regs <+: regs') (a b : Fin k) :
    l1L V X U regs' cells a b = l1L V X U regs cells a b := by
  unfold l1L
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [cellSet_of_isPrefix (h c hc).valid hp]

theorem freeCount_of_isPrefix {cells : List (AttemptCell n k C)}
    (h : ∀ c ∈ cells, CellOK V X U regs c) (hp : regs <+: regs') :
    freeCount regs' cells = freeCount regs cells := by
  unfold freeCount
  congr 1
  refine List.filter_congr fun c hc => ?_
  rw [(h c hc).fvals_of_isPrefix hp]

theorem cellWt_of_isPrefix {c : AttemptCell n k C} (h : CellOK V X U regs c)
    (hp : regs <+: regs') : cellWt V X U regs' c = cellWt V X U regs c := by
  unfold cellWt
  rw [cellSet_of_isPrefix h.valid hp]

theorem nval_nonneg (i : Fin k) (S : Set ℝ) : 0 ≤ nval V X U i S := by
  unfold nval
  split_ifs
  · exact div_nonneg ((V _).val_nonneg _) ((V _).val_nonneg _)
  · exact le_rfl

theorem nval_empty (i : Fin k) : nval V X U i ∅ = 0 := by
  unfold nval
  split_ifs
  · rw [(V _).val_empty, zero_div]
  · rfl

/-- Normalized values add up on disjoint sets. -/
theorem nval_union {A B : Set ℝ} (hd : Disjoint A B) (hB : MeasurableSet B) (i : Fin k) :
    nval V X U i (A ∪ B) = nval V X U i A + nval V X U i B := by
  unfold nval
  split_ifs
  · rw [(V _).val_union_disjoint hd hB, add_div]
  · ring

theorem nval_mono {A B : Set ℝ} (h : A ⊆ B) (i : Fin k) : nval V X U i A ≤ nval V X U i B := by
  unfold nval
  split_ifs
  · exact div_le_div_of_nonneg_right ((V _).val_mono h) ((V _).val_nonneg _)
  · exact le_rfl

theorem cellWt_nonneg (c : AttemptCell n k C) : 0 ≤ cellWt V X U regs c :=
  sum_nonneg fun i _ => nval_nonneg i _

theorem nval_le_cellWt (c : AttemptCell n k C) (i : Fin k) :
    nval V X U i (cellSet regs c) ≤ cellWt V X U regs c :=
  single_le_sum (f := fun i => nval V X U i (cellSet regs c)) (fun j _ => nval_nonneg j _)
    (mem_univ i)

end Basics

/-! ## The programs of one attempt -/

/-- The start of the first interval of a chart. -/
def startPos (Cc : Chart n) : ChartPos := ⟨0, (chartSeg Cc 0).seg.leftReg⟩

/-- The half-value mark of buyer `i` in a cell: a position before which she sees half of her
value of the cell. A buyer that is not positive gets the start of the cell. -/
def halfMarkM (X : AttemptCtx n k) (Cc : Chart n) (rawR : Fin k → Reg) (i : Fin k) :
    ProgM n ChartPos :=
  if i ∈ X.posB then do
    let h ← emitDiv (rawR i) X.twoR
    markChartAtTargetM Cc (X.buyer i) h
  else pure (startPos Cc)

/-- The rank of mark `i`: the number of marks at or before it, read off the comparisons
`cmp i j`, which tell whether mark `j` is at or before mark `i`. -/
def rankOf (cmp : Fin k → Fin k → Bool) (i : Fin k) : ℕ :=
  (univ.filter fun j => cmp i j = true).card

/-- Bisect a cell at a weighted median of the half-value marks, weighting each mark by the
buyer's normalized value of the cell. We compare the marks in chart order and sort them by their
ranks. Both children inherit the fractions of the cell. -/
def bisectM [NeZero k] (X : AttemptCtx n k) (cell : AttemptCell n k C) :
    ProgM n (List (AttemptCell n k C)) := do
  let marks ← ofFnM k (halfMarkM X cell.chart cell.rawR)
  let cmp ← ofFnM k fun i => ofFnM k fun j => cmpChartPosM (marks j) (marks i)
  let rk ← ofFnM k fun i => emitNat (rankOf cmp i)
  let med ← weightedMedianM rk cell.valR
  let parts ← splitChartAtPosM cell.chart X.readers (marks med)
  let rawL ← ofFnM k fun i =>
    if i ∈ X.posB then totalChartValM parts.1 (X.buyer i) else pure X.zR
  let rawRt ← ofFnM k fun i =>
    if i ∈ X.posB then emitSub (cell.rawR i) (rawL i) else pure X.zR
  let valL ← ofFnM k fun i =>
    if i ∈ X.posB then emitDiv (rawL i) (X.totR i) else pure X.zR
  let valRt ← ofFnM k fun i =>
    if i ∈ X.posB then emitDiv (rawRt i) (X.totR i) else pure X.zR
  pure [⟨parts.1, rawL, valL, cell.fR⟩, ⟨parts.2, rawRt, valRt, cell.fR⟩]

/-- The first color with a positive fraction, read off the positivity pattern. -/
def firstPos [NeZero C] (pos : Fin C → Bool) : Fin C :=
  ((List.finRange C).find? fun d => pos d).getD 0

/-- The fractions that send a whole cell to the color `d₀`. -/
def assignReg (X : AttemptCtx n k) (d₀ : Fin C) : Fin C → Reg :=
  fun d => if d = d₀ then X.oneR else X.zR

/-- One cell after the reduction of a round. A cell that is not free stays as it is. A free cell
of zero mass goes to its first positive color. Any other free cell is bisected. -/
def processCellM [NeZero k] [NeZero C] (X : AttemptCtx n k) (cell : AttemptCell n k C) :
    ProgM n (List (AttemptCell n k C)) := do
  let pos ← ofFnM C fun d => emitLt X.zR (cell.fR d)
  if 2 ≤ (univ.filter fun d => pos d = true).card then do
    let W ← sumRegsM X.zR k cell.valR
    let hasMass ← emitLt X.zR W
    if hasMass then bisectM X cell
    else pure [{ cell with fR := assignReg X (firstPos pos) }]
  else pure [cell]

/-- All cells after the reduction of a round. -/
def processCellsM [NeZero k] [NeZero C] (X : AttemptCtx n k) :
    List (AttemptCell n k C) → ProgM n (List (AttemptCell n k C))
  | [] => pure []
  | c :: cs => do
    let a ← processCellM X c
    let b ← processCellsM X cs
    pure (a ++ b)

/-! ## Ranks of marks in a total preorder -/

/-- Ranks by counting compare like the marks: `rank i ≤ rank j` if and only if mark `i` is at or
before mark `j`. -/
theorem rankOf_le_iff {R : Fin k → Fin k → Prop} (hrefl : ∀ i, R i i)
    (htrans : ∀ a b c, R a b → R b c → R a c) (htot : ∀ a b, R a b ∨ R b a)
    {cmp : Fin k → Fin k → Bool} (hcmp : ∀ i j, cmp i j = true ↔ R j i) (i j : Fin k) :
    rankOf cmp i ≤ rankOf cmp j ↔ R i j := by
  unfold rankOf
  constructor
  · intro hle
    by_contra hij
    have hji : R j i := (htot i j).resolve_left hij
    have hsub : univ.filter (fun j' => cmp j j' = true) ⊂ univ.filter (fun j' => cmp i j' = true) := by
      refine Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.mpr ⟨i, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, hcmp] at hx ⊢
        exact htrans _ _ _ hx hji
      · simp [hcmp, hrefl i]
      · simpa [hcmp] using hij
    have := Finset.card_lt_card hsub
    omega
  · intro hij
    refine Finset.card_le_card fun x hx => ?_
    simp only [mem_filter, mem_univ, true_and, hcmp] at hx ⊢
    exact htrans _ _ _ hx hij

theorem atOrBefore_of_isPrefix {regs regs' : List ℝ} (h : regs <+: regs') {p₁ p₂ : ChartPos}
    (h₁ : p₁.ptReg < regs.length) (h₂ : p₂.ptReg < regs.length) :
    AtOrBefore regs' p₁ p₂ ↔ AtOrBefore regs p₁ p₂ := by
  unfold AtOrBefore
  rw [evalReg_of_isPrefix h h₁, evalReg_of_isPrefix h h₂]

/-! ## Bisecting one cell -/

/-- The operations of `bisectM` on a cell whose chart has `ℓ` intervals. -/
def bisectOps (k ℓ : ℕ) : ℕ :=
  k * (6 * ℓ + 11) + k * (k * 1) + k * 1 + (k ^ 2 + 3 * k + 3) + (2 * k + 10) + k * (ℓ + 2) +
    k * 1 + k * 1 + k * 1

section Bisect

variable {X : AttemptCtx n k} {U : Set ℝ} {regs : List ℝ}

theorem cellWt_pos_ne_nil {c : AttemptCell n k C} (hW : 0 < cellWt V X U regs c) :
    c.chart ≠ [] := by
  intro h
  have : cellWt V X U regs c = 0 := by
    unfold cellWt cellSet
    rw [h, chartSet_nil]
    simp [nval_empty]
  linarith

/-- **Bisecting a cell.** A cell of positive mass splits into two cells that inherit the
fractions, partition the cell, and each keep at most `3/4` of its value summed over the buyers.
It takes at most `2 k` queries. -/
theorem bisectM_spec [NeZero k] {cell : AttemptCell n k C} (hX : CtxOK V X U regs)
    (hc : CellOK V X U regs cell) (hW : 0 < cellWt V X U regs cell) :
    ProgSpec (bisectM X cell) V regs (2 * k) (bisectOps k cell.chart.length) fun out regs' =>
      ∃ L R : AttemptCell n k C, out = [L, R] ∧ L.fR = cell.fR ∧ R.fR = cell.fR ∧
        CellOK V X U regs' L ∧ CellOK V X U regs' R ∧
        Disjoint (cellSet regs' L) (cellSet regs' R) ∧
        cellSet regs' L ∪ cellSet regs' R = cellSet regs cell ∧
        L.chart.length + R.chart.length ≤ cell.chart.length + 1 ∧
        cellWt V X U regs' L ≤ 3 / 4 * cellWt V X U regs cell ∧
        cellWt V X U regs' R ≤ 3 / 4 * cellWt V X U regs cell := by
  set Cc := cell.chart with hCcdef
  set ℓ := Cc.length with hℓ
  have hCc : ChartValid regs V X.readers Cc := hc.valid
  have hne : Cc ≠ [] := cellWt_pos_ne_nil hW
  have hlen : 0 < Cc.length := List.length_pos_iff.mpr hne
  unfold bisectM bisectOps
  -- The half-value marks.
  refine ProgSpec.bind_sub (ofFnM_specQ (q := 1) (c := 6 * ℓ + 11)
      (fun i (pos : ChartPos) regs₁ => regs <+: regs₁ ∧ pos.Valid regs₁ Cc ∧
        (i ∈ X.posB → (V (X.buyer i)).val (prefixSet regs₁ Cc pos) =
          (V (X.buyer i)).val (cellSet regs cell) / 2))
      (fun i pos regs₁ regs₂ hp ⟨hp₁, hv, hval⟩ => ⟨hp₁.trans hp,
        hv.of_isPrefix (hCc.of_isPrefix hp₁) hp, fun hi => by
          rw [(hCc.of_isPrefix hp₁).prefixSet_of_isPrefix hv hp]; exact hval hi⟩)
      fun i regsCur hpc => ?_) (by omega) (by omega) fun marks regsM hpM hmarks => ?_
  · have hCcur := hCc.of_isPrefix hpc
    unfold halfMarkM
    refine ProgSpec.ite' (fun hi => ?_) (fun hi => ?_)
    · have hraw := ((hc.raw i hi).mono hpc)
      have htwo := (hX.two.mono hpc)
      refine ProgSpec.bind_sub (emitDiv_regIs hraw htwo two_ne_zero) (Nat.zero_le _)
        (by omega) fun h regs₁ hp₁ hh => ?_
      have hC₁ := hCcur.of_isPrefix hp₁
      have hset₁ : chartSet regs₁ Cc = cellSet regs cell := by
        rw [hC₁.chartSet_of_isPrefix (List.prefix_refl _)]
        exact (hCc.chartSet_of_isPrefix (hpc.trans hp₁))
      have hv0 : 0 ≤ (V (X.buyer i)).val (cellSet regs cell) := (V _).val_nonneg _
      refine (markChartAtTargetM_spec hC₁ hne (hX.readers i hi) hh.1 ?_ ?_).mono le_rfl
        (by omega) fun pos regs' hp' hm => ⟨(hpc.trans hp₁).trans hp', hm.valid, fun _ => ?_⟩
      · rw [hh.2]; positivity
      · rw [hh.2, hset₁]; linarith
      · rw [hm.val_eq, hh.2]
    · exact ProgSpec.pure_le ⟨hpc, hCcur.start_valid hlen, fun h => absurd h hi⟩
  have hCM := hCc.of_isPrefix hpM
  have hvM : ∀ i, (marks i).Valid regsM Cc := fun i => (hmarks i).2.1
  -- Chart order of the marks.
  refine ProgSpec.bind_sub (ofFnM_spec (c := k * 1)
      (fun i (row : Fin k → Bool) _ => ∀ j, row j = true ↔ AtOrBefore regsM (marks j) (marks i))
      (fun _ _ _ _ _ h => h) fun i regs₁ hp₁ => ofFnM_spec (c := 1)
        (fun j b _ => b = true ↔ AtOrBefore regsM (marks j) (marks i)) (fun _ _ _ _ _ h => h)
        fun j regs₂ hp₂ => ?_) (Nat.zero_le _) (by omega) fun cmp regs₃ hp₃ hcmp => ?_
  · have hp := hp₁.trans hp₂
    refine (cmpChartPosM_spec (lt_length_of_isPrefix hp (hvM j).2.1)
      (lt_length_of_isPrefix hp (hvM i).2.1)).weaken fun b _ _ ⟨_, hb, _⟩ => ?_
    rw [hb, atOrBefore_of_isPrefix hp (hvM j).2.1 (hvM i).2.1]
  -- The ranks.
  refine ProgSpec.bind_sub (ofFnM_spec (c := 1)
      (fun i r regs₁ => RegIs regs₁ r (rankOf cmp i : ℝ)) (fun _ _ _ _ hp h => h.mono hp)
      fun i regs₁ _ => emitNat_spec (rankOf cmp i)) (Nat.zero_le _) (by omega)
    fun rk regs₄ hp₄ hrk => ?_
  have hp04 : regs <+: regs₄ := hpM.trans (hp₃.trans hp₄)
  have hval₄ : ∀ i, RegIs regs₄ (cell.valR i) (nval V X U i (cellSet regs cell)) :=
    fun i => (hc.val i).mono hp04
  -- The weighted median.
  refine ProgSpec.bind_sub (weightedMedianM_eq rk cell.valR (fun i => (hrk i).1)
      (fun i => (hval₄ i).1)) (Nat.zero_le _) (by omega) fun med regs₅ hp₅ hmed => ?_
  have hmed' : med = weightedMedian (fun i => (rankOf cmp i : ℝ))
      (fun i => nval V X U i (cellSet regs cell)) := by
    rw [hmed]
    congr 1
    · exact funext fun i => (hrk i).2
    · exact funext fun i => (hval₄ i).2
  -- The split at the median mark.
  have hpM5 : regsM <+: regs₅ := hp₃.trans (hp₄.trans hp₅)
  have hC₅ := hCM.of_isPrefix hpM5
  have hv₅ : (marks med).Valid regs₅ Cc := (hvM med).of_isPrefix hCM hpM5
  have hrc := hX.readers_card
  refine ProgSpec.bind_sub (splitChartAtPosM_spec hC₅ hv₅) (by omega)
    (by omega) fun parts regs₆ hp₆ hsplit => ?_
  set Cl := parts.1
  set Cr := parts.2
  have hCl := hsplit.left_valid
  have hCr := hsplit.right_valid
  have hClen : Cl.length ≤ ℓ + 1 := by
    have := hsplit.length_le
    have hℓ' : ℓ = cell.chart.length := rfl
    omega
  have hp06 : regs <+: regs₆ := (hpM.trans hpM5).trans hp₆
  have hU6 : chartSet regs₅ Cc = cellSet regs cell := hCc.chartSet_of_isPrefix (hpM.trans hpM5)
  -- The values of the left child.
  refine ProgSpec.bind_sub (ofFnM_spec (c := ℓ + 2)
      (fun i r regs₁ => i ∈ X.posB → RegIs regs₁ r ((V (X.buyer i)).val (chartSet regs₆ Cl)))
      (fun _ _ _ _ hp h hi => (h hi).mono hp) fun i regs₁ hp₁ => ?_) (Nat.zero_le _) (by omega)
    fun rawL regs₇ hp₇ hrawL => ?_
  · refine ProgSpec.ite' (fun hi => ?_) (fun hi => ProgSpec.pure_le fun h => absurd h hi)
    refine (totalChartValM_spec (hCl.of_isPrefix hp₁) (hX.readers i hi)).mono le_rfl
      (by omega) fun r regs' _ hr _ => ⟨hr.1, ?_⟩
    rw [hr.2, hCl.chartSet_of_isPrefix hp₁]
  -- The values of the right child.
  have hp67 := hp₆.trans hp₇
  refine ProgSpec.bind_sub (ofFnM_spec (c := 1)
      (fun i r regs₁ => i ∈ X.posB → RegIs regs₁ r ((V (X.buyer i)).val (chartSet regs₆ Cr)))
      (fun _ _ _ _ hp h hi => (h hi).mono hp) fun i regs₁ hp₁ => ?_) (Nat.zero_le _) (by omega)
    fun rawRt regs₈ hp₈ hrawRt => ?_
  · refine ProgSpec.ite' (fun hi => ?_) (fun hi => ProgSpec.pure_le fun h => absurd h hi)
    refine (emitSub_regIs (((hc.raw i hi).mono (hp06.trans hp₇)).mono hp₁)
      ((hrawL i hi).mono hp₁)).weaken fun r regs' _ hr _ => ?_
    have hadd := hsplit.val_add (X.buyer i)
    rw [hU6] at hadd
    convert hr using 1
    linarith
  -- The normalized values of the children.
  have hp08 : regs <+: regs₈ := hp06.trans (hp₇.trans hp₈)
  refine ProgSpec.bind_sub (ofFnM_spec (c := 1)
      (fun i r regs₁ => RegIs regs₁ r (nval V X U i (chartSet regs₆ Cl)))
      (fun _ _ _ _ hp h => h.mono hp) fun i regs₁ hp₁ => ?_) (Nat.zero_le _) (by omega)
    fun valL regs₉ hp₉ hvalL => ?_
  · refine ProgSpec.ite' (fun hi => ?_) (fun hi => ProgSpec.pure_le ?_)
    · refine (emitDiv_regIs (((hrawL i hi).mono hp₈).mono hp₁) ((hX.tot i hi).mono
        (hp08.trans hp₁)) (hX.tot_pos i hi).ne').weaken fun r regs' _ hr => ?_
      simpa [nval, hi] using hr
    · simpa [nval, hi] using (hX.z.mono (hp08.trans hp₁))
  have hp09 := hp08.trans hp₉
  refine ProgSpec.bind_sub (ofFnM_spec (c := 1)
      (fun i r regs₁ => RegIs regs₁ r (nval V X U i (chartSet regs₆ Cr)))
      (fun _ _ _ _ hp h => h.mono hp) fun i regs₁ hp₁ => ?_) (Nat.zero_le _) (by omega)
    fun valRt regs₁₀ hp₁₀ hvalRt => ?_
  · refine ProgSpec.ite' (fun hi => ?_) (fun hi => ProgSpec.pure_le ?_)
    · refine (emitDiv_regIs (((hrawRt i hi).mono hp₉).mono hp₁) ((hX.tot i hi).mono
        (hp09.trans hp₁)) (hX.tot_pos i hi).ne').weaken fun r regs' _ hr => ?_
      simpa [nval, hi] using hr
    · simpa [nval, hi] using (hX.z.mono (hp09.trans hp₁))
  -- The two children.
  have hp6f : regs₆ <+: regs₁₀ := hp₇.trans (hp₈.trans (hp₉.trans hp₁₀))
  have hSL : cellSet regs₁₀ ⟨Cl, rawL, valL, cell.fR⟩ = chartSet regs₆ Cl :=
    hCl.chartSet_of_isPrefix hp6f
  have hSR : cellSet regs₁₀ ⟨Cr, rawRt, valRt, cell.fR⟩ = chartSet regs₆ Cr :=
    hCr.chartSet_of_isPrefix hp6f
  have hunion : chartSet regs₆ Cl ∪ chartSet regs₆ Cr = cellSet regs cell := by
    rw [hsplit.union_eq, hU6]
  have hcf := hc.mono (hp09.trans hp₁₀)
  refine ProgSpec.pure_le ⟨⟨Cl, rawL, valL, cell.fR⟩, ⟨Cr, rawRt, valRt, cell.fR⟩, rfl, rfl, rfl,
    ⟨hCl.of_isPrefix hp6f, fun i hi => ?_, fun i => ?_, hcf.frac, hcf.frac_nonneg, hcf.frac_sum⟩,
    ⟨hCr.of_isPrefix hp6f, fun i hi => ?_, fun i => ?_, hcf.frac, hcf.frac_nonneg, hcf.frac_sum⟩,
    by rw [hSL, hSR]; exact hsplit.disjoint, by rw [hSL, hSR]; exact hunion,
    hsplit.length_le, ?_⟩
  · rw [hSL]; exact ((hrawL i hi).mono hp₈).mono (hp₉.trans hp₁₀)
  · rw [hSL]; exact (hvalL i).mono hp₁₀
  · rw [hSR]; exact (hrawRt i hi).mono (hp₉.trans hp₁₀)
  · rw [hSR]; exact hvalRt i
  -- The three-quarters decay.
  unfold cellWt
  rw [hSL, hSR]
  have hdisj := hsplit.disjoint
  have hmeasR : MeasurableSet (chartSet regs₆ Cr) := hCr.measurableSet
  have hsum : ∀ i, nval V X U i (chartSet regs₆ Cl) + nval V X U i (chartSet regs₆ Cr) =
      nval V X U i (cellSet regs cell) := fun i => by
    rw [← nval_union hdisj hmeasR, hunion]
  -- The marks compare like their ranks.
  have hrank : ∀ i j, (rankOf cmp i : ℝ) ≤ rankOf cmp j ↔
      AtOrBefore regsM (marks i) (marks j) := fun i j => by
    rw [Nat.cast_le]
    exact rankOf_le_iff (R := fun a b => AtOrBefore regsM (marks a) (marks b))
      (fun a => atOrBefore_refl _ _) (fun a b c h₁ h₂ => h₁.trans h₂)
      (fun a b => atOrBefore_total _ _ _) (fun i j => hcmp i j) i j
  -- The left child is the cake before the median mark.
  have hleft : ∀ j : Fin n, (V j).val (chartSet regs₆ Cl) =
      (V j).val (prefixSet regsM Cc (marks med)) := fun j => by
    rw [hsplit.left_eq, hCM.prefixSet_of_isPrefix (hvM med) hpM5]
  have hhalf : ∀ i ∈ X.posB, (V (X.buyer i)).val (prefixSet regsM Cc (marks i)) =
      (V (X.buyer i)).val (cellSet regs cell) / 2 := fun i hi => (hmarks i).2.2 hi
  have key := three_quarters_decay (fun i => (rankOf cmp i : ℝ))
    (fun i => nval V X U i (cellSet regs cell)) (fun i => nval V X U i (chartSet regs₆ Cl))
    (fun i => nval V X U i (chartSet regs₆ Cr)) (fun i => nval_nonneg i _) hW
    (fun i => ⟨nval_nonneg i _, nval_nonneg i _, hsum i⟩) ?_ ?_
  · exact key
  · intro i hi
    rw [← hmed'] at hi
    have hab := (hrank med i).mp hi
    simp only [nval]
    split_ifs with hpos
    · have h1 := (hCM.val_prefixSet_mono (hvM med) hab (X.buyer i))
      rw [← hleft, hhalf i hpos] at h1
      rw [div_div, mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right h1 ((V _).val_nonneg _)
    · simp
  · intro i hi
    rw [← hmed'] at hi
    have hab := (hrank i med).mp hi
    simp only [nval]
    split_ifs with hpos
    · have h1 := (hCM.val_prefixSet_mono (hvM i) hab (X.buyer i))
      rw [← hleft, hhalf i hpos] at h1
      have hadd := hsplit.val_add (X.buyer i)
      rw [hU6] at hadd
      rw [div_div, mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right (by linarith) ((V _).val_nonneg _)
    · simp

end Bisect

/-! ## Processing the cells of a round -/

/-- `1` for a free cell and `0` otherwise. -/
noncomputable def freeInd (regs : List ℝ) (c : AttemptCell n k C) : ℕ :=
  if FreeF (fvals regs c) then 1 else 0

/-- The operations of `processCellM` on a cell whose chart has `ℓ` intervals. -/
def cellOps (k C ℓ : ℕ) : ℕ := C * 1 + (k + 1 + bisectOps k ℓ)

/-- What processing one cell achieves. The output cells partition the cell and keep the
values of the colors. They can only increase `ℓ₁` differences. An output cell is free only if
the cell was free, and then it keeps at most `3/4` of its value. -/
structure ProcPost (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ)
    (regs : List ℝ) (cell : AttemptCell n k C) (out : List (AttemptCell n k C))
    (regs' : List ℝ) : Prop where
  ok : ∀ c ∈ out, CellOK V X U regs' c
  disj : out.Pairwise fun a b => Disjoint (cellSet regs' a) (cellSet regs' b)
  cover : (⋃ c ∈ out, cellSet regs' c) = cellSet regs cell
  cv : ∀ i d, cvL V X U regs' out i d =
    nval V X U i (cellSet regs cell) * evalReg regs (cell.fR d)
  l1 : ∀ a b, |nval V X U a (cellSet regs cell) - nval V X U b (cellSet regs cell)| ≤
    l1L V X U regs' out a b
  free : ∀ c ∈ out, FreeF (fvals regs' c) →
    FreeF (fvals regs cell) ∧ cellWt V X U regs' c ≤ 3 / 4 * cellWt V X U regs cell
  count : freeCount regs' out ≤ 2 * freeInd regs cell
  len : out.length ≤ 1 + freeInd regs cell
  seg : segCount out ≤ cell.chart.length + freeInd regs cell

section Process

variable {X : AttemptCtx n k} {U : Set ℝ} {regs regs' : List ℝ}

theorem procPost_single {cell c' : AttemptCell n k C} (hc : CellOK V X U regs cell)
    (hp : regs <+: regs') (hc' : CellOK V X U regs' c') (hchart : c'.chart = cell.chart)
    (hnf : ¬FreeF (fvals regs' c'))
    (hcv : ∀ i d, nval V X U i (cellSet regs cell) * evalReg regs' (c'.fR d) =
      nval V X U i (cellSet regs cell) * evalReg regs (cell.fR d)) :
    ProcPost V X U regs cell [c'] regs' := by
  have hset : cellSet regs' c' = cellSet regs cell := by
    unfold cellSet; rw [hchart]; exact hc.valid.chartSet_of_isPrefix hp
  refine ⟨fun c hc => ?_, List.pairwise_singleton _ _, by simp [hset], fun i d => ?_,
    fun a b => ?_, fun c hc hf => ?_, ?_, by simp, ?_⟩
  · rw [List.mem_singleton.mp hc]; exact hc'
  · simp [cvL, hset, hcv]
  · simp [l1L, hset]
  · rw [List.mem_singleton.mp hc] at hf; exact absurd hf hnf
  · simp [freeCount, hnf]
  · simp [segCount, hchart]

theorem procPost_pair {cell L R : AttemptCell n k C} (hc : CellOK V X U regs cell)
    (hfree : FreeF (fvals regs cell)) (hp : regs <+: regs') (hLf : L.fR = cell.fR)
    (hRf : R.fR = cell.fR) (hL : CellOK V X U regs' L) (hR : CellOK V X U regs' R)
    (hd : Disjoint (cellSet regs' L) (cellSet regs' R))
    (hu : cellSet regs' L ∪ cellSet regs' R = cellSet regs cell)
    (hlen : L.chart.length + R.chart.length ≤ cell.chart.length + 1)
    (hwL : cellWt V X U regs' L ≤ 3 / 4 * cellWt V X U regs cell)
    (hwR : cellWt V X U regs' R ≤ 3 / 4 * cellWt V X U regs cell) :
    ProcPost V X U regs cell [L, R] regs' := by
  have hmR : MeasurableSet (cellSet regs' R) := hR.valid.measurableSet
  have hsum : ∀ i, nval V X U i (cellSet regs' L) + nval V X U i (cellSet regs' R) =
      nval V X U i (cellSet regs cell) := fun i => by rw [← nval_union hd hmR, hu]
  have hind : freeInd regs cell = 1 := by simp [freeInd, hfree]
  refine ⟨fun c hc => ?_, ?_, ?_, fun i d => ?_, fun a b => ?_, fun c hc _ => ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hL
    · exact hR
  · simpa using hd
  · simp [← hu]
  · have hg := evalReg_of_isPrefix hp (hc.frac d)
    simp only [cvL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hLf,
      hRf, hg, ← hsum i]
    ring
  · simp only [l1L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [← hsum a, ← hsum b]
    calc |nval V X U a (cellSet regs' L) + nval V X U a (cellSet regs' R) -
          (nval V X U b (cellSet regs' L) + nval V X U b (cellSet regs' R))|
        = |(nval V X U a (cellSet regs' L) - nval V X U b (cellSet regs' L)) +
          (nval V X U a (cellSet regs' R) - nval V X U b (cellSet regs' R))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hfree, hwL⟩
    · exact ⟨hfree, hwR⟩
  · rw [hind]
    unfold freeCount
    exact (List.length_filter_le _ _).trans (by simp)
  · simp [hind]
  · simp only [segCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hind]
    omega

/-- **Processing one cell.** It asks `2 k` queries if the cell is free and none otherwise. -/
theorem processCellM_spec [NeZero k] [NeZero C] {cell : AttemptCell n k C}
    (hX : CtxOK V X U regs) (hc : CellOK V X U regs cell) :
    ProgSpec (processCellM X cell) V regs (2 * k * freeInd regs cell)
      (cellOps k C cell.chart.length) (ProcPost V X U regs cell) := by
  unfold processCellM cellOps
  have hfv : ∀ d, RegIs regs (cell.fR d) (fvals regs cell d) := fun d => ⟨hc.frac d, rfl⟩
  refine ProgSpec.bind_sub (ofFnM_spec (c := 1) (fun d b _ => b = decide (0 < fvals regs cell d))
      (fun _ _ _ _ _ h => h) fun d regs₁ hp₁ =>
        (emitLt_regIs (hX.z.mono hp₁) ((hfv d).mono hp₁)).weaken fun _ _ _ h => h.2)
    (Nat.zero_le _) (Nat.le_add_right _ _) fun pos regs₁ hp₁ hpos => ?_
  obtain rfl : pos = fun d => decide (0 < fvals regs cell d) := funext hpos
  have hcond : (univ.filter fun d => decide (0 < fvals regs cell d) = true) =
      univ.filter fun d => 0 < fvals regs cell d := by simp
  rw [hcond]
  refine ProgSpec.ite' (fun hfree => ?_) (fun hnf => ?_)
  · have hind : freeInd regs cell = 1 := by simp [freeInd, FreeF, hfree]
    rw [hind, Nat.add_sub_cancel_left]
    have hX₁ := hX.mono hp₁
    have hc₁ := hc.mono hp₁
    refine ProgSpec.bind_sub (sumRegsM_spec hX₁.z (x := fun i => nval V X U i (cellSet regs₁ cell))
      fun i => hc₁.val i) (Nat.zero_le _) (by omega) fun W regs₂ hp₂ hW => ?_
    refine ProgSpec.bind_sub (emitLt_regIs (hX₁.z.mono hp₂) hW) (Nat.zero_le _) (by omega)
      fun hasMass regs₃ _ ⟨hr₃, hm⟩ => ?_
    subst regs₃
    have hp02 := hp₁.trans hp₂
    have hwt : cellWt V X U regs₁ cell = cellWt V X U regs cell := cellWt_of_isPrefix hc hp₁
    refine ProgSpec.ite' (fun hb => ?_) (fun hb => ?_)
    · have hW0 : 0 < cellWt V X U regs₂ cell := by
        rw [cellWt_of_isPrefix hc hp02, ← hwt]
        rw [hm] at hb
        simpa [cellWt] using hb
      refine (bisectM_spec (hX.mono hp02) (hc.mono hp02) hW0).mono (by omega) (by omega)
        fun out regs' hp' ⟨L, R, hout, hLf, hRf, hL, hR, hd, hu, hlen, hwL, hwR⟩ => ?_
      subst hout
      rw [cellSet_of_isPrefix hc.valid hp02] at hu
      rw [cellWt_of_isPrefix hc hp02] at hwL hwR
      exact procPost_pair hc (by simpa [FreeF] using hfree) (hp02.trans hp') hLf hRf hL hR hd hu
        hlen hwL hwR
    · -- A free cell of zero mass goes to its first positive color.
      have hW0 : cellWt V X U regs cell ≤ 0 := by
        have : ¬(0 < cellWt V X U regs₁ cell) := by
          intro h; rw [hm] at hb; simp at hb; unfold cellWt at h; linarith
        rw [← hwt]; linarith
      have hzero : ∀ i, nval V X U i (cellSet regs cell) = 0 := by
        intro i
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nval_nonneg (V := V) (X := X)
          (U := U) j (cellSet regs cell))).mp (le_antisymm hW0 (cellWt_nonneg cell))
        exact hall i (mem_univ i)
      set d₀ := firstPos fun d => decide (0 < fvals regs cell d)
      have hXf := hX.mono hp02
      have hval : ∀ d, evalReg regs₂ (assignReg X d₀ d) = if d = d₀ then 1 else 0 := by
        intro d; unfold assignReg; split_ifs
        · exact hXf.one.2
        · exact hXf.z.2
      refine ProgSpec.pure_le (procPost_single hc hp02 ?_ rfl ?_ fun i d => by
        rw [hzero i, zero_mul, zero_mul])
      · have hcf := hc.mono hp02
        refine ⟨hcf.valid, hcf.raw, hcf.val, fun d => ?_, fun d => ?_, ?_⟩
        · show assignReg X d₀ d < _
          unfold assignReg; split_ifs
          · exact hXf.one.1
          · exact hXf.z.1
        · show 0 ≤ evalReg regs₂ (assignReg X d₀ d)
          rw [hval]; split_ifs <;> norm_num
        · show ∑ d, evalReg regs₂ (assignReg X d₀ d) = 1
          simp [hval]
      · unfold FreeF fvals
        simp only [hval]
        have : (univ.filter fun d : Fin C => (0 : ℝ) < if d = d₀ then 1 else 0) = {d₀} := by
          ext d; by_cases h : d = d₀ <;> simp [h]
        rw [this, card_singleton]
        omega
  · have hind : freeInd regs cell = 0 := by simp [freeInd, FreeF, hnf]
    rw [hind]
    refine ProgSpec.pure_le (procPost_single hc hp₁ (hc.mono hp₁) rfl ?_ fun i d => by
      rw [evalReg_of_isPrefix hp₁ (hc.frac d)])
    rw [hc.fvals_of_isPrefix hp₁]
    simpa [FreeF] using hnf

/-- The operations of `processCellsM` on a list of cells. -/
def procOps (k C : ℕ) (cells : List (AttemptCell n k C)) : ℕ :=
  (cells.map fun c => cellOps k C c.chart.length).sum

/-- What processing a list of cells achieves. -/
structure ProcsPost (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ)
    (regs : List ℝ) (cells out : List (AttemptCell n k C)) (regs' : List ℝ) : Prop where
  ok : ∀ c ∈ out, CellOK V X U regs' c
  disj : out.Pairwise fun a b => Disjoint (cellSet regs' a) (cellSet regs' b)
  cover : (⋃ c ∈ out, cellSet regs' c) = ⋃ c ∈ cells, cellSet regs c
  cv : ∀ i d, cvL V X U regs' out i d = cvL V X U regs cells i d
  l1 : ∀ a b, l1L V X U regs cells a b ≤ l1L V X U regs' out a b
  free : ∀ c ∈ out, FreeF (fvals regs' c) → ∃ c₀ ∈ cells, FreeF (fvals regs c₀) ∧
    cellWt V X U regs' c ≤ 3 / 4 * cellWt V X U regs c₀
  count : freeCount regs' out ≤ 2 * freeCount regs cells
  len : out.length ≤ cells.length + freeCount regs cells
  seg : segCount out ≤ segCount cells + freeCount regs cells

theorem freeCount_cons (regs : List ℝ) (c : AttemptCell n k C) (cs : List (AttemptCell n k C)) :
    freeCount regs (c :: cs) = freeInd regs c + freeCount regs cs := by
  unfold freeCount freeInd
  by_cases h : FreeF (fvals regs c) <;> simp [h, Nat.add_comm]

theorem freeCount_append (regs : List ℝ) (a b : List (AttemptCell n k C)) :
    freeCount regs (a ++ b) = freeCount regs a + freeCount regs b := by
  simp [freeCount, List.filter_append]

theorem cvL_append (regs : List ℝ) (a b : List (AttemptCell n k C)) (i : Fin k) (d : Fin C) :
    cvL V X U regs (a ++ b) i d = cvL V X U regs a i d + cvL V X U regs b i d := by
  simp [cvL]

theorem l1L_append (regs : List ℝ) (a b : List (AttemptCell n k C)) (i j : Fin k) :
    l1L V X U regs (a ++ b) i j = l1L V X U regs a i j + l1L V X U regs b i j := by
  simp [l1L]

theorem segCount_append (a b : List (AttemptCell n k C)) :
    segCount (a ++ b) = segCount a + segCount b := by
  simp [segCount]

/-- **Processing the cells of a round.** It asks `2 k` queries per free cell. -/
theorem processCellsM_spec [NeZero k] [NeZero C] :
    ∀ (cells : List (AttemptCell n k C)) (regs₀ : List ℝ), CtxOK V X U regs₀ →
      (∀ c ∈ cells, CellOK V X U regs₀ c) →
      cells.Pairwise (fun a b => Disjoint (cellSet regs₀ a) (cellSet regs₀ b)) →
      ProgSpec (processCellsM X cells) V regs₀ (2 * k * freeCount regs₀ cells)
        (procOps k C cells) (ProcsPost V X U regs₀ cells)
  | [], _, _, _, _ => ProgSpec.pure_le ⟨by simp, List.Pairwise.nil, by simp, by simp [cvL],
      by simp [l1L], by simp, by simp [freeCount], by simp, by simp [segCount]⟩
  | c :: cs, regs, hX, hok, hdisj => by
    rw [List.pairwise_cons] at hdisj
    have hc := hok c List.mem_cons_self
    have hcs : ∀ c' ∈ cs, CellOK V X U regs c' := fun c' h => hok c' (List.mem_cons_of_mem _ h)
    unfold processCellsM procOps
    rw [freeCount_cons, List.map_cons, List.sum_cons]
    refine ProgSpec.bind_sub (processCellM_spec hX hc) (by rw [Nat.mul_add]; omega) (by omega)
      fun a regs₁ hp₁ ha => ?_
    have hcs₁ : ∀ c' ∈ cs, CellOK V X U regs₁ c' := fun c' h => (hcs c' h).mono hp₁
    have hdisj₁ : cs.Pairwise fun a b => Disjoint (cellSet regs₁ a) (cellSet regs₁ b) := by
      refine hdisj.2.imp_of_mem fun {x y} hx hy hd => ?_
      rw [cellSet_of_isPrefix (hcs x hx).valid hp₁, cellSet_of_isPrefix (hcs y hy).valid hp₁]
      exact hd
    have hfc : freeCount regs₁ cs = freeCount regs cs := freeCount_of_isPrefix hcs hp₁
    refine ProgSpec.bind_sub (processCellsM_spec cs regs₁ (hX.mono hp₁) hcs₁ hdisj₁)
      (by rw [hfc, Nat.mul_add]; omega) (by unfold procOps; omega) fun b regs₂ hp₂ hb => ?_
    refine ProgSpec.pure_le ?_
    have hSa : ∀ x ∈ a, cellSet regs₂ x = cellSet regs₁ x := fun x hx =>
      cellSet_of_isPrefix (ha.ok x hx).valid hp₂
    have hcs_set : (⋃ x ∈ cs, cellSet regs₁ x) = ⋃ x ∈ cs, cellSet regs x :=
      Set.iUnion₂_congr fun x hx => cellSet_of_isPrefix (hcs x hx).valid hp₁
    have hcovA : (⋃ x ∈ a, cellSet regs₂ x) = cellSet regs c := by
      rw [← ha.cover]; exact Set.iUnion₂_congr fun x hx => hSa x hx
    have hcovB : (⋃ y ∈ b, cellSet regs₂ y) = ⋃ x ∈ cs, cellSet regs x := by
      rw [← hcs_set, ← hb.cover]
    have hsubA : ∀ x ∈ a, cellSet regs₂ x ⊆ cellSet regs c := fun x hx => by
      rw [← hcovA]
      exact Set.subset_iUnion₂ (s := fun y (_ : y ∈ a) => cellSet regs₂ y) x hx
    have hsubB : ∀ y ∈ b, cellSet regs₂ y ⊆ ⋃ x ∈ cs, cellSet regs x := fun y hy => by
      rw [← hcovB]
      exact Set.subset_iUnion₂ (s := fun y (_ : y ∈ b) => cellSet regs₂ y) y hy
    have hcvA : ∀ i d, cvL V X U regs₂ a i d =
        nval V X U i (cellSet regs c) * evalReg regs (c.fR d) := fun i d => by
      rw [cvL_of_isPrefix ha.ok hp₂, ha.cv]
    have hcvB : ∀ i d, cvL V X U regs₂ b i d = cvL V X U regs cs i d := fun i d => by
      rw [hb.cv, cvL_of_isPrefix hcs hp₁]
    refine ⟨fun x hx => ?_, ?_, ?_, fun i d => ?_, fun p q => ?_, fun x hx hf => ?_, ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact (ha.ok x hx).mono hp₂
      · exact hb.ok x hx
    · rw [List.pairwise_append]
      refine ⟨ha.disj.imp_of_mem fun {x y} hx hy hd => ?_, hb.disj, fun x hx y hy => ?_⟩
      · rw [hSa x hx, hSa y hy]; exact hd
      · refine Set.disjoint_of_subset (hsubA x hx) (hsubB y hy) ?_
        exact Set.disjoint_iUnion₂_right.mpr fun z hz => hdisj.1 z hz
    · rw [biUnion_list_append, biUnion_list_cons, hcovA, hcovB]
    · rw [cvL_append, hcvA, hcvB]
      simp [cvL]
    · rw [l1L_append, l1L_of_isPrefix ha.ok hp₂]
      have h1 := ha.l1 p q
      have h2 := hb.l1 p q
      rw [l1L_of_isPrefix hcs hp₁] at h2
      simp only [l1L, List.map_cons, List.sum_cons] at h1 h2 ⊢
      linarith
    · rcases List.mem_append.mp hx with hx | hx
      · rw [(ha.ok x hx).fvals_of_isPrefix hp₂] at hf
        obtain ⟨hf₀, hw⟩ := ha.free x hx hf
        exact ⟨c, List.mem_cons_self, hf₀, by rw [cellWt_of_isPrefix (ha.ok x hx) hp₂]; exact hw⟩
      · obtain ⟨c₀, hc₀, hf₀, hw⟩ := hb.free x hx hf
        refine ⟨c₀, List.mem_cons_of_mem _ hc₀, ?_, ?_⟩
        · rwa [(hcs c₀ hc₀).fvals_of_isPrefix hp₁] at hf₀
        · rwa [cellWt_of_isPrefix (hcs c₀ hc₀) hp₁] at hw
    · rw [freeCount_append, freeCount_of_isPrefix ha.ok hp₂, freeCount_cons]
      have := ha.count
      have := hb.count
      omega
    · have := ha.len
      have := hb.len
      simp only [List.length_append, List.length_cons, freeCount_cons]
      omega
    · have := ha.seg
      have := hb.seg
      rw [segCount_append, freeCount_cons]
      simp only [segCount, List.map_cons, List.sum_cons] at *
      omega

end Process

/-! ## The final assignment -/

/-- The color of a cell: its first color with a positive fraction. -/
def colorOfM [NeZero C] (X : AttemptCtx n k) (cell : AttemptCell n k C) : ProgM n (Fin C) := do
  let pos ← ofFnM C fun d => emitLt X.zR (cell.fR d)
  pure (firstPos pos)

/-- Every cell with its color. -/
def colorCellsM [NeZero C] (X : AttemptCtx n k) :
    List (AttemptCell n k C) → ProgM n (List (AttemptCell n k C × Fin C))
  | [] => pure []
  | c :: cs => do
    let d ← colorOfM X c
    let rest ← colorCellsM X cs
    pure ((c, d) :: rest)

/-- The chart of color `d`: the intervals of all cells of color `d`. -/
def colorChartOf (L : List (AttemptCell n k C × Fin C)) (d : Fin C) : Chart n :=
  (L.filter fun x => x.2 = d).flatMap fun x => x.1.chart

/-- After the last round, every remaining fractional cell goes to its first positive color, and
the cells of each color form one chart. -/
def finalizeM [NeZero C] (X : AttemptCtx n k) (cells : List (AttemptCell n k C)) :
    ProgM n (AttemptResult n k C) := do
  let L ← colorCellsM X cells
  pure (.success (colorChartOf L))

section Final

variable {X : AttemptCtx n k} {U : Set ℝ} {regs regs' : List ℝ}

theorem firstPos_pos [NeZero C] {f : Fin C → ℝ} (h0 : ∀ d, 0 ≤ f d) (h1 : ∑ d, f d = 1) :
    0 < f (firstPos fun d => decide (0 < f d)) := by
  obtain ⟨d₁, hd₁⟩ : ∃ d, 0 < f d := by
    by_contra hcon
    push Not at hcon
    have : ∑ d, f d = 0 := Finset.sum_eq_zero fun d _ => le_antisymm (hcon d) (h0 d)
    linarith
  unfold firstPos
  rcases hfind : (List.finRange C).find? (fun d => decide (0 < f d)) with _ | d
  · have := List.find?_eq_none.mp hfind d₁ (List.mem_finRange d₁)
    simp [hd₁] at this
  · have := List.find?_some hfind
    simpa using this

theorem firstPos_indicator [NeZero C] {f : Fin C → ℝ} (h0 : ∀ d, 0 ≤ f d) (h1 : ∑ d, f d = 1)
    (hnf : ¬FreeF f) (d : Fin C) :
    f d = if d = firstPos (fun d => decide (0 < f d)) then 1 else 0 := by
  set d₀ := firstPos fun d => decide (0 < f d)
  have hpos : 0 < f d₀ := firstPos_pos h0 h1
  have hzero : ∀ d, d ≠ d₀ → f d = 0 := by
    intro d hd
    refine le_antisymm (not_lt.mp fun hlt => hnf ?_) (h0 d)
    unfold FreeF
    have : ({d, d₀} : Finset (Fin C)) ⊆ univ.filter fun d => 0 < f d := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hlt, hpos]
    exact (card_pair hd).symm.le.trans (card_le_card this)
  split_ifs with h
  · rw [h, ← h1, Finset.sum_eq_single d₀ (fun d _ hd => hzero d hd) (by simp)]
  · exact hzero d h

/-- The values of a chart made of disjoint parts add up. -/
theorem nval_biUnion_list {α : Type} {S : α → Set ℝ} {L : List α}
    (hm : ∀ x ∈ L, MeasurableSet (S x)) (hd : L.Pairwise fun x y => Disjoint (S x) (S y))
    (i : Fin k) : nval V X U i (⋃ x ∈ L, S x) = (L.map fun x => nval V X U i (S x)).sum := by
  induction L with
  | nil => simp [nval_empty]
  | cons a L ih =>
    rw [List.pairwise_cons] at hd
    have hm' : ∀ x ∈ L, MeasurableSet (S x) := fun x hx => hm x (List.mem_cons_of_mem a hx)
    rw [biUnion_list_cons, nval_union _ (measurableSet_biUnion_list hm'), ih hm' hd.2,
      List.map_cons, List.sum_cons]
    exact Set.disjoint_iUnion₂_right.mpr fun x hx => hd.1 x hx

theorem chartSet_flatMap {α : Type} (f : α → Chart n) (L : List α) :
    chartSet regs (L.flatMap f) = ⋃ x ∈ L, chartSet regs (f x) := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, chartSet_append, ih, biUnion_list_cons]

theorem chartValid_flatMap {α : Type} {R : Finset (Fin n)} {f : α → Chart n} {L : List α}
    (hv : ∀ x ∈ L, ChartValid regs V R (f x))
    (hd : L.Pairwise fun x y => Disjoint (chartSet regs (f x)) (chartSet regs (f y))) :
    ChartValid regs V R (L.flatMap f) := by
  induction L with
  | nil => exact ChartValid.nil
  | cons a L ih =>
    rw [List.pairwise_cons] at hd
    rw [List.flatMap_cons]
    refine (hv a List.mem_cons_self).append (ih (fun x hx => hv x (List.mem_cons_of_mem a hx))
      hd.2) ?_
    rw [chartSet_flatMap]
    exact Set.disjoint_iUnion₂_right.mpr fun x hx => hd.1 x hx

theorem pairwise_rel_of_ne {α : Type} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ {L : List α}, L.Pairwise R → ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b
  | [], _, a, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: L, h, a, ha, b, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hR _ _ (h.1 a ha')
      · exact pairwise_rel_of_ne hR h.2 a ha' b hb' hab

theorem sum_map_filter_eq {α : Type} (L : List α) (p : α → Bool) (g : α → ℝ) :
    ((L.filter p).map g).sum = (L.map fun x => if p x then g x else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : p a <;> simp [h, ih]

theorem colorOfM_spec [NeZero C] (hX : CtxOK V X U regs) {c : AttemptCell n k C}
    (hc : CellOK V X U regs c) :
    ProgSpec (colorOfM X c) V regs 0 (C * 1) fun d _ =>
      d = firstPos fun d => decide (0 < fvals regs c d) := by
  unfold colorOfM
  refine ProgSpec.bind_sub (ofFnM_spec (c := 1)
      (fun d b _ => b = decide (0 < fvals regs c d)) (fun _ _ _ _ _ h => h) fun d regs₁ hp₁ =>
        (emitLt_regIs (hX.z.mono hp₁) (RegIs.mono hp₁
          (show RegIs regs (c.fR d) (fvals regs c d) from ⟨hc.frac d, rfl⟩))).weaken
          fun _ _ _ h => h.2) (Nat.zero_le _) le_rfl fun pos regs₁ hp₁ hpos => ?_
  obtain rfl : pos = fun d => decide (0 < fvals regs c d) := funext hpos
  exact ProgSpec.pure_le rfl

/-- The facts that the coloring of the cells establishes. -/
theorem colorCellsM_spec [NeZero C] :
    ∀ (cells : List (AttemptCell n k C)) (regs₀ : List ℝ), CtxOK V X U regs₀ →
      (∀ c ∈ cells, CellOK V X U regs₀ c) →
      ProgSpec (colorCellsM X cells) V regs₀ 0 (cells.length * (C * 1)) fun L _ =>
        L.map Prod.fst = cells ∧
          ∀ x ∈ L, x.2 = firstPos fun d => decide (0 < fvals regs₀ x.1 d)
  | [], _, _, _ => ProgSpec.pure_le ⟨rfl, by simp⟩
  | c :: cs, regs, hX, hok => by
    have hc := hok c List.mem_cons_self
    unfold colorCellsM
    refine ProgSpec.bind_sub (colorOfM_spec hX hc) (Nat.zero_le _)
      (by simp only [List.length_cons]; rw [Nat.add_mul]; omega) fun d regs₁ hp₁ hd => ?_
    refine ProgSpec.bind_sub (colorCellsM_spec cs regs₁ (hX.mono hp₁) fun c' h =>
      (hok c' (List.mem_cons_of_mem _ h)).mono hp₁) (Nat.zero_le _)
      (by simp only [List.length_cons]; rw [Nat.add_mul]; omega) fun L regs₂ hp₂ ⟨hL, hLc⟩ =>
        ProgSpec.pure_le ⟨by simp [hL], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hd
    · have hx₁ : x.1 ∈ cs := by rw [← hL]; exact List.mem_map_of_mem hx
      rw [hLc x hx, (hok x.1 (List.mem_cons_of_mem _ hx₁)).fvals_of_isPrefix hp₁]

theorem list_sum_map_sub {α : Type} (L : List α) (f g : α → ℝ) :
    (L.map fun x => f x - g x).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem abs_list_sum_map_le {α : Type} (L : List α) (g : α → ℝ) :
    |(L.map g).sum| ≤ (L.map fun x => |g x|).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (by linarith)

/-- The total weight of the free cells. -/
noncomputable def freeWt (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ)
    (regs : List ℝ) (cells : List (AttemptCell n k C)) : ℝ :=
  (cells.map fun c => if FreeF (fvals regs c) then cellWt V X U regs c else 0).sum

theorem freeWt_le {cells : List (AttemptCell n k C)} {K : ℝ}
    (h : ∀ c ∈ cells, FreeF (fvals regs c) → cellWt V X U regs c ≤ K) :
    freeWt V X U regs cells ≤ freeCount regs cells * K := by
  induction cells with
  | nil => simp [freeWt, freeCount]
  | cons c cs ih =>
    have ih' := ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    have hfc := freeCount_cons regs c cs
    unfold freeWt at ih' ⊢
    rw [List.map_cons, List.sum_cons, hfc]
    unfold freeInd
    by_cases hf : FreeF (fvals regs c)
    · simp only [hf, ite_true]
      have := h c List.mem_cons_self hf
      push_cast
      linarith
    · simp only [hf, ite_false]
      push_cast
      linarith

/-- **The final assignment.** The charts of the colors are valid, pairwise disjoint and cover
`U`. Each color's value for every buyer differs from the fractional one by at most the total
weight of the free cells. -/
theorem finalizeM_spec [NeZero C] (hX : CtxOK V X U regs) {cells : List (AttemptCell n k C)}
    (hcs : CellsOK V X U regs cells) :
    ProgSpec (finalizeM X cells) V regs 0 (cells.length * (C * 1)) fun res regs' =>
      ∃ cc, res = .success cc ∧ (∀ d, ChartValid regs' V X.readers (cc d)) ∧
        (∀ d d', d ≠ d' → Disjoint (chartSet regs' (cc d)) (chartSet regs' (cc d'))) ∧
        (⋃ d, chartSet regs' (cc d)) = U ∧
        ∀ i d, |nval V X U i (chartSet regs' (cc d)) - cvL V X U regs cells i d| ≤
          freeWt V X U regs cells := by
  unfold finalizeM
  refine ProgSpec.bind_sub (colorCellsM_spec cells regs hX hcs.ok) (Nat.zero_le _) le_rfl
    fun L regs' hp ⟨hL, hLc⟩ => ProgSpec.pure_le ⟨colorChartOf L, rfl, ?_⟩
  have hmemL : ∀ x ∈ L, x.1 ∈ cells := fun x hx => by
    rw [← hL]; exact List.mem_map_of_mem hx
  have hS : ∀ x ∈ L, chartSet regs' x.1.chart = cellSet regs x.1 := fun x hx =>
    cellSet_of_isPrefix (hcs.ok x.1 (hmemL x hx)).valid hp
  have hdL : L.Pairwise fun x y => Disjoint (cellSet regs x.1) (cellSet regs y.1) := by
    have := hcs.disj
    rw [← hL, List.pairwise_map] at this
    exact this
  have hset : ∀ d, chartSet regs' (colorChartOf L d) =
      ⋃ x ∈ L.filter (fun x => x.2 = d), cellSet regs x.1 := fun d => by
    rw [colorChartOf, chartSet_flatMap]
    exact Set.iUnion₂_congr fun x hx => hS x (List.mem_of_mem_filter hx)
  refine ⟨fun d => ?_, fun d d' hdd => ?_, ?_, fun i d => ?_⟩
  · refine chartValid_flatMap (fun x hx => ?_) ?_
    · exact (hcs.ok x.1 (hmemL x (List.mem_of_mem_filter hx))).valid.of_isPrefix hp
    · refine (hdL.filter _).imp_of_mem fun {x y} hx hy hd => ?_
      rw [hS x (List.mem_of_mem_filter hx), hS y (List.mem_of_mem_filter hy)]
      exact hd
  · rw [hset, hset]
    refine Set.disjoint_iUnion₂_left.mpr fun x hx => Set.disjoint_iUnion₂_right.mpr fun y hy => ?_
    have hx2 : x.2 = d := by simpa using (List.mem_filter.mp hx).2
    have hy2 : y.2 = d' := by simpa using (List.mem_filter.mp hy).2
    refine pairwise_rel_of_ne (fun a b h => h.symm) hdL x (List.mem_of_mem_filter hx) y
      (List.mem_of_mem_filter hy) fun hxy => hdd ?_
    rw [← hx2, ← hy2, hxy]
  · simp_rw [hset]
    rw [← hcs.cover, ← hL]
    ext y
    simp only [Set.mem_iUnion, List.mem_filter, decide_eq_true_eq, List.mem_map, exists_prop]
    constructor
    · rintro ⟨d, x, ⟨hx, -⟩, hy⟩
      exact ⟨x.1, ⟨x, hx, rfl⟩, hy⟩
    · rintro ⟨c, ⟨x, hx, rfl⟩, hy⟩
      exact ⟨x.2, x, ⟨hx, rfl⟩, hy⟩
  · -- The error of the final assignment.
    have hval : nval V X U i (chartSet regs' (colorChartOf L d)) =
        (L.map fun x => if x.2 = d then nval V X U i (cellSet regs x.1) else 0).sum := by
      rw [hset, nval_biUnion_list (fun x hx => (hcs.ok x.1
        (hmemL x (List.mem_of_mem_filter hx))).valid.measurableSet) (hdL.filter _),
        sum_map_filter_eq]
      simp
    have hcv : cvL V X U regs cells i d =
        (L.map fun x => nval V X U i (cellSet regs x.1) * evalReg regs (x.1.fR d)).sum := by
      rw [cvL, ← hL, List.map_map]
      rfl
    have hfw : freeWt V X U regs cells =
        (L.map fun x => if FreeF (fvals regs x.1) then cellWt V X U regs x.1 else 0).sum := by
      rw [freeWt, ← hL, List.map_map]
      rfl
    rw [hval, hcv, hfw, ← list_sum_map_sub]
    refine (abs_list_sum_map_le _ _).trans (List.sum_le_sum fun x hx => ?_)
    have hok := hcs.ok x.1 (hmemL x hx)
    have hnv := nval_nonneg (V := V) (X := X) (U := U) i (cellSet regs x.1)
    by_cases hf : FreeF (fvals regs x.1)
    · simp only [hf, ite_true]
      have h01 : |(if x.2 = d then (1 : ℝ) else 0) - evalReg regs (x.1.fR d)| ≤ 1 := by
        have h0 := hok.frac_nonneg d
        have h1 : evalReg regs (x.1.fR d) ≤ 1 := by
          rw [← hok.frac_sum]
          exact single_le_sum (f := fun d => evalReg regs (x.1.fR d))
            (fun d _ => hok.frac_nonneg d) (mem_univ d)
        rw [abs_le]
        split_ifs <;> constructor <;> linarith
      calc |(if x.2 = d then nval V X U i (cellSet regs x.1) else 0) -
            nval V X U i (cellSet regs x.1) * evalReg regs (x.1.fR d)|
          = nval V X U i (cellSet regs x.1) *
            |(if x.2 = d then (1 : ℝ) else 0) - evalReg regs (x.1.fR d)| := by
            rw [← abs_of_nonneg hnv, ← abs_mul, abs_of_nonneg hnv]
            congr 1
            split_ifs <;> ring
        _ ≤ nval V X U i (cellSet regs x.1) * 1 := mul_le_mul_of_nonneg_left h01 hnv
        _ ≤ cellWt V X U regs x.1 := by rw [mul_one]; exact nval_le_cellWt _ _
    · simp only [hf, ite_false]
      have hind : evalReg regs (x.1.fR d) = if d = x.2 then 1 else 0 := by
        rw [hLc x hx]
        exact firstPos_indicator (f := fvals regs x.1) hok.frac_nonneg hok.frac_sum hf d
      rw [hind]
      by_cases hd : x.2 = d
      · subst hd; simp
      · simp [hd, Ne.symm hd]

end Final

/-! ## The rounds -/

/-- The registers of the normalized values of the cells, indexed by `Fin cells.length`. -/
def cellsValR (cells : List (AttemptCell n k C)) : Fin k → Fin cells.length → Reg :=
  fun i c => cells[c].valR i

/-- The registers of the fractions of the cells, indexed by `Fin cells.length`. -/
def cellsFR (cells : List (AttemptCell n k C)) : Fin cells.length → Fin C → Reg :=
  fun c d => cells[c].fR d

/-- The cells with new fractions. -/
def withFracs (cells : List (AttemptCell n k C)) (g : Fin cells.length → Fin C → Reg) :
    List (AttemptCell n k C) :=
  (List.finRange cells.length).map fun c => { cells[c] with fR := g c }

/-- `fuel` more rounds of the attempt, followed by the final assignment. Each round pairs,
reduces, and processes the cells. It stops at once if the pairing budget overruns. -/
def roundsM [NeZero k] [NeZero C] (X : AttemptCtx n k) (w : ℕ) :
    ℕ → List (AttemptCell n k C) → List (Fin k × Fin k) → ProgM n (AttemptResult n k C)
  | 0, cells, _ => finalizeM X cells
  | fuel + 1, cells, pairs => do
    let res ← attemptRoundM X.posB X.C_set (cellsValR cells) (cellsFR cells) X.xiR w pairs
    match res.2 with
    | none => pure (.overrun res.1 cells)
    | some fRed => do
      let cells' ← processCellsM X (withFracs cells fRed)
      roundsM X w fuel cells' res.1

/-- The bound `((posB \ C_set).card + 2 w + 1) C_col` on the free cells after a reduction. -/
def blockB (X : AttemptCtx n k) (w C : ℕ) : ℕ := ((X.posB \ X.C_set).card + 2 * w + 1) * C

/-- The invariant at the start of round `r`. -/
structure RoundInv (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ) (x : ℝ)
    (w m₀ L₀ : ℕ) (cv0 : Fin k → Fin C → ℝ) (initPairs : List (Fin k × Fin k)) (r : ℕ)
    (regs : List ℝ) (cells : List (AttemptCell n k C)) (pairs : List (Fin k × Fin k)) :
    Prop where
  ctx : CtxOK V X U regs
  xi : RegIs regs X.xiR x
  cells_ok : CellsOK V X U regs cells
  pairs_in : PairsIn X.C_set pairs
  pairs_len : pairs.length ≤ w
  pairs_init : ∃ more, pairs = initPairs ++ more
  pairs_sep : ∀ p ∈ pairs, x < l1L V X U regs cells p.1 p.2
  close : ∀ i ∈ X.posB, ∀ d, |cvL V X U regs cells i d - cv0 i d| ≤ r * x
  exact : ∀ i ∈ endpoints initPairs, ∀ d, cvL V X U regs cells i d = cv0 i d
  free_wt : ∀ c ∈ cells, FreeF (fvals regs c) → cellWt V X U regs c ≤ k * (3 / 4) ^ r
  free_count : 1 ≤ r → freeCount regs cells ≤ 2 * blockB X w C
  len : cells.length ≤ m₀ + r * blockB X w C
  seg : segCount cells ≤ L₀ + r * blockB X w C

/-- What an attempt returns. On an overrun, `w + 1` disjoint pairs in `C_set` that extend the
initial pairs and each disagree by more than `x` in `ℓ₁` on the returned cells, which are valid,
pairwise disjoint and cover `U`. On success, one valid chart per color, pairwise disjoint and
covering `U`, where every color is accurate to `eta` for every positive buyer and to `eps` for
every buyer paired from the start. -/
def AttemptPost (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ) (x eta eps : ℝ)
    (w Mmax : ℕ) (cv0 : Fin k → Fin C → ℝ) (initPairs : List (Fin k × Fin k)) :
    AttemptResult n k C → List ℝ → Prop
  | .overrun pairs cells, regs' => PairsIn X.C_set pairs ∧ pairs.length = w + 1 ∧
      (∃ more, pairs = initPairs ++ more) ∧ (∀ p ∈ pairs, x < l1L V X U regs' cells p.1 p.2) ∧
      CellsOK V X U regs' cells ∧ cells.length ≤ Mmax
  | .success cc, regs' => (∀ d, ChartValid regs' V X.readers (cc d)) ∧
      (∀ d d', d ≠ d' → Disjoint (chartSet regs' (cc d)) (chartSet regs' (cc d'))) ∧
      (⋃ d, chartSet regs' (cc d)) = U ∧
      (∀ i ∈ X.posB, ∀ d, |nval V X U i (chartSet regs' (cc d)) - cv0 i d| ≤ eta) ∧
      (∀ i ∈ endpoints initPairs, ∀ d, |nval V X U i (chartSet regs' (cc d)) - cv0 i d| ≤ eps)

/-- The operations of one round when there are at most `M` cells with at most `L` intervals. -/
def roundOps (k C M L : ℕ) : ℕ :=
  20 * (M + k + 1) ^ 4 * (C + 1) ^ 4 + (M * cellOps k C 0 + 7 * k * L)

section Rounds

variable {X : AttemptCtx n k} {U : Set ℝ} {regs regs' : List ℝ}

theorem budget_first {A R F fuel : ℕ} (h : A ≤ R) : A ≤ (fuel + 1) * R + F := by
  have : (fuel + 1) * R = fuel * R + R := by ring
  omega

theorem budget_split {A P R F fuel : ℕ} (h : A + P ≤ R) :
    P ≤ (fuel + 1) * R + F - A ∧ fuel * R + F ≤ (fuel + 1) * R + F - A - P := by
  have : (fuel + 1) * R = fuel * R + R := by ring
  constructor <;> omega

theorem qbudget_split {q Q fuel : ℕ} (h : q ≤ Q) :
    q ≤ (fuel + 1) * Q - 0 ∧ fuel * Q ≤ (fuel + 1) * Q - 0 - q := by
  have : (fuel + 1) * Q = fuel * Q + Q := by ring
  constructor <;> omega

theorem cellOps_eq (k C ℓ : ℕ) : cellOps k C ℓ = cellOps k C 0 + 7 * k * ℓ := by
  unfold cellOps bisectOps; ring

theorem procOps_eq (cells : List (AttemptCell n k C)) :
    procOps k C cells = cells.length * cellOps k C 0 + 7 * k * segCount cells := by
  induction cells with
  | nil => simp [procOps, segCount]
  | cons c cs ih =>
    unfold procOps segCount at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [cellOps_eq]
    ring

theorem length_withFracs (cells : List (AttemptCell n k C)) (g : Fin cells.length → Fin C → Reg) :
    (withFracs cells g).length = cells.length := by simp [withFracs]

theorem segCount_withFracs (cells : List (AttemptCell n k C))
    (g : Fin cells.length → Fin C → Reg) : segCount (withFracs cells g) = segCount cells := by
  unfold segCount withFracs
  rw [List.map_map]
  conv_rhs => rw [← List.map_getElem_finRange cells, List.map_map]
  rfl

theorem freeCount_withFracs (cells : List (AttemptCell n k C))
    (g : Fin cells.length → Fin C → Reg) (regs : List ℝ) :
    freeCount regs (withFracs cells g) = (freeCells (evalMat regs g)).card := by
  unfold freeCount withFracs
  rw [List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext c
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Function.comp_apply,
    freeCells, IsFreeCell, mem_filter, mem_univ]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem biUnion_withFracs (cells : List (AttemptCell n k C))
    (g : Fin cells.length → Fin C → Reg) (regs : List ℝ) :
    (⋃ c ∈ withFracs cells g, cellSet regs c) = ⋃ c ∈ cells, cellSet regs c := by
  ext y
  simp only [withFracs, Set.mem_iUnion, List.mem_map, List.mem_finRange, true_and,
    exists_prop]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, hy⟩
    exact ⟨cells[c], List.getElem_mem _, hy⟩
  · rintro ⟨x, hx, hy⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨_, ⟨⟨j, hj⟩, rfl⟩, hy⟩

/-- The normalized values of the cells, indexed by `Fin cells.length`. -/
noncomputable def cellsVal (V : Fin n → CakeValuation) (X : AttemptCtx n k) (U : Set ℝ)
    (regs : List ℝ) (cells : List (AttemptCell n k C)) : Fin k → Fin cells.length → ℝ :=
  fun i c => nval V X U i (cellSet regs cells[c])

theorem cvL_eq_colorVal (cells : List (AttemptCell n k C)) (i : Fin k) (d : Fin C) :
    cvL V X U regs cells i d =
      colorVal (cellsVal V X U regs cells) (evalMat regs (cellsFR cells)) i d := by
  unfold cvL colorVal
  rw [Fin.sum_univ_def]
  conv_lhs => rw [← List.map_getElem_finRange cells]
  rw [List.map_map]
  rfl

theorem cvL_withFracs {cells : List (AttemptCell n k C)} (hok : ∀ c ∈ cells, CellOK V X U regs c)
    (hp : regs <+: regs') (g : Fin cells.length → Fin C → Reg) (i : Fin k) (d : Fin C) :
    cvL V X U regs' (withFracs cells g) i d =
      colorVal (cellsVal V X U regs cells) (evalMat regs' g) i d := by
  unfold cvL colorVal withFracs
  rw [Fin.sum_univ_def, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, cellsVal, evalMat]
  rw [show cellSet regs' { cells[c] with fR := g c } = cellSet regs cells[c] from
    cellSet_of_isPrefix (hok _ (List.getElem_mem _)).valid hp]

theorem l1L_eq_sum (cells : List (AttemptCell n k C)) (a b : Fin k) :
    l1L V X U regs cells a b =
      ∑ c, |cellsVal V X U regs cells a c - cellsVal V X U regs cells b c| := by
  unfold l1L
  rw [Fin.sum_univ_def]
  conv_lhs => rw [← List.map_getElem_finRange cells]
  rw [List.map_map]
  rfl

theorem l1L_withFracs {cells : List (AttemptCell n k C)} (hok : ∀ c ∈ cells, CellOK V X U regs c)
    (hp : regs <+: regs') (g : Fin cells.length → Fin C → Reg) (a b : Fin k) :
    l1L V X U regs' (withFracs cells g) a b = l1L V X U regs cells a b := by
  conv_rhs => rw [l1L_eq_sum]
  unfold l1L withFracs
  rw [Fin.sum_univ_def, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, cellsVal]
  rw [show cellSet regs' { cells[c] with fR := g c } = cellSet regs cells[c] from
    cellSet_of_isPrefix (hok _ (List.getElem_mem _)).valid hp]

theorem l1DiffOn_le_l1L (cells : List (AttemptCell n k C)) (F : Finset (Fin cells.length))
    (a b : Fin k) : l1DiffOn F (cellsVal V X U regs cells) a b ≤ l1L V X U regs cells a b := by
  rw [l1L_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ => abs_nonneg _

theorem mem_endpoints_append {pairs more : List (Fin k × Fin k)} {i : Fin k}
    (h : i ∈ endpoints pairs) : i ∈ endpoints (pairs ++ more) := by
  simp only [endpoints, List.map_append, List.mem_append] at h ⊢
  tauto

/-- **The rounds of an attempt.** Started at round `r` with `fuel = J - r` rounds left and the
invariant of round `r`, the rounds and the final assignment ask at most `2 k B` queries per
round, where `B = ((posB \ C_set).card + 2 w + 1) C_col` bounds the free cells after each
reduction. -/
theorem roundsM_spec [NeZero k] [NeZero C] {x eta eps : ℝ} {w m₀ L₀ J : ℕ}
    {cv0 : Fin k → Fin C → ℝ} {initPairs : List (Fin k × Fin k)} (hx : 0 ≤ x)
    (hJx : (J : ℝ) * x ≤ eta / 2)
    (hdecay : ((2 * blockB X w C : ℕ) : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ J ≤ eps / 2)
    (heps : eps ≤ eta) (hJ : 1 ≤ J) :
    ∀ (fuel r : ℕ) (cells : List (AttemptCell n k C)) (pairs : List (Fin k × Fin k))
      (regs₀ : List ℝ), r + fuel = J →
      RoundInv V X U x w m₀ L₀ cv0 initPairs r regs₀ cells pairs →
      ProgSpec (roundsM X w fuel cells pairs) V regs₀ (fuel * (2 * k * blockB X w C))
        (fuel * roundOps k C (m₀ + J * blockB X w C) (L₀ + J * blockB X w C) +
          (m₀ + J * blockB X w C) * (C * 1))
        (AttemptPost V X U x eta eps w (m₀ + J * blockB X w C) cv0 initPairs)
  | 0, r, cells, pairs, regs, hr, hinv => by
    obtain rfl : r = J := by omega
    rw [roundsM]
    have hlen := hinv.len
    refine (finalizeM_spec hinv.ctx hinv.cells_ok).mono (by simp)
      (by simp only [Nat.zero_mul, Nat.zero_add]; exact Nat.mul_le_mul_right _ hlen)
      fun res regs' _ ⟨cc, hres, hv, hd, hc, herr⟩ => ?_
    subst hres
    have hK : 0 ≤ (k : ℝ) * (3 / 4 : ℝ) ^ r := by positivity
    have hfw : freeWt V X U regs cells ≤ eps / 2 := by
      refine (freeWt_le hinv.free_wt).trans ?_
      have hfc : (freeCount regs cells : ℝ) ≤ ((2 * blockB X w C : ℕ) : ℝ) := by
        exact_mod_cast hinv.free_count hJ
      calc (freeCount regs cells : ℝ) * ((k : ℝ) * (3 / 4 : ℝ) ^ r)
          ≤ ((2 * blockB X w C : ℕ) : ℝ) * ((k : ℝ) * (3 / 4 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_right hfc hK
        _ = ((2 * blockB X w C : ℕ) : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ r := by ring
        _ ≤ eps / 2 := hdecay
    refine ⟨hv, hd, hc, fun i hi d => ?_, fun i hi d => ?_⟩
    · have h1 := herr i d
      have h2 := hinv.close i hi d
      calc |nval V X U i (chartSet regs' (cc d)) - cv0 i d|
          ≤ |nval V X U i (chartSet regs' (cc d)) - cvL V X U regs cells i d| +
            |cvL V X U regs cells i d - cv0 i d| := abs_sub_le _ _ _
        _ ≤ eps / 2 + eta / 2 := add_le_add (h1.trans hfw) (h2.trans hJx)
        _ ≤ eta := by linarith
    · rw [← hinv.exact i hi d]
      exact (herr i d).trans (hfw.trans (by
        have : 0 ≤ ((2 * blockB X w C : ℕ) : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ r := by positivity
        linarith))
  | fuel + 1, r, cells, pairs, regs, hr, hinv => by
    have hX := hinv.ctx
    have hcs := hinv.cells_ok
    have hok := hcs.ok
    set B := blockB X w C with hB
    set M := m₀ + J * B with hM
    set L := L₀ + J * B with hL
    have hrJ : r * B ≤ J * B := Nat.mul_le_mul_right _ (by omega)
    have hlen0 : cells.length ≤ m₀ + r * B := hinv.len
    have hseg0 : segCount cells ≤ L₀ + r * B := hinv.seg
    have hmM : cells.length ≤ M := by omega
    have hval : MatIs regs (cellsValR cells) (cellsVal V X U regs cells) := fun i c =>
      (hok _ (List.getElem_mem _)).val i
    have hfR : MatIs regs (cellsFR cells) (evalMat regs (cellsFR cells)) := fun c d =>
      ⟨(hok _ (List.getElem_mem _)).frac d, rfl⟩
    have hf : IsValidFractions (evalMat regs (cellsFR cells)) :=
      ⟨fun c d => (hok _ (List.getElem_mem _)).frac_nonneg d,
        fun c => (hok _ (List.getElem_mem _)).frac_sum⟩
    have hA1 : 20 * (cells.length + k + 1) ^ 4 * (C + 1) ^ 4 ≤
        20 * (M + k + 1) ^ 4 * (C + 1) ^ 4 := by
      have h1 := Nat.pow_le_pow_left (show cells.length + k + 1 ≤ M + k + 1 by omega) 4
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 h1)
    have hR1 : 20 * (cells.length + k + 1) ^ 4 * (C + 1) ^ 4 ≤ roundOps k C M L := by
      unfold roundOps; omega
    rw [roundsM]
    refine ProgSpec.bind_sub (attemptRoundM_correct (posB := X.posB) (C_set := X.C_set)
      hval hfR hinv.xi hf hx hinv.pairs_in hinv.pairs_len) (Nat.zero_le _) (budget_first hR1)
      fun res regs₁ hp₁ ⟨_, hnone, hsome⟩ => ?_
    obtain ⟨more, hmore⟩ := hinv.pairs_init
    rcases hres : res.2 with _ | fRed
    · -- The budget overruns.
      obtain ⟨hin, ⟨new, hnew, hnewp⟩, hlen1, -⟩ := hnone hres
      refine ProgSpec.pure_le ⟨hin, hlen1, ⟨more ++ new, by rw [hnew, hmore, List.append_assoc]⟩,
        fun p hp => ?_, hcs.mono hp₁, hmM⟩
      rw [l1L_of_isPrefix hok hp₁]
      rw [hnew] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hinv.pairs_sep p hp
      · exact (hnewp p hp).2.trans_le (l1DiffOn_le_l1L cells _ _ _)
    · -- The reduction succeeds.
      obtain ⟨hrange, hin, ⟨new, hnew, hnewp⟩, hlen1, hvalid, hcard, hfix, hposOut, hposPairs,
        hclose⟩ := hsome fRed hres
      set cells₁ := withFracs cells fRed with hcells₁
      have hok₁ : ∀ c ∈ cells₁, CellOK V X U regs₁ c := by
        intro c hc
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
        have h := (hok cells[j] (List.getElem_mem _)).mono hp₁
        exact ⟨h.valid, h.raw, h.val, fun d => hrange j d, fun d => hvalid.1 j d, hvalid.2 j⟩
      have hdisj₁ : cells₁.Pairwise fun a b => Disjoint (cellSet regs₁ a) (cellSet regs₁ b) := by
        have h := hcs.disj
        rw [← List.map_getElem_finRange cells, List.pairwise_map] at h
        rw [hcells₁, withFracs, List.pairwise_map]
        have hS : ∀ c ∈ cells, cellSet regs₁ c = cellSet regs c := fun c hc =>
          cellSet_of_isPrefix (hok c hc).valid hp₁
        refine h.imp fun {a b} hab => ?_
        change Disjoint (cellSet regs₁ cells[a]) (cellSet regs₁ cells[b])
        rw [hS cells[a] (List.getElem_mem _), hS cells[b] (List.getElem_mem _)]
        exact hab
      have hfc₁ : freeCount regs₁ cells₁ ≤ B := by
        rw [hcells₁, freeCount_withFracs]; exact hcard
      have hproc : procOps k C cells₁ ≤ M * cellOps k C 0 + 7 * k * L := by
        rw [procOps_eq, hcells₁, length_withFracs, segCount_withFracs]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hmM) (Nat.mul_le_mul_left _ (by omega))
      have hq₁ : 2 * k * freeCount regs₁ cells₁ ≤ 2 * k * B := Nat.mul_le_mul_left _ hfc₁
      have hA : 20 * (cells.length + k + 1) ^ 4 * (C + 1) ^ 4 + procOps k C cells₁ ≤
          roundOps k C M L := by
        unfold roundOps; omega
      refine ProgSpec.bind_sub (processCellsM_spec cells₁ regs₁ (hX.mono hp₁) hok₁ hdisj₁)
        (qbudget_split hq₁).1 (budget_split hA).1 fun out regs₂ hp₂ hpost => ?_
      have hp12 := hp₁.trans hp₂
      refine (roundsM_spec hx hJx hdecay heps hJ fuel (r + 1) out res.1 regs₂ (by omega)
        ?_).mono (qbudget_split hq₁).2 (budget_split hA).2 fun _ _ _ h => h
      -- The invariant of round `r + 1`.
      have hcvOut : ∀ i d, cvL V X U regs₂ out i d =
          colorVal (cellsVal V X U regs cells) (evalMat regs₁ fRed) i d := fun i d => by
        rw [hpost.cv, cvL_withFracs hok hp₁]
      have hres_init : res.1 = initPairs ++ (more ++ new) := by
        rw [hnew, hmore, List.append_assoc]
      refine ⟨hX.mono hp12, hinv.xi.mono hp12, ⟨hpost.ok, hpost.disj, ?_⟩, hin, hlen1,
        ⟨more ++ new, hres_init⟩, fun p hp => ?_, fun i hi d => ?_, fun i hi d => ?_,
        fun c hc hfree => ?_, fun _ => ?_, ?_, ?_⟩
      · rw [hpost.cover, biUnion_withFracs, (hcs.mono hp₁).cover]
      · refine lt_of_lt_of_le ?_ (hpost.l1 p.1 p.2)
        rw [l1L_withFracs hok hp₁]
        rw [hnew] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hinv.pairs_sep p hp
        · exact (hnewp p hp).2.trans_le (l1DiffOn_le_l1L cells _ _ _)
      · have hstep : |colorVal (cellsVal V X U regs cells) (evalMat regs₁ fRed) i d -
            colorVal (cellsVal V X U regs cells) (evalMat regs (cellsFR cells)) i d| ≤ x := by
          by_cases hC : i ∈ X.C_set
          · exact hclose i hC d
          · rw [hposOut i (mem_sdiff.mpr ⟨hi, hC⟩) d, sub_self, abs_zero]; exact hx
        rw [hcvOut]
        have h2 := hinv.close i hi d
        rw [cvL_eq_colorVal] at h2
        calc |colorVal (cellsVal V X U regs cells) (evalMat regs₁ fRed) i d - cv0 i d|
            ≤ |colorVal (cellsVal V X U regs cells) (evalMat regs₁ fRed) i d -
                colorVal (cellsVal V X U regs cells) (evalMat regs (cellsFR cells)) i d| +
              |colorVal (cellsVal V X U regs cells) (evalMat regs (cellsFR cells)) i d -
                cv0 i d| := abs_sub_le _ _ _
          _ ≤ x + r * x := add_le_add hstep h2
          _ = ((r + 1 : ℕ) : ℝ) * x := by push_cast; ring
      · rw [hcvOut, hposPairs i (by rw [hres_init]; exact mem_endpoints_append hi) d,
          ← cvL_eq_colorVal, hinv.exact i hi d]
      · obtain ⟨c₀, hc₀, hf₀, hw⟩ := hpost.free c hc hfree
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc₀
        have hjfree : FreeF (fvals regs cells[j]) := by
          by_contra hnf
          have hnot : j ∉ freeCells (evalMat regs (cellsFR cells)) := by
            rw [mem_freeCells]; exact hnf
          have heq : evalMat regs₁ fRed j = evalMat regs (cellsFR cells) j :=
            funext (hfix j hnot)
          have h₀ : IsFreeCell (evalMat regs₁ fRed) j := hf₀
          unfold IsFreeCell at h₀
          rw [heq] at h₀
          exact hnf h₀
        have hw₀ := hinv.free_wt cells[j] (List.getElem_mem _) hjfree
        have hwt : cellWt V X U regs₁ cells[j] = cellWt V X U regs cells[j] :=
          cellWt_of_isPrefix (hok _ (List.getElem_mem _)) hp₁
        have hw' : cellWt V X U regs₂ c ≤ 3 / 4 * cellWt V X U regs₁ cells[j] := hw
        rw [hwt] at hw'
        calc cellWt V X U regs₂ c ≤ 3 / 4 * cellWt V X U regs cells[j] := hw'
          _ ≤ 3 / 4 * ((k : ℝ) * (3 / 4) ^ r) := by linarith
          _ = (k : ℝ) * (3 / 4) ^ (r + 1) := by ring
      · have := hpost.count
        show freeCount regs₂ out ≤ 2 * B
        omega
      · have h1 := hpost.len
        have h2 : cells₁.length = cells.length := length_withFracs cells fRed
        show out.length ≤ m₀ + (r + 1) * B
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · have h1 := hpost.seg
        have h2 : segCount cells₁ = segCount cells := segCount_withFracs cells fRed
        show segCount out ≤ L₀ + (r + 1) * B
        rw [Nat.add_mul, Nat.one_mul]
        omega

end Rounds

/-! ## One rounding attempt -/

/-- **One rounding attempt** (Section 2.1, lines 129–163). We write the constants `0`, `1`, `2`
and the values `v_i(U)` of the positive buyers into registers, and run `J = rounds_J k` rounds of
pairing, reduction and bisection, followed by the final assignment. The context `X₀` gives the
buyers, the positive buyers, the group `C_set`, the readers of the charts, and the register of
`ξ`. The bank is the chart `Uc`. -/
def runRoundingAttemptM [NeZero k] [NeZero C] (X₀ : AttemptCtx n k) (Uc : Chart n) (w : ℕ)
    (cells : List (AttemptCell n k C)) (initPairs : List (Fin k × Fin k)) :
    ProgM n (AttemptResult n k C) := do
  let zR ← emitConst 0
  let oneR ← emitConst 1
  let twoR ← emitConst 2
  let totR ← ofFnM k fun i =>
    if i ∈ X₀.posB then totalChartValM Uc (X₀.buyer i) else pure zR
  roundsM { X₀ with totR := totR, zR := zR, oneR := oneR, twoR := twoR } w (rounds_J k) cells
    initPairs

/-- The operations of `runRoundingAttemptM`. -/
def attemptOpsBound (k C Ulen m₀ L₀ B J : ℕ) : ℕ :=
  1 + 1 + 1 + k * (Ulen + 1) +
    (J * roundOps k C (m₀ + J * B) (L₀ + J * B) + (m₀ + J * B) * (C * 1))

theorem nval_of_mem {X : AttemptCtx n k} {U S : Set ℝ} {i : Fin k} (hi : i ∈ X.posB) :
    nval V X U i S = (V (X.buyer i)).val S / (V (X.buyer i)).val U := by
  simp [nval, hi]

theorem nval_le_one {X : AttemptCtx n k} {U S : Set ℝ} (hS : S ⊆ U) (i : Fin k) :
    nval V X U i S ≤ 1 := by
  unfold nval
  split_ifs
  · exact div_le_one_of_le₀ ((V _).val_mono hS) ((V _).val_nonneg _)
  · exact zero_le_one

theorem one_le_rounds_J (k : ℕ) : 1 ≤ rounds_J k := by
  rw [rounds_J_eq]
  have : 0 < Nat.clog 2 (P_scale k) :=
    Nat.clog_pos (by norm_num) (by unfold P_scale L_const; omega)
  omega

theorem card_sdiff_le_sub {X : AttemptCtx n k} :
    (X.posB \ X.C_set).card ≤ k - X.C_set.card := by
  have h := card_le_card (sdiff_subset_sdiff (subset_univ X.posB) (subset_refl X.C_set))
  rw [card_univ_sdiff, Fintype.card_fin] at h
  exact h

theorem two_blockB_le {X : AttemptCtx n k} {w : ℕ} (hk : 1 ≤ k) (hw : w ≤ k) (hC : C ≤ 4 * k) :
    2 * blockB X w C ≤ 64 * k ^ 2 := by
  unfold blockB
  have h1 : (X.posB \ X.C_set).card ≤ k := (card_le_univ _).trans (by simp)
  have h2 : ((X.posB \ X.C_set).card + 2 * w + 1) * C ≤ (3 * k + 1) * (4 * k) :=
    Nat.mul_le_mul (by omega) hC
  nlinarith

theorem two_k_blockB_le {X : AttemptCtx n k} {w : ℕ} (hC : C ≤ 4 * k) :
    2 * k * blockB X w C ≤ 16 * k ^ 2 * (k - X.C_set.card + w + 1) := by
  unfold blockB
  have h1 := card_sdiff_le_sub (X := X)
  have h2 : ((X.posB \ X.C_set).card + 2 * w + 1) * C ≤
      (k - X.C_set.card + 2 * w + 1) * (4 * k) := Nat.mul_le_mul (by omega) hC
  have h3 : k - X.C_set.card + 2 * w + 1 ≤ 2 * (k - X.C_set.card + w + 1) := by omega
  calc 2 * k * (((X.posB \ X.C_set).card + 2 * w + 1) * C)
      ≤ 2 * k * ((k - X.C_set.card + 2 * w + 1) * (4 * k)) := Nat.mul_le_mul_left _ h2
    _ = 8 * k ^ 2 * (k - X.C_set.card + 2 * w + 1) := by ring
    _ ≤ 8 * k ^ 2 * (2 * (k - X.C_set.card + w + 1)) := Nat.mul_le_mul_left _ h3
    _ = 16 * k ^ 2 * (k - X.C_set.card + w + 1) := by ring

section WithRegs

variable {X₀ : AttemptCtx n k} {t : Fin k → Reg} {z o tw : Reg} {U : Set ℝ} {regs : List ℝ}

/-- Changing the registers of the context does not change the facts about a cell. -/
theorem CellOK.withRegs {c : AttemptCell n k C} (h : CellOK V X₀ U regs c) :
    CellOK V { X₀ with totR := t, zR := z, oneR := o, twoR := tw } U regs c :=
  ⟨h.valid, h.raw, h.val, h.frac, h.frac_nonneg, h.frac_sum⟩

theorem CellOK.ofRegs {c : AttemptCell n k C}
    (h : CellOK V { X₀ with totR := t, zR := z, oneR := o, twoR := tw } U regs c) :
    CellOK V X₀ U regs c :=
  ⟨h.valid, h.raw, h.val, h.frac, h.frac_nonneg, h.frac_sum⟩

theorem CellsOK.withRegs {cells : List (AttemptCell n k C)} (h : CellsOK V X₀ U regs cells) :
    CellsOK V { X₀ with totR := t, zR := z, oneR := o, twoR := tw } U regs cells :=
  ⟨fun c hc => (h.ok c hc).withRegs, h.disj, h.cover⟩

theorem CellsOK.ofRegs {cells : List (AttemptCell n k C)}
    (h : CellsOK V { X₀ with totR := t, zR := z, oneR := o, twoR := tw } U regs cells) :
    CellsOK V X₀ U regs cells :=
  ⟨fun c hc => (h.ok c hc).ofRegs, h.disj, h.cover⟩

theorem AttemptPost.ofRegs {x eta eps : ℝ} {w M : ℕ} {cv0 : Fin k → Fin C → ℝ}
    {initPairs : List (Fin k × Fin k)} {res : AttemptResult n k C}
    (h : AttemptPost V { X₀ with totR := t, zR := z, oneR := o, twoR := tw } U x eta eps w M cv0
      initPairs res regs) :
    AttemptPost V X₀ U x eta eps w M cv0 initPairs res regs := by
  cases res with
  | overrun pairs cells =>
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.ofRegs, h.2.2.2.2.2⟩
  | success cc => exact h

end WithRegs

/-- **One rounding attempt** (Section 2.1). Suppose the regime of the division is valid, the
register `X₀.xiR` holds `ξ`, the cells partition the bank `U = Uc` into valid charts with exact
normalized values and valid fractions on `C_col ≤ 4 k` colors, and the initial pairs are disjoint
pairs in `C_set` that disagree by more than `ξ` in `ℓ₁`, with `w ≤ k` and at most `w` of them.
Then the attempt asks at most `16 k² (s + w + 1) J` queries, where `s = k - |C_set|` and
`J = rounds_J k`, and either

* the budget overruns: it returns `w + 1` disjoint pairs in `C_set` that extend the initial
  pairs and disagree by more than `ξ` on the returned cells, which partition `U` into at most
  `m₀ + J B` valid cells (`B = ((posB \ C_set).card + 2 w + 1) C_col`); or
* it succeeds: it returns one valid chart per color, pairwise disjoint and covering `U`, and for
  every positive buyer `i` and color `d`, `v_i(chart d) / v_i(U)` is within `η` of the initial
  color value `∑_c (v_i(c) / v_i(U)) f_c(d)`, and within `ε` for the buyers of the initial pairs
  (see `AttemptPost` and `nval_of_mem`). -/
theorem runRoundingAttemptM_spec [NeZero k] [NeZero C] {S beta : ℝ}
    (hreg : ValidDivRegime k S beta) {X₀ : AttemptCtx n k} {Uc : Chart n} {w : ℕ}
    {cells : List (AttemptCell n k C)} {initPairs : List (Fin k × Fin k)} {regs : List ℝ}
    (hU : ChartValid regs V X₀.readers Uc)
    (htot : ∀ i ∈ X₀.posB, 0 < (V (X₀.buyer i)).val (chartSet regs Uc))
    (hrd : ∀ i ∈ X₀.posB, X₀.buyer i ∈ X₀.readers) (hrdc : X₀.readers.card ≤ k)
    (hCsub : X₀.C_set ⊆ X₀.posB) (hxi : RegIs regs X₀.xiR (xi k beta))
    (hcells : CellsOK V X₀ (chartSet regs Uc) regs cells)
    (hinit : PairsIn X₀.C_set initPairs) (hinitw : initPairs.length ≤ w)
    (hsep : ∀ p ∈ initPairs, xi k beta < l1L V X₀ (chartSet regs Uc) regs cells p.1 p.2)
    (hw : w ≤ k) (hC : C ≤ 4 * k) :
    ProgSpec (runRoundingAttemptM X₀ Uc w cells initPairs) V regs
      (16 * k ^ 2 * (k - X₀.C_set.card + w + 1) * rounds_J k)
      (attemptOpsBound k C Uc.length cells.length (segCount cells) (blockB X₀ w C) (rounds_J k))
      (AttemptPost V X₀ (chartSet regs Uc) (xi k beta) (eta k beta) (eps k beta) w
        (cells.length + rounds_J k * blockB X₀ w C) (cvL V X₀ (chartSet regs Uc) regs cells)
        initPairs) := by
  set U := chartSet regs Uc with hUdef
  set J := rounds_J k with hJdef
  have hk : 1 ≤ k := hreg.one_le
  unfold runRoundingAttemptM attemptOpsBound
  refine ProgSpec.bind_sub (emitConst_regIs 0) (Nat.zero_le _) (by omega)
    fun zR regs₁ hp₁ hz => ?_
  refine ProgSpec.bind_sub (emitConst_regIs 1) (Nat.zero_le _) (by omega)
    fun oneR regs₂ hp₂ hone => ?_
  refine ProgSpec.bind_sub (emitConst_regIs 2) (Nat.zero_le _) (by omega)
    fun twoR regs₃ hp₃ htwo => ?_
  have hp03 : regs <+: regs₃ := hp₁.trans (hp₂.trans hp₃)
  refine ProgSpec.bind_sub (ofFnM_spec (c := Uc.length + 1)
      (fun i r regs₄ => i ∈ X₀.posB → RegIs regs₄ r ((V (X₀.buyer i)).val U))
      (fun _ _ _ _ hp h hi => (h hi).mono hp) fun i regsCur hpc => ?_) (Nat.zero_le _)
    (by omega) fun totR regs₄ hp₄ htotR => ?_
  · refine ProgSpec.ite' (fun hi => ?_) (fun hi => ProgSpec.pure_le fun h => absurd h hi)
    refine (totalChartValM_spec (hU.of_isPrefix (hp03.trans hpc)) (hrd i hi)).weaken
      fun r regs' _ hr _ => ⟨hr.1, ?_⟩
    rw [hr.2, hU.chartSet_of_isPrefix (hp03.trans hpc)]
  have hp04 : regs <+: regs₄ := hp03.trans hp₄
  set X : AttemptCtx n k := { X₀ with totR := totR, zR := zR, oneR := oneR, twoR := twoR }
    with hXdef
  have hX : CtxOK V X U regs₄ :=
    ⟨by simpa using (hz.mono (hp₂.trans hp₃)).mono hp₄, by simpa using (hone.mono hp₃).mono hp₄,
      by simpa using htwo.mono hp₄, htotR, htot, hrd, hrdc, hCsub⟩
  have hcs₄ : CellsOK V X U regs₄ cells := (hcells.mono hp04).withRegs
  have hinv : RoundInv V X U (xi k beta) w cells.length (segCount cells)
      (cvL V X₀ U regs cells) initPairs 0 regs₄ cells initPairs := by
    refine ⟨hX, hxi.mono hp04, hcs₄, hinit, hinitw, ⟨[], by simp⟩, fun p hp => ?_,
      fun i _ d => ?_, fun i _ d => ?_, fun c hc _ => ?_, fun h => absurd h (by omega),
      by simp, by simp⟩
    · exact (l1L_of_isPrefix hcells.ok hp04 p.1 p.2).symm ▸ hsep p hp
    · rw [show cvL V X U regs₄ cells i d = cvL V X₀ U regs cells i d from
        cvL_of_isPrefix hcells.ok hp04 i d]
      simp
    · exact cvL_of_isPrefix hcells.ok hp04 i d
    · have hsub : cellSet regs₄ c ⊆ U := by
        rw [← hcs₄.cover]
        exact Set.subset_iUnion₂ (s := fun y (_ : y ∈ cells) => cellSet regs₄ y) c hc
      calc cellWt V X U regs₄ c ≤ ∑ _i : Fin k, (1 : ℝ) :=
            sum_le_sum fun i _ => nval_le_one hsub i
        _ = (k : ℝ) * (3 / 4) ^ 0 := by simp
  have hdecay : ((2 * blockB X w C : ℕ) : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ J ≤ eps k beta / 2 :=
    hreg.bisection_decay_le_half_eps (two_blockB_le hk hw hC)
  have heps : eps k beta ≤ eta k beta :=
    mul_le_of_le_one_left hreg.eta_pos.le (pow_le_one₀ (lam_pos k).le (lam_le_one k))
  refine (roundsM_spec (X := X) (m₀ := cells.length) (L₀ := segCount cells)
    (cv0 := cvL V X₀ U regs cells) (initPairs := initPairs) hreg.xi_pos.le
    hreg.rounds_J_mul_xi_le hdecay heps (one_le_rounds_J k) J 0 cells initPairs regs₄
    (by omega) hinv).mono ?_ ?_ fun _ _ _ h => h.ofRegs
  · rw [Nat.mul_comm J]
    exact Nat.mul_le_mul_right _ (two_k_blockB_le hC)
  · have e1 : blockB X w C = blockB X₀ w C := rfl
    rw [e1, ← hJdef]
    omega

/-! ## The base grants (lines 106–128) -/

/-- The open graph of the rematching. A positive buyer may take an open positive label of her
group, and a null buyer keeps her label. -/
def rematchGraph {k : ℕ} (openB : Fin k → Fin k → Bool) (M₀ : Equiv.Perm (Fin k))
    (grp₀ : Fin k → ℕ) (posB : Finset (Fin k)) : Fin k → Fin k → Bool :=
  fun i ℓ => if i ∈ posB then
      openB i ℓ && decide (M₀.symm ℓ ∈ posB) && decide (grp₀ (M₀.symm ℓ) = grp₀ i)
    else decide (ℓ = M₀ i)

/-- The number of groups after separating the null buyers. -/
def numGroupsOf {k : ℕ} (posB : Finset (Fin k)) (grp₀ : Fin k → ℕ) : ℕ :=
  (univ.image (sepGroup posB grp₀)).card

/-- The base grants as fractions of the cells: color `ℓ < k` is label `ℓ`, the next
`numGroups` colors are the group banks, and the last color is the reserve for the options. -/
def baseColor {k : ℕ} (g : ℕ) (lab : Fin k → ℝ) (bank opt : ℝ) (d : Fin (k + g + 1)) : ℝ :=
  if h : d.val < k then lab ⟨d.val, h⟩ else if d.val < k + g then bank else opt

theorem sum_baseColor {k : ℕ} (g : ℕ) (lab : Fin k → ℝ) (bank opt : ℝ) :
    ∑ d, baseColor g lab bank opt d = ∑ ℓ, lab ℓ + g * bank + opt := by
  unfold baseColor
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
  simp [Fin.castSucc, Fin.castAdd, Fin.natAdd, Fin.last]

/-- **Leaving room for the new banks** (lines 106–128). From registers holding the unspent rate
`S`, the scale `β`, the option reserve `opt`, the plan rates, the cell values and the values of
the current label contents, we compute the planned values, rematch the positive buyers within
their groups by maximum planned value with least credits (`Section1.solveMaxMatchingCreditsM`),
add the credits and `β/(8k)` to every positive label, give each group bank the rate `γ`, set
aside `opt`, and divide the rest equally among the labels. We return the new matching, the
credits, and the fractions of the base grants on every cell. -/
def prepareBaseGrantsM (k m₀ : ℕ) (openB : Fin k → Fin k → Bool) (M₀ : Equiv.Perm (Fin k))
    (grp₀ : Fin k → ℕ) (posB : Finset (Fin k)) (SR betaR optR : Reg)
    (planR cellR : Fin k → Fin m₀ → Reg) (preR : Fin k → Fin k → Reg) :
    ProgM n (Equiv.Perm (Fin k) × (Fin k → Reg) ×
      (Fin m₀ → Fin (k + numGroupsOf posB grp₀ + 1) → Reg)) := do
  let zR ← emitConst 0
  let TR ← ofFnM k fun i => ofFnM k fun ℓ => do
    let s ← sumOfM zR m₀ fun c => emitMul (planR ℓ c) (cellR i c)
    emitAdd (preR i ℓ) s
  let sol ← solveMaxMatchingCreditsM k (rematchGraph openB M₀ grp₀ posB) TR
  let c8k ← emitConst (8 * k : ℚ)
  let bdiv ← emitDiv betaR c8k
  let addR ← ofFnM k fun ℓ => if M₀.symm ℓ ∈ posB then emitAdd (sol.2.1 ℓ) bdiv else pure zR
  let P3 ← emitConst ((P_scale k : ℚ) ^ 3)
  let gamR ← emitDiv betaR P3
  let sumAdd ← sumRegsM zR k addR
  let gR ← emitConst (numGroupsOf posB grp₀ : ℚ)
  let gG ← emitMul gR gamR
  let t1 ← emitSub SR sumAdd
  let t2 ← emitSub t1 gG
  let t3 ← emitSub t2 optR
  let kR ← emitConst (k : ℚ)
  let shareR ← emitDiv t3 kR
  let labR ← ofFnM k fun ℓ => ofFnM m₀ fun c => do
    let a ← emitAdd (planR ℓ c) (addR ℓ)
    emitAdd a shareR
  pure (sol.1, sol.2.1, fun c d =>
    if h : d.val < k then labR ⟨d.val, h⟩ c
    else if d.val < k + numGroupsOf posB grp₀ then gamR else optR)

/-- The operations of `prepareBaseGrantsM`. -/
def baseOps (k m₀ : ℕ) : ℕ :=
  1 + k * (k * (m₀ * 1 + m₀ + 1)) + Section1.matchCreditsOps k + 1 + 1 + k * 1 + 1 + 1 + k +
    1 + 1 + 1 + 1 + 1 + 1 + 1 + k * (m₀ * 2)

section BaseGrants

variable {k m₀ : ℕ}

/-- The rematching of `solveMaxMatchingCreditsM` on the graph `rematchGraph` is a `Rematch` of
the division: the matching is open and stays inside the groups, it loses at most `k τ_k β` per
positive buyer, and its least credits are at most `k τ_k β ≤ k² τ_k β`. -/
theorem rematchGraph_M₀ (D : DivisionInput k m₀) {openB : Fin k → Fin k → Bool}
    (hopen : ∀ i ℓ, D.openE i ℓ ↔ openB i ℓ = true) (i : Fin k) :
    rematchGraph openB D.M₀ D.grp₀ D.posB i (D.M₀ i) = true := by
  by_cases hi : i ∈ D.posB
  · simp [rematchGraph, hi, (hopen i _).mp (D.M₀_open i)]
  · simp [rematchGraph, hi]

theorem rematch_of_facts (D : DivisionInput k m₀) {openB : Fin k → Fin k → Bool}
    (hopen : ∀ i ℓ, D.openE i ℓ ↔ openB i ℓ = true) {M : Equiv.Perm (Fin k)}
    {p : Fin k → ℝ} {slack : Fin k → Fin k → ℝ}
    (hf : MatchingCreditsFacts (rematchGraph openB D.M₀ D.grp₀ D.posB) D.T M p slack) :
    ∃ R : Rematch D, R.M₁ = M ∧ R.cred = p := by
  set G := rematchGraph openB D.M₀ D.grp₀ D.posB with hG
  have hk : 1 ≤ k := D.regime.one_le
  have hτ : 0 ≤ tau k * D.beta := mul_nonneg (tau_pos hk).le D.beta_pos.le
  have hGpos : ∀ i ∈ D.posB, ∀ ℓ, G i ℓ = true ↔
      D.openE i ℓ ∧ D.M₀.symm ℓ ∈ D.posB ∧ D.grp₀ (D.M₀.symm ℓ) = D.grp₀ i := by
    intro i hi ℓ
    simp [hG, rematchGraph, hi, hopen, Bool.and_eq_true, and_assoc]
  have hGnull : ∀ i ∉ D.posB, ∀ ℓ, G i ℓ = true ↔ ℓ = D.M₀ i := by
    intro i hi ℓ
    simp [hG, rematchGraph, hi]
  have hM₀ : ∀ i, G i (D.M₀ i) = true := by
    intro i
    by_cases hi : i ∈ D.posB
    · exact (hGpos i hi _).mpr ⟨D.M₀_open i, by simpa using hi, by simp⟩
    · exact (hGnull i hi _).mpr rfl
  have hE : ∀ i, shortfall (fun i j => G i j = true) D.T D.M₀ i ≤ tau k * D.beta := by
    intro i
    obtain ⟨j, hj, hjeq⟩ := exists_rowMax_eq (G := fun i j => G i j = true) (T := D.T)
      ⟨D.M₀ i, hM₀ i⟩
    unfold shortfall
    rw [hjeq]
    by_cases hi : i ∈ D.posB
    · obtain ⟨ho, hp, hg⟩ := (hGpos i hi j).mp hj
      have := D.shortfall_le i hi j ho hg
      unfold DivisionInput.T
      linarith
    · rw [(hGnull i hi j).mp hj]
      linarith
  obtain ⟨hshort, hcred⟩ := hf.amplification D.M₀ (tau k * D.beta) hM₀ hE
  have hkE : (k : ℝ) * (tau k * D.beta) ≤ (k : ℝ) ^ 2 * tau k * D.beta := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h0 : 0 ≤ (k : ℝ) * (tau k * D.beta) := mul_nonneg (by positivity) hτ
    calc (k : ℝ) * (tau k * D.beta) ≤ (k : ℝ) * ((k : ℝ) * (tau k * D.beta)) :=
          le_mul_of_one_le_left h0 hk'
      _ = (k : ℝ) ^ 2 * tau k * D.beta := by ring
  refine ⟨⟨M, p, fun i => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun ℓ _ => hf.credits_nonneg ℓ, fun ℓ _ => (hcred ℓ).trans hkE,
    fun i hi ℓ ho hp hg => hf.supported i ℓ ((hGpos i hi ℓ).mpr ⟨ho, hp, hg⟩)⟩, rfl, rfl⟩
  · by_cases hi : i ∈ D.posB
    · exact ((hGpos i hi _).mp (hf.isOpen i)).1
    · rw [(hGnull i hi _).mp (hf.isOpen i)]; exact D.M₀_open i
  · exact (hGnull i hi _).mp (hf.isOpen i)
  · exact ((hGpos i hi _).mp (hf.isOpen i)).2.1
  · exact ((hGpos i hi _).mp (hf.isOpen i)).2.2
  · have h1 := hshort i
    have h2 := le_rowMax (G := fun i j => G i j = true) (T := D.T) (hM₀ i)
    unfold shortfall at h1
    nlinarith

/-- The fractions of the base grants on cell `c`, over the `k + numGroups + 1` colors. -/
noncomputable def baseFrac (D : DivisionInput k m₀) (R : Rematch D) (opt : ℝ) (c : Fin m₀) :
    Fin (k + numGroupsOf D.posB D.grp₀ + 1) → ℝ :=
  baseColor (numGroupsOf D.posB D.grp₀) (fun ℓ => R.labelFrac opt ℓ c) (gam k D.beta) opt

/-- The base grants are valid fractions. -/
theorem baseFrac_valid (D : DivisionInput k m₀) (R : Rematch D) {opt : ℝ} (hopt0 : 0 ≤ opt)
    (hopt : opt ≤ D.S / 4) : IsValidFractions (baseFrac D R opt) := by
  refine ⟨fun c d => ?_, fun c => ?_⟩
  · unfold baseFrac baseColor
    split_ifs
    · exact R.labelFrac_nonneg hopt _ c
    · exact D.regime.gam_pos.le
    · exact hopt0
  · have h := R.colorFrac_sum opt c
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [Rematch.colorFrac, sum_const, card_univ, Fintype.card_coe, Fintype.card_unit,
      nsmul_eq_mul, Nat.cast_one, one_mul] at h
    unfold baseFrac
    rw [sum_baseColor]
    have hg : numGroupsOf D.posB D.grp₀ = D.groupSet.card := rfl
    rw [hg]
    linarith

/-- **Leaving room for the new banks** (lines 106–128). `prepareBaseGrantsM` uses no query and
`baseOps k m₀` operations. It returns a rematching `R` of the division in the sense of
`Rematch` (the matching of maximum planned value inside the groups, with its least credits),
registers holding the credits, and registers holding the base grants `baseFrac D R opt`. These
are valid fractions on every cell. Each positive buyer holds a planned favorite among the open
labels of her group, her margin against every open label of another group exceeds `20 γ`, and
the null buyers keep their actual open favorites. The option reserve is `opt = 0` on a first
attempt and `opt = 2 p λ` on a restart (`Rematch.restart_opt_valid`). -/
theorem prepareBaseGrantsM_spec (D : DivisionInput k m₀) {openB : Fin k → Fin k → Bool}
    (hopen : ∀ i ℓ, D.openE i ℓ ↔ openB i ℓ = true) {SR betaR optR : Reg}
    {planR cellR : Fin k → Fin m₀ → Reg} {preR : Fin k → Fin k → Reg} {opt : ℝ}
    {regs : List ℝ} (hS : RegIs regs SR D.S) (hβ : RegIs regs betaR D.beta)
    (hoptR : RegIs regs optR opt) (hplan : MatIs regs planR D.planRate)
    (hcell : MatIs regs cellR D.cellVal) (hpre : MatIs regs preR D.preVal) (hopt0 : 0 ≤ opt)
    (hopt : opt ≤ D.S / 4) :
    ProgSpec (prepareBaseGrantsM k m₀ openB D.M₀ D.grp₀ D.posB SR betaR optR planR cellR preR)
      V regs 0 (baseOps k m₀) fun out regs' => ∃ R : Rematch D, out.1 = R.M₁ ∧
        (∀ ℓ, RegIs regs' (out.2.1 ℓ) (R.cred ℓ)) ∧ MatIs regs' out.2.2 (baseFrac D R opt) ∧
        IsValidFractions (baseFrac D R opt) ∧
        (∀ i ∈ D.posB, ∀ ℓ, D.openE i ℓ → D.labelGroup ℓ = D.group i →
          R.baseVal opt i ℓ ≤ R.baseVal opt i (R.M₁ i)) ∧
        (∀ i ∈ D.posB, ∀ ℓ, D.openE i ℓ → D.labelGroup ℓ ≠ D.group i →
          R.baseVal opt i ℓ + 20 * gam k D.beta < R.baseVal opt i (R.M₁ i)) ∧
        (∀ i ∉ D.posB, ∀ ℓ, D.openE i ℓ → R.baseVal opt i ℓ ≤ R.baseVal opt i (R.M₁ i)) := by
  have hk : 1 ≤ k := D.regime.one_le
  unfold prepareBaseGrantsM baseOps
  refine ProgSpec.bind_sub (emitConst_regIs 0) le_rfl (by omega) fun zR regs₁ hp₁ hz => ?_
  have hz₁ : RegIs regs₁ zR 0 := by simpa using hz
  -- The planned values.
  refine ProgSpec.bind_sub (ofFnM_spec (c := k * (m₀ * 1 + m₀ + 1))
      (fun i (row : Fin k → Reg) regs' => ∀ ℓ, RegIs regs' (row ℓ) (D.T i ℓ))
      (fun _ _ _ _ hp h ℓ => (h ℓ).mono hp) fun i regs₂ hp₂ => ofFnM_spec (c := m₀ * 1 + m₀ + 1)
        (fun ℓ r regs' => RegIs regs' r (D.T i ℓ)) (fun _ _ _ _ hp h => h.mono hp)
        fun ℓ regs₃ hp₃ => ?_) le_rfl (by omega) fun TR regs₄ hp₄ hTR => ?_
  · have hp := hp₁.trans (hp₂.trans hp₃)
    refine ProgSpec.bind_sub (sumOfM_spec ((hz₁.mono hp₂).mono hp₃) (c := 1)
      (x := fun c => D.planRate ℓ c * D.cellVal i c) fun c regsCur hpc =>
        emitMul_regIs (((hplan ℓ c).mono hp).mono hpc) (((hcell i c).mono hp).mono hpc))
      le_rfl (by omega) fun s regs₅ hp₅ hs => ?_
    exact (emitAdd_regIs (((hpre i ℓ).mono hp).mono hp₅) hs).mono le_rfl (by omega)
      fun _ _ _ h => h
  have hp04 : regs <+: regs₄ := hp₁.trans hp₄
  -- The rematching with its least credits.
  refine ProgSpec.bind_sub (solveMaxMatchingCreditsM_spec (V := V)
      (rematchGraph openB D.M₀ D.grp₀ D.posB) TR (fun i j => (hTR i j).1)
      ⟨D.M₀, rematchGraph_M₀ D hopen⟩) le_rfl (by omega)
    fun sol regs₅ hp₅ ⟨hcredR, _, _, hfacts⟩ => ?_
  have hT : (fun i j => evalReg regs₄ (TR i j)) = D.T := funext fun i => funext fun j => (hTR i j).2
  rw [hT] at hfacts
  obtain ⟨R, hRM, hRc⟩ := rematch_of_facts D hopen hfacts
  have hcred₅ : ∀ ℓ, RegIs regs₅ (sol.2.1 ℓ) (R.cred ℓ) := fun ℓ => ⟨hcredR ℓ, by rw [hRc]⟩
  have hp05 := hp04.trans hp₅
  -- The additions.
  refine ProgSpec.bind_sub (emitConst_regIs (8 * k : ℚ)) le_rfl (by omega)
    fun c8k regs₆ hp₆ h8 => ?_
  have h8' : RegIs regs₆ c8k (8 * k) := by simpa using h8
  have hk0 : (8 * k : ℝ) ≠ 0 := by have := D.regime.k_pos; positivity
  refine ProgSpec.bind_sub (emitDiv_regIs ((hβ.mono hp05).mono hp₆) h8' hk0) le_rfl (by omega)
    fun bdiv regs₇ hp₇ hbdiv => ?_
  have hp57 := hp₆.trans hp₇
  refine ProgSpec.bind_sub (ofFnM_spec (c := 1) (fun ℓ r regs' => RegIs regs' r (R.add ℓ))
      (fun _ _ _ _ hp h => h.mono hp) fun ℓ regsCur hpc => ?_) le_rfl (by omega)
    fun addR regs₈ hp₈ hadd => ?_
  · refine ProgSpec.ite' (fun hℓ => ?_) (fun hℓ => ?_)
    · refine (emitAdd_regIs (((hcred₅ ℓ).mono hp57).mono hpc) (hbdiv.mono hpc)).weaken
        fun _ _ _ h => ?_
      rwa [R.add_pos_label hℓ]
    · refine ProgSpec.pure_le ?_
      rw [R.add_null_label hℓ]
      exact ((hz₁.mono (hp₄.trans (hp₅.trans hp57))).mono hpc)
  have hp08 : regs <+: regs₈ := hp05.trans (hp57.trans hp₈)
  -- The rate `γ` of a group bank.
  refine ProgSpec.bind_sub (emitConst_regIs ((P_scale k : ℚ) ^ 3)) le_rfl (by omega)
    fun P3 regs₉ hp₉ hP3 => ?_
  have hP3' : RegIs regs₉ P3 ((P_scale k : ℝ) ^ 3) := by simpa using hP3
  refine ProgSpec.bind_sub (emitDiv_regIs ((hβ.mono hp08).mono hp₉) hP3'
      (pow_ne_zero 3 (P_pos k).ne')) le_rfl (by omega) fun gamR regs₁₀ hp₁₀ hgam => ?_
  have hgam' : RegIs regs₁₀ gamR (gam k D.beta) := hgam
  have hp8₁₀ := hp₉.trans hp₁₀
  -- The equal share of the remaining balance.
  refine ProgSpec.bind_sub (sumRegsM_spec (((hz₁.mono (hp₄.trans (hp₅.trans hp57))).mono hp₈).mono
      hp8₁₀) (x := R.add) fun ℓ => (hadd ℓ).mono hp8₁₀) le_rfl (by omega)
    fun sumAdd regs₁₁ hp₁₁ hsum => ?_
  refine ProgSpec.bind_sub (emitConst_regIs (numGroupsOf D.posB D.grp₀ : ℚ)) le_rfl (by omega)
    fun gR regs₁₂ hp₁₂ hgR => ?_
  have hgR' : RegIs regs₁₂ gR (D.numGroups : ℝ) := by
    have h := hgR
    simp only [Rat.cast_natCast] at h
    exact h
  refine ProgSpec.bind_sub (emitMul_regIs hgR' ((hgam'.mono hp₁₁).mono hp₁₂)) le_rfl (by omega)
    fun gG regs₁₃ hp₁₃ hgG => ?_
  have hp0₁₃ : regs <+: regs₁₃ := hp08.trans (hp8₁₀.trans (hp₁₁.trans (hp₁₂.trans hp₁₃)))
  refine ProgSpec.bind_sub (emitSub_regIs (hS.mono hp0₁₃) ((hsum.mono hp₁₂).mono hp₁₃)) le_rfl
    (by omega) fun t1 regs₁₄ hp₁₄ ht1 => ?_
  refine ProgSpec.bind_sub (emitSub_regIs ht1 (hgG.mono hp₁₄)) le_rfl (by omega)
    fun t2 regs₁₅ hp₁₅ ht2 => ?_
  refine ProgSpec.bind_sub (emitSub_regIs ht2 ((hoptR.mono hp0₁₃).mono (hp₁₄.trans hp₁₅)))
    le_rfl (by omega) fun t3 regs₁₆ hp₁₆ ht3 => ?_
  refine ProgSpec.bind_sub (emitConst_regIs (k : ℚ)) le_rfl (by omega)
    fun kR regs₁₇ hp₁₇ hkR => ?_
  have hkR' : RegIs regs₁₇ kR (k : ℝ) := by simpa using hkR
  refine ProgSpec.bind_sub (emitDiv_regIs (ht3.mono hp₁₇) hkR' D.regime.k_pos.ne') le_rfl
    (by omega) fun shareR regs₁₈ hp₁₈ hshare => ?_
  have hshare' : RegIs regs₁₈ shareR (R.share opt) := by
    unfold Rematch.share
    exact hshare
  have hp8₁₈ : regs₈ <+: regs₁₈ :=
    hp8₁₀.trans (hp₁₁.trans (hp₁₂.trans (hp₁₃.trans (hp₁₄.trans (hp₁₅.trans (hp₁₆.trans
      (hp₁₇.trans hp₁₈)))))))
  -- The label grants.
  refine ProgSpec.bind_sub (ofFnM_spec (c := m₀ * 2)
      (fun ℓ (row : Fin m₀ → Reg) regs' => ∀ c, RegIs regs' (row c) (R.labelFrac opt ℓ c))
      (fun _ _ _ _ hp h c => (h c).mono hp) fun ℓ regs₁₉ hp₁₉ => ofFnM_spec (c := 2)
        (fun c r regs' => RegIs regs' r (R.labelFrac opt ℓ c)) (fun _ _ _ _ hp h => h.mono hp)
        fun c regs₂₀ hp₂₀ => ?_) le_rfl (by omega) fun labR regs₂₁ hp₂₁ hlab => ?_
  · have hp := hp₁₉.trans hp₂₀
    refine ProgSpec.bind_sub (emitAdd_regIs ((((hplan ℓ c).mono hp08).mono hp8₁₈).mono hp)
      ((((hadd ℓ).mono hp8₁₈)).mono hp)) le_rfl (by omega) fun a regs₂₂ hp₂₂ ha => ?_
    exact (emitAdd_regIs ha ((hshare'.mono hp).mono hp₂₂)).weaken fun _ _ _ h => h
  have hp1821 := hp₂₁
  obtain ⟨-, -, -, -, hfav, hmargin, -, -, hnull⟩ := R.baseGrants_spec hopt0 hopt
  refine ProgSpec.pure_le ⟨R, hRM.symm, fun ℓ => ((((hcred₅ ℓ).mono hp57).mono hp₈).mono
    hp8₁₈).mono hp1821, fun c d => ?_, baseFrac_valid D R hopt0 hopt, hfav,
    fun i hi ℓ ho hg => ?_, hnull⟩
  · show RegIs regs₂₁ (if h : d.val < k then labR ⟨d.val, h⟩ c
      else if d.val < k + numGroupsOf D.posB D.grp₀ then gamR else optR) (baseFrac D R opt c d)
    unfold baseFrac baseColor
    split_ifs
    · exact hlab _ c
    · exact (((hgam'.mono (hp₁₁.trans (hp₁₂.trans (hp₁₃.trans (hp₁₄.trans (hp₁₅.trans
        (hp₁₆.trans (hp₁₇.trans hp₁₈))))))))).mono hp1821)
    · exact ((hoptR.mono hp0₁₃).mono (hp₁₄.trans (hp₁₅.trans (hp₁₆.trans (hp₁₇.trans
        (hp₁₈.trans hp1821))))))
  · have := (hmargin i hi ℓ ho hg).2
    rwa [D.bankVal_pos hi] at this

end BaseGrants

/-! ## Bounds for an attempt -/

theorem blockB_le {X : AttemptCtx n k} {w : ℕ} (hC : C ≤ 4 * k) :
    blockB X w C ≤ 4 * k * (k - X.C_set.card + 2 * w + 1) := by
  unfold blockB
  have h1 := card_sdiff_le_sub (X := X)
  calc ((X.posB \ X.C_set).card + 2 * w + 1) * C
      ≤ (k - X.C_set.card + 2 * w + 1) * (4 * k) := Nat.mul_le_mul (by omega) hC
    _ = 4 * k * (k - X.C_set.card + 2 * w + 1) := by ring

/-- On an overrun, the attempt returns at most `m₀ + 12 k (s + 2 w + 1) J` cells. -/
theorem overrun_cells_le {X : AttemptCtx n k} {w m₀ J : ℕ} (hC : C ≤ 4 * k) :
    m₀ + J * blockB X w C ≤ m₀ + 12 * k * (k - X.C_set.card + 2 * w + 1) * J := by
  have h := Nat.mul_le_mul_left J (blockB_le (X := X) (w := w) hC)
  have h2 : J * (4 * k * (k - X.C_set.card + 2 * w + 1)) ≤
      12 * k * (k - X.C_set.card + 2 * w + 1) * J := by
    rw [Nat.mul_comm J]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  omega

theorem blockB_le_sq {X : AttemptCtx n k} {w : ℕ} (hw : w ≤ k) (hC : C ≤ 4 * k) :
    blockB X w C ≤ 16 * k ^ 2 := by
  have h := blockB_le (X := X) (w := w) hC
  have h1 : k - X.C_set.card + 2 * w + 1 ≤ 4 * k ∨ k = 0 := by omega
  rcases h1 with h1 | rfl
  · calc blockB X w C ≤ 4 * k * (k - X.C_set.card + 2 * w + 1) := h
      _ ≤ 4 * k * (4 * k) := Nat.mul_le_mul_left _ h1
      _ = 16 * k ^ 2 := by ring
  · simp at hC; subst hC; simp [blockB]

/-- The constant of the polynomial bound on the operations of an attempt. -/
def C_att_a : ℕ := 2000000000

/-- An attempt uses polynomially many operations: at most
`C_att_a (|Uc| + m₀ + L₀ + k³ J + 1)⁹`, where `m₀` and `L₀` are the numbers of initial cells and
of their intervals. -/
theorem attemptOpsBound_le {k C Ulen m₀ L₀ B J : ℕ} (hk : 1 ≤ k) (hJ : 1 ≤ J) (hC : C ≤ 4 * k)
    (hB : B ≤ 16 * k ^ 2) :
    attemptOpsBound k C Ulen m₀ L₀ B J ≤ C_att_a * (Ulen + m₀ + L₀ + k ^ 3 * J + 1) ^ 9 := by
  set Y := Ulen + m₀ + L₀ + k ^ 3 * J + 1 with hY
  clear_value Y
  have hk3 : k ≤ k ^ 3 * J :=
    (Nat.le_self_pow (by norm_num) k).trans (Nat.le_mul_of_pos_right _ hJ)
  have hkY : k ≤ Y := by omega
  have hJ3 : J ≤ k ^ 3 * J := Nat.le_mul_of_pos_left J (pow_pos hk 3)
  have hJY : J ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have hk23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have hJB : J * B ≤ 16 * Y := by
    have h1 : J * B ≤ J * (16 * k ^ 3) := Nat.mul_le_mul_left _ (hB.trans (by omega))
    have h2 : J * (16 * k ^ 3) = 16 * (k ^ 3 * J) := by ring
    omega
  have hM : m₀ + J * B ≤ 17 * Y := by omega
  have hL : L₀ + J * B ≤ 17 * Y := by omega
  have hYY : Y ≤ Y ^ 2 := Nat.le_self_pow (by norm_num) Y
  have hkY2 : k ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hkY 2
  have hcell : cellOps k C 0 ≤ 43 * Y ^ 2 := by
    have e : cellOps k C 0 = C + 2 * k ^ 2 + 23 * k + 14 := by unfold cellOps bisectOps; ring
    omega
  have hround : roundOps k C (m₀ + J * B) (L₀ + J * B) ≤ 1629013350 * Y ^ 8 := by
    unfold roundOps
    have h1 : 20 * (m₀ + J * B + k + 1) ^ 4 * (C + 1) ^ 4 ≤ 20 * (19 * Y) ^ 4 * (5 * Y) ^ 4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))
        (Nat.pow_le_pow_left (by omega) 4)
    have h2 : (m₀ + J * B) * cellOps k C 0 ≤ (17 * Y) * (43 * Y ^ 2) := Nat.mul_le_mul hM hcell
    have h3 : 7 * k * (L₀ + J * B) ≤ 7 * Y * (17 * Y) := Nat.mul_le_mul (by omega) hL
    have e1 : 20 * (19 * Y) ^ 4 * (5 * Y) ^ 4 = 1629012500 * Y ^ 8 := by ring
    have e2 : (17 * Y) * (43 * Y ^ 2) = 731 * Y ^ 3 := by ring
    have e3 : 7 * Y * (17 * Y) = 119 * Y ^ 2 := by ring
    have h4 : Y ^ 3 ≤ Y ^ 8 := Nat.pow_le_pow_right hY1 (by norm_num)
    have h5 : Y ^ 2 ≤ Y ^ 8 := Nat.pow_le_pow_right hY1 (by norm_num)
    omega
  have hJR : J * roundOps k C (m₀ + J * B) (L₀ + J * B) ≤ 1629013350 * Y ^ 9 := by
    have h := Nat.mul_le_mul hJY hround
    have e : Y * (1629013350 * Y ^ 8) = 1629013350 * Y ^ 9 := by ring
    omega
  have hY29 : Y ^ 2 ≤ Y ^ 9 := Nat.pow_le_pow_right hY1 (by norm_num)
  have hfin : (m₀ + J * B) * (C * 1) ≤ 68 * Y ^ 9 := by
    have h := Nat.mul_le_mul hM (show C * 1 ≤ 4 * Y by omega)
    have e : 17 * Y * (4 * Y) = 68 * Y ^ 2 := by ring
    omega
  have htot : k * (Ulen + 1) ≤ 2 * Y ^ 9 := by
    have h := Nat.mul_le_mul hkY (show Ulen + 1 ≤ 2 * Y by omega)
    have e : Y * (2 * Y) = 2 * Y ^ 2 := by ring
    omega
  have h0 : 1 ≤ Y ^ 9 := Nat.one_le_pow _ _ hY1
  unfold attemptOpsBound C_att_a
  omega

/-! ## The option reserve -/

/-- The constant rate `2 p λ` set aside for the options on a restart, with `λ = P^{-D}`. -/
def optionReserveM (k p : ℕ) : ProgM n Reg := do
  let pinvR ← emitConst ((P_scale k : ℚ)⁻¹)
  let lamR ← emitPowNat pinvR D_exp
  let twoP ← emitConst (2 * p : ℚ)
  emitMul twoP lamR

/-- `optionReserveM` writes `2 p λ`. For `p ≤ k` this is a valid option reserve for
`prepareBaseGrantsM_spec`: `0 ≤ 2 p λ ≤ S / 4` (`ValidDivRegime.options_rate_lt`). -/
theorem optionReserveM_spec (k p : ℕ) {regs : List ℝ} :
    ProgSpec (optionReserveM (n := n) k p) V regs 0 (1 + (2 * Nat.log 2 D_exp + 1) + 1 + 1)
      fun r regs' => RegIs regs' r (2 * p * lam k) := by
  unfold optionReserveM
  refine ProgSpec.bind_sub (emitConst_regIs ((P_scale k : ℚ)⁻¹)) le_rfl (by omega)
    fun pinvR regs₁ _ hpinv => ?_
  refine ProgSpec.bind_sub (emitPowNat_spec hpinv.1 D_exp) le_rfl (by omega)
    fun lamR regs₂ hp₂ hlam => ?_
  refine ProgSpec.bind_sub (emitConst_regIs (2 * p : ℚ)) le_rfl (by omega)
    fun twoP regs₃ hp₃ htwo => ?_
  have hlam' : RegIs regs₃ lamR (lam k) := by
    refine (RegIs.mono hp₃ ⟨hlam.1, ?_⟩)
    rw [hlam.2, hpinv.2, lam_eq, pinv]
    push_cast
    rfl
  refine (emitMul_regIs htwo hlam').mono le_rfl (by omega) fun _ _ _ h => ?_
  simpa using h

/-! ## Summary: one attempt with a polynomial operation bound -/

/-- **One rounding attempt** (Section 2.1), with the bounds of the paper: at most
`16 k² (s + w + 1) J` queries, where `s = k - |C_set|` and `J = rounds_J k = O(log(2k))`, and
at most `C_att_a (|Uc| + m₀ + L₀ + k³ J + 1)⁹` operations. On an overrun the returned cells
number at most `m₀ + J B ≤ m₀ + 12 k (s + 2 w + 1) J` (`overrun_cells_le`). -/
theorem runRoundingAttemptM_spec_poly [NeZero k] [NeZero C] {S beta : ℝ}
    (hreg : ValidDivRegime k S beta) {X₀ : AttemptCtx n k} {Uc : Chart n} {w : ℕ}
    {cells : List (AttemptCell n k C)} {initPairs : List (Fin k × Fin k)} {regs : List ℝ}
    (hU : ChartValid regs V X₀.readers Uc)
    (htot : ∀ i ∈ X₀.posB, 0 < (V (X₀.buyer i)).val (chartSet regs Uc))
    (hrd : ∀ i ∈ X₀.posB, X₀.buyer i ∈ X₀.readers) (hrdc : X₀.readers.card ≤ k)
    (hCsub : X₀.C_set ⊆ X₀.posB) (hxi : RegIs regs X₀.xiR (xi k beta))
    (hcells : CellsOK V X₀ (chartSet regs Uc) regs cells)
    (hinit : PairsIn X₀.C_set initPairs) (hinitw : initPairs.length ≤ w)
    (hsep : ∀ p ∈ initPairs, xi k beta < l1L V X₀ (chartSet regs Uc) regs cells p.1 p.2)
    (hw : w ≤ k) (hC : C ≤ 4 * k) :
    ProgSpec (runRoundingAttemptM X₀ Uc w cells initPairs) V regs
      (16 * k ^ 2 * (k - X₀.C_set.card + w + 1) * rounds_J k)
      (C_att_a * (Uc.length + cells.length + segCount cells + k ^ 3 * rounds_J k + 1) ^ 9)
      (AttemptPost V X₀ (chartSet regs Uc) (xi k beta) (eta k beta) (eps k beta) w
        (cells.length + rounds_J k * blockB X₀ w C) (cvL V X₀ (chartSet regs Uc) regs cells)
        initPairs) :=
  (runRoundingAttemptM_spec hreg hU htot hrd hrdc hCsub hxi hcells hinit hinitw hsep hw hC).mono
    le_rfl (attemptOpsBound_le hreg.one_le (one_le_rounds_J k) hC (blockB_le_sq hw hC))
    fun _ _ _ h => h

/-! ## The cells of a division -/

/-- The cells of a division on `m₀` recorded cells: the chart of cell `c` with the registers of
its values and of its fractions. -/
def initialCells {m₀ : ℕ} (charts : Fin m₀ → Chart n) (rawR valR : Fin m₀ → Fin k → Reg)
    (fR : Fin m₀ → Fin C → Reg) : List (AttemptCell n k C) :=
  List.ofFn fun c => ⟨charts c, rawR c, valR c, fR c⟩

section Initial

variable {m₀ : ℕ} {X : AttemptCtx n k} {U : Set ℝ} {regs : List ℝ} {charts : Fin m₀ → Chart n}
  {rawR valR : Fin m₀ → Fin k → Reg} {fR : Fin m₀ → Fin C → Reg}

/-- Valid, pairwise disjoint cell charts that cover `U`, with exact values and valid fractions,
form valid cells for an attempt. -/
theorem initialCells_ok (hvalid : ∀ c, ChartValid regs V X.readers (charts c))
    (hdisj : ∀ c c', c ≠ c' → Disjoint (chartSet regs (charts c)) (chartSet regs (charts c')))
    (hcover : (⋃ c, chartSet regs (charts c)) = U)
    (hraw : ∀ c, ∀ i ∈ X.posB,
      RegIs regs (rawR c i) ((V (X.buyer i)).val (chartSet regs (charts c))))
    (hval : ∀ c i, RegIs regs (valR c i) (nval V X U i (chartSet regs (charts c))))
    (hfR : ∀ c d, fR c d < regs.length) (hf : IsValidFractions (evalMat regs fR)) :
    CellsOK V X U regs (initialCells charts rawR valR fR) := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨hvalid c, hraw c, hval c, hfR c, fun d => hf.1 c d, hf.2 c⟩
  · rw [initialCells, List.pairwise_ofFn]
    exact fun c c' h => hdisj c c' (ne_of_lt h)
  · rw [← hcover]
    ext y
    simp only [initialCells, Set.mem_iUnion, List.mem_ofFn, exists_prop]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, hy⟩
      exact ⟨c, hy⟩
    · rintro ⟨c, hy⟩
      exact ⟨_, ⟨c, rfl⟩, hy⟩

/-- The initial color values of an attempt on the cells of a division are the color values
`∑_c (v_i(c) / v_i(U)) f_c(d)` of its fractional plan. -/
theorem cvL_initialCells (i : Fin k) (d : Fin C) :
    cvL V X U regs (initialCells charts rawR valR fR) i d =
      ∑ c, nval V X U i (chartSet regs (charts c)) * evalReg regs (fR c d) := by
  rw [cvL, initialCells, List.map_ofFn, List.sum_ofFn]
  rfl

end Initial

end LeanAlmostCubic.Section2
