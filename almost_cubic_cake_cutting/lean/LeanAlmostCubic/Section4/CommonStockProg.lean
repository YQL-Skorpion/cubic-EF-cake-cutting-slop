import LeanAlmostCubic.ProgM
import LeanAlmostCubic.ProgSortMedian
import LeanAlmostCubic.Section1.ChartsProg
import LeanAlmostCubic.Section4.CommonStockMath

/-!
# Section 4.2: Finding a common stock, as a program

This file runs Section 4.2 of `good_docs/near_cubic.tex` (lines 500–556, PDF pp. 9–10) as a
`ProgM n` program, and proves with `ProgSpec` that its registers and charts realize the
`StockData` of `Section4/CommonStockMath.lean`. The active group is an embedding
`buyer : Fin k ↪ Fin n` of `k ≥ 2` buyers who all value the bank chart `U` positively; charts
record the readings of the group `groupOf buyer`. Values are normalized by `v_i(U)`
(`normVal`).

* **Step 1** (`step1M`, `step1M_spec`). In `N = 1000k` successive slots, every buyer marks
  `F v_i(U)` from the start of the rest of `U`, and the slot ends at the earliest mark
  (`makeSlotM_spec`, `makeSlotsM_spec`). Every slot is worth at most `F v_i(U)` to every buyer and
  exactly `F v_j(U)` to some buyer, and we record the costs `c_{is} = F - v_i(W_s) / v_i(U)`.
  If some cost exceeds `F N^{-5000}`, that slot and everything else are an early split whose
  values have range above `N^{-5001}` (`earlyPost_of_slot`, via `Stock.slot_measured_split`).
* **Step 2** (`step2M`, `step2M_spec`). We take the row medians (`orderStatRegM`), mark every
  positive deviation `(|c_{is} - m_i| / q) v_i(U)` in `W_0` (`markDevM`), take the latest mark
  `x_s` of every other slot, sort these positions, and split `W_0` at the `(N - 1 - 20k)`-th of
  them into `B` and the rest of `W_0`. Reading a position `(q, x)` of `W_0` as the coordinate
  `2q + x` (`posVal`, `cv_belowSet_posVal`), the registers realize a `StockData` built by
  `mkStockData` (`StockRel`). If some `b_j > 2 F N^{-1000}`, `B` is an early split
  (via `StockData.split_on_B`).
* **Step 3** (`step3M`, `step3M_spec`). We compare positions and costs to tabulate the near
  stock, `StockData.NearOK` and `StockData.FarOK` (`Step3Facts`). The greedy matchings,
  the case, the foreground, the eligible parents and the parking in `1000` layers are then pure
  functions of these tables (`caseOf_eq`, `fgOf_eq`, `parentsOf_eq`, `parkOf_eq`), equal to
  `StockData.stockCase`, `StockData.foreground`, `StockData.parents` and
  `StockData.layerParking`.
* **The whole program** (`buildCommonStockM`, `buildCommonStockM_spec`) returns
  `.earlySplit piece rest` (`EarlyPost`) or `.stockBuilt res` (`BuiltPost`, with the
  `StockData` in `StockLink`). It uses at most `stockQ k ≤ 3001 k²` queries and
  `stockOps k |U|` operations, which is at most `2 · 10⁷ k⁵` when `|U| ≤ k³`
  (`buildCommonStockM_spec_bounds`).
* **Segment counts** (`buildCommonStockM_spec_len_sum`, with `OutcomePostLen`). Every split adds at
  most one segment (`splitChartAtPosM_len_sum`). So, after `s` slots, the slots and the rest have
  at most `s` more segments in total than `U` (`SlotsInv.len_sum`), and the charts of either
  outcome have at most `N + 2` more segments in total than `U` (`EarlyPostLen.len_sum`,
  `BuiltPostLen.len_sum`). A common stock also has at most `|U| + 2` segments in `B` and in every
  slot, and at most `|U|` in the leftover.
* **What the stock provides** (`BuiltPost.stock_facts`): `e = 0`, `2q` or `η₀` by case, `B = ∅`
  in the identical case, ten dedicated layers of eligible parents worth between `F - F N^{-5000}`
  and `F` and within `e b_i` of each other in row `i`, the foreground pairs in layers `0` and `1`,
  and both weak signs for every foreground pair.
-/

namespace LeanAlmostCubic.Section4

open Set Section1 Section1.ChartPos Stock

variable {n : ℕ}

/-! ### Generic tools -/

section Tools

instance : Inhabited ChartPos := ⟨⟨0, 0⟩⟩

/-- Run `g x` for every `x : Fin m` in order, and collect the results into a function. -/
def stockTabM {β : Type} [Inhabited β] (m : ℕ) (g : Fin m → ProgM n β) : ProgM n (Fin m → β) := do
  let l ← (List.finRange m).mapM g
  pure fun x => l.getD x default

variable {V : Fin n → CakeValuation}

theorem stockTabM_spec {β : Type} [Inhabited β] {m : ℕ} {g : Fin m → ProgM n β}
    {regs : List ℝ} {q op : ℕ} (P : Fin m → β → List ℝ → Prop)
    (hP : ∀ x b regs₁ regs₂, regs₁ <+: regs₂ → P x b regs₁ → P x b regs₂)
    (hg : ∀ x regsCur, regs <+: regsCur → ProgSpec (g x) V regsCur q op (P x)) :
    ProgSpec (stockTabM m g) V regs (m * q) (m * op) fun f regs' => ∀ x, P x (f x) regs' := by
  unfold stockTabM
  refine ProgSpec.bind_le (ProgSpec.mapM_pointwise (l := List.finRange m) (f := g)
      (fun i b regs' => ∀ h : i < m, P ⟨i, h⟩ b regs') q op
      (fun i b regs₁ regs₂ hp hb h => hP _ _ _ _ hp (hb h)) fun i hi regsCur hp => ?_)
    (fun l regs₁ _ hl => ProgSpec.pure ?_) (q₂ := 0) (op₂ := 0) (by simp) (by simp)
  · have him : i < m := by simpa using hi
    have hget : (List.finRange m)[i] = ⟨i, him⟩ := Fin.ext (by simp)
    rw [hget]
    exact (hg _ regsCur hp).weaken fun b regs' _ hb _ => hb
  · intro x
    have hx : (x : ℕ) < l.length := by rw [hl.1, List.length_finRange]; exact x.2
    show P x (l.getD x default) regs₁
    rw [List.getD_eq_getElem _ _ hx]
    exact hl.2 x hx x.2

/-- `stockTabM` when every call also keeps the register file prefix-related to the start. -/
theorem stockTabM_spec' {β : Type} [Inhabited β] {m : ℕ} {g : Fin m → ProgM n β}
    {regs : List ℝ} {q op : ℕ} (P : Fin m → β → List ℝ → Prop)
    (hP : ∀ x b regs₁ regs₂, regs <+: regs₁ → regs₁ <+: regs₂ → P x b regs₁ → P x b regs₂)
    (hg : ∀ x regsCur, regs <+: regsCur → ProgSpec (g x) V regsCur q op (P x)) :
    ProgSpec (stockTabM m g) V regs (m * q) (m * op) fun f regs' => ∀ x, P x (f x) regs' := by
  refine (stockTabM_spec (fun x b regs' => regs <+: regs' ∧ P x b regs')
    (fun x b regs₁ regs₂ h ⟨h₀, hb⟩ => ⟨h₀.trans h, hP x b regs₁ regs₂ h₀ h hb⟩)
    fun x regsCur hp => ((hg x regsCur hp).prefix).weaken fun b regs' _ ⟨h₁, hb⟩ =>
      ⟨hp.trans h₁, hb⟩).weaken fun f regs' _ h x => (h x).2

end Tools

/-! ### Chart positions as real coordinates

A position `(q, x)` of a chart is read as the real coordinate `2q + x`. Since every point of a
chart lies in `[0, 1]`, chart order is the order of these coordinates. -/

section Coordinates

variable {regs regs' : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)} {C : Chart n}

/-- The coordinate `2q + x` of the position `(q, x)`. -/
noncomputable def posVal (regs : List ℝ) (p : ChartPos) : ℝ :=
  2 * (p.segIdx : ℝ) + evalReg regs p.ptReg

lemma posVal_of_isPrefix (h : regs <+: regs') {p : ChartPos} (hp : p.ptReg < regs.length) :
    posVal regs' p = posVal regs p := by
  unfold posVal
  rw [evalReg_of_isPrefix h hp]

/-- A valid position lies in `[0, 1]`. -/
lemma cv_pt_mem (hC : ChartValid regs V B C) {p : ChartPos} (hp : p.Valid regs C) :
    0 ≤ evalReg regs p.ptReg ∧ evalReg regs p.ptReg ≤ 1 :=
  ⟨(hC.segStart_nonneg hp.1).trans hp.2.2.1, hp.2.2.2.trans (hC.segEnd_le_one hp.1)⟩

/-- Chart order is the order of the coordinates. -/
lemma atOrBefore_iff_posVal {p₁ p₂ : ChartPos} (h₁ : 0 ≤ evalReg regs p₁.ptReg ∧ evalReg regs p₁.ptReg ≤ 1)
    (h₂ : 0 ≤ evalReg regs p₂.ptReg ∧ evalReg regs p₂.ptReg ≤ 1) :
    AtOrBefore regs p₁ p₂ ↔ posVal regs p₁ ≤ posVal regs p₂ := by
  unfold AtOrBefore posVal
  constructor
  · rintro (h | ⟨h, h'⟩)
    · have : (p₁.segIdx : ℝ) + 1 ≤ p₂.segIdx := by exact_mod_cast h
      linarith [h₁.2, h₂.1]
    · rw [h]; linarith
  · intro h
    rcases lt_trichotomy p₁.segIdx p₂.segIdx with hlt | heq | hgt
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      rw [heq] at h
      linarith
    · exfalso
      have : (p₂.segIdx : ℝ) + 1 ≤ p₁.segIdx := by exact_mod_cast hgt
      linarith [h₁.1, h₂.2]

/-- The cake of the chart `C` whose coordinate is below `y`. -/
def belowSet (regs : List ℝ) (C : Chart n) (y : ℝ) : Set ℝ :=
  ⋃ q ∈ List.range C.length, (chartSeg C q).seg.toSet regs ∩ {x | 2 * (q : ℝ) + x < y}

lemma belowSet_mono (regs : List ℝ) (C : Chart n) : Monotone (belowSet regs C) := by
  intro y y' hy x hx
  simp only [belowSet, mem_iUnion, mem_inter_iff, mem_ofPred_eq] at hx ⊢
  obtain ⟨q, hq, hx, hlt⟩ := hx
  exact ⟨q, hq, hx, lt_of_lt_of_le hlt hy⟩

/-- A point of a valid segment lies in `[0, 1]`. -/
lemma cv_mem_seg_bounds (hC : ChartValid regs V B C) {q : ℕ} (hq : q < C.length) {x : ℝ}
    (hx : x ∈ (chartSeg C q).seg.toSet regs) :
    segStart regs C q ≤ x ∧ x ≤ segEnd regs C q ∧ 0 ≤ x ∧ x ≤ 1 := by
  have h := (chartSeg C q).seg.kind.toSet_subset_Icc _ _ hx
  exact ⟨h.1, h.2, (hC.segStart_nonneg hq).trans h.1, h.2.trans (hC.segEnd_le_one hq)⟩

/-- At a valid position, the cake below its coordinate is the cake before it. -/
lemma cv_belowSet_posVal (hC : ChartValid regs V B C) {p : ChartPos}
    (hp : p.Valid regs C) : belowSet regs C (posVal regs p) = prefixSet regs C p := by
  obtain ⟨hq, hr, ha, hb⟩ := hp
  have hpt := cv_pt_mem hC ⟨hq, hr, ha, hb⟩
  ext x
  simp only [belowSet, mem_iUnion, mem_inter_iff, mem_ofPred_eq, List.mem_range, posVal,
    prefixSet]
  constructor
  · rintro ⟨q, hqC, hx, hlt⟩
    obtain ⟨hxa, hxb, hx0, hx1⟩ := cv_mem_seg_bounds hC hqC hx
    rcases lt_trichotomy q p.segIdx with h | h | h
    · left
      have hmem : chartSeg C q ∈ C.take p.segIdx := by
        rw [← chartSeg_take h]
        exact chartSeg_mem (by rw [List.length_take]; omega)
      exact subset_chartSet hmem hx
    · right
      subst h
      exact ⟨hxa, by linarith⟩
    · exfalso
      have : (p.segIdx : ℝ) + 1 ≤ q := by exact_mod_cast h
      linarith [hpt.2]
  · rintro (hx | hx)
    · simp only [chartSet, mem_iUnion] at hx
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      rw [List.length_take] at hj
      have hjq : j < p.segIdx := lt_of_lt_of_le hj (min_le_left _ _)
      have hjC : j < C.length := lt_of_lt_of_le hj (min_le_right _ _)
      have hseg : (C.take p.segIdx)[j] = chartSeg C j := by
        rw [chartSeg_eq_getElem hjC, List.getElem_take]
      rw [hseg] at hxs
      obtain ⟨_, _, _, hx1⟩ := cv_mem_seg_bounds hC hjC hxs
      refine ⟨j, hjC, hxs, ?_⟩
      have : (j : ℝ) + 1 ≤ p.segIdx := by exact_mod_cast hjq
      linarith [hpt.1]
    · refine ⟨p.segIdx, hq, hC.Ico_subset_chartSeg ⟨hq, hr, ha, hb⟩ hx, ?_⟩
      linarith [hx.2]

end Coordinates

/-! ### Charts made of several charts -/

section Pieces

variable {regs : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)}

lemma chartSet_perm {C C' : Chart n} (h : C.Perm C') : chartSet regs C = chartSet regs C' := by
  ext x
  simp only [chartSet, mem_iUnion]
  exact ⟨fun ⟨s, hs, hx⟩ => ⟨s, h.mem_iff.mp hs, hx⟩, fun ⟨s, hs, hx⟩ => ⟨s, h.mem_iff.mpr hs, hx⟩⟩

lemma cv_perm {C C' : Chart n} (hC : ChartValid regs V B C) (h : C.Perm C') :
    ChartValid regs V B C' :=
  ⟨fun s hs => hC.seg_valid s (h.mem_iff.mpr hs),
    (h.pairwise_iff fun hd => Disjoint.symm hd).mp hC.pairwise_disjoint⟩

/-- The two parts of a valid chart `C₁ ++ C₂` are valid, disjoint, and cover it. -/
lemma cv_append_parts {C₁ C₂ : Chart n} (hC : ChartValid regs V B (C₁ ++ C₂)) :
    ChartValid regs V B C₁ ∧ ChartValid regs V B C₂ ∧
      Disjoint (chartSet regs C₁) (chartSet regs C₂) ∧
      chartSet regs C₁ ∪ chartSet regs C₂ = chartSet regs (C₁ ++ C₂) := by
  refine ⟨hC.sublist (List.sublist_append_left _ _), hC.sublist (List.sublist_append_right _ _),
    ?_, (chartSet_append _ _).symm⟩
  have h := hC.pairwise_disjoint
  rw [List.pairwise_append] at h
  exact disjoint_biUnion_list h.2.2

/-- Splitting a chart at a valid position adds at most one segment, i.e., the two charts have at
most `C.length + 1` segments in total. -/
theorem splitChartAtPosM_len_sum {C : Chart n} {pos : ChartPos} (hC : ChartValid regs V B C)
    (hpos : pos.Valid regs C) :
    ProgSpec (splitChartAtPosM C B pos) V regs B.card (2 * B.card + 10) fun out regs' =>
      SplitPost regs V B C pos out.1 out.2 regs' ∧ out.1.length + out.2.length ≤ C.length + 1 :=
  (splitChartAtPosM_spec hC hpos).weaken fun _ _ _ h => ⟨h, h.length_le⟩

end Pieces

/-! ### Extreme positions -/

section Extreme

variable {regs : List ℝ} {V : Fin n → CakeValuation}

lemma atOrBefore_of_isPrefix {regs regs' : List ℝ} (h : regs <+: regs') {p₁ p₂ : ChartPos}
    (h₁ : p₁.ptReg < regs.length) (h₂ : p₂.ptReg < regs.length) :
    AtOrBefore regs' p₁ p₂ ↔ AtOrBefore regs p₁ p₂ := by
  unfold AtOrBefore
  rw [evalReg_of_isPrefix h h₁, evalReg_of_isPrefix h h₂]

/-- The earliest of a list of positions in chart order. -/
def earliestPosM (ps : List ChartPos) : ProgM n ChartPos :=
  ps.foldlM (fun acc p => do
    let b ← cmpChartPosM acc p
    pure (if b then acc else p)) (ps.headD default)

/-- The latest of `p₀` and a list of positions in chart order. -/
def latestPosM (p₀ : ChartPos) (ps : List ChartPos) : ProgM n ChartPos :=
  ps.foldlM (fun acc p => do
    let b ← cmpChartPosM acc p
    pure (if b then p else acc)) p₀

theorem earliestPosM_spec (ps : List ChartPos) (hne : ps ≠ [])
    (hps : ∀ p ∈ ps, p.ptReg < regs.length) :
    ProgSpec (earliestPosM (n := n) ps) V regs 0 ps.length fun out regs' =>
      regs' = regs ∧ out ∈ ps ∧ ∀ p ∈ ps, AtOrBefore regs out p := by
  have h := ProgSpec.foldlM (V := V) (regs := regs) (l := ps)
    (f := fun acc p => do
      let b ← cmpChartPosM (n := n) acc p
      pure (if b then acc else p)) (init := ps.headD default)
    (fun i acc regs' => regs' = regs ∧ acc ∈ ps ∧
      ∀ (j : ℕ) (hj : j < ps.length), j < i → AtOrBefore regs acc ps[j]) 0 1
    ⟨rfl, by cases ps with | nil => exact absurd rfl hne | cons p ps => simp,
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
  · refine (h.mono (by simp) (by simp) fun out regs' _ ⟨hr, hmem, hall⟩ => ⟨hr, hmem, ?_⟩)
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact hall j hj hj
  · intro i hi acc regsCur _ ⟨hr, hmem, hall⟩
    subst regsCur
    refine ProgSpec.bind_sub (cmpChartPosM_spec (hps acc hmem) (hps _ (List.getElem_mem hi)))
      le_rfl le_rfl fun b regs₁ _ ⟨hr₁, hbt, hbf⟩ => ProgSpec.pure_le ?_
    subst regs₁
    cases b with
    | true =>
      refine ⟨rfl, hmem, fun j hj hji => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hji with hji | rfl
      · exact hall j hj hji
      · exact hbt.mp rfl
    | false =>
      have hlt := (hbf.mp rfl).atOrBefore
      refine ⟨rfl, List.getElem_mem hi, fun j hj hji => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hji with hji | rfl
      · exact hlt.trans (hall j hj hji)
      · exact atOrBefore_refl _ _

theorem latestPosM_spec (p₀ : ChartPos) (ps : List ChartPos) (h₀ : p₀.ptReg < regs.length)
    (hps : ∀ p ∈ ps, p.ptReg < regs.length) :
    ProgSpec (latestPosM (n := n) p₀ ps) V regs 0 ps.length fun out regs' =>
      regs' = regs ∧ (out = p₀ ∨ out ∈ ps) ∧ AtOrBefore regs p₀ out ∧
        ∀ p ∈ ps, AtOrBefore regs p out := by
  have h := ProgSpec.foldlM (V := V) (regs := regs) (l := ps)
    (f := fun acc p => do
      let b ← cmpChartPosM (n := n) acc p
      pure (if b then p else acc)) (init := p₀)
    (fun i acc regs' => regs' = regs ∧ (acc = p₀ ∨ acc ∈ ps) ∧ AtOrBefore regs p₀ acc ∧
      ∀ (j : ℕ) (hj : j < ps.length), j < i → AtOrBefore regs ps[j] acc) 0 1
    ⟨rfl, Or.inl rfl, atOrBefore_refl _ _, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
  · refine (h.mono (by simp) (by simp) fun out regs' _ ⟨hr, hmem, h0, hall⟩ =>
      ⟨hr, hmem, h0, ?_⟩)
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact hall j hj hj
  · intro i hi acc regsCur _ ⟨hr, hmem, h0, hall⟩
    subst regsCur
    have hacc : acc.ptReg < regs.length := by
      rcases hmem with rfl | hmem
      · exact h₀
      · exact hps acc hmem
    refine ProgSpec.bind_sub (cmpChartPosM_spec hacc (hps _ (List.getElem_mem hi)))
      le_rfl le_rfl fun b regs₁ _ ⟨hr₁, hbt, hbf⟩ => ProgSpec.pure_le ?_
    subst regs₁
    cases b with
    | true =>
      have hle := hbt.mp rfl
      refine ⟨rfl, Or.inr (List.getElem_mem hi), h0.trans hle, fun j hj hji => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hji with hji | rfl
      · exact (hall j hj hji).trans hle
      · exact atOrBefore_refl _ _
    | false =>
      have hlt := (hbf.mp rfl).atOrBefore
      refine ⟨rfl, hmem, h0, fun j hj hji => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hji with hji | rfl
      · exact hall j hj hji
      · exact hlt

end Extreme

/-! ### Constants and the active group -/

section Constants

/-- `F = 1/N` as a rational constant. -/
def FQ (k : ℕ) : ℚ := 1 / (N_slots k : ℚ)

/-- `N^{-a}` as a rational constant. -/
def invPowQ (k a : ℕ) : ℚ := FQ k ^ a

lemma FQ_cast (k : ℕ) : ((FQ k : ℚ) : ℝ) = F_cap k := by
  simp [FQ, F_cap]

lemma invPowQ_cast (k a : ℕ) : ((invPowQ k a : ℚ) : ℝ) = invPow k a := by
  rw [invPow_def, invPowQ, Rat.cast_pow, FQ_cast, F_cap_eq]

/-- The active group of `k` distinct buyers. -/
def groupOf {k : ℕ} (buyer : Fin k ↪ Fin n) : Finset (Fin n) := Finset.univ.map buyer

lemma mem_groupOf {k : ℕ} (buyer : Fin k ↪ Fin n) (i : Fin k) : buyer i ∈ groupOf buyer :=
  Finset.mem_map_of_mem _ (Finset.mem_univ i)

lemma card_groupOf {k : ℕ} (buyer : Fin k ↪ Fin n) : (groupOf buyer).card = k := by
  simp [groupOf]

end Constants

/-! ### Step 1: the slots -/

/-- A slot `W_s`: its chart, the registers of the values `v_i(W_s)`, and the registers of the
normalized costs `c_{is} = F - v_i(W_s) / v_i(U)`. -/
structure SlotRec (n k : ℕ) where
  chart : Chart n
  val : Fin k → Reg
  cost : Fin k → Reg

instance {k : ℕ} : Inhabited (SlotRec n k) := ⟨⟨[], fun _ => 0, fun _ => 0⟩⟩

/-- One slot: every buyer marks `F v_i(U)` (held in `tReg i`) from the start of the rest `R`,
we split `R` at the earliest mark, and we read the slot and its costs. -/
def makeSlotM {k : ℕ} (buyer : Fin k ↪ Fin n) (tReg uReg : Fin k → Reg) (FReg : Reg)
    (R : Chart n) : ProgM n (SlotRec n k × Chart n) := do
  let marks ← stockTabM k fun i => markChartAtTargetM R (buyer i) (tReg i)
  let pmin ← earliestPosM (List.ofFn marks)
  let lr ← splitChartAtPosM R (groupOf buyer) pmin
  let vals ← stockTabM k fun i => totalChartValM lr.1 (buyer i)
  let costs ← stockTabM k fun i => do
    let d ← emitDiv (vals i) (uReg i)
    emitSub FReg d
  pure (⟨lr.1, vals, costs⟩, lr.2)

/-- `m` successive slots from the start of `U`. It returns the slots and the rest of `U`. -/
def makeSlotsM {k : ℕ} (buyer : Fin k ↪ Fin n) (tReg uReg : Fin k → Reg) (FReg : Reg)
    (U : Chart n) (m : ℕ) : ProgM n (List (SlotRec n k) × Chart n) :=
  (List.range m).foldlM (fun acc _ => do
    let res ← makeSlotM buyer tReg uReg FReg acc.2
    pure (acc.1 ++ [res.1], res.2)) ([], U)

section Step1

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The facts about a slot, where `u i = v_i(U)` and `L` bounds the chart length of `U`. -/
structure SlotOK (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n) (u : Fin k → ℝ) (L : ℕ)
    (regs : List ℝ) (w : SlotRec n k) : Prop where
  valid : ChartValid regs V (groupOf buyer) w.chart
  length_le : w.chart.length ≤ L + 1
  val_lt : ∀ i, w.val i < regs.length
  val_eq : ∀ i, evalReg regs (w.val i) = (V (buyer i)).val (chartSet regs w.chart)
  cost_lt : ∀ i, w.cost i < regs.length
  cost_eq : ∀ i, evalReg regs (w.cost i) =
    F_cap k - (V (buyer i)).val (chartSet regs w.chart) / u i
  le_F : ∀ i, (V (buyer i)).val (chartSet regs w.chart) ≤ F_cap k * u i
  eq_F : ∃ j, (V (buyer j)).val (chartSet regs w.chart) = F_cap k * u j

lemma SlotOK.mono {buyer : Fin k ↪ Fin n} {u : Fin k → ℝ} {L : ℕ} {regs regs' : List ℝ}
    (h : regs <+: regs') {w : SlotRec n k} (hw : SlotOK V buyer u L regs w) :
    SlotOK V buyer u L regs' w := by
  have hs := hw.valid.chartSet_of_isPrefix h
  refine ⟨hw.valid.of_isPrefix h, hw.length_le, fun i => lt_length_of_isPrefix h (hw.val_lt i),
    fun i => ?_, fun i => lt_length_of_isPrefix h (hw.cost_lt i), fun i => ?_, fun i => ?_, ?_⟩
  · rw [evalReg_of_isPrefix h (hw.val_lt i), hs, hw.val_eq i]
  · rw [evalReg_of_isPrefix h (hw.cost_lt i), hs, hw.cost_eq i]
  · rw [hs]; exact hw.le_F i
  · rw [hs]; exact hw.eq_F

lemma chart_ne_nil_of_val_pos {regs : List ℝ} {C : Chart n} {v : CakeValuation}
    (h : 0 < v.val (chartSet regs C)) : C ≠ [] := by
  rintro rfl
  simp at h

/-- **One slot**, with the segments it adds. It uses `2k` queries. Every buyer values the slot at
most `F v_i(U)`, and some buyer values it at exactly `F v_j(U)`. The slot and the new rest have at
most one more segment in total than the rest `R` they come from. -/
theorem makeSlotM_spec_len_sum (buyer : Fin k ↪ Fin n) (u : Fin k → ℝ) (L : ℕ) (hk : 1 ≤ k)
    {regs : List ℝ} {tReg uReg : Fin k → Reg} {FReg : Reg} {R : Chart n}
    (hR : ChartValid regs V (groupOf buyer) R) (hRL : R.length ≤ L) (hu : ∀ i, 0 < u i)
    (htReg : ∀ i, tReg i < regs.length ∧ evalReg regs (tReg i) = F_cap k * u i)
    (huReg : ∀ i, uReg i < regs.length ∧ evalReg regs (uReg i) = u i)
    (hFReg : FReg < regs.length ∧ evalReg regs FReg = F_cap k)
    (hfit : ∀ i, F_cap k * u i ≤ (V (buyer i)).val (chartSet regs R)) :
    ProgSpec (makeSlotM buyer tReg uReg FReg R) V regs (2 * k) (7 * (k * L) + 17 * k + 10)
      fun out regs' => SlotOK V buyer u L regs' out.1 ∧
        ChartValid regs' V (groupOf buyer) out.2 ∧ out.2.length ≤ L ∧
        Disjoint (chartSet regs' out.1.chart) (chartSet regs' out.2) ∧
        chartSet regs' out.1.chart ∪ chartSet regs' out.2 = chartSet regs R ∧
        out.1.chart.length + out.2.length ≤ R.length + 1 := by
  have hcard := card_groupOf buyer
  have hF := F_cap_pos hk
  have hFu : ∀ i, 0 < F_cap k * u i := fun i => mul_pos hF (hu i)
  have hRne : R ≠ [] := by
    have i : Fin k := ⟨0, hk⟩
    exact chart_ne_nil_of_val_pos ((hFu i).trans_le (hfit i))
  have hm1 : k * (6 * R.length + 10) ≤ 6 * (k * L) + 10 * k := by
    have := Nat.mul_le_mul_left k hRL
    nlinarith
  unfold makeSlotM
  -- The marks.
  refine ProgSpec.bind_sub ((stockTabM_spec' (V := V) (q := 1) (op := 6 * R.length + 10)
      (fun i pos regs' => pos.Valid regs' R ∧
        (V (buyer i)).val (prefixSet regs' R pos) = F_cap k * u i)
      (fun i pos regs₁ regs₂ h₀ h ⟨hv, hval⟩ => by
        have hR₁ := hR.of_isPrefix h₀
        exact ⟨hv.of_isPrefix hR₁ h, by rw [hR₁.prefixSet_of_isPrefix hv h]; exact hval⟩)
      fun i regsCur hp => ?_).mono le_rfl hm1 fun _ _ _ h => h) (by omega) (by omega)
    fun marks regs₁ hp₁ hmarks => ?_
  · have hRc := hR.of_isPrefix hp
    have ht := htReg i
    have htc : evalReg regsCur (tReg i) = F_cap k * u i := by
      rw [evalReg_of_isPrefix hp ht.1]; exact ht.2
    refine (markChartAtTargetM_spec hRc hRne (mem_groupOf buyer i)
      (lt_length_of_isPrefix hp ht.1) (by rw [htc]; exact (hFu i).le)
      (by rw [htc, hR.chartSet_of_isPrefix hp]; exact hfit i)).weaken
      fun pos regs' _ hm => ⟨hm.valid, by rw [hm.val_eq, htc]⟩
  have hR₁ := hR.of_isPrefix hp₁
  have hmreg : ∀ p ∈ List.ofFn marks, p.ptReg < regs₁.length := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact (hmarks i).1.2.1
  -- The earliest mark.
  refine ProgSpec.bind_sub (earliestPosM_spec (List.ofFn marks)
      (by simpa using Nat.pos_iff_ne_zero.mp hk) hmreg) (Nat.zero_le _)
    (by simp only [List.length_ofFn]; omega) fun pmin regs₂ _ ⟨hr₂, hpmem, hpmin⟩ => ?_
  subst regs₂
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hpmem
  have hpv : (marks j).Valid regs₁ R := (hmarks j).1
  -- The split.
  refine ProgSpec.bind_sub (splitChartAtPosM_len_sum hR₁ hpv) (by omega)
    (by simp only [List.length_ofFn]; omega) fun lr regs₃ hp₃ ⟨hs, hlr⟩ => ?_
  have hL := hs.left_valid
  have hval : ∀ i, (V (buyer i)).val (chartSet regs₃ lr.1) =
      (V (buyer i)).val (prefixSet regs₁ R (marks j)) := fun i => by rw [hs.left_eq]
  have hle : ∀ i, (V (buyer i)).val (chartSet regs₃ lr.1) ≤ F_cap k * u i := by
    intro i
    rw [hval i, ← (hmarks i).2]
    exact hR₁.val_prefixSet_mono hpv (hpmin _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) _
  have heq : (V (buyer j)).val (chartSet regs₃ lr.1) = F_cap k * u j := by
    rw [hval j, (hmarks j).2]
  have hne : lr.1 ≠ [] := chart_ne_nil_of_val_pos (heq ▸ hFu j)
  have hlen := hs.length_le
  have hlen₁ : 1 ≤ lr.1.length := List.length_pos_iff.mpr hne
  have hm2 : k * (lr.1.length + 1) ≤ k * L + 2 * k := by
    have := Nat.mul_le_mul_left k (show lr.1.length ≤ L + 1 by omega)
    nlinarith
  -- The readings of the slot.
  refine ProgSpec.bind_sub ((stockTabM_spec' (V := V) (q := 0) (op := lr.1.length + 1)
      (fun i r regs' => r < regs'.length ∧
        evalReg regs' r = (V (buyer i)).val (chartSet regs₃ lr.1))
      (fun i r regs₁ regs₂ _ h ⟨hr, hv⟩ =>
        ⟨lt_length_of_isPrefix h hr, by rw [evalReg_of_isPrefix h hr]; exact hv⟩)
      fun i regsCur hp => ?_).mono le_rfl hm2 fun _ _ _ h => h) (by omega)
      (by simp only [List.length_ofFn]; omega) fun vals regs₄ hp₄ hvals => ?_
  · exact (totalChartValM_spec (hL.of_isPrefix hp) (mem_groupOf buyer i)).weaken
      fun r regs' _ ⟨hr, hv⟩ => ⟨hr, by rw [hv, hL.chartSet_of_isPrefix hp]⟩
  have hp₁₄ := (hp₃.trans hp₄)
  -- The costs.
  refine ProgSpec.bind_sub (stockTabM_spec' (V := V) (q := 0) (op := 2)
      (fun i r regs' => r < regs'.length ∧
        evalReg regs' r = F_cap k - (V (buyer i)).val (chartSet regs₃ lr.1) / u i)
      (fun i r regs₁ regs₂ _ h ⟨hr, hv⟩ =>
        ⟨lt_length_of_isPrefix h hr, by rw [evalReg_of_isPrefix h hr]; exact hv⟩)
      fun i regsCur hp => ?_) (by omega) (by simp only [List.length_ofFn]; omega)
    fun costs regs₅ hp₅ hcosts => ProgSpec.pure_le ?_
  · have hp₀ : regs <+: regsCur := ((hp₁.trans hp₁₄).trans hp)
    have hu' := huReg i
    have huc : evalReg regsCur (uReg i) = u i := by
      rw [evalReg_of_isPrefix hp₀ hu'.1]; exact hu'.2
    refine ProgSpec.bind_sub (emitDiv_spec (lt_length_of_isPrefix hp (hvals i).1)
      (lt_length_of_isPrefix hp₀ hu'.1) (by rw [huc]; exact (hu i).ne')) (Nat.zero_le _)
      (by omega) fun d regs₆ hp₆ ⟨hd, hdv⟩ => ?_
    refine (emitSub_spec (lt_length_of_isPrefix (hp₀.trans hp₆) hFReg.1) hd).mono
      le_rfl (by omega) fun r regs₇ _ ⟨hr, hv⟩ => ⟨hr, ?_⟩
    rw [hv, hdv, evalReg_of_isPrefix (hp₀.trans hp₆) hFReg.1, hFReg.2,
      evalReg_of_isPrefix hp (hvals i).1, (hvals i).2, huc]
  -- The slot.
  have hp₃₅ : regs₃ <+: regs₅ := hp₄.trans hp₅
  have hs₃ := hL.chartSet_of_isPrefix hp₃₅
  have hRr₃ := hs.right_valid
  refine ⟨⟨hL.of_isPrefix hp₃₅, show lr.1.length ≤ L + 1 by omega, fun i => lt_length_of_isPrefix hp₅ (hvals i).1,
    fun i => ?_, fun i => (hcosts i).1, fun i => ?_, fun i => ?_, ⟨j, ?_⟩⟩,
    hRr₃.of_isPrefix hp₃₅, show lr.2.length ≤ L by omega, ?_, ?_, hlr⟩
  · rw [evalReg_of_isPrefix hp₅ (hvals i).1, (hvals i).2, hs₃]
  · rw [(hcosts i).2, hs₃]
  · rw [hs₃]; exact hle i
  · rw [hs₃]; exact heq
  · rw [hs₃, hRr₃.chartSet_of_isPrefix hp₃₅]; exact hs.disjoint
  · rw [hs₃, hRr₃.chartSet_of_isPrefix hp₃₅, hs.union_eq]
    exact hR.chartSet_of_isPrefix hp₁

/-- **One slot.** It uses `2k` queries. Every buyer values the slot at most `F v_i(U)`, and some
buyer values it at exactly `F v_j(U)`. -/
theorem makeSlotM_spec (buyer : Fin k ↪ Fin n) (u : Fin k → ℝ) (L : ℕ) (hk : 1 ≤ k)
    {regs : List ℝ} {tReg uReg : Fin k → Reg} {FReg : Reg} {R : Chart n}
    (hR : ChartValid regs V (groupOf buyer) R) (hRL : R.length ≤ L) (hu : ∀ i, 0 < u i)
    (htReg : ∀ i, tReg i < regs.length ∧ evalReg regs (tReg i) = F_cap k * u i)
    (huReg : ∀ i, uReg i < regs.length ∧ evalReg regs (uReg i) = u i)
    (hFReg : FReg < regs.length ∧ evalReg regs FReg = F_cap k)
    (hfit : ∀ i, F_cap k * u i ≤ (V (buyer i)).val (chartSet regs R)) :
    ProgSpec (makeSlotM buyer tReg uReg FReg R) V regs (2 * k) (7 * (k * L) + 17 * k + 10)
      fun out regs' => SlotOK V buyer u L regs' out.1 ∧
        ChartValid regs' V (groupOf buyer) out.2 ∧ out.2.length ≤ L ∧
        Disjoint (chartSet regs' out.1.chart) (chartSet regs' out.2) ∧
        chartSet regs' out.1.chart ∪ chartSet regs' out.2 = chartSet regs R :=
  (makeSlotM_spec_len_sum buyer u L hk hR hRL hu htReg huReg hFReg hfit).weaken
    fun _ _ _ ⟨h₁, h₂, h₃, h₄, h₅, _⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩


/-- The invariant after `s` slots: the slots and the rest `R` partition `U`, every slot is fine,
and the rest is still worth `(N - s) F v_i(U)` to every buyer. Since every slot adds at most one
segment, the slots and the rest have at most `s` more segments in total than `U`. -/
structure SlotsInv (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n) (u : Fin k → ℝ) (L : ℕ)
    (regs₀ : List ℝ) (U : Chart n) (s : ℕ) (acc : List (SlotRec n k) × Chart n)
    (regs : List ℝ) : Prop where
  pre : regs₀ <+: regs
  length_eq : acc.1.length = s
  valid : ChartValid regs V (groupOf buyer) ((acc.1.map SlotRec.chart).flatten ++ acc.2)
  union_eq : chartSet regs ((acc.1.map SlotRec.chart).flatten ++ acc.2) = chartSet regs₀ U
  rest_len : acc.2.length ≤ L
  rest_val : ∀ i, ((N_slots k : ℝ) - s) * (F_cap k * u i) ≤
    (V (buyer i)).val (chartSet regs acc.2)
  slots_ok : ∀ w ∈ acc.1, SlotOK V buyer u L regs w
  len_sum : (acc.1.map fun w => w.chart.length).sum + acc.2.length ≤ U.length + acc.1.length

/-- **The slots.** `m ≤ N` successive slots use `2km` queries. -/
theorem makeSlotsM_spec (buyer : Fin k ↪ Fin n) (L : ℕ) (hk : 1 ≤ k) {regs : List ℝ}
    {tReg uReg : Fin k → Reg} {FReg : Reg} {U : Chart n}
    (hU : ChartValid regs V (groupOf buyer) U) (hUL : U.length ≤ L)
    (hu : ∀ i, 0 < (V (buyer i)).val (chartSet regs U))
    (htReg : ∀ i, tReg i < regs.length ∧
      evalReg regs (tReg i) = F_cap k * (V (buyer i)).val (chartSet regs U))
    (huReg : ∀ i, uReg i < regs.length ∧
      evalReg regs (uReg i) = (V (buyer i)).val (chartSet regs U))
    (hFReg : FReg < regs.length ∧ evalReg regs FReg = F_cap k) {m : ℕ} (hm : m ≤ N_slots k) :
    ProgSpec (makeSlotsM buyer tReg uReg FReg U m) V regs (m * (2 * k))
      (m * (7 * (k * L) + 17 * k + 10)) fun out regs' =>
        SlotsInv V buyer (fun i => (V (buyer i)).val (chartSet regs U)) L regs U m out regs' := by
  set u : Fin k → ℝ := fun i => (V (buyer i)).val (chartSet regs U) with hu_def
  have hF := F_cap_pos hk
  have h := ProgSpec.foldlM (V := V) (regs := regs) (l := List.range m)
    (f := fun acc _ => do
      let res ← makeSlotM buyer tReg uReg FReg acc.2
      pure (acc.1 ++ [res.1], res.2)) (init := (([] : List (SlotRec n k)), U))
    (fun s acc regs' => SlotsInv V buyer u L regs U s acc regs') (2 * k)
    (7 * (k * L) + 17 * k + 10) ?_ ?_
  · unfold makeSlotsM; rw [List.length_range] at h; exact h
  · refine ⟨List.prefix_refl _, rfl, by simpa using hU, by simp, hUL, fun i => ?_, by simp, by simp⟩
    have := N_mul_F hk
    simp only [Nat.cast_zero, sub_zero]
    rw [← mul_assoc, this, one_mul]
  · intro s hs acc regsCur hpc hinv
    rw [List.length_range] at hs
    have hparts := cv_append_parts hinv.valid
    have hR := hparts.2.1
    have hfit : ∀ i, F_cap k * u i ≤ (V (buyer i)).val (chartSet regsCur acc.2) := by
      intro i
      have h1 : (1 : ℝ) ≤ (N_slots k : ℝ) - s := by
        have : ((s : ℕ) : ℝ) + 1 ≤ (N_slots k : ℝ) := by exact_mod_cast hs.trans_le hm
        linarith
      have h2 := hinv.rest_val i
      have h3 : 0 ≤ F_cap k * u i := (mul_pos hF (hu i)).le
      nlinarith
    refine ProgSpec.bind_sub (makeSlotM_spec_len_sum buyer u L hk hR hinv.rest_len hu
      (fun i => ⟨lt_length_of_isPrefix hpc (htReg i).1,
        by rw [evalReg_of_isPrefix hpc (htReg i).1]; exact (htReg i).2⟩)
      (fun i => ⟨lt_length_of_isPrefix hpc (huReg i).1,
        by rw [evalReg_of_isPrefix hpc (huReg i).1]; exact (huReg i).2⟩)
      ⟨lt_length_of_isPrefix hpc hFReg.1,
        by rw [evalReg_of_isPrefix hpc hFReg.1]; exact hFReg.2⟩ hfit) le_rfl le_rfl
      fun res regs' hp' ⟨hw, hR', hR'len, hdisj, hunion, hlen⟩ => ProgSpec.pure_le ?_
    have hX := hparts.1.of_isPrefix hp'
    have hXs := hparts.1.chartSet_of_isPrefix hp'
    have hWR : ChartValid regs' V (groupOf buyer) (res.1.chart ++ res.2) :=
      hw.valid.append hR' hdisj
    have hWRs : chartSet regs' (res.1.chart ++ res.2) = chartSet regsCur acc.2 := by
      rw [chartSet_append, hunion]
    have hflat : ((acc.1 ++ [res.1]).map SlotRec.chart).flatten ++ res.2 =
        (acc.1.map SlotRec.chart).flatten ++ (res.1.chart ++ res.2) := by
      simp
    refine ⟨hinv.pre.trans hp', by simp [hinv.length_eq], ?_, ?_, hR'len, fun i => ?_,
      fun w hw' => ?_, ?_⟩
    · rw [hflat]
      refine hX.append hWR ?_
      rw [hXs, hWRs]
      exact hparts.2.2.1
    · rw [hflat, chartSet_append, hXs, hWRs, ← chartSet_append]
      exact hinv.union_eq
    · have hsum : (V (buyer i)).val (chartSet regs' res.1.chart) +
          (V (buyer i)).val (chartSet regs' res.2) =
          (V (buyer i)).val (chartSet regsCur acc.2) := by
        rw [← hunion, (V (buyer i)).val_union_disjoint hdisj hR'.measurableSet]
      have h1 := hinv.rest_val i
      have h2 := hw.le_F i
      push_cast
      nlinarith
    · rcases List.mem_append.mp hw' with hw' | hw'
      · exact (hinv.slots_ok w hw').mono hp'
      · rw [List.mem_singleton] at hw'
        subst hw'
        exact hw
    · have := hinv.len_sum
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, List.length_append, List.length_cons, List.length_nil]
      omega

end Step1

/-! ### The outcomes -/

section Outcomes

variable {k : ℕ}

/-- The value of the chart `C` (at the register file `regs'`) to buyer `i`, in units of the value
`v_i(U)` of the bank `U` (at the register file `regs`). -/
noncomputable def normVal (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n) (regs : List ℝ)
    (U : Chart n) (regs' : List ℝ) (C : Chart n) (i : Fin k) : ℝ :=
  (V (buyer i)).val (chartSet regs' C) / (V (buyer i)).val (chartSet regs U)

/-- An early split: `piece` and `rest` partition `U`, and the values of `piece` in units of the
bank have range above `N^{-5001}` across the active buyers. -/
structure EarlyPost (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n) (regs : List ℝ)
    (U : Chart n) (piece rest : Chart n) (regs' : List ℝ) : Prop where
  piece_valid : ChartValid regs' V (groupOf buyer) piece
  rest_valid : ChartValid regs' V (groupOf buyer) rest
  disjoint : Disjoint (chartSet regs' piece) (chartSet regs' rest)
  union_eq : chartSet regs' piece ∪ chartSet regs' rest = chartSet regs U
  range : ∃ a b : Fin k, invPow k 5001 <
    normVal V buyer regs U regs' piece a - normVal V buyer regs U regs' piece b

lemma flatten_append_perm_eraseIdx (Ls : List (Chart n)) (R : Chart n) {s : ℕ}
    (hs : s < Ls.length) :
    (Ls.flatten ++ R).Perm (Ls[s] ++ ((Ls.eraseIdx s).flatten ++ R)) := by
  rw [List.eraseIdx_eq_take_drop_succ, List.flatten_append]
  conv_lhs => rw [← List.take_append_drop s Ls, List.drop_eq_getElem_cons hs]
  simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  exact List.perm_append_comm_assoc _ _ _

/-- A piece of a partition: if `C ++ rest` is valid and covers `U`, then `C` and `rest` are an
early split, apart from the value range. -/
lemma earlyParts {V : Fin n → CakeValuation} {buyer : Fin k ↪ Fin n} {regs regs' : List ℝ}
    {U piece rest : Chart n} (hv : ChartValid regs' V (groupOf buyer) (piece ++ rest))
    (hu : chartSet regs' (piece ++ rest) = chartSet regs U) :
    ChartValid regs' V (groupOf buyer) piece ∧ ChartValid regs' V (groupOf buyer) rest ∧
      Disjoint (chartSet regs' piece) (chartSet regs' rest) ∧
      chartSet regs' piece ∪ chartSet regs' rest = chartSet regs U := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := cv_append_parts hv
  exact ⟨h₁, h₂, h₃, h₄.trans hu⟩

/-- The segments of the charts in `Cs`, counted chart by chart, add up to the segments of their
concatenation. -/
lemma length_flatten_map {α : Type} (Cs : List α) (f : α → Chart n) :
    (Cs.map f).flatten.length = (Cs.map fun c => (f c).length).sum := by
  rw [List.length_flatten, List.map_map]
  rfl

/-- The segments of the first `m` charts of a list of `m` charts add up to all its segments. -/
lemma sum_fin_getD_length {m : ℕ} (Cs : List (Chart n)) (hm : Cs.length = m) :
    ∑ s : Fin m, (Cs.getD s []).length = (Cs.map List.length).sum := by
  subst hm
  rw [Fin.sum_univ_eq_sum_range (fun i => (Cs.getD i []).length) Cs.length]
  induction Cs with
  | nil => simp
  | cons C Cs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    omega

end Outcomes

/-! ### Step 1 as a whole, and the cost check -/

/-- The constants `F`, the bank values `v_i(U)` and the requests `F v_i(U)`. -/
def setupM {k : ℕ} (buyer : Fin k ↪ Fin n) (U : Chart n) :
    ProgM n (Reg × (Fin k → Reg) × (Fin k → Reg)) := do
  let FReg ← emitConst (FQ k)
  let uReg ← stockTabM k fun i => totalChartValM U (buyer i)
  let tReg ← stockTabM k fun i => emitMul FReg (uReg i)
  pure (FReg, uReg, tReg)

/-- The result of Step 1. -/
structure Step1Out (n k : ℕ) where
  FReg : Reg
  uReg : Fin k → Reg
  tReg : Fin k → Reg
  slots : List (SlotRec n k)
  rest : Chart n

/-- Step 1: the `N` slots of `U`. -/
def step1M {k : ℕ} (buyer : Fin k ↪ Fin n) (U : Chart n) : ProgM n (Step1Out n k) := do
  let c ← setupM buyer U
  let sl ← makeSlotsM buyer c.2.2 c.2.1 c.1 U (N_slots k)
  pure ⟨c.1, c.2.1, c.2.2, sl.1, sl.2⟩

/-- Whether the cost `c_{is}` exceeds `F N^{-5000}`, for every slot and every buyer. -/
def bigTableM {k : ℕ} (thr : Reg) (slots : List (SlotRec n k)) :
    ProgM n (Fin (N_slots k) → Fin k → Bool) :=
  stockTabM (N_slots k) fun s => stockTabM k fun i => emitLt thr ((slots.getD s default).cost i)

/-- The first slot with a large cost. -/
def firstBig {k : ℕ} (big : Fin (N_slots k) → Fin k → Bool) : Option (Fin (N_slots k)) :=
  (List.finRange (N_slots k)).find? fun s => (List.finRange k).any (big s)

/-- The chart of slot `s`. -/
def slotPiece {k : ℕ} (slots : List (SlotRec n k)) (s : ℕ) : Chart n := (slots.getD s default).chart

/-- All slots but `s`, followed by the leftover `R`. -/
def slotRest {k : ℕ} (slots : List (SlotRec n k)) (R : Chart n) (s : ℕ) : Chart n :=
  ((slots.eraseIdx s).map SlotRec.chart).flatten ++ R

section Step1Whole

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The facts after Step 1. -/
structure Step1Post (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n) (L : ℕ) (regs : List ℝ)
    (U : Chart n) (out : Step1Out n k) (regs' : List ℝ) : Prop where
  F_lt : out.FReg < regs'.length
  F_eq : evalReg regs' out.FReg = F_cap k
  u_lt : ∀ i, out.uReg i < regs'.length
  u_eq : ∀ i, evalReg regs' (out.uReg i) = (V (buyer i)).val (chartSet regs U)
  inv : SlotsInv V buyer (fun i => (V (buyer i)).val (chartSet regs U)) L regs U (N_slots k)
    (out.slots, out.rest) regs'

theorem setupM_spec (buyer : Fin k ↪ Fin n) {regs : List ℝ} {U : Chart n}
    (hU : ChartValid regs V (groupOf buyer) U) :
    ProgSpec (setupM buyer U) V regs 0 (1 + k * (U.length + 1) + k) fun out regs' =>
      regs <+: regs' ∧ (out.1 < regs'.length ∧ evalReg regs' out.1 = F_cap k) ∧
      (∀ i, out.2.1 i < regs'.length ∧
        evalReg regs' (out.2.1 i) = (V (buyer i)).val (chartSet regs U)) ∧
      (∀ i, out.2.2 i < regs'.length ∧
        evalReg regs' (out.2.2 i) = F_cap k * (V (buyer i)).val (chartSet regs U)) := by
  unfold setupM
  refine ProgSpec.bind_sub (emitConst_spec (FQ k)) le_rfl (by omega)
    fun FReg regs₁ hp₁ ⟨hF, hFv⟩ => ?_
  rw [FQ_cast] at hFv
  refine ProgSpec.bind_sub (stockTabM_spec (V := V) (q := 0) (op := U.length + 1)
      (fun i r regs' => r < regs'.length ∧
        evalReg regs' r = (V (buyer i)).val (chartSet regs U))
      (fun i r regs₁ regs₂ h ⟨hr, hv⟩ =>
        ⟨lt_length_of_isPrefix h hr, by rw [evalReg_of_isPrefix h hr]; exact hv⟩)
      fun i regsCur hp => ?_) (by omega) (by omega) fun uReg regs₂ hp₂ huReg => ?_
  · exact (totalChartValM_spec (hU.of_isPrefix (hp₁.trans hp)) (mem_groupOf buyer i)).weaken
      fun r regs' _ ⟨hr, hv⟩ => ⟨hr, by rw [hv, hU.chartSet_of_isPrefix (hp₁.trans hp)]⟩
  refine ProgSpec.bind_sub (stockTabM_spec (V := V) (q := 0) (op := 1)
      (fun i r regs' => r < regs'.length ∧
        evalReg regs' r = F_cap k * (V (buyer i)).val (chartSet regs U))
      (fun i r regs₁ regs₂ h ⟨hr, hv⟩ =>
        ⟨lt_length_of_isPrefix h hr, by rw [evalReg_of_isPrefix h hr]; exact hv⟩)
      fun i regsCur hp => ?_) (by omega) (by omega)
    fun tReg regs₃ hp₃ htReg => ProgSpec.pure_le ?_
  · refine (emitMul_spec (lt_length_of_isPrefix (hp₂.trans hp) hF)
      (lt_length_of_isPrefix hp (huReg i).1)).weaken fun r regs' _ ⟨hr, hv⟩ => ⟨hr, ?_⟩
    rw [hv, evalReg_of_isPrefix (hp₂.trans hp) hF, hFv, evalReg_of_isPrefix hp (huReg i).1,
      (huReg i).2]
  refine ⟨hp₁.trans (hp₂.trans hp₃), ⟨lt_length_of_isPrefix (hp₂.trans hp₃) hF,
    by rw [evalReg_of_isPrefix (hp₂.trans hp₃) hF, hFv]⟩, fun i => ⟨lt_length_of_isPrefix hp₃
    (huReg i).1, by rw [evalReg_of_isPrefix hp₃ (huReg i).1, (huReg i).2]⟩, htReg⟩

/-- **Step 1.** The `N` slots use `2kN` queries. -/
theorem step1M_spec (buyer : Fin k ↪ Fin n) (L : ℕ) (hk : 1 ≤ k) {regs : List ℝ} {U : Chart n}
    (hU : ChartValid regs V (groupOf buyer) U) (hUL : U.length ≤ L)
    (hu : ∀ i, 0 < (V (buyer i)).val (chartSet regs U)) :
    ProgSpec (step1M buyer U) V regs (N_slots k * (2 * k))
      (1 + k * (L + 1) + k + N_slots k * (7 * (k * L) + 17 * k + 10)) fun out regs' =>
        Step1Post V buyer L regs U out regs' := by
  have hm : k * (U.length + 1) ≤ k * (L + 1) := Nat.mul_le_mul_left k (by omega)
  unfold step1M
  refine ProgSpec.bind_sub ((setupM_spec buyer hU).mono le_rfl
    (show 1 + k * (U.length + 1) + k ≤ 1 + k * (L + 1) + k by omega) fun _ _ _ h => h)
    (Nat.zero_le _) (by omega) fun c regs₁ hp₁ ⟨hpre, hF, huR, htR⟩ => ?_
  refine ProgSpec.bind_sub (makeSlotsM_spec buyer L hk (hU.of_isPrefix hpre) hUL
    (fun i => by rw [hU.chartSet_of_isPrefix hpre]; exact hu i)
    (fun i => by rw [hU.chartSet_of_isPrefix hpre]; exact htR i)
    (fun i => by rw [hU.chartSet_of_isPrefix hpre]; exact huR i) hF le_rfl) (by omega) (by omega)
    fun sl regs₂ hp₂ hinv => ProgSpec.pure_le ?_
  have hUs := hU.chartSet_of_isPrefix hpre
  simp only [hUs] at hinv
  refine ⟨lt_length_of_isPrefix hp₂ hF.1, by rw [evalReg_of_isPrefix hp₂ hF.1, hF.2],
    fun i => lt_length_of_isPrefix hp₂ (huR i).1,
    fun i => by rw [evalReg_of_isPrefix hp₂ (huR i).1, (huR i).2], ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv
  exact ⟨hpre.trans h1, h2, h3, by rw [h4, hUs], h5, h6, h7, h8⟩

end Step1Whole

section Check

variable {k : ℕ} {V : Fin n → CakeValuation}

theorem bigTableM_spec {regs : List ℝ} {thr : Reg} {slots : List (SlotRec n k)}
    (hthr : thr < regs.length) (hc : ∀ (s : Fin (N_slots k)) i,
      (slots.getD s default).cost i < regs.length) :
    ProgSpec (bigTableM thr slots) V regs 0 (N_slots k * (k * 1)) fun big _ =>
      ∀ s i, (big s i = true ↔
        evalReg regs thr < evalReg regs ((slots.getD s default).cost i)) := by
  unfold bigTableM
  refine (stockTabM_spec (V := V) (q := 0) (op := k * 1)
    (fun s (f : Fin k → Bool) _ => ∀ i, (f i = true ↔
        evalReg regs thr < evalReg regs ((slots.getD s default).cost i)))
    (fun _ _ _ _ _ h => h) fun s regsCur hp => ?_).mono le_rfl le_rfl fun _ _ _ h => h
  refine (stockTabM_spec (V := V) (q := 0) (op := 1)
    (fun i (b : Bool) _ => b = true ↔ evalReg regs thr < evalReg regs ((slots.getD s default).cost i))
    (fun _ _ _ _ _ h => h) fun i regsCur' hp' => ?_).mono (by omega) le_rfl fun _ _ _ h => h
  have hp₀ := hp.trans hp'
  refine (emitLt_spec (lt_length_of_isPrefix hp₀ hthr)
    (lt_length_of_isPrefix hp₀ (hc s i))).weaken fun b _ _ ⟨_, hb, _⟩ => ?_
  rw [hb, evalReg_of_isPrefix hp₀ hthr, evalReg_of_isPrefix hp₀ (hc s i)]

/-- **A large cost gives a measured split on `U`.** -/
theorem earlyPost_of_slot (buyer : Fin k ↪ Fin n) (L : ℕ) (hk : 1 ≤ k) {regs regs' : List ℝ}
    {U : Chart n} {out : Step1Out n k} (hpost : Step1Post V buyer L regs U out regs')
    (hu : ∀ i, 0 < (V (buyer i)).val (chartSet regs U)) {s : Fin (N_slots k)} {i : Fin k}
    (hbig : invPow k 5001 < evalReg regs' ((out.slots.getD s default).cost i)) :
    EarlyPost V buyer regs U (slotPiece out.slots s) (slotRest out.slots out.rest s) regs' := by
  have hinv := hpost.inv
  have hs : (s : ℕ) < out.slots.length := by rw [hinv.length_eq]; exact s.isLt
  have hsL : (s : ℕ) < (out.slots.map SlotRec.chart).length := by rw [List.length_map]; exact hs
  have hget : out.slots.getD s default = out.slots[(s : ℕ)] := List.getD_eq_getElem _ _ hs
  have hpiece : slotPiece out.slots s = (out.slots.map SlotRec.chart)[(s : ℕ)] := by
    rw [slotPiece, hget, List.getElem_map]
  have hrest : slotRest out.slots out.rest s =
      ((out.slots.map SlotRec.chart).eraseIdx s).flatten ++ out.rest := by
    rw [slotRest, List.eraseIdx_map]
  have hperm := flatten_append_perm_eraseIdx (out.slots.map SlotRec.chart) out.rest hsL
  rw [← hpiece, ← hrest] at hperm
  obtain ⟨h₁, h₂, h₃, h₄⟩ := earlyParts (U := U) (regs := regs) (cv_perm hinv.valid hperm)
    (by rw [← chartSet_perm hperm]; exact hinv.union_eq)
  refine ⟨h₁, h₂, h₃, h₄, ?_⟩
  have hw : SlotOK V buyer (fun i => (V (buyer i)).val (chartSet regs U)) L regs'
      (out.slots.getD s default) := by
    rw [hget]; exact hinv.slots_ok _ (List.getElem_mem hs)
  have H : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  set v : Fin k → ℝ := fun i => normVal V buyer regs U regs' (slotPiece out.slots s) i with hv
  have hv' : ∀ i, v i = (V (buyer i)).val (chartSet regs' (out.slots.getD s default).chart) /
      (V (buyer i)).val (chartSet regs U) := fun i => rfl
  have heq : ∃ j, v j = F_cap k := by
    obtain ⟨j, hj⟩ := hw.eq_F
    exact ⟨j, by rw [hv', hj, mul_div_assoc, div_self (hu j).ne', mul_one]⟩
  have hc : F_cap k * invPow k 5000 < F_cap k - v i := by
    rw [F_mul_invPow (by norm_num : 5000 + 1 = 5001), hv', ← hw.cost_eq i]
    exact hbig
  obtain ⟨_, a, b, hab⟩ := slot_measured_split H v heq hc
  exact ⟨a, b, hab⟩

end Check

/-! ### Step 2: the prefix `B` of `W_0` -/

/-- The start of a chart, as a position. -/
def startPosOf (C : Chart n) : ChartPos := ⟨0, (chartSeg C 0).seg.leftReg⟩

/-- The median rank `500k - 1` (counting from `0`) of the `N - 1` other slots. -/
def medRank {k : ℕ} (hk : 2 ≤ k) : OtherSlot k := ⟨500 * k - 1, by unfold N_slots; omega⟩

/-- The register of the cost `c_{i,s+1}` of the other slot `s`. -/
def costRegOf {k : ℕ} (slots : List (SlotRec n k)) (i : Fin k) (s : OtherSlot k) : Reg :=
  (slots.getD (otherToSlot s) default).cost i

/-- The mark of the deviation `|c - m|` in `W_0`: for a positive deviation, a mark of the target
`(|c - m| / q) v_i(U)` from the start of `W_0`; otherwise the start of `W_0`. -/
def markDevM (W0 : Chart n) (b : Fin n) (c m u q z : Reg) (startPos : ChartPos) :
    ProgM n ChartPos := do
  let d ← emitSub c m
  let a ← emitAbs d z
  let pos ← emitLt z a
  if pos then do
    let t₁ ← emitDiv a q
    let t ← emitMul t₁ u
    markChartAtTargetM W0 b t
  else pure startPos

/-- The result of Step 2. -/
structure Step2Out (n k : ℕ) where
  zReg : Reg
  qReg : Reg
  meds : Fin k → Reg
  markPos : OtherSlot k → Fin k → ChartPos
  xs : OtherSlot k → ChartPos
  cut : ChartPos
  bChart : Chart n
  w0Rest : Chart n
  bReg : Fin k → Reg

/-- Step 2: the row medians, the marks in `W_0`, the cutoff, the prefix `B` of `W_0` and the
values `b_i = v_i(B) / v_i(U)`. -/
def step2M {k : ℕ} (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (uReg : Fin k → Reg)
    (slots : List (SlotRec n k)) : ProgM n (Step2Out n k) := do
  let zReg ← emitConst 0
  let qReg ← emitConst (invPowQ k 3000)
  let meds ← stockTabM k fun i => do
    let r ← orderStatRegM (costRegOf slots i) (medRank hk)
    pure r.2.2
  let markPos ← stockTabM (N_slots k - 1) fun s => stockTabM k fun i =>
    markDevM (slotPiece slots 0) (buyer i) (costRegOf slots i s) (meds i) (uReg i) qReg zReg
      (startPosOf (slotPiece slots 0))
  let xs ← stockTabM (N_slots k - 1) fun s =>
    latestPosM (startPosOf (slotPiece slots 0)) (List.ofFn (markPos s))
  let sorted ← sortPosM (List.ofFn xs)
  let cut := sorted.getD (StockData.cutIdx k) (startPosOf (slotPiece slots 0))
  let lr ← splitChartAtPosM (slotPiece slots 0) (groupOf buyer) cut
  let bReg ← stockTabM k fun i => do
    let t ← totalChartValM lr.1 (buyer i)
    emitDiv t (uReg i)
  pure ⟨zReg, qReg, meds, markPos, xs, cut, lr.1, lr.2, bReg⟩

section Step2Lemmas

variable {regs : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)} {C : Chart n}

lemma startPosOf_valid (hC : ChartValid regs V B C) (hne : C ≠ []) :
    (startPosOf C).Valid regs C :=
  hC.start_valid (List.length_pos_iff.mpr hne)

lemma prefixSet_startPosOf (regs : List ℝ) (C : Chart n) : prefixSet regs C (startPosOf C) = ∅ := by
  rw [startPosOf, prefixSet_start, List.take_zero, chartSet_nil]

lemma startPosOf_atOrBefore {p : ChartPos} (hp : p.Valid regs C) :
    AtOrBefore regs (startPosOf C) p := by
  rcases Nat.eq_zero_or_pos p.segIdx with h | h
  · exact Or.inr ⟨h.symm, by have := hp.2.2.1; rw [h] at this; exact this⟩
  · exact Or.inl h

theorem markDevM_spec (hW : ChartValid regs V B C) (hne : C ≠ []) {b : Fin n} (hb : b ∈ B)
    {c m u q z : Reg} (hc : c < regs.length) (hm : m < regs.length) (hu : u < regs.length)
    (hq : q < regs.length) (hz : z < regs.length) (hz0 : evalReg regs z = 0)
    (hq0 : 0 < evalReg regs q) (hu0 : 0 ≤ evalReg regs u)
    (htgt : 0 < |evalReg regs c - evalReg regs m| →
      |evalReg regs c - evalReg regs m| / evalReg regs q * evalReg regs u ≤
        (V b).val (chartSet regs C)) (startPos : ChartPos) :
    ProgSpec (markDevM C b c m u q z startPos) V regs 1 (6 * C.length + 16) fun p regs' =>
      (|evalReg regs c - evalReg regs m| = 0 ∧ p = startPos) ∨
      (0 < |evalReg regs c - evalReg regs m| ∧ p.Valid regs' C ∧
        (V b).val (prefixSet regs' C p) =
          |evalReg regs c - evalReg regs m| / evalReg regs q * evalReg regs u) := by
  unfold markDevM
  refine ProgSpec.bind_sub (emitSub_spec hc hm) (Nat.zero_le _) (by omega)
    fun d regs₁ hp₁ ⟨hd, hdv⟩ => ?_
  refine ProgSpec.bind_sub (emitAbs_spec hd (lt_length_of_isPrefix hp₁ hz)
      (by rw [evalReg_of_isPrefix hp₁ hz, hz0])) (Nat.zero_le _) (by omega)
    fun a regs₂ hp₂ ⟨ha, hav⟩ => ?_
  have hp₀₂ := hp₁.trans hp₂
  rw [hdv] at hav
  refine ProgSpec.bind_sub (emitLt_spec (lt_length_of_isPrefix hp₀₂ hz) ha) (Nat.zero_le _)
    (by omega) fun pos regs₃ _ ⟨hr₃, hpt, hpf⟩ => ?_
  subst regs₃
  rw [evalReg_of_isPrefix hp₀₂ hz, hz0, hav] at hpt hpf
  refine ProgSpec.ite' (fun hpos => ?_) (fun hpos => ProgSpec.pure_le (Or.inl ⟨?_, rfl⟩))
  · have hlt := hpt.mp hpos
    refine ProgSpec.bind_sub (emitDiv_spec ha (lt_length_of_isPrefix hp₀₂ hq)
      (by rw [evalReg_of_isPrefix hp₀₂ hq]; exact hq0.ne')) (Nat.zero_le _) (by omega)
      fun t₁ regs₄ hp₄ ⟨ht₁, ht₁v⟩ => ?_
    have hp₀₄ := hp₀₂.trans hp₄
    refine ProgSpec.bind_sub (emitMul_spec ht₁ (lt_length_of_isPrefix hp₀₄ hu)) (Nat.zero_le _)
      (by omega) fun t regs₅ hp₅ ⟨ht, htv⟩ => ?_
    have hp₀₅ := hp₀₄.trans hp₅
    have htv' : evalReg regs₅ t =
        |evalReg regs c - evalReg regs m| / evalReg regs q * evalReg regs u := by
      rw [htv, ht₁v, evalReg_of_isPrefix hp₀₂ hq, evalReg_of_isPrefix hp₀₄ hu, hav]
    have hW₅ := hW.of_isPrefix hp₀₅
    refine (markChartAtTargetM_spec hW₅ hne hb ht
      (by rw [htv']; exact mul_nonneg (div_nonneg (abs_nonneg _) hq0.le) hu0)
      (by rw [htv', hW.chartSet_of_isPrefix hp₀₅]; exact htgt hlt)).mono le_rfl (by omega)
      fun p regs' _ hmk => Or.inr ⟨hlt, hmk.valid, by rw [hmk.val_eq, htv']⟩
  · have := hpf.mp (by simpa using hpos)
    exact le_antisymm this (abs_nonneg _)

/-- The sorted positions: the position of rank `j` has the coordinate of rank `j`. -/
lemma sorted_posVal {m : ℕ} (xs : Fin m → ChartPos) {sorted : List ChartPos}
    (hperm : sorted.Perm (List.ofFn xs)) (hsort : sorted.Pairwise (AtOrBefore regs))
    (hb : ∀ s, 0 ≤ evalReg regs (xs s).ptReg ∧ evalReg regs (xs s).ptReg ≤ 1) {j : ℕ}
    (hj : j < m) : ∃ h : j < sorted.length,
      posVal regs (sorted[j]) = orderStat (fun s => posVal regs (xs s)) j := by
  have hlen : sorted.length = m := by rw [hperm.length_eq, List.length_ofFn]
  have hb' : ∀ p ∈ sorted, 0 ≤ evalReg regs p.ptReg ∧ evalReg regs p.ptReg ≤ 1 := by
    intro p hp
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp (hperm.mem_iff.mp hp)
    exact hb s
  have hpw : (sorted.map (posVal regs)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (hsort.imp_of_mem fun ha hb'' h =>
      (atOrBefore_iff_posVal (hb' _ ha) (hb' _ hb'')).mp h)
  have hms : ((sorted.map (posVal regs) : List ℝ) : Multiset ℝ) =
      Finset.univ.val.map fun s => posVal regs (xs s) := by
    rw [Fin.univ_val_map, Multiset.coe_eq_coe]
    have := hperm.map (posVal regs)
    rwa [List.map_ofFn] at this
  have hsorted : (Finset.univ.val.map fun s => posVal regs (xs s)).sort (· ≤ ·) =
      sorted.map (posVal regs) := by
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpw ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hms]
  refine ⟨by omega, ?_⟩
  unfold orderStat
  rw [hsorted, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]

end Step2Lemmas

section Step2

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- How the registers and positions of Step 2 realize a `StockData`. -/
structure StockRel (D : StockData k) (slots : List (SlotRec n k)) (o : Step2Out n k)
    (W0 : Chart n) (regs : List ℝ) : Prop where
  c_lt : ∀ i s, costRegOf slots i s < regs.length
  c_eq : ∀ i s, D.c i s = evalReg regs (costRegOf slots i s)
  m_lt : ∀ i, o.meds i < regs.length
  m_eq : ∀ i, D.m i = evalReg regs (o.meds i)
  b_lt : ∀ i, o.bReg i < regs.length
  b_eq : ∀ i, D.b i = evalReg regs (o.bReg i)
  xs_lt : ∀ s, (o.xs s).ptReg < regs.length
  cut_lt : o.cut.ptReg < regs.length
  start_lt : (startPosOf W0).ptReg < regs.length
  x_le_cut : ∀ s, AtOrBefore regs (o.xs s) o.cut ↔ D.x s ≤ D.cutPos
  cut_le_x : ∀ s, AtOrBefore regs o.cut (o.xs s) ↔ D.cutPos ≤ D.x s
  cut_start : AtOrBefore regs o.cut (startPosOf W0) ↔ D.cutPos = D.start
  empty_of_start : D.cutPos = D.start → chartSet regs o.bChart = ∅
  costs_small : CostsSmall D.c

lemma StockRel.mono {D : StockData k} {slots : List (SlotRec n k)} {o : Step2Out n k}
    {W0 : Chart n} {regs regs' : List ℝ} {B : Finset (Fin n)} (h : regs <+: regs')
    (hB : ChartValid regs V B o.bChart) (hr : StockRel D slots o W0 regs) :
    StockRel D slots o W0 regs' where
  c_lt i s := lt_length_of_isPrefix h (hr.c_lt i s)
  c_eq i s := by rw [evalReg_of_isPrefix h (hr.c_lt i s)]; exact hr.c_eq i s
  m_lt i := lt_length_of_isPrefix h (hr.m_lt i)
  m_eq i := by rw [evalReg_of_isPrefix h (hr.m_lt i)]; exact hr.m_eq i
  b_lt i := lt_length_of_isPrefix h (hr.b_lt i)
  b_eq i := by rw [evalReg_of_isPrefix h (hr.b_lt i)]; exact hr.b_eq i
  xs_lt s := lt_length_of_isPrefix h (hr.xs_lt s)
  cut_lt := lt_length_of_isPrefix h hr.cut_lt
  start_lt := lt_length_of_isPrefix h hr.start_lt
  x_le_cut s := by rw [atOrBefore_of_isPrefix h (hr.xs_lt s) hr.cut_lt]; exact hr.x_le_cut s
  cut_le_x s := by rw [atOrBefore_of_isPrefix h hr.cut_lt (hr.xs_lt s)]; exact hr.cut_le_x s
  cut_start := by rw [atOrBefore_of_isPrefix h hr.cut_lt hr.start_lt]; exact hr.cut_start
  empty_of_start hcs := by rw [hB.chartSet_of_isPrefix h]; exact hr.empty_of_start hcs
  costs_small := hr.costs_small

/-- The facts after Step 2. -/
structure Step2Post (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n) (regs : List ℝ)
    (U : Chart n) (regs₀ : List ℝ) (out : Step1Out n k) (o : Step2Out n k) (regs' : List ℝ) :
    Prop where
  pre : regs₀ <+: regs'
  z_lt : o.zReg < regs'.length
  z_eq : evalReg regs' o.zReg = 0
  q_lt : o.qReg < regs'.length
  q_eq : evalReg regs' o.qReg = q_stock k
  split_valid : ChartValid regs' V (groupOf buyer) (o.bChart ++ o.w0Rest)
  split_eq : chartSet regs' (o.bChart ++ o.w0Rest) = chartSet regs₀ (slotPiece out.slots 0)
  b_norm : ∀ i, evalReg regs' (o.bReg i) = normVal V buyer regs U regs' o.bChart i
  rel : ∃ D : StockData k, StockRel D out.slots o (slotPiece out.slots 0) regs'

/-- The slot `s` of Step 1 is fine. -/
lemma Step1Post.slotOK {buyer : Fin k ↪ Fin n} {L : ℕ} {regs regs₀ : List ℝ} {U : Chart n}
    {out : Step1Out n k} (hpost : Step1Post V buyer L regs U out regs₀) (s : Fin (N_slots k)) :
    SlotOK V buyer (fun i => (V (buyer i)).val (chartSet regs U)) L regs₀
      (out.slots.getD s default) := by
  have hs : (s : ℕ) < out.slots.length := by rw [hpost.inv.length_eq]; exact s.isLt
  rw [List.getD_eq_getElem _ _ hs]
  exact hpost.inv.slots_ok _ (List.getElem_mem hs)

/-- Every cost is nonnegative. -/
lemma SlotOK.cost_nonneg {buyer : Fin k ↪ Fin n} {u : Fin k → ℝ} {L : ℕ} {regs : List ℝ}
    {w : SlotRec n k} (hw : SlotOK V buyer u L regs w) (hu : ∀ i, 0 < u i) (i : Fin k) :
    0 ≤ evalReg regs (w.cost i) := by
  rw [hw.cost_eq i, sub_nonneg, div_le_iff₀ (hu i)]
  exact hw.le_F i

/-- The outcome of a deviation mark (`markDevM`) for the cost `cs`, the median `ms`, the scale
`q` and the bank value `u`. -/
def MDFact (V : Fin n → CakeValuation) (regs : List ℝ) (W0 : Chart n) (b : Fin n) (q u cs ms : ℝ)
    (p : ChartPos) : Prop :=
  (|cs - ms| = 0 ∧ p = startPosOf W0) ∨
    (0 < |cs - ms| ∧ p.Valid regs W0 ∧ (V b).val (prefixSet regs W0 p) = |cs - ms| / q * u)

lemma MDFact.mono {regs regs' : List ℝ} {W0 : Chart n} {B : Finset (Fin n)} {b : Fin n}
    {q u cs ms : ℝ} {p : ChartPos} (hW : ChartValid regs V B W0) (h : regs <+: regs')
    (hf : MDFact V regs W0 b q u cs ms p) : MDFact V regs' W0 b q u cs ms p := by
  rcases hf with hf | ⟨h1, h2, h3⟩
  · exact Or.inl hf
  · exact Or.inr ⟨h1, h2.of_isPrefix hW h, by rw [hW.prefixSet_of_isPrefix h2 h]; exact h3⟩

lemma MDFact.valid {regs : List ℝ} {W0 : Chart n} {B : Finset (Fin n)} {b : Fin n}
    {q u cs ms : ℝ} {p : ChartPos} (hW : ChartValid regs V B W0) (hne : W0 ≠ [])
    (hf : MDFact V regs W0 b q u cs ms p) : p.Valid regs W0 := by
  rcases hf with ⟨_, rfl⟩ | ⟨_, h2, _⟩
  · exact startPosOf_valid hW hne
  · exact h2

/-- The `StockData` of Step 2: costs `c`, cumulative values `Φ_i(y) = v_i(W_0 below y) / v_i(U)`,
and the marks read as coordinates. -/
noncomputable def mkStockData (V : Fin n → CakeValuation) (hk : 2 ≤ k) (regs : List ℝ)
    (W0 : Chart n) {B : Finset (Fin n)} (hW : ChartValid regs V B W0) (hne : W0 ≠ [])
    (buyer : Fin k → Fin n) (u : Fin k → ℝ) (hu : ∀ i, 0 < u i) (c : Fin k → OtherSlot k → ℝ)
    (markPos : OtherSlot k → Fin k → ChartPos)
    (hmp : ∀ s i, MDFact V regs W0 (buyer i) (q_stock k) (u i) (c i s) (medianCost c i)
      (markPos s i)) : StockData k where
  two_le := hk
  c := c
  Φ i y := (V (buyer i)).val (belowSet regs W0 y) / u i
  Φ_mono i _ _ h :=
    div_le_div_of_nonneg_right ((V (buyer i)).val_mono (belowSet_mono regs W0 h)) (hu i).le
  start := posVal regs (startPosOf W0)
  mark i s := posVal regs (markPos s i)
  mark_of_zero i s h := by
    rcases hmp s i with ⟨_, hp⟩ | ⟨hpos, _⟩
    · simp only [hp]
    · exact absurd h hpos.ne'
  mark_of_pos i s h := by
    rcases hmp s i with ⟨h0, _⟩ | ⟨_, hv, hval⟩
    · exact absurd h0 h.ne'
    · rw [cv_belowSet_posVal hW hv, cv_belowSet_posVal hW (startPosOf_valid hW hne),
        prefixSet_startPosOf, (V (buyer i)).val_empty, hval, zero_div, sub_zero,
        mul_div_assoc, div_self (hu i).ne', mul_one]


/-- **Step 2**, with the segments it adds. It uses at most `(N - 1) k + k` queries. The registers
realize a `StockData` whose costs are the slot costs, and `B` and the rest of `W_0` have at most one
more segment in total than `W_0`. -/
theorem step2M_spec_len_sum (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (L : ℕ) {regs regs₀ : List ℝ}
    {U : Chart n} {out : Step1Out n k} (hpost : Step1Post V buyer L regs U out regs₀)
    (hu : ∀ i, 0 < (V (buyer i)).val (chartSet regs U))
    (hsmall : ∀ (s : Fin (N_slots k)) i,
      evalReg regs₀ ((out.slots.getD s default).cost i) ≤ invPow k 5001) :
    ProgSpec (step2M hk buyer out.uReg out.slots) V regs₀ ((N_slots k - 1) * (k * 1) + k)
      (1 + 1 + k * (N_slots k - 1) ^ 2 + (N_slots k - 1) * (k * (6 * L + 22)) +
        (N_slots k - 1) * k + (N_slots k - 1) * (N_slots k - 1) + (2 * k + 10) + k * (L + 4))
      fun o regs' => Step2Post V buyer regs U regs₀ out o regs' ∧
        o.bChart.length + o.w0Rest.length ≤ (slotPiece out.slots 0).length + 1 := by
  have hk1 : 1 ≤ k := by omega
  have hinv := hpost.inv
  unfold step2M
  set u : Fin k → ℝ := fun i => (V (buyer i)).val (chartSet regs U) with hu_def
  have hN : 0 < N_slots k := by unfold N_slots; omega
  set W0 := slotPiece out.slots 0 with hW0_def
  have hw0 := hpost.slotOK ⟨0, hN⟩
  have hW0 : ChartValid regs₀ V (groupOf buyer) W0 := hw0.valid
  have hW0ne : W0 ≠ [] := by
    obtain ⟨j, hj⟩ := hw0.eq_F
    exact chart_ne_nil_of_val_pos (hj ▸ mul_pos (F_cap_pos hk1) (hu j))
  have hW0L : W0.length ≤ L + 1 := hw0.length_le
  have hcost_lt : ∀ (s : Fin (N_slots k)) i, (out.slots.getD s default).cost i < regs₀.length :=
    fun s i => (hpost.slotOK s).cost_lt i
  have hcost0 : ∀ (s : Fin (N_slots k)) i, 0 ≤ evalReg regs₀ ((out.slots.getD s default).cost i) :=
    fun s i => (hpost.slotOK s).cost_nonneg hu i
  have hcost1 : ∀ (s : Fin (N_slots k)) i,
      evalReg regs₀ ((out.slots.getD s default).cost i) ≤ F_cap k * invPow k 5000 := by
    intro s i
    rw [F_mul_invPow (by norm_num : 5000 + 1 = 5001)]
    exact hsmall s i
  set c : Fin k → OtherSlot k → ℝ := fun i s => evalReg regs₀ (costRegOf out.slots i s) with hc_def
  have hcs : CostsSmall c := fun i s => ⟨hcost0 (otherToSlot s) i, hcost1 (otherToSlot s) i⟩
  have hc_lt : ∀ i s, costRegOf out.slots i s < regs₀.length := fun i s => hcost_lt _ i
  -- The target of every deviation mark fits inside `W_0`.
  have htgt : ∀ i s, 0 < |c i s - medianCost c i| →
      |c i s - medianCost c i| / q_stock k * u i ≤ (V (buyer i)).val (chartSet regs₀ W0) := by
    intro i s _
    obtain ⟨t, ht⟩ := median_mem hk1 c i
    have hv₀ : F_cap k - (V (buyer i)).val (chartSet regs₀ W0) / u i ≤
        F_cap k * invPow k 5000 := by
      have h := hcost1 ⟨0, hN⟩ i
      rw [hw0.cost_eq i] at h
      exact h
    have := mark_target_lt_W0 hk1 (hcs i s).1 (hcs i s).2 (ht ▸ (hcs i t).1) (ht ▸ (hcs i t).2) hv₀
    rw [lt_div_iff₀ (hu i)] at this
    exact this.le
  -- The constants `0` and `q`.
  refine ProgSpec.bind_sub (emitConst_spec 0) (Nat.zero_le _) (by omega)
    fun zReg regs₁ hp₁ ⟨hz, hzv⟩ => ?_
  refine ProgSpec.bind_sub (emitConst_spec (invPowQ k 3000)) (Nat.zero_le _) (by omega)
    fun qReg regs₂ hp₂ ⟨hq, hqv⟩ => ?_
  rw [invPowQ_cast, ← q_stock_eq] at hqv
  have hp₀₂ := hp₁.trans hp₂
  have hzv₂ : evalReg regs₂ zReg = 0 := by
    rw [evalReg_of_isPrefix hp₂ hz]; simpa using hzv
  have hz₂ := lt_length_of_isPrefix hp₂ hz
  -- The row medians.
  refine ProgSpec.bind_sub (stockTabM_spec (V := V) (q := 0) (op := (N_slots k - 1) ^ 2)
      (fun i (r : Reg) regs' => r < regs'.length ∧ evalReg regs' r = medianCost c i)
      (fun i r regs₁ regs₂ h ⟨hr, hv⟩ =>
        ⟨lt_length_of_isPrefix h hr, by rw [evalReg_of_isPrefix h hr]; exact hv⟩)
      fun i regsCur hp => ?_) (Nat.zero_le _) (by omega) fun meds regs₃ hp₃ hmeds => ?_
  · have hp' := hp₀₂.trans hp
    refine ProgSpec.bind_sub (orderStatRegM_spec (costRegOf out.slots i) (medRank hk)
      fun s => lt_length_of_isPrefix hp' (hc_lt i s)) le_rfl le_rfl
      fun res regs' _ ⟨hr, _, hres1, hres2, _, _, hstat⟩ => ProgSpec.pure_le ?_
    subst regs'
    refine ⟨by rw [hres2, hres1]; exact lt_length_of_isPrefix hp' (hc_lt i _), ?_⟩
    rw [hstat, medianCost]
    congr 1
    funext s
    exact evalReg_of_isPrefix hp' (hc_lt i s)
  have hp₀₃ := hp₀₂.trans hp₃
  have hW₃ := hW0.of_isPrefix hp₀₃
  have hm1 : (N_slots k - 1) * (k * (6 * W0.length + 16)) ≤ (N_slots k - 1) * (k * (6 * L + 22)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  -- The deviation marks.
  refine ProgSpec.bind_sub ((stockTabM_spec' (V := V) (q := k * 1)
      (op := k * (6 * W0.length + 16))
      (fun s (f : Fin k → ChartPos) regs' => ∀ i,
        MDFact V regs' W0 (buyer i) (q_stock k) (u i) (c i s) (medianCost c i) (f i))
      (fun s f regs₁ regs₂ h₀ h hf i => (hf i).mono (hW₃.of_isPrefix h₀) h)
      fun s regsCur hp => ?_).mono le_rfl hm1 fun _ _ _ h => h) (by omega) (by omega)
    fun markPos regs₄ hp₄ hmarks => ?_
  · refine stockTabM_spec' (V := V) (q := 1) (op := 6 * W0.length + 16)
      (fun i p regs' => MDFact V regs' W0 (buyer i) (q_stock k) (u i) (c i s) (medianCost c i) p)
      (fun i p regs₁ regs₂ h₀ h hf => hf.mono ((hW₃.of_isPrefix hp).of_isPrefix h₀) h)
      fun i regsCur' hp' => ?_
    have hpc := hp.trans hp'
    have hp₀c := hp₀₃.trans hpc
    have hcv : evalReg regsCur' (costRegOf out.slots i s) = c i s :=
      evalReg_of_isPrefix hp₀c (hc_lt i s)
    have hmv : evalReg regsCur' (meds i) = medianCost c i := by
      rw [evalReg_of_isPrefix hpc (hmeds i).1]; exact (hmeds i).2
    have huv : evalReg regsCur' (out.uReg i) = u i := by
      rw [evalReg_of_isPrefix hp₀c (hpost.u_lt i)]; exact hpost.u_eq i
    have hqv' : evalReg regsCur' qReg = q_stock k := by
      rw [evalReg_of_isPrefix ((hp₃.trans hpc)) hq]; exact hqv
    have hzv' : evalReg regsCur' zReg = 0 := by
      rw [evalReg_of_isPrefix ((hp₃.trans hpc)) hz₂]; exact hzv₂
    refine (markDevM_spec (hW0.of_isPrefix hp₀c) hW0ne (mem_groupOf buyer i)
      (lt_length_of_isPrefix hp₀c (hc_lt i s)) (lt_length_of_isPrefix hpc (hmeds i).1)
      (lt_length_of_isPrefix hp₀c (hpost.u_lt i)) (lt_length_of_isPrefix (hp₃.trans hpc) hq)
      (lt_length_of_isPrefix (hp₃.trans hpc) hz₂) hzv' (by rw [hqv']; exact q_stock_pos hk1)
      (by rw [huv]; exact (hu i).le)
      (by rw [hcv, hmv, hqv', huv, hW0.chartSet_of_isPrefix hp₀c]; exact htgt i s)
      _).weaken fun p regs' _ hf => ?_
    rw [hcv, hmv, hqv', huv] at hf
    exact hf
  have hp₀₄ := hp₀₃.trans hp₄
  have hW₄ := hW0.of_isPrefix hp₀₄
  have hst₄ := startPosOf_valid hW₄ hW0ne
  have hmv₄ : ∀ s i, (markPos s i).Valid regs₄ W0 := fun s i => (hmarks s i).valid hW₄ hW0ne
  -- The latest mark of every other slot.
  refine ProgSpec.bind_sub ((stockTabM_spec' (V := V) (q := 0) (op := k)
      (fun s (p : ChartPos) regs' => (p = startPosOf W0 ∨ p ∈ List.ofFn (markPos s)) ∧
        AtOrBefore regs' (startPosOf W0) p ∧ ∀ p' ∈ List.ofFn (markPos s), AtOrBefore regs' p' p)
      (fun s p regs₁ regs₂ h₀ h ⟨hm, h1, h2⟩ => ?_)
      fun s regsCur hp => ?_)) (Nat.zero_le _) (by omega) fun xs regs₅ hp₅ hxs => ?_
  · have hp₄₁ := h₀
    have hplt : p.ptReg < regs₄.length := by
      rcases hm with rfl | hm
      · exact hst₄.2.1
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm; exact (hmv₄ s i).2.1
    refine ⟨hm, (atOrBefore_of_isPrefix h (lt_length_of_isPrefix hp₄₁ hst₄.2.1)
      (lt_length_of_isPrefix hp₄₁ hplt)).mpr h1, fun p' hp' => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp'
    exact (atOrBefore_of_isPrefix h (lt_length_of_isPrefix hp₄₁ (hmv₄ s i).2.1)
      (lt_length_of_isPrefix hp₄₁ hplt)).mpr (h2 _ hp')
  · refine (latestPosM_spec (startPosOf W0) (List.ofFn (markPos s))
      (lt_length_of_isPrefix hp hst₄.2.1) (fun p hp' => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp'
        exact lt_length_of_isPrefix hp (hmv₄ s i).2.1)).mono le_rfl (by simp)
      fun p regs' _ ⟨hr, h1, h2, h3⟩ => ?_
    subst regs'
    exact ⟨h1, h2, h3⟩
  have hp₀₅ := hp₀₄.trans hp₅
  have hW₅ := hW0.of_isPrefix hp₀₅
  have hxv₅ : ∀ s, (xs s).Valid regs₅ W0 := by
    intro s
    rcases (hxs s).1 with h | h
    · rw [h]; exact startPosOf_valid hW₅ hW0ne
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
      rw [← hi]; exact (hmv₄ s i).of_isPrefix hW₄ hp₅
  -- Sorting and the cutoff.
  refine ProgSpec.bind_sub (sortPosM_spec (List.ofFn xs) fun p hp => by
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp; exact (hxv₅ s).2.1) (Nat.zero_le _)
    (by simp only [List.length_ofFn]; omega) fun sorted regs₆ _ ⟨hr₆, hperm, hsort⟩ => ?_
  subst regs₆
  have hcutIdx : StockData.cutIdx k < N_slots k - 1 := by
    unfold StockData.cutIdx N_slots; omega
  obtain ⟨hlt, hcutv⟩ := sorted_posVal xs hperm hsort (fun s => cv_pt_mem hW₅ (hxv₅ s)) hcutIdx
  rw [← List.getD_eq_getElem _ (startPosOf W0) hlt] at hcutv
  set cut := sorted.getD (StockData.cutIdx k) (startPosOf W0) with hcut_def
  have hcutmem : cut ∈ List.ofFn xs := by
    rw [hcut_def, List.getD_eq_getElem _ _ hlt]
    exact hperm.mem_iff.mp (List.getElem_mem hlt)
  have hcut5 : cut.Valid regs₅ W0 := by
    obtain ⟨s, hs⟩ := List.mem_ofFn.mp hcutmem
    rw [← hs]; exact hxv₅ s
  -- The prefix `B` of `W_0`.
  refine ProgSpec.bind_sub (splitChartAtPosM_len_sum hW₅ hcut5) (by rw [card_groupOf]; omega)
    (by rw [card_groupOf]; simp only [List.length_ofFn]; omega) fun lr regs₇ hp₇ ⟨hs, hlr⟩ => ?_
  have hlen7 := hs.length_le
  have hm2 : k * (lr.1.length + 1 + 1) ≤ k * (L + 4) := Nat.mul_le_mul_left _ (by omega)
  have hL₇ := hs.left_valid
  refine ProgSpec.bind_sub ((stockTabM_spec' (V := V) (q := 0) (op := lr.1.length + 1 + 1)
      (fun i (r : Reg) regs' => r < regs'.length ∧
        evalReg regs' r = (V (buyer i)).val (chartSet regs₇ lr.1) / u i)
      (fun i r regs₁ regs₂ _ h ⟨hr, hv⟩ =>
        ⟨lt_length_of_isPrefix h hr, by rw [evalReg_of_isPrefix h hr]; exact hv⟩)
      fun i regsCur hp => ?_).mono le_rfl hm2 fun _ _ _ h => h) (Nat.zero_le _)
    (by simp only [List.length_ofFn]; rw [card_groupOf]; omega)
    fun bReg regs₈ hp₈ hbReg => ProgSpec.pure_le ⟨?_, hlr⟩
  · refine ProgSpec.bind_sub (totalChartValM_spec (hL₇.of_isPrefix hp) (mem_groupOf buyer i))
      (Nat.zero_le _) (by omega) fun t regs' hp' ⟨ht, htv⟩ => ?_
    have hp₀c : regs₀ <+: regs' := ((hp₀₅.trans hp₇).trans hp).trans hp'
    have huv : evalReg regs' (out.uReg i) = u i := by
      rw [evalReg_of_isPrefix hp₀c (hpost.u_lt i)]; exact hpost.u_eq i
    refine (emitDiv_spec ht (lt_length_of_isPrefix hp₀c (hpost.u_lt i))
      (by rw [huv]; exact (hu i).ne')).mono le_rfl (by omega) fun r regs'' _ ⟨hr, hv⟩ =>
        ⟨hr, by rw [hv, htv, huv, hL₇.chartSet_of_isPrefix hp]⟩
  -- The `StockData`.
  have hp₅₈ := hp₇.trans hp₈
  have hp₀₈ := hp₀₅.trans hp₅₈
  have hW₈ := hW0.of_isPrefix hp₀₈
  have hmarks₈ : ∀ s i, MDFact V regs₈ W0 (buyer i) (q_stock k) (u i) (c i s) (medianCost c i)
      (markPos s i) := fun s i => (hmarks s i).mono hW₄ (hp₅.trans hp₅₈)
  set D := mkStockData V hk regs₈ W0 hW₈ hW0ne buyer u hu c markPos hmarks₈ with hD
  have hmv₈ : ∀ s i, (markPos s i).Valid regs₈ W0 := fun s i => (hmarks₈ s i).valid hW₈ hW0ne
  have hxv₈ : ∀ s, (xs s).Valid regs₈ W0 := fun s => (hxv₅ s).of_isPrefix hW₅ hp₅₈
  have hst₈ := startPosOf_valid hW₈ hW0ne
  have hcut₈ := hcut5.of_isPrefix hW₅ hp₅₈
  have hb₈ : ∀ p : ChartPos, p.Valid regs₈ W0 →
      0 ≤ evalReg regs₈ p.ptReg ∧ evalReg regs₈ p.ptReg ≤ 1 := fun p hp => cv_pt_mem hW₈ hp
  have hx : ∀ s, D.x s = posVal regs₈ (xs s) := by
    intro s
    obtain ⟨h1, _, h3⟩ := hxs s
    have h3' : ∀ i, posVal regs₈ (markPos s i) ≤ posVal regs₈ (xs s) := by
      intro i
      have h := h3 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [← atOrBefore_of_isPrefix hp₅₈ ((hmv₄ s i).of_isPrefix hW₄ hp₅).2.1 (hxv₅ s).2.1] at h
      exact (atOrBefore_iff_posVal (hb₈ _ (hmv₈ s i)) (hb₈ _ (hxv₈ s))).mp h
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ => h3' i
    · have i0 : Fin k := ⟨0, by omega⟩
      rcases h1 with h | h
      · rw [h]
        refine le_trans ?_ (Finset.le_sup' (fun i => D.mark i s) (Finset.mem_univ i0))
        exact (atOrBefore_iff_posVal (hb₈ _ hst₈) (hb₈ _ (hmv₈ s i0))).mp
          (startPosOf_atOrBefore (hmv₈ s i0))
      · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
        rw [← hi]
        exact Finset.le_sup' (fun i => D.mark i s) (Finset.mem_univ i)
  have hxfun : D.x = fun s => posVal regs₅ (xs s) :=
    funext fun s => by rw [hx s, posVal_of_isPrefix hp₅₈ (hxv₅ s).2.1]
  have hcutPos : D.cutPos = posVal regs₈ cut := by
    unfold StockData.cutPos
    rw [hxfun, posVal_of_isPrefix hp₅₈ hcut5.2.1, ← hcutv]
  have hstart : D.start = posVal regs₈ (startPosOf W0) := rfl
  have hΦ : ∀ i (p : ChartPos), p.Valid regs₈ W0 →
      D.Φ i (posVal regs₈ p) = (V (buyer i)).val (prefixSet regs₈ W0 p) / u i := by
    intro i p hp
    show (V (buyer i)).val (belowSet regs₈ W0 (posVal regs₈ p)) / u i = _
    rw [cv_belowSet_posVal hW₈ hp]
  have hBset : chartSet regs₈ lr.1 = prefixSet regs₈ W0 cut := by
    rw [hL₇.chartSet_of_isPrefix hp₈, hs.left_eq, hW₅.prefixSet_of_isPrefix hcut5 hp₅₈]
  have hp₂₈ : regs₂ <+: regs₈ := hp₃.trans (hp₄.trans (hp₅.trans hp₅₈))
  have hp₃₈ : regs₃ <+: regs₈ := hp₄.trans (hp₅.trans hp₅₈)
  refine ⟨hp₀₈, lt_length_of_isPrefix hp₂₈ hz₂, by rw [evalReg_of_isPrefix hp₂₈ hz₂, hzv₂],
    lt_length_of_isPrefix hp₂₈ hq, by rw [evalReg_of_isPrefix hp₂₈ hq, hqv],
    (hL₇.append hs.right_valid hs.disjoint).of_isPrefix hp₈, ?_, fun i => ?_, D, ?_⟩
  · rw [(hL₇.append hs.right_valid hs.disjoint).chartSet_of_isPrefix hp₈, chartSet_append,
      hs.union_eq, hW0.chartSet_of_isPrefix hp₀₅]
  · rw [(hbReg i).2, normVal, hL₇.chartSet_of_isPrefix hp₈]
  refine ⟨fun i s => lt_length_of_isPrefix hp₀₈ (hc_lt i s),
    fun i s => (evalReg_of_isPrefix hp₀₈ (hc_lt i s)).symm,
    fun i => lt_length_of_isPrefix hp₃₈ (hmeds i).1,
    fun i => by rw [evalReg_of_isPrefix hp₃₈ (hmeds i).1, (hmeds i).2]; rfl,
    fun i => (hbReg i).1, fun i => ?_, fun s => (hxv₈ s).2.1, hcut₈.2.1, hst₈.2.1,
    fun s => ?_, fun s => ?_, ?_, fun h => ?_, hcs⟩
  · show D.Φ i D.cutPos - D.Φ i D.start = _
    rw [hcutPos, hstart, hΦ i _ hcut₈, hΦ i _ hst₈, prefixSet_startPosOf,
      (V (buyer i)).val_empty, zero_div, sub_zero, (hbReg i).2, ← hBset,
      hL₇.chartSet_of_isPrefix hp₈]
  · rw [atOrBefore_iff_posVal (hb₈ _ (hxv₈ s)) (hb₈ _ hcut₈), hx s, hcutPos]
  · rw [atOrBefore_iff_posVal (hb₈ _ hcut₈) (hb₈ _ (hxv₈ s)), hx s, hcutPos]
  · rw [atOrBefore_iff_posVal (hb₈ _ hcut₈) (hb₈ _ hst₈), ← hcutPos, ← hstart]
    exact ⟨fun h => le_antisymm h D.start_le_cut, fun h => h.le⟩
  · rw [hBset, ← cv_belowSet_posVal hW₈ hcut₈, ← hcutPos, h, hstart,
      cv_belowSet_posVal hW₈ hst₈, prefixSet_startPosOf]

/-- **Step 2.** It uses at most `(N - 1) k + k` queries. The registers realize a `StockData`
whose costs are the slot costs. -/
theorem step2M_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (L : ℕ) {regs regs₀ : List ℝ}
    {U : Chart n} {out : Step1Out n k} (hpost : Step1Post V buyer L regs U out regs₀)
    (hu : ∀ i, 0 < (V (buyer i)).val (chartSet regs U))
    (hsmall : ∀ (s : Fin (N_slots k)) i,
      evalReg regs₀ ((out.slots.getD s default).cost i) ≤ invPow k 5001) :
    ProgSpec (step2M hk buyer out.uReg out.slots) V regs₀ ((N_slots k - 1) * (k * 1) + k)
      (1 + 1 + k * (N_slots k - 1) ^ 2 + (N_slots k - 1) * (k * (6 * L + 22)) +
        (N_slots k - 1) * k + (N_slots k - 1) * (N_slots k - 1) + (2 * k + 10) + k * (L + 4))
      fun o regs' => Step2Post V buyer regs U regs₀ out o regs' :=
  (step2M_spec_len_sum hk buyer L hpost hu hsmall).weaken fun _ _ _ h => h.1

end Step2

/-! ### Step 3: the pair tables -/

/-- Whether `0 < |c₁ - c₂|` and `e ≤ |c₁ - c₂|`, given a register `z` holding `0`. -/
def rowNearM (c₁ c₂ e z : Reg) : ProgM n Bool := do
  let d ← emitSub c₁ c₂
  let a ← emitAbs d z
  let p ← emitLt z a
  if p then emitLe e a else pure false

/-- Whether `0 < |cs - m|`, `qb ≤ |cs - m|` and `(cs - m)(ct - m) ≤ 0`, given a register `z`
holding `0`. -/
def rowFarM (cs ct m qb z : Reg) : ProgM n Bool := do
  let d ← emitSub cs m
  let a ← emitAbs d z
  let p ← emitLt z a
  if p then do
    let ge ← emitLe qb a
    if ge then do
      let dt ← emitSub ct m
      let pr ← emitMul d dt
      emitLe pr z
    else pure false
  else pure false

/-- Whether some row passes the test `g i`. -/
def anyRowM (k : ℕ) (g : Fin k → ProgM n Bool) : ProgM n Bool := do
  let bs ← stockTabM k g
  pure ((List.finRange k).any bs)

/-- The result of Step 3. -/
structure Step3Out (k : ℕ) where
  nearF : OtherSlot k → Bool
  nearT : OtherSlot k → OtherSlot k → Bool
  farT : OtherSlot k → OtherSlot k → Bool
  atStart : Bool

/-- Step 3: the near stock, the tables of the near pairs and the far pairs, and whether the
cutoff is the start of `W_0`. -/
def step3M {k : ℕ} (o : Step2Out n k) (slots : List (SlotRec n k)) (W0 : Chart n) :
    ProgM n (Step3Out k) := do
  let nearF ← stockTabM (N_slots k - 1) fun s => cmpChartPosM (o.xs s) o.cut
  let farF ← stockTabM (N_slots k - 1) fun s => cmpChartPosM o.cut (o.xs s)
  let e0Reg ← emitConst (invPowQ k 3160)
  let eb ← stockTabM k fun i => emitMul e0Reg (o.bReg i)
  let qb ← stockTabM k fun i => emitMul o.qReg (o.bReg i)
  let nearT ← stockTabM (N_slots k - 1) fun s => stockTabM (N_slots k - 1) fun t =>
    if nearF s && nearF t then
      anyRowM k fun i => rowNearM (costRegOf slots i s) (costRegOf slots i t) (eb i) o.zReg
    else pure false
  let farT ← stockTabM (N_slots k - 1) fun s => stockTabM (N_slots k - 1) fun t =>
    if farF s then
      anyRowM k fun i =>
        rowFarM (costRegOf slots i s) (costRegOf slots i t) (o.meds i) (qb i) o.zReg
    else pure false
  let atStart ← cmpChartPosM o.cut (startPosOf W0)
  pure ⟨nearF, nearT, farT, atStart⟩

section Step3

variable {k : ℕ} {V : Fin n → CakeValuation} {regs : List ℝ}

theorem rowNearM_spec {c₁ c₂ e z : Reg} (h₁ : c₁ < regs.length) (h₂ : c₂ < regs.length)
    (he : e < regs.length) (hz : z < regs.length) (hz0 : evalReg regs z = 0) :
    ProgSpec (rowNearM c₁ c₂ e z) V regs 0 5 fun b _ =>
      (b = true ↔ 0 < |evalReg regs c₁ - evalReg regs c₂| ∧
        evalReg regs e ≤ |evalReg regs c₁ - evalReg regs c₂|) := by
  unfold rowNearM
  refine ProgSpec.bind_sub (emitSub_spec h₁ h₂) le_rfl (by omega)
    fun d regs₁ hp₁ ⟨hd, hdv⟩ => ?_
  refine ProgSpec.bind_sub (emitAbs_spec hd (lt_length_of_isPrefix hp₁ hz)
      (by rw [evalReg_of_isPrefix hp₁ hz, hz0])) le_rfl (by omega)
    fun a regs₂ hp₂ ⟨ha, hav⟩ => ?_
  have hp₀₂ := hp₁.trans hp₂
  rw [hdv] at hav
  refine ProgSpec.bind_sub (emitLt_spec (lt_length_of_isPrefix hp₀₂ hz) ha) le_rfl (by omega)
    fun p regs₃ _ ⟨hr₃, hpt, hpf⟩ => ?_
  subst regs₃
  rw [evalReg_of_isPrefix hp₀₂ hz, hz0, hav] at hpt hpf
  refine ProgSpec.ite' (fun hp => ?_) (fun hp => ProgSpec.pure_le ?_)
  · refine (emitLe_spec (lt_length_of_isPrefix hp₀₂ he) ha).mono le_rfl (by omega)
      fun b _ _ ⟨_, hbt, _⟩ => ?_
    rw [hbt, evalReg_of_isPrefix hp₀₂ he, hav]
    exact ⟨fun h => ⟨hpt.mp hp, h⟩, fun h => h.2⟩
  · have := hpf.mp (by simpa using hp)
    simp only [Bool.false_eq_true, false_iff, not_and, not_le]
    exact fun h => absurd h (not_lt.mpr this)

theorem rowFarM_spec {cs ct m qb z : Reg} (hs : cs < regs.length) (ht : ct < regs.length)
    (hm : m < regs.length) (hq : qb < regs.length) (hz : z < regs.length)
    (hz0 : evalReg regs z = 0) :
    ProgSpec (rowFarM cs ct m qb z) V regs 0 8 fun b _ =>
      (b = true ↔ 0 < |evalReg regs cs - evalReg regs m| ∧
        evalReg regs qb ≤ |evalReg regs cs - evalReg regs m| ∧
        (evalReg regs cs - evalReg regs m) * (evalReg regs ct - evalReg regs m) ≤ 0) := by
  unfold rowFarM
  refine ProgSpec.bind_sub (emitSub_spec hs hm) le_rfl (by omega)
    fun d regs₁ hp₁ ⟨hd, hdv⟩ => ?_
  refine ProgSpec.bind_sub (emitAbs_spec hd (lt_length_of_isPrefix hp₁ hz)
      (by rw [evalReg_of_isPrefix hp₁ hz, hz0])) le_rfl (by omega)
    fun a regs₂ hp₂ ⟨ha, hav⟩ => ?_
  have hp₀₂ := hp₁.trans hp₂
  rw [hdv] at hav
  refine ProgSpec.bind_sub (emitLt_spec (lt_length_of_isPrefix hp₀₂ hz) ha) le_rfl (by omega)
    fun p regs₃ _ ⟨hr₃, hpt, hpf⟩ => ?_
  subst regs₃
  rw [evalReg_of_isPrefix hp₀₂ hz, hz0, hav] at hpt hpf
  refine ProgSpec.ite' (fun hp => ?_) (fun hp => ProgSpec.pure_le ?_)
  · have hpos := hpt.mp hp
    refine ProgSpec.bind_sub (emitLe_spec (lt_length_of_isPrefix hp₀₂ hq) ha) le_rfl (by omega)
      fun ge regs₄ _ ⟨hr₄, hgt, hgf⟩ => ?_
    subst regs₄
    rw [evalReg_of_isPrefix hp₀₂ hq, hav] at hgt hgf
    refine ProgSpec.ite' (fun hg => ?_) (fun hg => ProgSpec.pure_le ?_)
    · have hge := hgt.mp hg
      refine ProgSpec.bind_sub (emitSub_spec (lt_length_of_isPrefix hp₀₂ ht)
        (lt_length_of_isPrefix hp₀₂ hm)) le_rfl (by omega) fun dt regs₅ hp₅ ⟨hdt, hdtv⟩ => ?_
      refine ProgSpec.bind_sub (emitMul_spec (lt_length_of_isPrefix (hp₂.trans hp₅) hd) hdt) le_rfl
        (by omega) fun pr regs₆ hp₆ ⟨hpr, hprv⟩ => ?_
      have hp₀₆ := hp₀₂.trans (hp₅.trans hp₆)
      refine (emitLe_spec hpr (lt_length_of_isPrefix hp₀₆ hz)).mono le_rfl (by omega)
        fun b _ _ ⟨_, hbt, _⟩ => ?_
      rw [hbt, hprv, evalReg_of_isPrefix hp₀₆ hz, hz0, evalReg_of_isPrefix (hp₂.trans hp₅) hd, hdv, hdtv,
        evalReg_of_isPrefix hp₀₂ ht, evalReg_of_isPrefix hp₀₂ hm]
      exact ⟨fun h => ⟨hpos, hge, h⟩, fun h => h.2.2⟩
    · have := hgf.mp (by simpa using hg)
      simp only [Bool.false_eq_true, false_iff, not_and]
      exact fun _ h => absurd h (not_le.mpr this)
  · have := hpf.mp (by simpa using hp)
    simp only [Bool.false_eq_true, false_iff, not_and]
    exact fun h => absurd h (not_lt.mpr this)

theorem anyRowM_spec {g : Fin k → ProgM n Bool} {op : ℕ} (P : Fin k → Prop)
    (hg : ∀ i regsCur, regs <+: regsCur → ProgSpec (g i) V regsCur 0 op fun b _ => (b = true ↔ P i)) :
    ProgSpec (anyRowM k g) V regs 0 (k * op) fun b _ => (b = true ↔ ∃ i, P i) := by
  unfold anyRowM
  refine ProgSpec.bind_sub (stockTabM_spec (V := V) (q := 0) (op := op)
      (fun i (b : Bool) _ => b = true ↔ P i) (fun _ _ _ _ _ h => h) hg) le_rfl le_rfl
    fun bs _ _ hbs => ProgSpec.pure_le ?_
  rw [List.any_eq_true]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, (hbs i).mp hi⟩, fun ⟨i, hi⟩ => ⟨i, List.mem_finRange i, (hbs i).mpr hi⟩⟩


/-- The facts after Step 3: the tables decide the relations of `CommonStockMath`. -/
structure Step3Facts (D : StockData k) (o3 : Step3Out k) : Prop where
  near : ∀ s, o3.nearF s = true ↔ s ∈ D.nearStock
  nearT : ∀ s t, o3.nearT s t = true ↔ D.NearOK s t
  farT : ∀ s t, o3.farT s t = true ↔ D.FarOK s t
  atStart : o3.atStart = true ↔ D.cutPos = D.start

lemma eta0_stock_eq_invPow (k : ℕ) : eta0_stock k = invPow k 3160 := by
  rw [eta0_stock_eq, q_stock_eq, invPow_mul (by norm_num : 3000 + 160 = 3160)]

/-- **Step 3.** It uses no query. -/
theorem step3M_spec {D : StockData k} {slots : List (SlotRec n k)} {o : Step2Out n k}
    {W0 : Chart n} (hrel : StockRel D slots o W0 regs) (hz : o.zReg < regs.length)
    (hz0 : evalReg regs o.zReg = 0) (hq : o.qReg < regs.length)
    (hq0 : evalReg regs o.qReg = q_stock k) :
    ProgSpec (step3M o slots W0) V regs 0
      ((N_slots k - 1) * 1 + (N_slots k - 1) * 1 + 1 + k * 1 + k * 1 +
        (N_slots k - 1) * ((N_slots k - 1) * (k * 5)) +
        (N_slots k - 1) * ((N_slots k - 1) * (k * 8)) + 1)
      fun o3 _ => Step3Facts D o3 := by
  unfold step3M
  have hmem : ∀ s, s ∈ D.nearStock ↔ D.x s ≤ D.cutPos := fun s => by
    simp [StockData.nearStock]
  -- The near stock and the far side.
  refine ProgSpec.bind_sub (stockTabM_spec (V := V) (q := 0) (op := 1)
      (fun s (b : Bool) _ => b = true ↔ s ∈ D.nearStock) (fun _ _ _ _ _ h => h)
      fun s regsCur hp => ?_) le_rfl (by omega) fun nearF regs₁ hp₁ hnear => ?_
  · refine (cmpChartPosM_spec (lt_length_of_isPrefix hp (hrel.xs_lt s))
      (lt_length_of_isPrefix hp hrel.cut_lt)).weaken fun b _ _ ⟨_, hbt, _⟩ => ?_
    rw [hbt, atOrBefore_of_isPrefix hp (hrel.xs_lt s) hrel.cut_lt, hrel.x_le_cut s, hmem s]
  refine ProgSpec.bind_sub (stockTabM_spec (V := V) (q := 0) (op := 1)
      (fun s (b : Bool) _ => b = true ↔ D.cutPos ≤ D.x s) (fun _ _ _ _ _ h => h)
      fun s regsCur hp => ?_) le_rfl (by omega) fun farF regs₂ hp₂ hfar => ?_
  · have hp' := hp₁.trans hp
    refine (cmpChartPosM_spec (lt_length_of_isPrefix hp' hrel.cut_lt)
      (lt_length_of_isPrefix hp' (hrel.xs_lt s))).weaken fun b _ _ ⟨_, hbt, _⟩ => ?_
    rw [hbt, atOrBefore_of_isPrefix hp' hrel.cut_lt (hrel.xs_lt s), hrel.cut_le_x s]
  have hp₀₂ := hp₁.trans hp₂
  -- The thresholds `η₀ b_i` and `q b_i`.
  refine ProgSpec.bind_sub (emitConst_spec (invPowQ k 3160)) le_rfl (by omega)
    fun e0 regs₃ hp₃ ⟨he0, he0v⟩ => ?_
  rw [invPowQ_cast, ← eta0_stock_eq_invPow] at he0v
  have hp₀₃ := hp₀₂.trans hp₃
  refine ProgSpec.bind_sub (stockTabM_spec (V := V) (q := 0) (op := 1)
      (fun i (r : Reg) regs' => r < regs'.length ∧ evalReg regs' r = eta0_stock k * D.b i)
      (fun i r regs₁ regs₂ h ⟨hr, hv⟩ =>
        ⟨lt_length_of_isPrefix h hr, by rw [evalReg_of_isPrefix h hr]; exact hv⟩)
      fun i regsCur hp => ?_) le_rfl (by omega) fun eb regs₄ hp₄ heb => ?_
  · refine (emitMul_spec (lt_length_of_isPrefix hp he0)
      (lt_length_of_isPrefix (hp₀₃.trans hp) (hrel.b_lt i))).weaken
      fun r regs' _ ⟨hr, hv⟩ => ⟨hr, ?_⟩
    rw [hv, evalReg_of_isPrefix hp he0, he0v, evalReg_of_isPrefix (hp₀₃.trans hp) (hrel.b_lt i),
      hrel.b_eq i]
  have hp₀₄ := hp₀₃.trans hp₄
  refine ProgSpec.bind_sub (stockTabM_spec (V := V) (q := 0) (op := 1)
      (fun i (r : Reg) regs' => r < regs'.length ∧ evalReg regs' r = q_stock k * D.b i)
      (fun i r regs₁ regs₂ h ⟨hr, hv⟩ =>
        ⟨lt_length_of_isPrefix h hr, by rw [evalReg_of_isPrefix h hr]; exact hv⟩)
      fun i regsCur hp => ?_) le_rfl (by omega) fun qb regs₅ hp₅ hqb => ?_
  · have hp' := hp₀₄.trans hp
    refine (emitMul_spec (lt_length_of_isPrefix hp' hq)
      (lt_length_of_isPrefix hp' (hrel.b_lt i))).weaken fun r regs' _ ⟨hr, hv⟩ => ⟨hr, ?_⟩
    rw [hv, evalReg_of_isPrefix hp' hq, hq0, evalReg_of_isPrefix hp' (hrel.b_lt i), hrel.b_eq i]
  have hp₀₅ := hp₀₄.trans hp₅
  have hc : ∀ (regsCur : List ℝ), regs <+: regsCur → ∀ i s,
      costRegOf slots i s < regsCur.length ∧
        evalReg regsCur (costRegOf slots i s) = D.c i s := fun regsCur hp i s =>
    ⟨lt_length_of_isPrefix hp (hrel.c_lt i s),
      by rw [evalReg_of_isPrefix hp (hrel.c_lt i s), hrel.c_eq i s]⟩
  -- The near pairs.
  refine ProgSpec.bind_sub (stockTabM_spec (V := V) (q := 0) (op := (N_slots k - 1) * (k * 5))
      (fun s (f : OtherSlot k → Bool) _ => ∀ t, f t = true ↔ D.NearOK s t)
      (fun _ _ _ _ _ h => h) fun s regsCur hp => ?_) le_rfl (by omega)
    fun nearT regs₆ hp₆ hnearT => ?_
  · refine stockTabM_spec (V := V) (q := 0) (op := k * 5)
      (fun t (b : Bool) _ => b = true ↔ D.NearOK s t) (fun _ _ _ _ _ h => h)
      fun t regsCur' hp' => ?_
    have hpc := (hp₀₅.trans hp).trans hp'
    unfold StockData.NearOK
    refine ProgSpec.ite' (fun hb => ?_) (fun hb => ProgSpec.pure_le ?_)
    · rw [Bool.and_eq_true, hnear, hnear] at hb
      refine (anyRowM_spec (fun i => 0 < |D.c i s - D.c i t| ∧
          eta0_stock k * D.b i ≤ |D.c i s - D.c i t|) fun i regsCur'' hp'' => ?_).weaken
        fun b _ _ h => by rw [h]; exact ⟨fun h => ⟨hb.1, hb.2, h⟩, fun h => h.2.2⟩
      have hp₀ := hpc.trans hp''
      have hp₄₀ : regs₄ <+: regsCur'' := (hp₅.trans hp).trans (hp'.trans hp'')
      refine (rowNearM_spec (hc _ hp₀ i s).1 (hc _ hp₀ i t).1
        (lt_length_of_isPrefix hp₄₀ (heb i).1) (lt_length_of_isPrefix hp₀ hz)
        (by rw [evalReg_of_isPrefix hp₀ hz, hz0])).weaken fun b _ _ h => ?_
      rw [h, (hc _ hp₀ i s).2, (hc _ hp₀ i t).2, evalReg_of_isPrefix hp₄₀ (heb i).1, (heb i).2]
    · rw [Bool.and_eq_true, hnear, hnear] at hb
      simp only [Bool.false_eq_true, false_iff]
      exact fun h => hb ⟨h.1, h.2.1⟩
  have hp₀₆ := hp₀₅.trans hp₆
  -- The far pairs.
  refine ProgSpec.bind_sub (stockTabM_spec (V := V) (q := 0) (op := (N_slots k - 1) * (k * 8))
      (fun s (f : OtherSlot k → Bool) _ => ∀ t, f t = true ↔ D.FarOK s t)
      (fun _ _ _ _ _ h => h) fun s regsCur hp => ?_) le_rfl (by omega)
    fun farT regs₇ hp₇ hfarT => ?_
  · refine stockTabM_spec (V := V) (q := 0) (op := k * 8)
      (fun t (b : Bool) _ => b = true ↔ D.FarOK s t) (fun _ _ _ _ _ h => h)
      fun t regsCur' hp' => ?_
    have hpc := (hp₀₆.trans hp).trans hp'
    unfold StockData.FarOK
    refine ProgSpec.ite' (fun hb => ?_) (fun hb => ProgSpec.pure_le ?_)
    · rw [hfar] at hb
      refine (anyRowM_spec (fun i => 0 < |D.c i s - D.m i| ∧
          q_stock k * D.b i ≤ |D.c i s - D.m i| ∧
          (D.c i s - D.m i) * (D.c i t - D.m i) ≤ 0) fun i regsCur'' hp'' => ?_).weaken
        fun b _ _ h => by rw [h]; exact ⟨fun h => ⟨hb, h⟩, fun h => h.2⟩
      have hp₀ := hpc.trans hp''
      have hp₅₀ : regs₅ <+: regsCur'' := (hp₆.trans hp).trans (hp'.trans hp'')
      have hm₀ : o.meds i < regsCur''.length := lt_length_of_isPrefix hp₀ (hrel.m_lt i)
      refine (rowFarM_spec (hc _ hp₀ i s).1 (hc _ hp₀ i t).1 hm₀
        (lt_length_of_isPrefix hp₅₀ (hqb i).1) (lt_length_of_isPrefix hp₀ hz)
        (by rw [evalReg_of_isPrefix hp₀ hz, hz0])).weaken fun b _ _ h => ?_
      rw [h, (hc _ hp₀ i s).2, (hc _ hp₀ i t).2, evalReg_of_isPrefix hp₅₀ (hqb i).1, (hqb i).2,
        evalReg_of_isPrefix hp₀ (hrel.m_lt i), ← hrel.m_eq i]
    · rw [hfar] at hb
      simp only [Bool.false_eq_true, false_iff, not_and]
      exact fun h => absurd h (by simpa using hb)
  have hp₀₇ := hp₀₆.trans hp₇
  -- Whether the cutoff is the start.
  refine ProgSpec.bind_sub (cmpChartPosM_spec (lt_length_of_isPrefix hp₀₇ hrel.cut_lt)
      (lt_length_of_isPrefix hp₀₇ hrel.start_lt)) le_rfl (by omega)
    fun atStart _ _ ⟨_, hat, _⟩ => ProgSpec.pure_le ⟨hnear, hnearT, hfarT, ?_⟩
  rw [hat, atOrBefore_of_isPrefix hp₀₇ hrel.cut_lt hrel.start_lt, hrel.cut_start]

end Step3

/-! ### Assembling the stock -/

section Assembly

variable {k : ℕ}

theorem greedyMatch_congr {m : ℕ} {ok ok' : Fin m → Fin m → Prop} [DecidableRel ok]
    [DecidableRel ok'] (h : ∀ s t, ok s t ↔ ok' s t) (r : ℕ) :
    greedyMatch ok r = greedyMatch ok' r := by
  obtain rfl : ok = ok' := funext fun s => funext fun t => propext (h s t)
  congr

/-- A choice by case. -/
def byCase {α : Type} (c : StockData.StockCase) (a b d : α) : α :=
  match c with
  | .identical => a
  | .comparable => b
  | .fine => d

/-- The greedy near matching, read from the table. -/
def nearMatchOf (o3 : Step3Out k) : List (OtherSlot k × OtherSlot k) :=
  greedyMatch (fun s t => o3.nearT s t = true) k

/-- The greedy far matching, read from the table. -/
def farMatchOf (o3 : Step3Out k) : List (OtherSlot k × OtherSlot k) :=
  greedyMatch (fun s t => o3.farT s t = true) k

/-- The case of the stock. -/
def caseOf (o3 : Step3Out k) : StockData.StockCase :=
  if o3.atStart then .identical
  else if (nearMatchOf o3).length = k then .comparable else .fine

/-- The foreground pairs. -/
def fgOf (o3 : Step3Out k) : List (OtherSlot k × OtherSlot k) :=
  byCase (caseOf o3) [] (nearMatchOf o3) (farMatchOf o3)

/-- The near stock. -/
def nearSetOf (o3 : Step3Out k) : Finset (OtherSlot k) :=
  Finset.univ.filter fun s => o3.nearF s = true

/-- The eligible parents. -/
def parentsOf (o3 : Step3Out k) : Finset (OtherSlot k) :=
  byCase (caseOf o3) (nearSetOf o3) (nearSetOf o3 \ (endpoints (nearMatchOf o3)).toFinset)
    ((nearSetOf o3 \ (endpoints (nearMatchOf o3)).toFinset) \ (endpoints (farMatchOf o3)).toFinset)

/-- The parking of the `N` slots in `1000` layers of one slot per label. -/
def parkOf (hk : 2 ≤ k) (o3 : Step3Out k) (x : Fin 1000 × Fin k) : Fin (N_slots k) :=
  (parkOrder ((fgOf o3).map fun p => (otherToSlot p.1, otherToSlot p.2))
    ((parentsOf o3).map ⟨otherToSlot, otherToSlot_injective⟩) (10 * k)).getD
      (x.2.val + k * x.1.val) ⟨0, by unfold N_slots; omega⟩

lemma foreground_eq_byCase (D : StockData k) :
    D.foreground = byCase D.stockCase [] D.nearMatch D.farMatch := by
  unfold StockData.foreground byCase
  rfl

lemma parents_eq_byCase (D : StockData k) :
    D.parents = byCase D.stockCase D.nearStock (D.nearStock \ (endpoints D.nearMatch).toFinset)
      ((D.nearStock \ (endpoints D.nearMatch).toFinset) \ (endpoints D.farMatch).toFinset) := by
  unfold StockData.parents byCase
  rfl

variable {D : StockData k} {o3 : Step3Out k}

lemma nearMatchOf_eq (h : Step3Facts D o3) : nearMatchOf o3 = D.nearMatch :=
  greedyMatch_congr h.nearT k

lemma farMatchOf_eq (h : Step3Facts D o3) : farMatchOf o3 = D.farMatch :=
  greedyMatch_congr h.farT k

lemma caseOf_eq (h : Step3Facts D o3) : caseOf o3 = D.stockCase := by
  unfold caseOf StockData.stockCase
  rw [nearMatchOf_eq h]
  by_cases hc : D.cutPos = D.start
  · rw [ite_eq_left_iff.mpr (fun h' => absurd hc h'), ite_eq_left_iff.mpr
      (fun h' => absurd (h.atStart.mpr hc) h')]
  · have hb : ¬ o3.atStart = true := fun hb => hc (h.atStart.mp hb)
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' hc), ite_eq_right_iff.mpr
      (fun h' => absurd h' hb)]

lemma fgOf_eq (h : Step3Facts D o3) : fgOf o3 = D.foreground := by
  rw [fgOf, foreground_eq_byCase D, caseOf_eq h, nearMatchOf_eq h, farMatchOf_eq h]

lemma nearSetOf_eq (h : Step3Facts D o3) : nearSetOf o3 = D.nearStock := by
  ext s
  rw [nearSetOf, Finset.mem_filter, h.near s]
  simp

lemma parentsOf_eq (h : Step3Facts D o3) : parentsOf o3 = D.parents := by
  rw [parentsOf, parents_eq_byCase D, caseOf_eq h, nearMatchOf_eq h, farMatchOf_eq h,
    nearSetOf_eq h]

lemma parkOf_eq (hk : 2 ≤ k) (h : Step3Facts D o3) (x : Fin 1000 × Fin k) :
    parkOf hk o3 x = D.layerParking x := by
  have hfg := D.fgSlots_nodup
  have hdisj := D.fgSlots_disjoint
  have hlen := length_parkOrder (10 * k) hfg hdisj
  have hidx : x.2.val + k * x.1.val < (parkOrder D.fgSlots D.parentSlots (10 * k)).length := by
    rw [hlen]
    have h1 := x.2.isLt
    have h2 : k * x.1.val ≤ k * 999 := Nat.mul_le_mul_left k (by omega)
    unfold N_slots
    omega
  rw [StockData.layerParking, parking_eq_getElem hfg hdisj x _ rfl hidx, parkOf, fgOf_eq h,
    parentsOf_eq h]
  exact List.getD_eq_getElem _ _ hidx

end Assembly

/-! ### The common stock -/

/-- A common stock: the slots (with `B` withheld from `W_0`), the prefix `B`, the leftover, the
registers of `v_i(U)`, of the costs `c_{is}` and of `b_i`, the case, the foreground pairs and
the parking of the slots in `1000` layers of one slot per label. -/
structure StockResult (n k : ℕ) where
  slots : List (Chart n)
  bChart : Chart n
  leftover : Chart n
  uReg : Fin k → Reg
  costReg : Fin k → Fin (N_slots k) → Reg
  bReg : Fin k → Reg
  caseTag : StockData.StockCase
  foreground : List (OtherSlot k × OtherSlot k)
  park : Fin 1000 × Fin k → Fin (N_slots k)

/-- The chart of slot `s` (for `s = 0`, the rest of `W_0` after `B`). -/
def StockResult.slot {k : ℕ} (res : StockResult n k) (s : Fin (N_slots k)) : Chart n :=
  res.slots.getD s []

/-- The slot parked for label `r` in layer `ℓ`. -/
def StockResult.layer {k : ℕ} (res : StockResult n k) (ℓ : Fin 1000) (r : Fin k) : Chart n :=
  res.slot (res.park (ℓ, r))

/-- The outcome of Section 4.2: an early split of `U`, or a common stock. -/
inductive StockOutcome (n k : ℕ)
  | earlySplit (piece rest : Chart n)
  | stockBuilt (res : StockResult n k)

/-- The common stock from the results of the three steps. -/
def assembleResult {k : ℕ} (hk : 2 ≤ k) (out : Step1Out n k) (o : Step2Out n k)
    (o3 : Step3Out k) : StockResult n k where
  slots := o.w0Rest :: out.slots.tail.map SlotRec.chart
  bChart := o.bChart
  leftover := out.rest
  uReg := out.uReg
  costReg i s := (out.slots.getD s default).cost i
  bReg := o.bReg
  caseTag := caseOf o3
  foreground := fgOf o3
  park := parkOf hk o3

/-- Everything but `B`: the rest of `W_0`, the other slots and the leftover. -/
def bRestOf {k : ℕ} (o : Step2Out n k) (slots : List (SlotRec n k)) (R : Chart n) : Chart n :=
  o.w0Rest ++ ((slots.tail.map SlotRec.chart).flatten ++ R)

/-- **Finding a common stock** (Section 4.2). -/
def buildCommonStockM {k : ℕ} (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (U : Chart n) :
    ProgM n (StockOutcome n k) := do
  let out ← step1M buyer U
  let thr ← emitConst (invPowQ k 5001)
  let big ← bigTableM thr out.slots
  match firstBig big with
  | some s => pure (.earlySplit (slotPiece out.slots s) (slotRest out.slots out.rest s))
  | none => do
    let o ← step2M hk buyer out.uReg out.slots
    let twoF ← emitConst (2 * invPowQ k 1001)
    let bBig ← stockTabM k fun i => emitLt twoF (o.bReg i)
    if (List.finRange k).any bBig then
      pure (.earlySplit o.bChart (bRestOf o out.slots out.rest))
    else do
      let o3 ← step3M o out.slots (slotPiece out.slots 0)
      pure (.stockBuilt (assembleResult hk out o o3))

section Main

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- How a common stock realizes a `StockData`. -/
structure StockLink (D : StockData k) (res : StockResult n k) (regs : List ℝ) : Prop where
  c_eq : ∀ i s, D.c i s = evalReg regs (res.costReg i (otherToSlot s))
  b_eq : ∀ i, D.b i = evalReg regs (res.bReg i)
  costs_small : CostsSmall D.c
  cost0_small : ∀ i (s : Fin (N_slots k)), (s : ℕ) = 0 →
    0 ≤ evalReg regs (res.costReg i s) ∧ evalReg regs (res.costReg i s) ≤ F_cap k * invPow k 5000
  col_zero : ∀ s, ∃ j, evalReg regs (res.costReg j s) = 0
  b_small : ∀ j, D.b j ≤ 2 * (F_cap k * invPow k 1000)
  case_eq : res.caseTag = D.stockCase
  fg_eq : res.foreground = D.foreground
  park_eq : ∀ x, res.park x = D.layerParking x
  empty_B : res.caseTag = .identical → chartSet regs res.bChart = ∅

/-- A common stock: `B`, the slots and the leftover partition `U`, the registers hold the costs
and the values of `B` in units of the bank, and they realize a `StockData`. -/
structure BuiltPost (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n) (regs : List ℝ)
    (U : Chart n) (res : StockResult n k) (regs' : List ℝ) : Prop where
  slots_length : res.slots.length = N_slots k
  valid : ChartValid regs' V (groupOf buyer) (res.bChart ++ res.slots.flatten ++ res.leftover)
  union_eq : chartSet regs' (res.bChart ++ res.slots.flatten ++ res.leftover) = chartSet regs U
  u_lt : ∀ i, res.uReg i < regs'.length
  u_eq : ∀ i, evalReg regs' (res.uReg i) = (V (buyer i)).val (chartSet regs U)
  cost_lt : ∀ i s, res.costReg i s < regs'.length
  cost_eq : ∀ i (s : OtherSlot k), evalReg regs' (res.costReg i (otherToSlot s)) =
    F_cap k - normVal V buyer regs U regs' (res.slot (otherToSlot s)) i
  cost0_eq : ∀ i (s : Fin (N_slots k)), (s : ℕ) = 0 → evalReg regs' (res.costReg i s) =
    F_cap k - normVal V buyer regs U regs' (res.bChart ++ res.slot s) i
  b_lt : ∀ i, res.bReg i < regs'.length
  b_eq : ∀ i, evalReg regs' (res.bReg i) = normVal V buyer regs U regs' res.bChart i
  stock : ∃ D : StockData k, StockLink D res regs'

/-- The postcondition of `buildCommonStockM`. -/
def OutcomePost (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n) (regs : List ℝ)
    (U : Chart n) : StockOutcome n k → List ℝ → Prop
  | .earlySplit piece rest, regs' => EarlyPost V buyer regs U piece rest regs'
  | .stockBuilt res, regs' => BuiltPost V buyer regs U res regs'

/-- An early split whose two charts have at most `N + 2` more segments in total than `U`. -/
structure EarlyPostLen (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n) (regs : List ℝ)
    (U : Chart n) (piece rest : Chart n) (regs' : List ℝ) : Prop
    extends EarlyPost V buyer regs U piece rest regs' where
  len_sum : piece.length + rest.length ≤ U.length + N_slots k + 2

/-- A common stock with the segment counts of its charts: `B` and every slot have at most
`|U| + 2` segments, the leftover has at most `|U|`, and all of them together have at most `N + 2`
more than `U`. -/
structure BuiltPostLen (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n) (regs : List ℝ)
    (U : Chart n) (res : StockResult n k) (regs' : List ℝ) : Prop
    extends BuiltPost V buyer regs U res regs' where
  bChart_len : res.bChart.length ≤ U.length + 2
  leftover_len : res.leftover.length ≤ U.length
  slot_len : ∀ s : Fin (N_slots k), (res.slot s).length ≤ U.length + 2
  len_sum : res.bChart.length + res.leftover.length + (∑ s : Fin (N_slots k), (res.slot s).length) ≤
    U.length + N_slots k + 2

/-- The postcondition of `buildCommonStockM`, with the segment counts. -/
def OutcomePostLen (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n) (regs : List ℝ)
    (U : Chart n) : StockOutcome n k → List ℝ → Prop
  | .earlySplit piece rest, regs' => EarlyPostLen V buyer regs U piece rest regs'
  | .stockBuilt res, regs' => BuiltPostLen V buyer regs U res regs'

lemma OutcomePostLen.toOutcomePost {buyer : Fin k ↪ Fin n} {regs : List ℝ} {U : Chart n}
    {o : StockOutcome n k} {regs' : List ℝ} (h : OutcomePostLen V buyer regs U o regs') :
    OutcomePost V buyer regs U o regs' := by
  cases o with
  | earlySplit piece rest => exact EarlyPostLen.toEarlyPost h
  | stockBuilt res => exact BuiltPostLen.toBuiltPost h

lemma SlotsInv.mono {buyer : Fin k ↪ Fin n} {u : Fin k → ℝ} {L : ℕ} {regs₀ : List ℝ}
    {U : Chart n} {s : ℕ} {acc : List (SlotRec n k) × Chart n} {regs regs' : List ℝ}
    (h : regs <+: regs') (hi : SlotsInv V buyer u L regs₀ U s acc regs) :
    SlotsInv V buyer u L regs₀ U s acc regs' := by
  have hR := (cv_append_parts hi.valid).2.1
  refine ⟨hi.pre.trans h, hi.length_eq, hi.valid.of_isPrefix h, ?_, hi.rest_len,
    fun i => ?_, fun w hw => (hi.slots_ok w hw).mono h, hi.len_sum⟩
  · rw [hi.valid.chartSet_of_isPrefix h]; exact hi.union_eq
  · rw [hR.chartSet_of_isPrefix h]; exact hi.rest_val i

lemma Step1Post.mono {buyer : Fin k ↪ Fin n} {L : ℕ} {regs : List ℝ} {U : Chart n}
    {out : Step1Out n k} {regs₀ regs₁ : List ℝ} (h : regs₀ <+: regs₁)
    (hp : Step1Post V buyer L regs U out regs₀) : Step1Post V buyer L regs U out regs₁ :=
  ⟨lt_length_of_isPrefix h hp.F_lt, by rw [evalReg_of_isPrefix h hp.F_lt, hp.F_eq],
    fun i => lt_length_of_isPrefix h (hp.u_lt i),
    fun i => by rw [evalReg_of_isPrefix h (hp.u_lt i), hp.u_eq i], hp.inv.mono h⟩

lemma flatten_map_chart_eq {slots : List (SlotRec n k)} (hne : slots ≠ []) :
    (slots.map SlotRec.chart).flatten =
      slotPiece slots 0 ++ (slots.tail.map SlotRec.chart).flatten := by
  cases slots with
  | nil => exact absurd rfl hne
  | cons w ws => simp [slotPiece]

/-- After Step 2, `B`, the rest of `W_0`, the other slots and the leftover partition `U`. -/
lemma partition_after_step2 (hk : 1 ≤ k) {buyer : Fin k ↪ Fin n} {L : ℕ}
    {regs regs₀ regs₃ : List ℝ} {U : Chart n} {out : Step1Out n k} {o : Step2Out n k}
    (hpost : Step1Post V buyer L regs U out regs₀)
    (h2 : Step2Post V buyer regs U regs₀ out o regs₃) :
    ChartValid regs₃ V (groupOf buyer)
        (o.bChart ++ (o.w0Rest ++ ((out.slots.tail.map SlotRec.chart).flatten ++ out.rest))) ∧
      chartSet regs₃
        (o.bChart ++ (o.w0Rest ++ ((out.slots.tail.map SlotRec.chart).flatten ++ out.rest))) =
        chartSet regs U := by
  have hne : out.slots ≠ [] := by
    intro h
    have := hpost.inv.length_eq
    rw [h] at this
    simp [N_slots] at this
    omega
  have hv := hpost.inv.valid
  have hu := hpost.inv.union_eq
  rw [flatten_map_chart_eq hne, List.append_assoc] at hv hu
  obtain ⟨hW, hT, hd, hun⟩ := cv_append_parts hv
  have hBW := h2.split_valid
  have hT₃ := hT.of_isPrefix h2.pre
  have hd₃ : Disjoint (chartSet regs₃ (o.bChart ++ o.w0Rest))
      (chartSet regs₃ ((out.slots.tail.map SlotRec.chart).flatten ++ out.rest)) := by
    rw [h2.split_eq, hT.chartSet_of_isPrefix h2.pre]; exact hd
  refine ⟨by rw [← List.append_assoc]; exact hBW.append hT₃ hd₃, ?_⟩
  rw [← List.append_assoc, chartSet_append, h2.split_eq, hT.chartSet_of_isPrefix h2.pre, hun, hu]


lemma tail_map_chart_getD (slots : List (SlotRec n k)) (s : ℕ) :
    (slots.tail.map SlotRec.chart).getD s [] = (slots.getD (s + 1) default).chart := by
  cases slots with
  | nil => rfl
  | cons w ws => exact List.getD_map ws default SlotRec.chart

lemma Step1Post.slots_ne_nil (hk : 1 ≤ k) {buyer : Fin k ↪ Fin n} {L : ℕ} {regs regs₀ : List ℝ}
    {U : Chart n} {out : Step1Out n k} (hpost : Step1Post V buyer L regs U out regs₀) :
    out.slots ≠ [] := by
  intro h
  have hl : out.slots.length = N_slots k := hpost.inv.length_eq
  rw [h, List.length_nil, N_slots] at hl
  omega

/-- After Step 1, the slots and the leftover have at most `N` more segments in total than `U`. -/
lemma Step1Post.len_sum {buyer : Fin k ↪ Fin n} {L : ℕ} {regs regs₀ : List ℝ} {U : Chart n}
    {out : Step1Out n k} (hpost : Step1Post V buyer L regs U out regs₀) :
    (out.slots.map SlotRec.chart).flatten.length + out.rest.length ≤ U.length + N_slots k := by
  have h : (out.slots.map fun w => w.chart.length).sum + out.rest.length ≤
      U.length + out.slots.length := hpost.inv.len_sum
  have hl : out.slots.length = N_slots k := hpost.inv.length_eq
  rw [length_flatten_map]
  omega

/-- The early split at slot `s` has at most `N` more segments in total than `U`. -/
lemma Step1Post.slotSplit_len_sum {buyer : Fin k ↪ Fin n} {L : ℕ} {regs regs₀ : List ℝ}
    {U : Chart n} {out : Step1Out n k} (hpost : Step1Post V buyer L regs U out regs₀)
    (s : Fin (N_slots k)) :
    (slotPiece out.slots s).length + (slotRest out.slots out.rest s).length ≤
      U.length + N_slots k := by
  have hl : out.slots.length = N_slots k := hpost.inv.length_eq
  have hs : (s : ℕ) < (out.slots.map SlotRec.chart).length := by
    rw [List.length_map, hl]; exact s.isLt
  have hpiece : slotPiece out.slots s = (out.slots.map SlotRec.chart)[(s : ℕ)] := by
    rw [slotPiece, List.getD_eq_getElem _ _ (by rw [hl]; exact s.isLt), List.getElem_map]
  have hrest : slotRest out.slots out.rest s =
      ((out.slots.map SlotRec.chart).eraseIdx s).flatten ++ out.rest := by
    rw [slotRest, List.eraseIdx_map]
  have hperm := (flatten_append_perm_eraseIdx (out.slots.map SlotRec.chart) out.rest hs).length_eq
  rw [← hpiece, ← hrest, List.length_append, List.length_append] at hperm
  have := hpost.len_sum
  omega

/-- The early split on `B` has at most `N + 1` more segments in total than `U`. -/
lemma Step1Post.bSplit_len_sum (hk : 1 ≤ k) {buyer : Fin k ↪ Fin n} {L : ℕ}
    {regs regs₀ : List ℝ} {U : Chart n} {out : Step1Out n k}
    (hpost : Step1Post V buyer L regs U out regs₀) {o : Step2Out n k}
    (h2 : o.bChart.length + o.w0Rest.length ≤ (slotPiece out.slots 0).length + 1) :
    o.bChart.length + (bRestOf o out.slots out.rest).length ≤ U.length + N_slots k + 1 := by
  have hfl := congrArg List.length (flatten_map_chart_eq (hpost.slots_ne_nil hk))
  rw [List.length_append] at hfl
  have := hpost.len_sum
  rw [bRestOf, List.length_append, List.length_append]
  omega

/-- The segment counts of the common stock: `B` and every slot have at most `|U| + 2` segments,
the leftover has at most `|U|`, and all of them together have at most `N + 1` more than `U`. -/
lemma Step1Post.built_lens (hk : 2 ≤ k) {buyer : Fin k ↪ Fin n} {regs regs₀ : List ℝ}
    {U : Chart n} {out : Step1Out n k} (hpost : Step1Post V buyer U.length regs U out regs₀)
    {o : Step2Out n k}
    (h2 : o.bChart.length + o.w0Rest.length ≤ (slotPiece out.slots 0).length + 1)
    (o3 : Step3Out k) :
    (assembleResult hk out o o3).bChart.length ≤ U.length + 2 ∧
      (assembleResult hk out o o3).leftover.length ≤ U.length ∧
      (∀ s : Fin (N_slots k), ((assembleResult hk out o o3).slot s).length ≤ U.length + 2) ∧
      (assembleResult hk out o o3).bChart.length + (assembleResult hk out o o3).leftover.length +
        (∑ s : Fin (N_slots k), ((assembleResult hk out o o3).slot s).length) ≤
          U.length + N_slots k + 1 := by
  have hk1 : 1 ≤ k := by omega
  have hN : 0 < N_slots k := by unfold N_slots; omega
  have hl : out.slots.length = N_slots k := hpost.inv.length_eq
  have hW0 : (slotPiece out.slots 0).length ≤ U.length + 1 := (hpost.slotOK ⟨0, hN⟩).length_le
  have hall : ∀ c ∈ o.w0Rest :: out.slots.tail.map SlotRec.chart, c.length ≤ U.length + 2 := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      have := (hpost.inv.slots_ok w (List.mem_of_mem_tail hw)).length_le
      omega
  refine ⟨show o.bChart.length ≤ U.length + 2 by omega, hpost.inv.rest_len, fun s => ?_, ?_⟩
  · show ((o.w0Rest :: out.slots.tail.map SlotRec.chart).getD s []).length ≤ _
    by_cases hs : (s : ℕ) < (o.w0Rest :: out.slots.tail.map SlotRec.chart).length
    · rw [List.getD_eq_getElem _ _ hs]
      exact hall _ (List.getElem_mem hs)
    · rw [List.getD_eq_default _ _ (not_lt.mp hs)]
      simp
  · have hlen : (o.w0Rest :: out.slots.tail.map SlotRec.chart).length = N_slots k := by
      simp only [List.length_cons, List.length_map, List.length_tail, hl]
      omega
    have hsum : ∑ s : Fin (N_slots k), ((assembleResult hk out o o3).slot s).length =
        o.w0Rest.length + (out.slots.tail.map SlotRec.chart).flatten.length := by
      show ∑ s : Fin (N_slots k),
        ((o.w0Rest :: out.slots.tail.map SlotRec.chart).getD s []).length = _
      rw [sum_fin_getD_length _ hlen, List.map_cons, List.sum_cons, List.length_flatten]
    have hfl := congrArg List.length (flatten_map_chart_eq (hpost.slots_ne_nil hk1))
    rw [List.length_append] at hfl
    have := hpost.len_sum
    show o.bChart.length + out.rest.length + _ ≤ _
    rw [hsum]
    omega

/-- The query budget of `buildCommonStockM`. -/
def stockQ (k : ℕ) : ℕ := N_slots k * (2 * k) + ((N_slots k - 1) * (k * 1) + k)

/-- The operation budget of `buildCommonStockM` for a bank chart of length `L`. -/
def stockOps (k L : ℕ) : ℕ :=
  (1 + k * (L + 1) + k + N_slots k * (7 * (k * L) + 17 * k + 10)) + 1 + N_slots k * (k * 1) +
  (1 + 1 + k * (N_slots k - 1) ^ 2 + (N_slots k - 1) * (k * (6 * L + 22)) +
    (N_slots k - 1) * k + (N_slots k - 1) * (N_slots k - 1) + (2 * k + 10) + k * (L + 4)) +
  1 + k * 1 +
  ((N_slots k - 1) * 1 + (N_slots k - 1) * 1 + 1 + k * 1 + k * 1 +
    (N_slots k - 1) * ((N_slots k - 1) * (k * 5)) +
    (N_slots k - 1) * ((N_slots k - 1) * (k * 8)) + 1)

/-- **Finding a common stock** (Section 4.2), with the segment counts. This is
`buildCommonStockM_spec`, and the charts it returns have at most `N + 2` more segments in total
than `U` (`EarlyPostLen.len_sum`, `BuiltPostLen.len_sum`), since each of the `N` slots and the
split of `W_0` into `B` and the rest add at most one segment. -/
theorem buildCommonStockM_spec_len_sum (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) {regs : List ℝ}
    {U : Chart n} (hU : ChartValid regs V (groupOf buyer) U)
    (hu : ∀ i, 0 < (V (buyer i)).val (chartSet regs U)) :
    ProgSpec (buildCommonStockM hk buyer U) V regs (stockQ k) (stockOps k U.length)
      (OutcomePostLen V buyer regs U) := by
  have hk1 : 1 ≤ k := by omega
  unfold buildCommonStockM stockQ stockOps
  refine ProgSpec.bind_sub (step1M_spec buyer U.length hk1 hU le_rfl hu) (by omega) (by omega)
    fun out regs₀ _ hpost => ?_
  refine ProgSpec.bind_sub (emitConst_spec (invPowQ k 5001)) (Nat.zero_le _) (by omega)
    fun thr regs₁ hp₁ ⟨hthr, hthrv⟩ => ?_
  rw [invPowQ_cast] at hthrv
  have hpost₁ := hpost.mono hp₁
  refine ProgSpec.bind_sub (bigTableM_spec hthr fun s i => (hpost₁.slotOK s).cost_lt i)
    (Nat.zero_le _) (by omega) fun big regs₂ hp₂ hbig => ?_
  have hpost₂ := hpost₁.mono hp₂
  have hcostv : ∀ (s : Fin (N_slots k)) i, evalReg regs₂ ((out.slots.getD s default).cost i) =
      evalReg regs₁ ((out.slots.getD s default).cost i) :=
    fun s i => evalReg_of_isPrefix hp₂ ((hpost₁.slotOK s).cost_lt i)
  split
  · -- A slot with a large cost.
    rename_i s hs
    refine ProgSpec.pure_le ⟨?_, by have := hpost₂.slotSplit_len_sum s; omega⟩
    have hany := List.find?_some hs
    rw [List.any_eq_true] at hany
    obtain ⟨i, _, hi⟩ := hany
    rw [hbig s i, hthrv] at hi
    exact earlyPost_of_slot buyer U.length hk1 hpost₂ hu (by rw [hcostv]; exact hi)
  rename_i hs
  have hsmall : ∀ (s : Fin (N_slots k)) i,
      evalReg regs₂ ((out.slots.getD s default).cost i) ≤ invPow k 5001 := by
    intro s i
    rw [firstBig, List.find?_eq_none] at hs
    have h := hs s (List.mem_finRange s)
    rw [List.any_eq_true] at h
    rw [hcostv, ← hthrv]
    by_contra hlt
    exact h ⟨i, List.mem_finRange i, (hbig s i).mpr (lt_of_not_ge hlt)⟩
  -- Step 2.
  refine ProgSpec.bind_sub (step2M_spec_len_sum hk buyer U.length hpost₂ hu hsmall) (by omega)
    (by omega) fun o regs₃ hp₃ ⟨h2, h2len⟩ => ?_
  obtain ⟨D, hrel⟩ := h2.rel
  have hB₃ := (cv_append_parts h2.split_valid).1
  refine ProgSpec.bind_sub (emitConst_spec (2 * invPowQ k 1001)) (Nat.zero_le _) (by omega)
    fun twoF regs₄ hp₄ ⟨htw, htwv⟩ => ?_
  have htwv' : evalReg regs₄ twoF = 2 * (F_cap k * invPow k 1000) := by
    rw [htwv, Rat.cast_mul, invPowQ_cast, F_mul_invPow (by norm_num : 1000 + 1 = 1001)]
    norm_num
  have hrel₄ := hrel.mono hp₄ hB₃
  refine ProgSpec.bind_sub (stockTabM_spec (V := V) (q := 0) (op := 1)
      (fun i (b : Bool) _ => b = true ↔ 2 * (F_cap k * invPow k 1000) < D.b i)
      (fun _ _ _ _ _ h => h) fun i regsCur hp => ?_) (Nat.zero_le _) (by omega)
    fun bBig regs₅ hp₅ hbBig => ?_
  · refine (emitLt_spec (lt_length_of_isPrefix hp htw)
      (lt_length_of_isPrefix hp (hrel₄.b_lt i))).weaken fun b _ _ ⟨_, hbt, _⟩ => ?_
    rw [hbt, evalReg_of_isPrefix hp htw, htwv', evalReg_of_isPrefix hp (hrel₄.b_lt i),
      ← hrel₄.b_eq i]
  have hp₃₅ := hp₄.trans hp₅
  have hpart := partition_after_step2 hk1 hpost₂ h2
  have hbn : ∀ (regs' : List ℝ), regs₃ <+: regs' → ∀ i,
      normVal V buyer regs U regs' o.bChart i = D.b i := by
    intro regs' h i
    rw [hrel.b_eq i, h2.b_norm i, normVal, normVal, hB₃.chartSet_of_isPrefix h]
  refine ProgSpec.ite' (fun hB => ProgSpec.pure_le ?_) (fun hB => ?_)
  · -- The prefix `B` gives a split.
    rw [List.any_eq_true] at hB
    obtain ⟨j, _, hj⟩ := hB
    have hj' := (hbBig j).mp hj
    have hcut : D.start < D.cutPos := by
      rcases lt_or_eq_of_le D.start_le_cut with h | h
      · exact h
      · exfalso
        rw [D.identical_b_zero h.symm j] at hj'
        have := F_cap_pos hk1
        have := invPow_pos hk1 1000
        nlinarith
    obtain ⟨a, a', hab, _⟩ := D.split_on_B hrel.costs_small hcut hj'
    obtain ⟨h₁, h₂, h₃, h₄⟩ := earlyParts (U := U) (regs := regs) (hpart.1.of_isPrefix hp₃₅)
      (by rw [hpart.1.chartSet_of_isPrefix hp₃₅]; exact hpart.2)
    refine ⟨⟨h₁, h₂, h₃, h₄, a, a', ?_⟩, by have := hpost₂.bSplit_len_sum hk1 h2len; omega⟩
    rw [hbn _ hp₃₅, hbn _ hp₃₅]
    have h1001 : invPow k 5001 ≤ F_cap k * invPow k 1000 := by
      rw [F_mul_invPow (by norm_num : 1000 + 1 = 1001)]
      exact invPow_anti hk1 (by norm_num)
    linarith
  -- Step 3.
  have hrel₅ := hrel.mono hp₃₅ hB₃
  refine ProgSpec.bind_sub (step3M_spec hrel₅ (lt_length_of_isPrefix hp₃₅ h2.z_lt)
      (by rw [evalReg_of_isPrefix hp₃₅ h2.z_lt, h2.z_eq]) (lt_length_of_isPrefix hp₃₅ h2.q_lt)
      (by rw [evalReg_of_isPrefix hp₃₅ h2.q_lt, h2.q_eq])) (Nat.zero_le _) (by omega)
    fun o3 regs₆ hp₆ h3 => ProgSpec.pure_le ?_
  have hp₃₆ := hp₃₅.trans hp₆
  have hp₂₆ := hp₃.trans hp₃₆
  have hrel₆ := hrel.mono hp₃₆ hB₃
  have hN : 0 < N_slots k := by unfold N_slots; omega
  have hlenS := hpost₂.inv.length_eq
  have heq : o.bChart ++ (o.w0Rest :: out.slots.tail.map SlotRec.chart).flatten ++ out.rest =
      o.bChart ++ (o.w0Rest ++ ((out.slots.tail.map SlotRec.chart).flatten ++ out.rest)) := by
    simp
  have hslot : ∀ s : OtherSlot k,
      (assembleResult hk out o o3).slot (otherToSlot s) =
        (out.slots.getD (otherToSlot s) default).chart := by
    intro s
    show (o.w0Rest :: out.slots.tail.map SlotRec.chart).getD (s.val + 1) [] = _
    rw [List.getD_cons_succ, tail_map_chart_getD]
    rfl
  have hslot0 : ∀ s : Fin (N_slots k), (s : ℕ) = 0 →
      (assembleResult hk out o o3).slot s = o.w0Rest := by
    intro s hs0
    show (o.w0Rest :: out.slots.tail.map SlotRec.chart).getD s.val [] = _
    rw [hs0, List.getD_cons_zero]
  have hnot : ∀ j, ¬ bBig j = true := by
    intro j hj
    exact hB ((List.any_eq_true).mpr ⟨j, List.mem_finRange j, hj⟩)
  obtain ⟨hBl, hll, hsl, hsum⟩ := hpost₂.built_lens hk h2len o3
  refine ⟨?_, hBl, hll, hsl, by omega⟩
  refine ⟨?_, ?_, ?_, fun i => lt_length_of_isPrefix hp₂₆ (hpost₂.u_lt i),
    fun i => by show evalReg regs₆ (out.uReg i) = _; rw [evalReg_of_isPrefix hp₂₆ (hpost₂.u_lt i),
      hpost₂.u_eq i],
    fun i s => lt_length_of_isPrefix hp₂₆ ((hpost₂.slotOK s).cost_lt i), fun i s => ?_,
    fun i s hs0 => ?_, fun i => lt_length_of_isPrefix hp₃₆ (hrel.b_lt i), fun i => ?_, D, ?_⟩
  · show (o.w0Rest :: out.slots.tail.map SlotRec.chart).length = N_slots k
    simp only [List.length_cons, List.length_map, List.length_tail, hlenS]
    omega
  · show ChartValid regs₆ V (groupOf buyer)
      (o.bChart ++ (o.w0Rest :: out.slots.tail.map SlotRec.chart).flatten ++ out.rest)
    rw [heq]; exact hpart.1.of_isPrefix hp₃₆
  · show chartSet regs₆
      (o.bChart ++ (o.w0Rest :: out.slots.tail.map SlotRec.chart).flatten ++ out.rest) = _
    rw [heq, hpart.1.chartSet_of_isPrefix hp₃₆]; exact hpart.2
  · have hw := hpost₂.slotOK (otherToSlot s)
    show evalReg regs₆ ((out.slots.getD (otherToSlot s) default).cost i) = _
    rw [hslot, evalReg_of_isPrefix hp₂₆ (hw.cost_lt i), hw.cost_eq i, normVal,
      hw.valid.chartSet_of_isPrefix hp₂₆]
  · have hs : s = ⟨0, hN⟩ := Fin.ext hs0
    subst hs
    have hw := hpost₂.slotOK ⟨0, hN⟩
    show evalReg regs₆ ((out.slots.getD 0 default).cost i) = F_cap k -
      normVal V buyer regs U regs₆ (o.bChart ++ (assembleResult hk out o o3).slot ⟨0, hN⟩) i
    rw [hslot0 _ rfl, evalReg_of_isPrefix hp₂₆ (hw.cost_lt i), hw.cost_eq i, normVal,
      h2.split_valid.chartSet_of_isPrefix hp₃₆, h2.split_eq]
    rfl
  · show evalReg regs₆ (o.bReg i) = normVal V buyer regs U regs₆ o.bChart i
    rw [evalReg_of_isPrefix hp₃₆ (hrel.b_lt i), h2.b_norm i, normVal, normVal,
      hB₃.chartSet_of_isPrefix hp₃₆]
  · refine ⟨fun i s => hrel₆.c_eq i s, fun i => hrel₆.b_eq i, hrel.costs_small,
      fun i s hs0 => ?_, fun s => ?_, fun j => ?_, caseOf_eq h3, fgOf_eq h3, parkOf_eq hk h3,
      fun hid => ?_⟩
    · have hw := hpost₂.slotOK s
      show 0 ≤ evalReg regs₆ ((out.slots.getD s default).cost i) ∧
        evalReg regs₆ ((out.slots.getD s default).cost i) ≤ F_cap k * invPow k 5000
      rw [evalReg_of_isPrefix hp₂₆ (hw.cost_lt i), F_mul_invPow (by norm_num : 5000 + 1 = 5001)]
      exact ⟨hw.cost_nonneg hu i, hsmall s i⟩
    · have hw := hpost₂.slotOK s
      obtain ⟨j, hj⟩ := hw.eq_F
      refine ⟨j, ?_⟩
      show evalReg regs₆ ((out.slots.getD s default).cost j) = 0
      rw [evalReg_of_isPrefix hp₂₆ (hw.cost_lt j), hw.cost_eq j, hj, mul_div_assoc,
        div_self (hu j).ne', mul_one, sub_self]
    · by_contra hlt
      exact hnot j ((hbBig j).mpr (lt_of_not_ge hlt))
    · have hc : D.stockCase = .identical := by rw [← caseOf_eq h3]; exact hid
      have hcut : D.cutPos = D.start := by
        rcases D.stockCase_cases with ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact h
        · rw [hc] at h; cases h
        · rw [hc] at h; cases h
      exact hrel₆.empty_of_start hcut

/-- **Finding a common stock** (Section 4.2). For an active group of `k ≥ 2` buyers who all
value the bank `U` positively, `buildCommonStockM` either returns an early split of `U` (a slot
with a large cost, or the prefix `B`, whose values in units of the bank have range above
`N^{-5001}`), or a common stock that realizes a `StockData` of `CommonStockMath`. It uses at most
`stockQ k` queries and `stockOps k |U|` operations. -/
theorem buildCommonStockM_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) {regs : List ℝ}
    {U : Chart n} (hU : ChartValid regs V (groupOf buyer) U)
    (hu : ∀ i, 0 < (V (buyer i)).val (chartSet regs U)) :
    ProgSpec (buildCommonStockM hk buyer U) V regs (stockQ k) (stockOps k U.length)
      (OutcomePost V buyer regs U) :=
  (buildCommonStockM_spec_len_sum hk buyer hU hu).weaken fun _ _ _ h => h.toOutcomePost

end Main

/-! ### Budgets -/

section Budgets

/-- The query constant: at most `3001 k²` queries. -/
def C_stock_q : ℕ := 3001

/-- The operation constant: at most `2 · 10⁷ k⁵` operations for a bank chart of at most `k³`
segments. -/
def C_stock_a : ℕ := 20000000

theorem stockQ_le {k : ℕ} : stockQ k ≤ C_stock_q * k ^ 2 := by
  unfold stockQ C_stock_q N_slots
  have h1 : (1000 * k - 1) * (k * 1) ≤ 1000 * k * k :=
    Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
  have h2 : k ≤ k ^ 2 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · nlinarith
  nlinarith

theorem stockOps_le {k L : ℕ} (hk : 1 ≤ k) (hL : L ≤ k ^ 3) :
    stockOps k L ≤ C_stock_a * k ^ 5 := by
  unfold stockOps C_stock_a
  have hN : N_slots k = 1000 * k := rfl
  have hN1 : N_slots k - 1 ≤ 1000 * k := by omega
  have p1 : 1 ≤ k ^ 5 := Nat.one_le_pow _ _ hk
  have p2 : k ≤ k ^ 5 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
  have p3 : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
  have p4 : k ^ 3 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
  have p5 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
  have hkL : k * L ≤ k ^ 4 := by
    calc k * L ≤ k * k ^ 3 := Nat.mul_le_mul_left _ hL
      _ = k ^ 4 := by ring
  have hkkL : k * (k * L) ≤ k ^ 5 := by
    calc k * (k * L) ≤ k * k ^ 4 := Nat.mul_le_mul_left _ hkL
      _ = k ^ 5 := by ring
  have t1 : k * (L + 1) ≤ k ^ 5 + k := by nlinarith
  have t2 : N_slots k * (7 * (k * L) + 17 * k + 10) ≤
      7000 * k ^ 5 + 17000 * k ^ 2 + 10000 * k := by
    rw [hN]; nlinarith
  have t3 : N_slots k * (k * 1) ≤ 1000 * k ^ 2 := by rw [hN]; nlinarith
  have t4 : k * (N_slots k - 1) ^ 2 ≤ 1000000 * k ^ 3 := by
    calc k * (N_slots k - 1) ^ 2 ≤ k * (1000 * k) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN1 2)
      _ = 1000000 * k ^ 3 := by ring
  have t5 : (N_slots k - 1) * (k * (6 * L + 22)) ≤ 6000 * k ^ 5 + 22000 * k ^ 2 := by
    calc (N_slots k - 1) * (k * (6 * L + 22)) ≤ 1000 * k * (k * (6 * L + 22)) :=
          Nat.mul_le_mul_right _ hN1
      _ ≤ 6000 * k ^ 5 + 22000 * k ^ 2 := by nlinarith
  have t6 : (N_slots k - 1) * k ≤ 1000 * k ^ 2 := by
    calc (N_slots k - 1) * k ≤ 1000 * k * k := Nat.mul_le_mul_right _ hN1
      _ = 1000 * k ^ 2 := by ring
  have t7 : (N_slots k - 1) * (N_slots k - 1) ≤ 1000000 * k ^ 2 := by
    calc (N_slots k - 1) * (N_slots k - 1) ≤ 1000 * k * (1000 * k) := Nat.mul_le_mul hN1 hN1
      _ = 1000000 * k ^ 2 := by ring
  have t8 : k * (L + 4) ≤ k ^ 5 + 4 * k := by nlinarith
  have t9 : (N_slots k - 1) * ((N_slots k - 1) * (k * 5)) ≤ 5000000 * k ^ 3 := by
    calc (N_slots k - 1) * ((N_slots k - 1) * (k * 5)) ≤ 1000 * k * (1000 * k * (k * 5)) :=
          Nat.mul_le_mul hN1 (Nat.mul_le_mul_right _ hN1)
      _ = 5000000 * k ^ 3 := by ring
  have t10 : (N_slots k - 1) * ((N_slots k - 1) * (k * 8)) ≤ 8000000 * k ^ 3 := by
    calc (N_slots k - 1) * ((N_slots k - 1) * (k * 8)) ≤ 1000 * k * (1000 * k * (k * 8)) :=
          Nat.mul_le_mul hN1 (Nat.mul_le_mul_right _ hN1)
      _ = 8000000 * k ^ 3 := by ring
  omega

end Budgets

section MainBounds

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- **Finding a common stock** within `C_stock_q k²` queries and `C_stock_a k⁵` operations, for
a bank chart of at most `k³` segments. -/
theorem buildCommonStockM_spec_bounds (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) {regs : List ℝ}
    {U : Chart n} (hU : ChartValid regs V (groupOf buyer) U)
    (hu : ∀ i, 0 < (V (buyer i)).val (chartSet regs U)) (hL : U.length ≤ k ^ 3) :
    ProgSpec (buildCommonStockM hk buyer U) V regs (C_stock_q * k ^ 2) (C_stock_a * k ^ 5)
      (OutcomePost V buyer regs U) :=
  (buildCommonStockM_spec hk buyer hU hu).mono stockQ_le (stockOps_le (by omega) hL)
    fun _ _ _ h => h

end MainBounds

/-! ### What the common stock provides -/

section Facts

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The diameter factor `e` of each case: `0`, `2q` or `η₀`. -/
noncomputable def eOfCase (k : ℕ) : StockData.StockCase → ℝ
  | .identical => 0
  | .comparable => 2 * q_stock k
  | .fine => eta0_stock k

lemma eFactor_eq_eOfCase (D : StockData k) : D.eFactor = eOfCase k D.stockCase := by
  unfold StockData.eFactor eOfCase
  rfl

/-- **The common stock.** A common stock realizes a `StockData` `D`, and:
* the diameter factor is `e = 0`, `2q` or `η₀` by case;
* in the identical case, `B` is empty and every `b_i` is `0`;
* the ten dedicated layers after the foreground layers hold eligible parents, each worth between
  `F - F N^{-5000}` and `F` in units of the bank, and any two of them differ by at most `e b_i` in
  row `i`;
* when the foreground is present, layers `0` and `1` hold the two slots of the foreground pair of
  each label;
* the two slots of a foreground pair take both weak signs in their cost differences. -/
theorem BuiltPost.stock_facts {buyer : Fin k ↪ Fin n} {regs regs' : List ℝ}
    {U : Chart n} {res : StockResult n k} (hb : BuiltPost V buyer regs U res regs') :
    ∃ D : StockData k, StockLink D res regs' ∧
      D.eFactor = eOfCase k res.caseTag ∧
      (res.caseTag = .identical → chartSet regs' res.bChart = ∅ ∧ ∀ i, D.b i = 0) ∧
      (∀ (ℓ : Fin 1000) (r : Fin k), D.fgLayers ≤ ℓ.val → ℓ.val < D.fgLayers + 10 →
        (∃ s ∈ D.parents, res.park (ℓ, r) = otherToSlot s) ∧
        ∀ i, F_cap k - F_cap k * invPow k 5000 ≤ normVal V buyer regs U regs' (res.layer ℓ r) i ∧
          normVal V buyer regs U regs' (res.layer ℓ r) i ≤ F_cap k) ∧
      (∀ (ℓ ℓ' : Fin 1000) (r r' : Fin k), D.fgLayers ≤ ℓ.val → ℓ.val < D.fgLayers + 10 →
        D.fgLayers ≤ ℓ'.val → ℓ'.val < D.fgLayers + 10 → ∀ i,
          |normVal V buyer regs U regs' (res.layer ℓ r) i -
            normVal V buyer regs U regs' (res.layer ℓ' r') i| ≤ D.eFactor * D.b i) ∧
      (∀ (h : D.foreground.length = k) (r : Fin k),
        res.park (0, r) = otherToSlot (D.foreground[r.val]'(by rw [h]; exact r.isLt)).1 ∧
          res.park (1, r) = otherToSlot (D.foreground[r.val]'(by rw [h]; exact r.isLt)).2) ∧
      (∀ p ∈ D.foreground, ∀ w : Fin k → ℝ, (∀ i, 0 ≤ w i) →
        Finset.univ.sup' D.univ_nonempty (fun i => w i * |D.c i p.2 - D.c i p.1|) ≤
          Finset.univ.sup' D.univ_nonempty (fun i => w i * (D.c i p.2 - D.c i p.1)) -
            Finset.univ.inf' D.univ_nonempty (fun i => w i * (D.c i p.2 - D.c i p.1))) := by
  obtain ⟨D, hl⟩ := hb.stock
  have hpark := D.layerParking_spec
  -- A dedicated layer holds a parent whose normalized value is `F - c_{is}`.
  have hded : ∀ (ℓ : Fin 1000) (r : Fin k), D.fgLayers ≤ ℓ.val → ℓ.val < D.fgLayers + 10 →
      ∃ s ∈ D.parents, res.park (ℓ, r) = otherToSlot s ∧
        ∀ i, normVal V buyer regs U regs' (res.layer ℓ r) i = F_cap k - D.c i s := by
    intro ℓ r h₁ h₂
    obtain ⟨s, hs, hps⟩ := hpark.2.1 ℓ r h₁ h₂
    refine ⟨s, hs, by rw [hl.park_eq]; exact hps, fun i => ?_⟩
    rw [hl.c_eq i s, hb.cost_eq i s, StockResult.layer, hl.park_eq, hps]
    ring
  refine ⟨D, hl, by rw [hl.case_eq]; exact eFactor_eq_eOfCase D, fun hid => ?_,
    fun ℓ r h₁ h₂ => ?_, fun ℓ ℓ' r r' h₁ h₂ h₁' h₂' i => ?_, fun h r => ?_,
    fun p hp w hw => ?_⟩
  · rw [hl.case_eq] at hid
    exact ⟨hl.empty_B (by rw [hl.case_eq]; exact hid), (D.identical_spec hid).2.2.2⟩
  · obtain ⟨s, hs, hps, hv⟩ := hded ℓ r h₁ h₂
    refine ⟨⟨s, hs, hps⟩, fun i => ?_⟩
    rw [hv i]
    have := hl.costs_small i s
    constructor <;> linarith [this.1, this.2]
  · obtain ⟨s, hs, _, hv⟩ := hded ℓ r h₁ h₂
    obtain ⟨s', hs', _, hv'⟩ := hded ℓ' r' h₁' h₂'
    rw [hv i, hv' i, sub_sub_sub_cancel_left, abs_sub_comm]
    exact D.parents_diam hs hs' i
  · rw [hl.park_eq, hl.park_eq]
    exact hpark.1 h r
  · have hzero : ∀ t : OtherSlot k, ∃ j, D.c j t = 0 := by
      intro t
      obtain ⟨j, hj⟩ := hl.col_zero (otherToSlot t)
      exact ⟨j, by rw [hl.c_eq j t, hj]⟩
    exact both_weak_signs_costs D.univ_nonempty (fun i => D.c i p.1) (fun i => D.c i p.2)
      (fun i => (hl.costs_small i p.1).1) (fun i => (hl.costs_small i p.2).1) (hzero p.1)
      (hzero p.2) w hw

end Facts

end LeanAlmostCubic.Section4
