import LeanAlmostCubic.ProgM
import LeanAlmostCubic.Section1.Charts

/-!
# Section 1: Chart queries as programs

This file drives the charts of `Section1/Charts.lean` from `ProgM` programs, following the query
conventions of Section 1 of `good_docs/near_cubic.tex` (lines 64–72). Every program comes with a
`ProgSpec`.

* `totalChartValM`: the recorded total value `P_m` of a chart for one buyer, by additions only.
* `markChartAtTargetM`: a mark of value `t` for buyer `i`, without splitting the chart. It scans
  the prefix sums `P_0 = 0, P_1, …, P_m`. A boundary target `t = P_q` uses a recorded endpoint and
  no query (`markChartAtTargetM_spec_boundary`). Any other target lies strictly inside the value
  of one segment, and a single cut from the start of this segment gives the mark. Every legal
  reply lies strictly inside the segment, also on plateaus (`MarkPost`).
* `cmpChartPosM`: chart order of two positions, with at most one comparison.
* `splitChartAtPosM`: split a chart at a position, reading the new end for a group of buyers.
  A position at a recorded endpoint costs no query (`splitChartAtPosM_spec_endpoint`), and the
  left chart is always exactly the cake before the position (`SplitPost`).
* `cutAndSplitChartM`: a mark followed by a split, which cuts off a prefix chart of value `t`.
* `partitionChartAtMarksM`: sort a list of marks in chart order, remove repeated positions, and
  split the chart at all of them, reading the new ends for a set of readers (`PartitionPost`).

At a recorded end `b_q` of a closed segment `[a_q, b_q]`, the cake before the position is
`[a_q, b_q)`, so the point `b_q` goes to the right chart as the segment `[b_q, b_q]` of value `0`.
This keeps the left chart exactly equal to the cake before the position.
-/

namespace LeanAlmostCubic.Section1

open Set ChartPos

variable {n : ℕ}

/-! ### Chart order -/

namespace ChartPos

/-- `p₁` is strictly before `p₂` in chart order. -/
def StrictBefore (regs : List ℝ) (p₁ p₂ : ChartPos) : Prop :=
  p₁.segIdx < p₂.segIdx ∨
    (p₁.segIdx = p₂.segIdx ∧ evalReg regs p₁.ptReg < evalReg regs p₂.ptReg)

/-- `p₁` and `p₂` are the same position: the same segment and the same point. -/
def SamePos (regs : List ℝ) (p₁ p₂ : ChartPos) : Prop :=
  p₁.segIdx = p₂.segIdx ∧ evalReg regs p₁.ptReg = evalReg regs p₂.ptReg

variable {regs regs' : List ℝ} {p₁ p₂ p₃ : ChartPos}

lemma StrictBefore.atOrBefore (h : StrictBefore regs p₁ p₂) : AtOrBefore regs p₁ p₂ :=
  h.imp id fun h => ⟨h.1, h.2.le⟩

lemma StrictBefore.trans_atOrBefore (h₁₂ : StrictBefore regs p₁ p₂)
    (h₂₃ : AtOrBefore regs p₂ p₃) : StrictBefore regs p₁ p₃ := by
  rcases h₁₂ with h | ⟨h, h'⟩ <;> rcases h₂₃ with g | ⟨g, g'⟩
  · exact Or.inl (h.trans g)
  · exact Or.inl (h.trans_eq g)
  · exact Or.inl (h.trans_lt g)
  · exact Or.inr ⟨h.trans g, h'.trans_le g'⟩

lemma AtOrBefore.strictBefore_of_not_samePos (h : AtOrBefore regs p₁ p₂)
    (hne : ¬SamePos regs p₁ p₂) : StrictBefore regs p₁ p₂ := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, lt_of_le_of_ne h' fun e => hne ⟨h, e⟩⟩

lemma SamePos.trans (h₁₂ : SamePos regs p₁ p₂) (h₂₃ : SamePos regs p₂ p₃) :
    SamePos regs p₁ p₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

lemma SamePos.prefixSet_eq (h : SamePos regs p₁ p₂) (C : Chart n) :
    prefixSet regs C p₁ = prefixSet regs C p₂ := by
  unfold prefixSet
  rw [h.1, h.2]

/-- Prefix stability of chart order. -/
lemma strictBefore_of_isPrefix (h : regs <+: regs') (h₁ : p₁.ptReg < regs.length)
    (h₂ : p₂.ptReg < regs.length) :
    StrictBefore regs' p₁ p₂ ↔ StrictBefore regs p₁ p₂ := by
  unfold StrictBefore
  rw [evalReg_of_isPrefix h h₁, evalReg_of_isPrefix h h₂]

end ChartPos

/-! ### Prefix stability of segments and positions -/

section Stability

variable {regs regs' : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)} {C : Chart n}
  {q : ℕ}

lemma ChartValid.segStart_of_isPrefix (hC : ChartValid regs V B C) (hq : q < C.length)
    (h : regs <+: regs') : segStart regs' C q = segStart regs C q :=
  evalReg_of_isPrefix h (hC.chartSeg_valid hq).valid.1

lemma ChartValid.segEnd_of_isPrefix (hC : ChartValid regs V B C) (hq : q < C.length)
    (h : regs <+: regs') : segEnd regs' C q = segEnd regs C q :=
  evalReg_of_isPrefix h (hC.chartSeg_valid hq).valid.2.1

lemma ChartValid.prefixReading_of_isPrefix (hC : ChartValid regs V B C) (h : regs <+: regs')
    {i : Fin n} (hi : i ∈ B) (q : ℕ) :
    prefixReading regs' C i q = prefixReading regs C i q := by
  rw [prefixReading, prefixReading, hC.readings_of_isPrefix h hi]

lemma ChartPos.Valid.of_isPrefix {p : ChartPos} (hp : p.Valid regs C)
    (hC : ChartValid regs V B C) (h : regs <+: regs') : p.Valid regs' C := by
  obtain ⟨hq, hr, ha, hb⟩ := hp
  refine ⟨hq, lt_length_of_isPrefix h hr, ?_, ?_⟩
  · rw [hC.segStart_of_isPrefix hq h, evalReg_of_isPrefix h hr]
    exact ha
  · rw [hC.segEnd_of_isPrefix hq h, evalReg_of_isPrefix h hr]
    exact hb

lemma ChartValid.prefixSet_of_isPrefix (hC : ChartValid regs V B C) {p : ChartPos}
    (hp : p.Valid regs C) (h : regs <+: regs') : prefixSet regs' C p = prefixSet regs C p := by
  unfold prefixSet
  rw [(hC.take _).chartSet_of_isPrefix h, hC.segStart_of_isPrefix hp.1 h,
    evalReg_of_isPrefix h hp.2.1]

end Stability

/-! ### Segments of truncated and split charts -/

section SegmentsOfParts

variable {regs : List ℝ} {C : Chart n} {q k : ℕ} {rx : Reg} {lv : Fin n → Reg}

lemma chartSeg_take (h : q < k) : chartSeg (C.take k) q = chartSeg C q := by
  simp [chartSeg, List.getD_eq_getElem?_getD, h]

lemma take_succ_eq (hq : q < C.length) : C.take (q + 1) = C.take q ++ [chartSeg C q] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hq, chartSeg_eq_getElem hq]
  rfl

lemma chartSet_take_succ (hq : q < C.length) :
    chartSet regs (C.take (q + 1)) =
      chartSet regs (C.take q) ∪ (chartSeg C q).seg.toSet regs := by
  rw [take_succ_eq hq, chartSet_append, chartSet_cons, chartSet_nil, union_empty]

lemma drop_eq_cons {s : RecordedSeg n} {rest : Chart n} (h : C.drop q = s :: rest) :
    q < C.length ∧ chartSeg C q = s ∧ C.drop (q + 1) = rest := by
  have hq : q < C.length := by
    by_contra hq
    rw [List.drop_eq_nil_of_le (not_lt.mp hq)] at h
    exact List.cons_ne_nil _ _ h.symm
  rw [List.drop_eq_getElem_cons hq] at h
  obtain ⟨h₁, h₂⟩ := List.cons.inj h
  exact ⟨hq, (chartSeg_eq_getElem hq).trans h₁, h₂⟩

lemma take_splitLeft (hq : q < C.length) (hk : k ≤ q) :
    (splitLeft C q rx lv).take k = C.take k := by
  rw [splitLeft, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
    min_eq_left hk]

lemma chartSeg_splitLeft_of_lt (hq : q < C.length) (hk : k < q) :
    chartSeg (splitLeft C q rx lv) k = chartSeg C k := by
  have hlen : k < (C.take q).length := by rw [List.length_take]; omega
  rw [splitLeft, chartSeg, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen,
    ← List.getD_eq_getElem?_getD]
  exact chartSeg_take hk

lemma chartSeg_splitLeft_self (hq : q < C.length) :
    chartSeg (splitLeft C q rx lv) q = splitSegLeft (chartSeg C q) rx lv := by
  have hlen : (C.take q).length = q := by rw [List.length_take]; omega
  simp [splitLeft, chartSeg, List.getD_eq_getElem?_getD, hlen]

end SegmentsOfParts

/-! ### Positions in truncated and split charts

A chart that agrees with `C` before a position `p` has the same cake before `p`. This is how the
marks that are strictly before a split survive in the left chart. -/

section Agree

variable {regs : List ℝ} {C C' : Chart n} {p : ChartPos}

lemma ChartPos.Valid.agree (hp : p.Valid regs C) (htake : C'.take p.segIdx = C.take p.segIdx)
    (hlen : p.segIdx < C'.length)
    (hstart : (chartSeg C' p.segIdx).seg.leftReg = (chartSeg C p.segIdx).seg.leftReg)
    (hend : evalReg regs p.ptReg ≤ segEnd regs C' p.segIdx) :
    p.Valid regs C' ∧ prefixSet regs C' p = prefixSet regs C p := by
  refine ⟨⟨hlen, hp.2.1, ?_, hend⟩, ?_⟩
  · unfold segStart
    rw [hstart]
    exact hp.2.2.1
  · unfold prefixSet segStart
    rw [htake, hstart]

lemma ChartPos.Valid.agree_take (hp : p.Valid regs C) {k : ℕ} (hk : p.segIdx < k) :
    p.Valid regs (C.take k) ∧ prefixSet regs (C.take k) p = prefixSet regs C p := by
  have hseg : chartSeg (C.take k) p.segIdx = chartSeg C p.segIdx := chartSeg_take hk
  refine hp.agree ?_ ?_ (by rw [hseg]) ?_
  · rw [List.take_take, min_eq_left hk.le]
  · rw [List.length_take]
    exact lt_min hk hp.1
  · unfold segEnd
    rw [hseg]
    exact hp.2.2.2

lemma ChartPos.Valid.agree_splitLeft (hp : p.Valid regs C) {q : ℕ} (hq : q < C.length)
    {rx : Reg} {lv : Fin n → Reg}
    (hpq : p.segIdx < q ∨ (p.segIdx = q ∧ evalReg regs p.ptReg ≤ evalReg regs rx)) :
    p.Valid regs (splitLeft C q rx lv) ∧
      prefixSet regs (splitLeft C q rx lv) p = prefixSet regs C p := by
  have hlen : (splitLeft C q rx lv).length = q + 1 := length_splitLeft hq
  rcases hpq with hlt | ⟨heq, hle⟩
  · have hseg := chartSeg_splitLeft_of_lt (rx := rx) (lv := lv) hq hlt
    refine hp.agree (take_splitLeft hq hlt.le) (by omega) (by rw [hseg]) ?_
    unfold segEnd
    rw [hseg]
    exact hp.2.2.2
  · have hseg : chartSeg (splitLeft C q rx lv) p.segIdx = splitSegLeft (chartSeg C q) rx lv := by
      rw [heq]
      exact chartSeg_splitLeft_self hq
    refine hp.agree (take_splitLeft hq heq.le) (by omega) ?_ ?_
    · rw [hseg, heq]
      rfl
    · unfold segEnd
      rw [hseg]
      exact hle

end Agree

/-! ### The total value of a chart -/

/-- The recorded total value `P_m = ∑_{q < m} V_i(s_q)` of a chart for buyer `i`. -/
def totalChartValM (C : Chart n) (i : Fin n) : ProgM n Reg := do
  let mut acc ← emitConst 0
  for s in C do
    acc ← emitAdd acc (s.valReg i)
  return acc

section Total

variable {regs : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)} {C : Chart n}

/-- `totalChartValM` uses no query and `m + 1` operations, and returns `V_i` of the chart. -/
theorem totalChartValM_spec (hC : ChartValid regs V B C) {i : Fin n} (hi : i ∈ B) :
    ProgSpec (totalChartValM C i) V regs 0 (C.length + 1) fun out regs' =>
      out < regs'.length ∧ evalReg regs' out = (V i).val (chartSet regs C) := by
  rw [hC.val_chartSet_eq_totalReading hi]
  refine ProgSpec.bind_sub (emitConst_spec 0) le_rfl (by omega) fun z regs₁ hp₁ hz => ?_
  refine ProgSpec.bind_sub (ProgSpec.forIn_yield (l := C)
      (fun k acc regs' => acc < regs'.length ∧ regs₁ <+: regs' ∧
        evalReg regs' acc = prefixReading regs C i k) 0 1
      ⟨hz.1, List.prefix_refl _, by simp [hz.2, prefixReading_zero]⟩ ?_) (by simp) (by simp)
    fun acc regs₂ _ hacc => ProgSpec.pure_le ⟨hacc.1, by rw [hacc.2.2, prefixReading_length]⟩
  intro k hk acc regsCur _ ⟨ha, hp, hv⟩
  have hs : C[k].valReg i < regs.length :=
    (hC.seg_valid _ (List.getElem_mem hk)).valReg_lt i hi
  refine ProgSpec.bind_sub (emitAdd_spec ha (lt_length_of_isPrefix (hp₁.trans hp) hs)) le_rfl
    le_rfl fun out regs'' hp'' ho => ProgSpec.pure_le ⟨out, rfl, ho.1, hp.trans hp'', ?_⟩
  rw [ho.2, hv, evalReg_of_isPrefix (hp₁.trans hp) hs, prefixReading_succ i hk,
    chartSeg_eq_getElem hk]

end Total

/-! ### Marking a target value -/

/-- The scan of `markChartAtTargetM` over the segments `s_q, …, s_{m-1}`, where `pReg` holds the
prefix sum `P_q`. A target `t = P_q` gives the start of `s_q`. Otherwise we compute `P_{q+1}`.
For `t < P_{q+1}` we cut from the start of `s_q` at the local target `t - P_q`. For the last
segment, `t ≥ P_m` means `t = P_m`, which gives the end of `s_{m-1}`. -/
def markScan (i : Fin n) (tReg : Reg) : Chart n → ℕ → Reg → ProgM n ChartPos
  | [], q, _ => pure ⟨q, 0⟩
  | s :: rest, q, pReg => do
    let hit ← emitEq tReg pReg
    if hit then pure ⟨q, s.seg.leftReg⟩ else do
      let pNext ← emitAdd pReg (s.valReg i)
      let below ← emitLt tReg pNext
      if below then do
        let tLoc ← emitSub tReg pReg
        let pt ← emitCut i s.seg.leftReg tLoc
        pure ⟨q, pt⟩
      else
        match rest with
        | [] => pure ⟨q, s.seg.rightReg⟩
        | _ :: _ => markScan i tReg rest (q + 1) pNext

/-- A mark of value `t` (held in `tReg`) for buyer `i` in the chart `C`, without splitting `C`. -/
def markChartAtTargetM (C : Chart n) (i : Fin n) (tReg : Reg) : ProgM n ChartPos := do
  let z ← emitConst 0
  markScan i tReg C 0 z

/-- The outcome of `markChartAtTargetM C i tReg`, started from `regs` with `t` in `tReg` and
ending at `regs'`. The mark `pos` is a valid position of `C` with value `t` before it for buyer
`i`. Its point is either a recorded endpoint of its segment, or a new register (the reply to the
single cut) strictly inside the segment, and it is a recorded endpoint for every boundary target
`t = P_q`. -/
structure MarkPost (regs : List ℝ) (V : Fin n → CakeValuation) (C : Chart n) (i : Fin n)
    (t : ℝ) (pos : ChartPos) (regs' : List ℝ) : Prop where
  valid : pos.Valid regs' C
  val_eq : (V i).val (prefixSet regs' C pos) = t
  endpoint_or_inside :
    (pos.ptReg = (chartSeg C pos.segIdx).seg.leftReg ∨
        pos.ptReg = (chartSeg C pos.segIdx).seg.rightReg) ∨
      (regs.length ≤ pos.ptReg ∧ segStart regs' C pos.segIdx < evalReg regs' pos.ptReg ∧
        evalReg regs' pos.ptReg < segEnd regs' C pos.segIdx)
  endpoint_of_boundary : (∃ q ≤ C.length, prefixReading regs C i q = t) →
    pos.ptReg = (chartSeg C pos.segIdx).seg.leftReg ∨
      pos.ptReg = (chartSeg C pos.segIdx).seg.rightReg

section Mark

variable {regs regs' : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)} {C : Chart n}
  {i : Fin n} {t : ℝ} {q : ℕ}

/-- Boundary target `t = P_q`: the start of `s_q`. -/
lemma markPost_start (hC : ChartValid regs V B C) (hi : i ∈ B) (hq : q < C.length)
    (h : regs <+: regs') (ht : prefixReading regs C i q = t) :
    MarkPost regs V C i t ⟨q, (chartSeg C q).seg.leftReg⟩ regs' where
  valid := (hC.start_valid hq).of_isPrefix hC h
  val_eq := by
    rw [prefixSet_start, (hC.of_isPrefix h).val_take hi, hC.prefixReading_of_isPrefix h hi, ht]
  endpoint_or_inside := Or.inl (Or.inl rfl)
  endpoint_of_boundary _ := Or.inl rfl

/-- Boundary target `t = P_{q+1}`: the end of `s_q`. -/
lemma markPost_end (hC : ChartValid regs V B C) (hi : i ∈ B) (hq : q < C.length)
    (h : regs <+: regs') (ht : prefixReading regs C i (q + 1) = t) :
    MarkPost regs V C i t ⟨q, (chartSeg C q).seg.rightReg⟩ regs' := by
  have hC' := hC.of_isPrefix h
  have hp : (ChartPos.mk q (chartSeg C q).seg.rightReg).Valid regs' C :=
    ⟨hq, (hC'.chartSeg_valid hq).valid.2.1, hC'.segStart_le_segEnd hq, le_rfl⟩
  refine ⟨hp, ?_, Or.inl (Or.inr rfl), fun _ => Or.inr rfl⟩
  rw [hC'.val_prefixSet_eq_reading hp hi]
  change prefixReading regs' C i q + (V i).val (Icc (segStart regs' C q) (segEnd regs' C q)) = t
  rw [← hC'.prefixReading_succ_eq hi hq, hC.prefixReading_of_isPrefix h hi, ht]

/-- Interior target `P_q < t < P_{q+1}`: a legal reply `x`, held in a new register, to the cut
from `a_q` at `t - P_q`. -/
lemma markPost_cut (hC : ChartValid regs V B C) (hi : i ∈ B) (hq : q < C.length)
    (hlo : prefixReading regs C i q < t) (hhi : t < prefixReading regs C i (q + 1))
    (h : regs <+: regs') {pt : Reg} (hpt : pt < regs'.length) (hnew : regs.length ≤ pt)
    (hx : (V i).val (Icc (segStart regs C q) (evalReg regs' pt)) = t - prefixReading regs C i q) :
    MarkPost regs V C i t ⟨q, pt⟩ regs' := by
  have hC' := hC.of_isPrefix h
  have hP := hC.prefixReading_of_isPrefix h hi
  have hlo' : prefixReading regs' C i q < t := by rw [hP]; exact hlo
  have hhi' : t < prefixReading regs' C i (q + 1) := by rw [hP]; exact hhi
  have hx' : (V i).val (Icc (segStart regs' C q) (evalReg regs' pt)) =
      t - prefixReading regs' C i q := by
    rw [hC.segStart_of_isPrefix hq h, hP]
    exact hx
  obtain ⟨hp, hval⟩ := hC'.interior_cut_pos hi hq hlo' hhi' hpt hx'
  exact ⟨hp, hval, Or.inr ⟨hnew, hC'.interior_cut_reply_mem hi hq hlo' hhi' hx'⟩,
    fun ⟨q', _, hq'⟩ => absurd hq' (hC.prefixReading_ne_of_interior hi ⟨hlo, hhi⟩ q')⟩

theorem markScan_spec (hC : ChartValid regs V B C) (hi : i ∈ B) {tReg : Reg}
    (htReg : tReg < regs.length) (ht1 : evalReg regs tReg ≤ totalReading regs C i) {qc : ℕ}
    (hqc : 1 ≤ qc ∨ ∃ q ≤ C.length, prefixReading regs C i q = evalReg regs tReg) :
    ∀ (rest : Chart n) (q : ℕ) (pReg : Reg) (regsCur : List ℝ), regs <+: regsCur →
      C.drop q = rest → rest ≠ [] → pReg < regsCur.length →
      evalReg regsCur pReg = prefixReading regs C i q →
      prefixReading regs C i q ≤ evalReg regs tReg →
      ProgSpec (markScan i tReg rest q pReg) V regsCur qc (4 * rest.length + 1)
        (MarkPost regs V C i (evalReg regs tReg)) := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ hne; exact absurd rfl hne
  | cons s rest ih =>
    intro q pReg regsCur hpc hdrop _ hpR hpv hPt
    obtain ⟨hq, hsq, hrest⟩ := drop_eq_cons hdrop
    subst hsq
    have htc : evalReg regsCur tReg = evalReg regs tReg := evalReg_of_isPrefix hpc htReg
    have hsv := hC.chartSeg_valid hq
    have hvi := hsv.valReg_lt i hi
    rw [markScan]
    refine ProgSpec.bind_sub (emitEq_spec (lt_length_of_isPrefix hpc htReg) hpR) (Nat.zero_le _)
      (by simp only [List.length_cons]; omega) fun hit regs₁ _ ⟨hr₁, hhit⟩ => ?_
    subst hr₁
    refine ProgSpec.ite' (fun h => ProgSpec.pure_le ?_) (fun h => ?_)
    · refine markPost_start hC hi hq hpc ?_
      rw [← hpv, ← htc]
      exact (hhit.mp h).symm
    have hPlt : prefixReading regs C i q < evalReg regs tReg :=
      lt_of_le_of_ne hPt fun e => h (hhit.mpr (by rw [htc, hpv, e]))
    refine ProgSpec.bind_sub (emitAdd_spec hpR (lt_length_of_isPrefix hpc hvi)) (Nat.zero_le _)
      (by simp only [List.length_cons]; omega) fun pNext regs₂ hp₂ ⟨hn, hnv⟩ => ?_
    have hp02 := hpc.trans hp₂
    have hnv' : evalReg regs₂ pNext = prefixReading regs C i (q + 1) := by
      rw [hnv, hpv, evalReg_of_isPrefix hpc hvi, prefixReading_succ i hq]
    refine ProgSpec.bind_sub (emitLt_spec (lt_length_of_isPrefix hp02 htReg) hn) (Nat.zero_le _)
      (by simp only [List.length_cons]; omega) fun below regs₃ _ ⟨hr₃, hbt, hbf⟩ => ?_
    subst hr₃
    rw [evalReg_of_isPrefix hp02 htReg, hnv'] at hbt hbf
    refine ProgSpec.ite' (fun hb => ?_) (fun hb => ?_)
    · -- Interior target: one cut from the start of `s_q`.
      have hhi := hbt.mp hb
      rcases hqc with hqc | ⟨q', _, hq'⟩
      swap
      · exact absurd hq' (hC.prefixReading_ne_of_interior hi ⟨hPlt, hhi⟩ q')
      refine ProgSpec.bind_sub (emitSub_spec (lt_length_of_isPrefix hp02 htReg)
        (lt_length_of_isPrefix hp₂ hpR)) (Nat.zero_le _) (by simp only [List.length_cons]; omega)
        fun tLoc regs₄ hp₄ ⟨htl, htlv⟩ => ?_
      have hp04 := hp02.trans hp₄
      have hC₄ := hC.of_isPrefix hp04
      have hP₄ := hC.prefixReading_of_isPrefix hp04 hi
      have htlv' : evalReg regs₄ tLoc = evalReg regs tReg - prefixReading regs₄ C i q := by
        rw [htlv, evalReg_of_isPrefix hp02 htReg, evalReg_of_isPrefix hp₂ hpR, hpv, hP₄]
      obtain ⟨hl, h0, h1, ht0', ht1'⟩ := hC₄.interior_cut_query hi hq
        (by rw [hP₄]; exact hPlt) (by rw [hP₄]; exact hhi) htlv'
      refine ProgSpec.bind_sub (emitCut_wp (Post := fun r regs' => regs₄.length ≤ r ∧
          r < regs'.length ∧ (V i).val (Icc (evalReg regs₄ (chartSeg C q).seg.leftReg)
            (evalReg regs' r)) = evalReg regs₄ tLoc) i hl htl h0 h1 ht0' ht1'
          fun b _ _ hb => ⟨le_rfl, by simp, by simpa using hb⟩) hqc (Nat.zero_le _)
        fun pt regs₅ hp₅ ⟨hfresh, hpt, hval⟩ => ProgSpec.pure_le ?_
      refine markPost_cut hC hi hq hPlt hhi (hp04.trans hp₅) hpt
        (hp04.length_le.trans hfresh) ?_
      rw [← hC.segStart_of_isPrefix hq hp04, segStart, hval, htlv', hP₄]
    · have hge : prefixReading regs C i (q + 1) ≤ evalReg regs tReg := hbf.mp (by simpa using hb)
      cases rest with
      | nil =>
        -- The last segment: `t = P_m`, the end of the chart.
        have hlast : q + 1 = C.length := by
          have := List.length_drop (l := C) (i := q + 1)
          rw [hrest] at this
          simp at this
          omega
        refine ProgSpec.pure_le (markPost_end hC hi hq hp02 (le_antisymm ?_ hge).symm)
        rw [hlast, prefixReading_length]
        exact ht1
      | cons s' rest' =>
        exact (ih (q + 1) pNext _ hp02 hrest (List.cons_ne_nil _ _) hn hnv' hge).mono
          (by omega) (by simp only [List.length_cons]; omega) fun _ _ _ h => h

/-- `markChartAtTargetM` within a query budget `qc`, which is either `1` or a boundary target. -/
theorem markChartAtTargetM_spec_le (hC : ChartValid regs V B C) (hne : C ≠ []) (hi : i ∈ B)
    {tReg : Reg} (htReg : tReg < regs.length) (ht0 : 0 ≤ evalReg regs tReg)
    (ht1 : evalReg regs tReg ≤ (V i).val (chartSet regs C)) {qc : ℕ}
    (hqc : 1 ≤ qc ∨ ∃ q ≤ C.length, prefixReading regs C i q = evalReg regs tReg) :
    ProgSpec (markChartAtTargetM C i tReg) V regs qc (6 * C.length + 10)
      (MarkPost regs V C i (evalReg regs tReg)) := by
  rw [hC.val_chartSet_eq_totalReading hi] at ht1
  refine ProgSpec.bind_sub (emitConst_spec 0) (Nat.zero_le _) (by omega)
    fun z regs₁ hp₁ ⟨hz, hzv⟩ => ?_
  refine (markScan_spec hC hi htReg ht1 hqc C 0 z regs₁ hp₁ (List.drop_zero) hne hz
    (by rw [hzv, prefixReading_zero]; simp) (by rw [prefixReading_zero]; exact ht0)).mono
    (by omega) (by omega) fun _ _ _ h => h

/-- `markChartAtTargetM` uses at most one query and `6 m + 10` operations. -/
theorem markChartAtTargetM_spec (hC : ChartValid regs V B C) (hne : C ≠ []) (hi : i ∈ B)
    {tReg : Reg} (htReg : tReg < regs.length) (ht0 : 0 ≤ evalReg regs tReg)
    (ht1 : evalReg regs tReg ≤ (V i).val (chartSet regs C)) :
    ProgSpec (markChartAtTargetM C i tReg) V regs 1 (6 * C.length + 10)
      (MarkPost regs V C i (evalReg regs tReg)) :=
  markChartAtTargetM_spec_le hC hne hi htReg ht0 ht1 (Or.inl le_rfl)

/-- A boundary target `t = P_q`, including `0` and the full value, uses a recorded endpoint and
no query. -/
theorem markChartAtTargetM_spec_boundary (hC : ChartValid regs V B C) (hne : C ≠ [])
    (hi : i ∈ B) {tReg : Reg} (htReg : tReg < regs.length) (ht0 : 0 ≤ evalReg regs tReg)
    (ht1 : evalReg regs tReg ≤ (V i).val (chartSet regs C))
    (hb : ∃ q ≤ C.length, prefixReading regs C i q = evalReg regs tReg) :
    ProgSpec (markChartAtTargetM C i tReg) V regs 0 (6 * C.length + 10)
      (MarkPost regs V C i (evalReg regs tReg)) :=
  markChartAtTargetM_spec_le hC hne hi htReg ht0 ht1 (Or.inr hb)

end Mark

/-! ### Comparing two positions -/

/-- Whether `p₁` is at or before `p₂` in chart order: we compare the segment indices, and the
points only if the indices are equal. -/
def cmpChartPosM (p₁ p₂ : ChartPos) : ProgM n Bool :=
  if p₁.segIdx < p₂.segIdx then pure true
  else if p₂.segIdx < p₁.segIdx then pure false
  else emitLe p₁.ptReg p₂.ptReg

section Compare

variable {regs : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)} {C : Chart n}
  {p₁ p₂ : ChartPos}

theorem cmpChartPosM_spec (h₁ : p₁.ptReg < regs.length) (h₂ : p₂.ptReg < regs.length) :
    ProgSpec (cmpChartPosM p₁ p₂) V regs 0 1 fun b regs' => regs' = regs ∧
      (b = true ↔ AtOrBefore regs p₁ p₂) ∧ (b = false ↔ StrictBefore regs p₂ p₁) := by
  unfold cmpChartPosM AtOrBefore StrictBefore
  refine ProgSpec.ite' (fun h => ProgSpec.pure_le ⟨rfl, ?_, ?_⟩) (fun h => ?_)
  · exact iff_of_true rfl (Or.inl h)
  · simp only [Bool.true_eq_false, false_iff, not_or, not_and, not_lt]
    exact ⟨h.le, fun e => absurd e h.ne'⟩
  refine ProgSpec.ite' (fun h' => ProgSpec.pure_le ⟨rfl, ?_, ?_⟩) (fun h' => ?_)
  · simp only [Bool.false_eq_true, false_iff, not_or, not_and]
    exact ⟨h, fun e => absurd e h'.ne'⟩
  · exact iff_of_true rfl (Or.inl h')
  have he : p₁.segIdx = p₂.segIdx := by omega
  refine (emitLe_spec h₁ h₂).weaken fun b regs' _ ⟨hr, hle, hgt⟩ => ⟨hr, ?_, ?_⟩
  · rw [hle]
    exact ⟨fun h => Or.inr ⟨he, h⟩,
      fun h => h.elim (fun h => absurd h (by omega)) And.right⟩
  · rw [hgt]
    exact ⟨fun h => Or.inr ⟨he.symm, h⟩,
      fun h => h.elim (fun h => absurd h (by omega)) And.right⟩

/-- `cmpChartPosM` decides the order of the cakes before two valid positions. -/
theorem cmpChartPosM_spec_prefixSet (hC : ChartValid regs V B C) (hp₁ : p₁.Valid regs C)
    (hp₂ : p₂.Valid regs C) :
    ProgSpec (cmpChartPosM p₁ p₂) V regs 0 1 fun b regs' => regs' = regs ∧
      (b = true → prefixSet regs C p₁ ⊆ prefixSet regs C p₂ ∧
        ∀ j, (V j).val (prefixSet regs C p₁) ≤ (V j).val (prefixSet regs C p₂)) ∧
      (b = false → prefixSet regs C p₂ ⊆ prefixSet regs C p₁ ∧
        ∀ j, (V j).val (prefixSet regs C p₂) ≤ (V j).val (prefixSet regs C p₁)) :=
  (cmpChartPosM_spec hp₁.2.1 hp₂.2.1).weaken fun _ _ _ ⟨hr, ht, hf⟩ =>
    ⟨hr, fun hb => ⟨hC.prefixSet_mono hp₁ (ht.mp hb),
        hC.val_prefixSet_mono hp₁ (ht.mp hb)⟩,
      fun hb => ⟨hC.prefixSet_mono hp₂ (hf.mp hb).atOrBefore,
        hC.val_prefixSet_mono hp₂ (hf.mp hb).atOrBefore⟩⟩

end Compare

/-! ### Splitting a chart at a position -/

/-- The buyers of a group in increasing order, the order in which we read them. -/
def groupList (B : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (· ∈ B)

lemma mem_groupList {B : Finset (Fin n)} {j : Fin n} : j ∈ groupList B ↔ j ∈ B := by
  simp [groupList]

lemma length_groupList (B : Finset (Fin n)) : (groupList B).length = B.card := by
  have hnd : (groupList B).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext j
  simp [groupList]

/-- For each buyer `j ∈ js`, we read `V_j([a, x])` for the segment `s = [a, b⟩` split at the
point `x` held in `rx`, and we get `V_j([x, b]) = V_j(s) - V_j([a, x])` by a subtraction. We
return the registers of the two halves. -/
def readHalvesM (s : RecordedSeg n) (rx : Reg) : List (Fin n) →
    ProgM n ((Fin n → Reg) × (Fin n → Reg))
  | [] => pure (s.valReg, s.valReg)
  | j :: js => do
    let l ← emitEval j s.seg.leftReg rx
    let r ← emitSub (s.valReg j) l
    let halves ← readHalvesM s rx js
    pure (Function.update halves.1 j l, Function.update halves.2 j r)

/-- Split the chart `C` at the position `pos = (q, x)`, and read the new end for the group `B`.
* If `x = a_q`, the chart splits into `C.take q` and `C.drop q`, with no query.
* If `x = b_q` and `s_q = [a_q, b_q)`, it splits into `C.take (q + 1)` and `C.drop (q + 1)`,
  with no query.
* If `x = b_q` and `s_q = [a_q, b_q]`, the left chart ends with `[a_q, b_q)` and the right chart
  starts with `[b_q, b_q]`, whose readings are `0`. There is no query.
* If `a_q < x < b_q`, the segment `s_q` splits into `[a_q, x)` and `[x, b_q⟩`, and we read
  `V_j([a_q, x])` for every `j ∈ B`. -/
def splitChartAtPosM (C : Chart n) (B : Finset (Fin n)) (pos : ChartPos) :
    ProgM n (Chart n × Chart n) := do
  let atStart ← emitEq pos.ptReg (chartSeg C pos.segIdx).seg.leftReg
  if atStart then pure (C.take pos.segIdx, C.drop pos.segIdx) else do
    let atEnd ← emitEq pos.ptReg (chartSeg C pos.segIdx).seg.rightReg
    if atEnd then
      if (chartSeg C pos.segIdx).seg.kind = .Ico then
        pure (C.take (pos.segIdx + 1), C.drop (pos.segIdx + 1))
      else do
        let z ← emitConst 0
        pure (splitLeft C pos.segIdx pos.ptReg (chartSeg C pos.segIdx).valReg,
          splitRight C pos.segIdx pos.ptReg fun _ => z)
    else do
      let halves ← readHalvesM (chartSeg C pos.segIdx) pos.ptReg (groupList B)
      pure (splitLeft C pos.segIdx pos.ptReg halves.1,
        splitRight C pos.segIdx pos.ptReg halves.2)

/-- The outcome of `splitChartAtPosM C B pos`, started from `regs` and ending at `regs'`. Both
charts are valid for `B`, they partition the cake of `C`, and the left chart is exactly the cake
before `pos`. Every position strictly before `pos` stays a valid position of the left chart, with
the same cake before it (`agree`). -/
structure SplitPost (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (C : Chart n) (pos : ChartPos) (Cl Cr : Chart n) (regs' : List ℝ) : Prop where
  left_valid : ChartValid regs' V B Cl
  right_valid : ChartValid regs' V B Cr
  length_le : Cl.length + Cr.length ≤ C.length + 1
  disjoint : Disjoint (chartSet regs' Cl) (chartSet regs' Cr)
  left_eq : chartSet regs' Cl = prefixSet regs C pos
  union_eq : chartSet regs' Cl ∪ chartSet regs' Cr = chartSet regs C
  agree : ∀ p : ChartPos, p.Valid regs C → StrictBefore regs p pos →
    p.Valid regs' Cl ∧ prefixSet regs' Cl p = prefixSet regs C p

section Split

variable {regs regs' : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)} {C : Chart n}
  {pos : ChartPos}

/-- The values of the two charts add up to the value of `C`, for every buyer. -/
lemma SplitPost.val_add {Cl Cr : Chart n} (h : SplitPost regs V B C pos Cl Cr regs')
    (j : Fin n) :
    (V j).val (chartSet regs' Cl) + (V j).val (chartSet regs' Cr) =
      (V j).val (chartSet regs C) := by
  rw [← h.union_eq, (V j).val_union_disjoint h.disjoint h.right_valid.measurableSet]

theorem readHalvesM_spec {s : RecordedSeg n} {rx : Reg} (hs : ValidRegInterval regs s.seg)
    (hrx : rx < regs.length) (hax : evalReg regs s.seg.leftReg ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ evalReg regs s.seg.rightReg) :
    ∀ (js : List (Fin n)) (regsCur : List ℝ), regs <+: regsCur →
      (∀ j ∈ js, s.valReg j < regs.length ∧ evalReg regs (s.valReg j) =
        (V j).val (Icc (evalReg regs s.seg.leftReg) (evalReg regs s.seg.rightReg))) →
      ProgSpec (readHalvesM s rx js) V regsCur js.length js.length fun out regs' =>
        ∀ j ∈ js, out.1 j < regs'.length ∧
          evalReg regs' (out.1 j) =
            (V j).val (Icc (evalReg regs s.seg.leftReg) (evalReg regs rx)) ∧
          out.2 j < regs'.length ∧
          evalReg regs' (out.2 j) =
            (V j).val (Icc (evalReg regs rx) (evalReg regs s.seg.rightReg)) := by
  intro js
  induction js with
  | nil => exact fun _ _ _ => ProgSpec.pure_le fun _ hj => absurd hj List.not_mem_nil
  | cons j js ih =>
    intro regsCur hpc hval
    obtain ⟨hvj, hvjv⟩ := hval j List.mem_cons_self
    rw [readHalvesM]
    have ha := evalReg_of_isPrefix hpc hs.1
    have hx := evalReg_of_isPrefix hpc hrx
    refine ProgSpec.bind_sub (emitEval_spec j (lt_length_of_isPrefix hpc hs.1)
        (lt_length_of_isPrefix hpc hrx) (by rw [ha]; exact hs.2.2.1) (by rw [ha, hx]; exact hax)
        (by rw [hx]; exact hxb.trans hs.2.2.2.2)) (by simp) (Nat.zero_le _)
      fun l regs₁ hp₁ ⟨hl, hlv⟩ => ?_
    rw [ha, hx] at hlv
    have hp01 := hpc.trans hp₁
    refine ProgSpec.bind_sub (emitSub_spec (lt_length_of_isPrefix hp01 hvj) hl) (Nat.zero_le _)
      (by simp) fun r regs₂ hp₂ ⟨hr, hrv⟩ => ?_
    rw [evalReg_of_isPrefix hp01 hvj, hvjv, hlv, ← val_Icc_add (V j) hax hxb, add_sub_cancel_left]
      at hrv
    have hp02 := hp01.trans hp₂
    refine ProgSpec.bind_sub (ih regs₂ hp02 fun j' hj' => hval j' (List.mem_cons_of_mem _ hj'))
      (by simp) (by simp) fun out regs₃ hp₃ hout => ProgSpec.pure_le fun j' hj' => ?_
    by_cases hjj : j' = j
    · subst hjj
      simp only [Function.update_self]
      exact ⟨lt_length_of_isPrefix (hp₂.trans hp₃) hl,
        by rw [evalReg_of_isPrefix (hp₂.trans hp₃) hl, hlv],
        lt_length_of_isPrefix hp₃ hr, by rw [evalReg_of_isPrefix hp₃ hr, hrv]⟩
    · simp only [Function.update_of_ne hjj]
      exact hout j' ((List.mem_cons.mp hj').resolve_left hjj)

/-- A split at a recorded boundary: the first `k` segments and the remaining segments. -/
lemma splitPost_take (hC : ChartValid regs V B C) {k : ℕ}
    (hset : chartSet regs (C.take k) = prefixSet regs C pos)
    (hbefore : ∀ p : ChartPos, p.Valid regs C → StrictBefore regs p pos → p.segIdx < k) :
    SplitPost regs V B C pos (C.take k) (C.drop k) regs where
  left_valid := hC.take k
  right_valid := hC.drop k
  length_le := by simp only [List.length_take, List.length_drop]; omega
  disjoint := hC.disjoint_take_drop k
  left_eq := hset
  union_eq := chartSet_take_union_drop regs C k
  agree p hp hb := hp.agree_take (hbefore p hp hb)

/-- A split of the segment `s_q` at `a_q ≤ x ≤ b_q`, with exact readings of the two halves. -/
lemma splitPost_splitLeft (hC : ChartValid regs V B C) (hpos : pos.Valid regs C)
    (h : regs <+: regs') {lv rv : Fin n → Reg}
    (hlv : ∀ j ∈ B, lv j < regs'.length ∧ evalReg regs' (lv j) =
      (V j).val (Icc (segStart regs C pos.segIdx) (evalReg regs pos.ptReg)))
    (hrv : ∀ j ∈ B, rv j < regs'.length ∧ evalReg regs' (rv j) =
      (V j).val (Icc (evalReg regs pos.ptReg) (segEnd regs C pos.segIdx))) :
    SplitPost regs V B C pos (splitLeft C pos.segIdx pos.ptReg lv)
      (splitRight C pos.segIdx pos.ptReg rv) regs' := by
  have hC' := hC.of_isPrefix h
  have hpos' := hpos.of_isPrefix hC h
  obtain ⟨hq, hx, hax, hxb⟩ := hpos'
  have hS := hC.segStart_of_isPrefix hpos.1 h
  have hE := hC.segEnd_of_isPrefix hpos.1 h
  have hX := evalReg_of_isPrefix h hpos.2.1
  refine ⟨hC'.splitLeft_valid hq hx hax hxb ?_, hC'.splitRight_valid hq hx hax hxb ?_, ?_,
    hC'.disjoint_splitLeft_splitRight hq hx hax hxb, ?_, ?_, fun p hp hb => ?_⟩
  · rw [hS, hX]
    exact hlv
  · rw [hE, hX]
    exact hrv
  · rw [length_splitLeft hq, length_splitRight hq]
    omega
  · rw [chartSet_splitLeft_eq_prefixSet]
    exact hC.prefixSet_of_isPrefix hpos h
  · rw [hC'.splitLeft_union_splitRight hq hax hxb]
    exact hC.chartSet_of_isPrefix h
  · have hb' := (strictBefore_of_isPrefix h hp.2.1 hpos.2.1).mpr hb
    obtain ⟨hv, hset⟩ := (hp.of_isPrefix hC h).agree_splitLeft (rx := pos.ptReg) (lv := lv) hq
      (hb'.imp id fun e => ⟨e.1, e.2.le⟩)
    exact ⟨hv, hset.trans (hC.prefixSet_of_isPrefix hp h)⟩

/-- `splitChartAtPosM` within a query budget `qc`, which is either `|B|` or a position at a
recorded endpoint. -/
theorem splitChartAtPosM_spec_le (hC : ChartValid regs V B C) (hpos : pos.Valid regs C)
    {qc : ℕ} (hqc : B.card ≤ qc ∨ evalReg regs pos.ptReg = segStart regs C pos.segIdx ∨
      evalReg regs pos.ptReg = segEnd regs C pos.segIdx) :
    ProgSpec (splitChartAtPosM C B pos) V regs qc (2 * B.card + 10) fun out regs' =>
      SplitPost regs V B C pos out.1 out.2 regs' := by
  obtain ⟨hq, hx, hax, hxb⟩ := hpos
  have hs := hC.chartSeg_valid hq
  unfold splitChartAtPosM
  refine ProgSpec.bind_sub (emitEq_spec hx hs.valid.1) (Nat.zero_le _) (by omega)
    fun b₁ regs₁ _ ⟨hr₁, hb₁⟩ => ?_
  subst hr₁
  refine ProgSpec.ite' (fun h₁ => ProgSpec.pure_le (splitPost_take hC ?_ ?_)) (fun h₁ => ?_)
  · -- `x = a_q`: the cake before `pos` is the first `q` segments.
    have he : evalReg regs₁ pos.ptReg = segStart regs₁ C pos.segIdx := hb₁.mp h₁
    rw [prefixSet, he, Ico_self, union_empty]
  · intro p hp hb
    rcases hb with hb | ⟨he, hlt⟩
    · exact hb
    · have := hp.2.2.1
      rw [he] at this
      exact absurd (hb₁.mp h₁ ▸ this) (not_le.mpr hlt)
  refine ProgSpec.bind_sub (emitEq_spec hx hs.valid.2.1) (Nat.zero_le _) (by omega)
    fun b₂ regs₂ _ ⟨hr₂, hb₂⟩ => ?_
  subst hr₂
  have hpos : pos.Valid regs₂ C := ⟨hq, hx, hax, hxb⟩
  refine ProgSpec.ite' (fun h₂ => ?_) (fun h₂ => ?_)
  · have he : evalReg regs₂ pos.ptReg = segEnd regs₂ C pos.segIdx := hb₂.mp h₂
    refine ProgSpec.ite' (fun hk => ProgSpec.pure_le (splitPost_take hC ?_ ?_)) (fun hk => ?_)
    · -- `x = b_q` and `s_q = [a_q, b_q)`: the cake before `pos` is the first `q + 1` segments.
      rw [chartSet_take_succ hq, prefixSet, he]
      change _ ∪ (chartSeg C pos.segIdx).seg.kind.toSet _ _ = _
      rw [hk]
      rfl
    · intro p hp hb
      rcases hb with hb | ⟨he, _⟩ <;> omega
    · -- `x = b_q` and `s_q = [a_q, b_q]`: the point `b_q` goes to the right chart.
      refine ProgSpec.bind_sub (emitConst_spec 0) (Nat.zero_le _) (by omega)
        fun z regs₃ hp₃ ⟨hz, hzv⟩ =>
          ProgSpec.pure_le (splitPost_splitLeft hC hpos hp₃ ?_ ?_)
      · intro j hj
        refine ⟨lt_length_of_isPrefix hp₃ (hs.valReg_lt j hj), ?_⟩
        rw [evalReg_of_isPrefix hp₃ (hs.valReg_lt j hj), hs.reading_eq j hj, hs.val_eq_Icc, he]
        rfl
      · intro j _
        refine ⟨hz, ?_⟩
        rw [hzv, he, Icc_self, (V j).val_singleton]
        simp
  · -- `a_q < x < b_q`: we read the new end for every buyer of the group.
    have hne₁ : evalReg regs₂ pos.ptReg ≠ segStart regs₂ C pos.segIdx :=
      fun e => h₁ (hb₁.mpr e)
    have hne₂ : evalReg regs₂ pos.ptReg ≠ segEnd regs₂ C pos.segIdx :=
      fun e => h₂ (hb₂.mpr e)
    have hcard : B.card ≤ qc := hqc.resolve_right (by rintro (e | e) <;> contradiction)
    refine ProgSpec.bind_sub (readHalvesM_spec (V := V) hs.valid hx hax hxb (groupList B) regs₂
        (List.prefix_refl _) fun j hj => ⟨hs.valReg_lt j (mem_groupList.mp hj),
          (hs.reading_eq j (mem_groupList.mp hj)).trans (hs.val_eq_Icc (V j))⟩)
      (by rw [length_groupList]; omega) (by rw [length_groupList]; omega)
      fun out regs₃ hp₃ hout => ProgSpec.pure_le (splitPost_splitLeft hC hpos hp₃ ?_ ?_)
    · exact fun j hj =>
        ⟨(hout j (mem_groupList.mpr hj)).1, (hout j (mem_groupList.mpr hj)).2.1⟩
    · exact fun j hj => (hout j (mem_groupList.mpr hj)).2.2

/-- `splitChartAtPosM` uses at most `|B|` queries and `2 |B| + 10` operations. -/
theorem splitChartAtPosM_spec (hC : ChartValid regs V B C) (hpos : pos.Valid regs C) :
    ProgSpec (splitChartAtPosM C B pos) V regs B.card (2 * B.card + 10) fun out regs' =>
      SplitPost regs V B C pos out.1 out.2 regs' :=
  splitChartAtPosM_spec_le hC hpos (Or.inl le_rfl)

/-- A split at a recorded endpoint `a_q` or `b_q` uses no query. -/
theorem splitChartAtPosM_spec_endpoint (hC : ChartValid regs V B C) (hpos : pos.Valid regs C)
    (he : evalReg regs pos.ptReg = segStart regs C pos.segIdx ∨
      evalReg regs pos.ptReg = segEnd regs C pos.segIdx) :
    ProgSpec (splitChartAtPosM C B pos) V regs 0 (2 * B.card + 10) fun out regs' =>
      SplitPost regs V B C pos out.1 out.2 regs' :=
  splitChartAtPosM_spec_le hC hpos (Or.inr he)

end Split

/-! ### Cutting off a prefix of a given value -/

/-- Cut off a prefix chart of value `t` (held in `tReg`) for buyer `i` from `C`: a mark followed
by a split that reads the new end for the group `B`. -/
def cutAndSplitChartM (C : Chart n) (B : Finset (Fin n)) (i : Fin n) (tReg : Reg) :
    ProgM n (Chart n × Chart n) := do
  let pos ← markChartAtTargetM C i tReg
  splitChartAtPosM C B pos

/-- The outcome of `cutAndSplitChartM C B i tReg`, started from `regs` with `t` in `tReg` and
ending at `regs'`. -/
structure CutPost (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n)) (C : Chart n)
    (i : Fin n) (t : ℝ) (Cl Cr : Chart n) (regs' : List ℝ) : Prop where
  left_valid : ChartValid regs' V B Cl
  right_valid : ChartValid regs' V B Cr
  length_le : Cl.length + Cr.length ≤ C.length + 1
  disjoint : Disjoint (chartSet regs' Cl) (chartSet regs' Cr)
  union_eq : chartSet regs' Cl ∪ chartSet regs' Cr = chartSet regs C
  val_left : (V i).val (chartSet regs' Cl) = t
  val_right : (V i).val (chartSet regs' Cr) = (V i).val (chartSet regs C) - t
  left_eq : ∃ pos : ChartPos, pos.Valid regs' C ∧ chartSet regs' Cl = prefixSet regs' C pos

section Cut

variable {regs regs₁ regs' : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)}
  {C : Chart n} {i : Fin n} {t : ℝ}

lemma cutPost_of (hC : ChartValid regs V B C) (h₁ : regs <+: regs₁) (h₂ : regs₁ <+: regs')
    {pos : ChartPos} (hm : MarkPost regs V C i t pos regs₁) {Cl Cr : Chart n}
    (hs : SplitPost regs₁ V B C pos Cl Cr regs') : CutPost regs V B C i t Cl Cr regs' := by
  have hC₁ := hC.of_isPrefix h₁
  have hU : chartSet regs₁ C = chartSet regs C := hC.chartSet_of_isPrefix h₁
  have hL : (V i).val (chartSet regs' Cl) = t := by rw [hs.left_eq, hm.val_eq]
  refine ⟨hs.left_valid, hs.right_valid, hs.length_le, hs.disjoint, hs.union_eq.trans hU, hL, ?_,
    ⟨pos, hm.valid.of_isPrefix hC₁ h₂,
      by rw [hs.left_eq, hC₁.prefixSet_of_isPrefix hm.valid h₂]⟩⟩
  have := hs.val_add i
  rw [hL, hU] at this
  linarith

/-- `cutAndSplitChartM` within a query budget `qc`, which is either `1 + |B|` or a boundary
target. -/
theorem cutAndSplitChartM_spec_le (hC : ChartValid regs V B C) (hne : C ≠ []) (hi : i ∈ B)
    {tReg : Reg} (htReg : tReg < regs.length) (ht0 : 0 ≤ evalReg regs tReg)
    (ht1 : evalReg regs tReg ≤ (V i).val (chartSet regs C)) {qc : ℕ}
    (hqc : 1 + B.card ≤ qc ∨ ∃ q ≤ C.length, prefixReading regs C i q = evalReg regs tReg) :
    ProgSpec (cutAndSplitChartM C B i tReg) V regs qc (6 * C.length + 2 * B.card + 20)
      fun out regs' => CutPost regs V B C i (evalReg regs tReg) out.1 out.2 regs' := by
  rcases hqc with hqc | hb
  · refine ProgSpec.bind_sub (markChartAtTargetM_spec hC hne hi htReg ht0 ht1) (by omega)
      (by omega) fun pos regs₁ hp₁ hm => ?_
    exact (splitChartAtPosM_spec (hC.of_isPrefix hp₁) hm.valid).mono (by omega) (by omega)
      fun _ _ hp₂ hs => cutPost_of hC hp₁ hp₂ hm hs
  · refine ProgSpec.bind_sub (markChartAtTargetM_spec_boundary hC hne hi htReg ht0 ht1 hb)
      (Nat.zero_le _) (by omega) fun pos regs₁ hp₁ hm => ?_
    have he : evalReg regs₁ pos.ptReg = segStart regs₁ C pos.segIdx ∨
        evalReg regs₁ pos.ptReg = segEnd regs₁ C pos.segIdx := by
      rcases hm.endpoint_of_boundary hb with e | e <;> rw [e]
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact (splitChartAtPosM_spec_endpoint (hC.of_isPrefix hp₁) hm.valid he).mono (Nat.zero_le _)
      (by omega) fun _ _ hp₂ hs => cutPost_of hC hp₁ hp₂ hm hs

/-- `cutAndSplitChartM` uses at most `1 + |B|` queries and `6 m + 2 |B| + 20` operations. -/
theorem cutAndSplitChartM_spec (hC : ChartValid regs V B C) (hne : C ≠ []) (hi : i ∈ B)
    {tReg : Reg} (htReg : tReg < regs.length) (ht0 : 0 ≤ evalReg regs tReg)
    (ht1 : evalReg regs tReg ≤ (V i).val (chartSet regs C)) :
    ProgSpec (cutAndSplitChartM C B i tReg) V regs (1 + B.card) (6 * C.length + 2 * B.card + 20)
      fun out regs' => CutPost regs V B C i (evalReg regs tReg) out.1 out.2 regs' :=
  cutAndSplitChartM_spec_le hC hne hi htReg ht0 ht1 (Or.inl le_rfl)

/-- A boundary target `t = P_q` is cut off with no query. -/
theorem cutAndSplitChartM_spec_boundary (hC : ChartValid regs V B C) (hne : C ≠ []) (hi : i ∈ B)
    {tReg : Reg} (htReg : tReg < regs.length) (ht0 : 0 ≤ evalReg regs tReg)
    (ht1 : evalReg regs tReg ≤ (V i).val (chartSet regs C))
    (hb : ∃ q ≤ C.length, prefixReading regs C i q = evalReg regs tReg) :
    ProgSpec (cutAndSplitChartM C B i tReg) V regs 0 (6 * C.length + 2 * B.card + 20)
      fun out regs' => CutPost regs V B C i (evalReg regs tReg) out.1 out.2 regs' :=
  cutAndSplitChartM_spec_le hC hne hi htReg ht0 ht1 (Or.inr hb)

end Cut

/-! ### Sorting and deduplicating marks -/

/-- Insert `p` into a list of positions sorted in chart order. -/
def insertPosM (p : ChartPos) : List ChartPos → ProgM n (List ChartPos)
  | [] => pure [p]
  | x :: xs => do
    let b ← cmpChartPosM p x
    if b then pure (p :: x :: xs) else do
      let rest ← insertPosM p xs
      pure (x :: rest)

/-- Insertion sort of positions in chart order, with at most `M ^ 2` comparisons. -/
def sortPosM : List ChartPos → ProgM n (List ChartPos)
  | [] => pure []
  | p :: ps => do
    let sorted ← sortPosM ps
    insertPosM p sorted

/-- Whether two positions are the same: the same segment and equal points. -/
def samePosM (p₁ p₂ : ChartPos) : ProgM n Bool :=
  if p₁.segIdx = p₂.segIdx then emitEq p₁.ptReg p₂.ptReg else pure false

/-- Remove repeated positions from a list sorted in chart order: of two equal neighbors we keep
the second. -/
def dedupPosM : List ChartPos → ProgM n (List ChartPos)
  | [] => pure []
  | [p] => pure [p]
  | p :: p' :: rest => do
    let same ← samePosM p p'
    let tail ← dedupPosM (p' :: rest)
    pure (if same then tail else p :: tail)

section Sorting

variable {regs : List ℝ} {V : Fin n → CakeValuation}

theorem insertPosM_spec {p : ChartPos} (hp : p.ptReg < regs.length) :
    ∀ xs : List ChartPos, (∀ x ∈ xs, x.ptReg < regs.length) →
      xs.Pairwise (AtOrBefore regs) →
      ProgSpec (insertPosM p xs) V regs 0 xs.length fun out regs' =>
        regs' = regs ∧ out.Perm (p :: xs) ∧ out.Pairwise (AtOrBefore regs) := by
  intro xs
  induction xs with
  | nil =>
    exact fun _ _ => ProgSpec.pure_le ⟨rfl, List.Perm.refl _, List.pairwise_singleton _ _⟩
  | cons x xs ih =>
    intro hxs hsorted
    rw [List.pairwise_cons] at hsorted
    rw [insertPosM]
    refine ProgSpec.bind_sub (cmpChartPosM_spec hp (hxs x List.mem_cons_self)) (Nat.zero_le _)
      (by simp) fun b regs₁ _ ⟨hr₁, hbt, hbf⟩ => ?_
    subst regs₁
    refine ProgSpec.ite' (fun hb => ProgSpec.pure_le ⟨rfl, List.Perm.refl _, ?_⟩) (fun hb => ?_)
    · have hpx := hbt.mp hb
      refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons hsorted.1 hsorted.2)
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hpx
      · exact hpx.trans (hsorted.1 y hy)
    have hxp := (hbf.mp (by simpa using hb)).atOrBefore
    refine ProgSpec.bind_sub (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hsorted.2)
      (Nat.zero_le _) (by simp) fun rest regs₂ _ ⟨hr₂, hperm, hrest⟩ => ?_
    subst regs₂
    refine ProgSpec.pure_le ⟨rfl, (hperm.cons x).trans (List.Perm.swap p x xs), ?_⟩
    refine List.Pairwise.cons (fun y hy => ?_) hrest
    rcases List.mem_cons.mp (hperm.mem_iff.mp hy) with rfl | hy
    · exact hxp
    · exact hsorted.1 y hy

theorem sortPosM_spec :
    ∀ ps : List ChartPos, (∀ p ∈ ps, p.ptReg < regs.length) →
      ProgSpec (sortPosM ps) V regs 0 (ps.length * ps.length) fun out regs' =>
        regs' = regs ∧ out.Perm ps ∧ out.Pairwise (AtOrBefore regs) := by
  intro ps
  induction ps with
  | nil => exact fun _ => ProgSpec.pure_le ⟨rfl, List.Perm.refl _, List.Pairwise.nil⟩
  | cons p ps ih =>
    intro hps
    have hsq : (ps.length + 1) * (ps.length + 1) = ps.length * ps.length + 2 * ps.length + 1 := by
      ring
    rw [sortPosM]
    refine ProgSpec.bind_sub (ih fun y hy => hps y (List.mem_cons_of_mem _ hy)) (Nat.zero_le _)
      (by simp only [List.length_cons, hsq]; omega)
      fun sorted regs₁ _ ⟨hr₁, hperm, hsorted⟩ => ?_
    subst regs₁
    refine (insertPosM_spec (hps p List.mem_cons_self) sorted
      (fun y hy => hps y (List.mem_cons_of_mem _ (hperm.mem_iff.mp hy))) hsorted).mono le_rfl
      (by rw [hperm.length_eq]; simp only [List.length_cons, hsq]; omega)
      fun out _ _ ⟨hr, hperm', hout⟩ => ⟨hr, hperm'.trans (hperm.cons p), hout⟩

theorem samePosM_spec {p₁ p₂ : ChartPos} (h₁ : p₁.ptReg < regs.length)
    (h₂ : p₂.ptReg < regs.length) :
    ProgSpec (samePosM p₁ p₂) V regs 0 2 fun b regs' =>
      regs' = regs ∧ (b = true ↔ SamePos regs p₁ p₂) := by
  unfold samePosM
  refine ProgSpec.ite'
    (fun he => (emitEq_spec h₁ h₂).weaken fun b regs' _ ⟨hr, hb⟩ => ⟨hr, ?_⟩)
    (fun he => ProgSpec.pure_le ⟨rfl, ?_⟩)
  · rw [hb]
    exact ⟨fun e => ⟨he, e⟩, And.right⟩
  · simp only [Bool.false_eq_true, false_iff]
    exact fun h => he h.1

theorem dedupPosM_spec :
    ∀ ps : List ChartPos, (∀ p ∈ ps, p.ptReg < regs.length) →
      ps.Pairwise (AtOrBefore regs) →
      ProgSpec (dedupPosM ps) V regs 0 (2 * ps.length) fun out regs' =>
        regs' = regs ∧ out.Pairwise (StrictBefore regs) ∧ List.Sublist out ps ∧
          ∀ p ∈ ps, ∃ p' ∈ out, SamePos regs p p' := by
  intro ps
  induction ps with
  | nil =>
    exact fun _ _ => ProgSpec.pure_le ⟨rfl, List.Pairwise.nil, List.Sublist.slnil,
      fun _ hp => absurd hp List.not_mem_nil⟩
  | cons p ps ih =>
    intro hps hsorted
    cases ps with
    | nil =>
      refine ProgSpec.pure_le ⟨rfl, List.pairwise_singleton _ _, List.Sublist.refl _,
        fun y hy => ⟨y, hy, rfl, rfl⟩⟩
    | cons p' rest =>
      rw [dedupPosM]
      have hps' : ∀ y ∈ p' :: rest, y.ptReg < regs.length :=
        fun y hy => hps y (List.mem_cons_of_mem _ hy)
      rw [List.pairwise_cons] at hsorted
      refine ProgSpec.bind_sub
        (samePosM_spec (hps p List.mem_cons_self) (hps' p' List.mem_cons_self)) (Nat.zero_le _)
        (by simp only [List.length_cons]; omega) fun same regs₁ _ ⟨hr₁, hsame⟩ => ?_
      subst regs₁
      refine ProgSpec.bind_sub (ih hps' hsorted.2) (Nat.zero_le _)
        (by simp only [List.length_cons]; omega)
        fun tail regs₂ _ ⟨hr₂, htail, hsub, hcov⟩ => ?_
      subst regs₂
      refine ProgSpec.pure_le ⟨rfl, ?_⟩
      cases same with
      | true =>
        -- `p` repeats `p'`, and we drop it.
        have hpp' := hsame.mp rfl
        refine ⟨htail, hsub.cons _, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · obtain ⟨y', hy', hs'⟩ := hcov p' List.mem_cons_self
          exact ⟨y', hy', hpp'.trans hs'⟩
        · exact hcov y hy
      | false =>
        have hlt : StrictBefore regs p p' :=
          (hsorted.1 p' List.mem_cons_self).strictBefore_of_not_samePos
            fun h => Bool.false_ne_true (hsame.mpr h)
        refine ⟨List.Pairwise.cons (fun y hy => ?_) htail, hsub.cons_cons _, fun y hy => ?_⟩
        · have hsorted' := hsorted.2
          rw [List.pairwise_cons] at hsorted'
          rcases List.mem_cons.mp (hsub.subset hy) with rfl | hy'
          · exact hlt
          · exact hlt.trans_atOrBefore (hsorted'.1 y hy')
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨y, List.mem_cons_self, rfl, rfl⟩
          · obtain ⟨y', hy', hs'⟩ := hcov y hy
            exact ⟨y', List.mem_cons_of_mem _ hy', hs'⟩

end Sorting

/-! ### Partitioning a chart at marks -/

/-- Split the chart `L` at the marks `desc`, which are strictly decreasing in chart order. We
split at the last mark first, so that every earlier mark stays a position of the left chart, with
the same cake before it. The pieces come out in chart order. -/
def splitDescM (B : Finset (Fin n)) : Chart n → List ChartPos → ProgM n (List (Chart n))
  | L, [] => pure [L]
  | L, p :: ps => do
    let lr ← splitChartAtPosM L B p
    let pieces ← splitDescM B lr.1 ps
    pure (pieces ++ [lr.2])

/-- Partition the chart `C` at a list of marks, such as the template or spare marks of
Section 4.3. We sort the marks in chart order, remove repeated positions, and split `C` at every
remaining mark, reading the new ends for the buyers in `readers`. We return the distinct marks in
chart order and the pieces of `C` between them. -/
def partitionChartAtMarksM (C : Chart n) (readers : Finset (Fin n)) (marks : List ChartPos) :
    ProgM n (List ChartPos × List (Chart n)) := do
  let sorted ← sortPosM marks
  let distinct ← dedupPosM sorted
  let pieces ← splitDescM readers C distinct.reverse
  pure (distinct, pieces)

/-- The pieces of `C` between the marks `asc`, listed in chart order, started from `regs` and
ending at `regs'`. Together the pieces form one valid chart for `B` that refines `C`, and the
first `k + 1` pieces are exactly the cake before the `k`-th mark. -/
structure PiecesPost (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (C : Chart n) (asc : List ChartPos) (pieces : List (Chart n)) (regs' : List ℝ) : Prop where
  length_eq : pieces.length = asc.length + 1
  valid : ChartValid regs' V B pieces.flatten
  length_flatten_le : pieces.flatten.length ≤ C.length + asc.length
  union_eq : chartSet regs' pieces.flatten = chartSet regs C
  prefix_eq : ∀ (k : ℕ) (hk : k < asc.length),
    chartSet regs' (pieces.take (k + 1)).flatten = prefixSet regs C asc[k]

/-- The outcome of `partitionChartAtMarksM C B marks`, started from `regs` and ending at
`regs'`. The marks `distinct` are strictly increasing in chart order, each of them is one of the
given marks, and each given mark is the same position as one of them. -/
structure PartitionPost (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (C : Chart n) (marks distinct : List ChartPos) (pieces : List (Chart n)) (regs' : List ℝ) :
    Prop where
  sorted : distinct.Pairwise (StrictBefore regs)
  mem_marks : ∀ p ∈ distinct, p ∈ marks
  covers : ∀ p ∈ marks, ∃ p' ∈ distinct, SamePos regs p p'
  pieces_post : PiecesPost regs V B C distinct pieces regs'

section Partition

variable {regs regs' : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)}
  {C : Chart n}

lemma ChartValid.append {C₁ C₂ : Chart n} (h₁ : ChartValid regs V B C₁)
    (h₂ : ChartValid regs V B C₂) (hd : Disjoint (chartSet regs C₁) (chartSet regs C₂)) :
    ChartValid regs V B (C₁ ++ C₂) := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact h₁.seg_valid s hs
    · exact h₂.seg_valid s hs
  · rw [List.pairwise_append]
    exact ⟨h₁.pairwise_disjoint, h₂.pairwise_disjoint, fun s hs t ht =>
      hd.mono (subset_chartSet hs) (subset_chartSet ht)⟩

/-- The charts of a list whose concatenation is a valid chart are pairwise disjoint. -/
lemma ChartValid.pairwise_disjoint_of_flatten {Ls : List (Chart n)}
    (h : ChartValid regs V B Ls.flatten) :
    Ls.Pairwise fun A A' => Disjoint (chartSet regs A) (chartSet regs A') := by
  induction Ls with
  | nil => exact List.Pairwise.nil
  | cons A Ls ih =>
    rw [List.flatten_cons] at h
    have hpw := h.pairwise_disjoint
    rw [List.pairwise_append] at hpw
    refine List.Pairwise.cons (fun A' hA' => ?_) (ih (h.sublist (List.sublist_append_right _ _)))
    exact disjoint_biUnion_list fun s hs t ht =>
      hpw.2.2 s hs t (List.mem_flatten.mpr ⟨A', hA', ht⟩)

lemma sublist_flatten_take (Ls : List (Chart n)) (k : ℕ) :
    List.Sublist (Ls.take k).flatten Ls.flatten := by
  conv_rhs => rw [← List.take_append_drop k Ls]
  rw [List.flatten_append]
  exact List.sublist_append_left _ _

/-- The pieces are pairwise disjoint. -/
lemma PiecesPost.pairwise_disjoint {asc : List ChartPos} {pieces : List (Chart n)}
    (h : PiecesPost regs V B C asc pieces regs') :
    pieces.Pairwise fun A A' => Disjoint (chartSet regs' A) (chartSet regs' A') :=
  h.valid.pairwise_disjoint_of_flatten

/-- Every piece is a valid chart for `B`. -/
lemma PiecesPost.piece_valid {asc : List ChartPos} {pieces : List (Chart n)}
    (h : PiecesPost regs V B C asc pieces regs') {A : Chart n} (hA : A ∈ pieces) :
    ChartValid regs' V B A :=
  h.valid.sublist (List.sublist_flatten_of_mem hA)

/-- For a buyer `j ∈ B`, the value of the cake before the `k`-th mark is the sum of the readings
of the first `k + 1` pieces. -/
lemma PiecesPost.val_prefixSet_eq_totalReading {asc : List ChartPos} {pieces : List (Chart n)}
    (h : PiecesPost regs V B C asc pieces regs') {k : ℕ} (hk : k < asc.length) {j : Fin n}
    (hj : j ∈ B) :
    (V j).val (prefixSet regs C asc[k]) = totalReading regs' (pieces.take (k + 1)).flatten j := by
  rw [← h.prefix_eq k hk,
    (h.valid.sublist (sublist_flatten_take pieces (k + 1))).val_chartSet_eq_totalReading hj]

/-- Every given mark has the cake before it as a union of first pieces. -/
lemma PartitionPost.prefixSet_of_mem {marks distinct : List ChartPos} {pieces : List (Chart n)}
    (h : PartitionPost regs V B C marks distinct pieces regs') {p : ChartPos} (hp : p ∈ marks) :
    ∃ (k : ℕ) (hk : k < distinct.length), distinct[k] ∈ distinct ∧
      chartSet regs' (pieces.take (k + 1)).flatten = prefixSet regs C p := by
  obtain ⟨p', hp', hs⟩ := h.covers p hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp'
  exact ⟨k, hk, hp', by rw [h.pieces_post.prefix_eq k hk, hs.prefixSet_eq C]⟩

theorem splitDescM_spec :
    ∀ (desc : List ChartPos) (L : Chart n) (regs : List ℝ), ChartValid regs V B L →
      (∀ p ∈ desc, p.Valid regs L) → desc.Pairwise (fun a b => StrictBefore regs b a) →
      ProgSpec (splitDescM B L desc) V regs (desc.length * B.card)
        (desc.length * (2 * B.card + 10)) fun pieces regs' =>
          PiecesPost regs V B L desc.reverse pieces regs' := by
  intro desc
  induction desc with
  | nil =>
    intro L regs hL _ _
    refine ProgSpec.pure_le ⟨rfl, by simpa using hL, by simp, by simp, fun k hk => ?_⟩
    simp at hk
  | cons p ps ih =>
    intro L regs hL hps hdesc
    rw [List.pairwise_cons] at hdesc
    have hq : (ps.length + 1) * B.card = ps.length * B.card + B.card := by ring
    have hop : (ps.length + 1) * (2 * B.card + 10) =
        ps.length * (2 * B.card + 10) + (2 * B.card + 10) := by ring
    rw [splitDescM]
    refine ProgSpec.bind_sub (splitChartAtPosM_spec hL (hps p List.mem_cons_self))
      (by simp only [List.length_cons, hq]; omega) (by simp only [List.length_cons, hop]; omega)
      fun lr regs₁ hp₁ hs => ?_
    have hps' : ∀ y ∈ ps, y.Valid regs₁ lr.1 := fun y hy =>
      (hs.agree y (hps y (List.mem_cons_of_mem _ hy)) (hdesc.1 y hy)).1
    have hdesc' : ps.Pairwise (fun a b => StrictBefore regs₁ b a) :=
      hdesc.2.imp_of_mem fun {a b} ha hb hab =>
        (strictBefore_of_isPrefix hp₁ (hps b (List.mem_cons_of_mem _ hb)).2.1
          (hps a (List.mem_cons_of_mem _ ha)).2.1).mpr hab
    refine ProgSpec.bind_sub (ih lr.1 regs₁ hs.left_valid hps' hdesc')
      (by simp only [List.length_cons, hq]; omega) (by simp only [List.length_cons, hop]; omega)
      fun pieces regs₂ hp₂ hP => ProgSpec.pure_le ?_
    have hRset : chartSet regs₂ lr.2 = chartSet regs₁ lr.2 :=
      hs.right_valid.chartSet_of_isPrefix hp₂
    have hlenP : pieces.length = ps.length + 1 := by rw [hP.length_eq, List.length_reverse]
    rw [List.reverse_cons]
    refine ⟨?_, ?_, ?_, ?_, fun k hk => ?_⟩
    · simp [hlenP]
    · rw [List.flatten_append, List.flatten_singleton]
      refine hP.valid.append (hs.right_valid.of_isPrefix hp₂) ?_
      rw [hP.union_eq, hRset]
      exact hs.disjoint
    · have h₁ := hP.length_flatten_le
      have h₂ := hs.length_le
      simp only [List.flatten_append, List.flatten_singleton, List.length_append,
        List.length_reverse, List.length_singleton] at h₁ ⊢
      omega
    · rw [List.flatten_append, List.flatten_singleton, chartSet_append, hP.union_eq, hRset,
        hs.union_eq]
    · simp only [List.length_append, List.length_reverse, List.length_singleton] at hk
      rcases Nat.lt_or_ge k ps.length with hk' | hk'
      · have hkr : k < ps.reverse.length := by rw [List.length_reverse]; exact hk'
        rw [List.take_append_of_le_length (by omega), List.getElem_append_left hkr,
          hP.prefix_eq k hkr]
        have hmem : ps.reverse[k] ∈ ps := List.mem_reverse.mp (List.getElem_mem hkr)
        exact (hs.agree _ (hps _ (List.mem_cons_of_mem _ hmem)) (hdesc.1 _ hmem)).2
      · obtain rfl : k = ps.length := by omega
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
          List.getElem_concat_length (by simp), hP.union_eq, hs.left_eq]

/-- `partitionChartAtMarksM` with `M` marks uses at most `M |B|` queries and
`M ^ 2 + M (2 |B| + 12)` operations. -/
theorem partitionChartAtMarksM_spec (hC : ChartValid regs V B C) {marks : List ChartPos}
    (hmarks : ∀ p ∈ marks, p.Valid regs C) :
    ProgSpec (partitionChartAtMarksM C B marks) V regs (marks.length * B.card)
      (marks.length * marks.length + marks.length * (2 * B.card + 12)) fun out regs' =>
        PartitionPost regs V B C marks out.1 out.2 regs' := by
  have hreg : ∀ p ∈ marks, p.ptReg < regs.length := fun p hp => (hmarks p hp).2.1
  unfold partitionChartAtMarksM
  refine ProgSpec.bind_sub (sortPosM_spec marks hreg) (Nat.zero_le _) (by omega)
    fun sorted regs₁ _ ⟨hr₁, hperm, hsorted⟩ => ?_
  subst regs₁
  have hsreg : ∀ p ∈ sorted, p.ptReg < regs.length := fun p hp => hreg p (hperm.mem_iff.mp hp)
  have hsq : marks.length * (2 * B.card + 12) =
      marks.length * (2 * B.card + 10) + 2 * marks.length := by ring
  refine ProgSpec.bind_sub (dedupPosM_spec sorted hsreg hsorted) (Nat.zero_le _)
    (by rw [hperm.length_eq, hsq]; omega)
    fun distinct regs₂ _ ⟨hr₂, hdist, hsub, hcov⟩ => ?_
  subst regs₂
  have hmem : ∀ p ∈ distinct, p ∈ marks := fun p hp => hperm.mem_iff.mp (hsub.subset hp)
  have hlen : distinct.length ≤ marks.length := hsub.length_le.trans hperm.length_eq.le
  have hq := Nat.mul_le_mul_right B.card hlen
  have hop := Nat.mul_le_mul_right (2 * B.card + 10) hlen
  refine ProgSpec.bind_sub (splitDescM_spec distinct.reverse C regs hC
      (fun p hp => hmarks p (hmem p (List.mem_reverse.mp hp))) (List.pairwise_reverse.mpr hdist))
    (by rw [List.length_reverse]; omega) (by rw [List.length_reverse, hperm.length_eq, hsq]; omega)
    fun pieces regs₃ _ hP => ProgSpec.pure_le ⟨hdist, hmem,
      fun p hp => hcov p (hperm.mem_iff.mpr hp), by rwa [List.reverse_reverse] at hP⟩

end Partition

end LeanAlmostCubic.Section1
