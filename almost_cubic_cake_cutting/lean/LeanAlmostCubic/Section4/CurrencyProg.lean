import LeanAlmostCubic.ProgM
import LeanAlmostCubic.ProgSortMedian
import LeanAlmostCubic.Section1.MatchingProg
import LeanAlmostCubic.Section1.ChartsProg
import LeanAlmostCubic.Section4.CurrencyMath

/-!
# Section 4.3 as register programs: pricing in a common currency

This file runs Section 4.3 of `good_docs/near_cubic.tex` (lines 557–638, PDF pp. 10–11) as
`ProgM n` programs. The mathematics is in `Section4/CurrencyMath.lean`. The physical parents are
charts (`Section1/Charts.lean`): a template chart `CT`, a spare chart `CS`, and payment and backup
charts for every label, all valid for a group `B` of buyers. The stage has `k` rows, and row `i`
belongs to the buyer `bOf i ∈ B`. Values are measured in `U` units: register `uR i` holds
`u i = v_{bOf i}(U) > 0`, and the reference length of a piece is its value to the reference row
`r` divided by `u r`.

* **Marking the template** (`markTemplateAndDebitsM`, lines 558–584). We mark the short and long
  template prefixes of reference lengths `L_s` and `L_ℓ` and read them for every row. If some row
  values the short prefix below `L_s / 2`, we split it off (`.earlySplitOnShort`), which is a
  measured split by `Currency.short_prefix_split` (`ShortSplitPost`). Otherwise we clip the
  requested targets of every row at the row's value of the long prefix and mark them on the
  template, with the empty prefix at zero and one recorded endpoint per repeated target
  (`markListM`). We read every mark for the reference row only. The nominal lengths form a
  monotone lookup table, a clipped target has nominal length exactly `L_ℓ`, and a target below
  the row's value of the short prefix has nominal length at most `L_s` (`TemplatePost`).
* **Realizing the credits** (`realizeNominalPlacementPaymentsM`, lines 585–600). For a nominal
  table we compute a maximum-weight matching `M` with its least credits `p`. The matching uses no
  clipped term and `0 ≤ p_j ≤ 3 k L_s` (`nominal_matching_bounds`, and
  `nominal_matching_templateView` via `Currency.maxWeight_nom` and `Currency.nom_credits_le`).
  We compute the cyclic transfers `y = Currency.transferY p` (`transfersM`), cut the payment
  prefixes of reference length `y_j` off the payment charts, read them for every row, and compute
  the paid table and its gaps (`PaymentsPost`).
* **Turning a failed comparison into a pair** (lines 601–621). `edgeList1` and `edgeList2` build
  the two lists of a tested edge, and `edgeLists_facts` shows that their reference lengths differ
  by the nominal supported slack and their values to the row by at most the gap.
  `alignEdgeOnSpareM` aligns two lists on the spare, with one endpoint per cumulative target, and
  gets the interval `E_{ij}` between the two ends. If `v_i(E_{ij}) - g_{ij} > 0`, a piece and its
  spare mate differ by at least `(v_i(E_{ij}) - g_{ij}) / (8 N)` in row `i`
  (`Currency.alignment_witness`, `align_witness_exists`), and we read both for every row
  (`AlignPost`). `alignTestedEdgeM` combines the two steps, and for an open edge `E_{ij}` has
  reference length equal to the nominal supported slack (`alignTestedEdgeM_spec`).
  `alignTemplateIntervalOnSpareM` aligns a single interval between two template marks.
* **The witness cap and the backups** (`checkWitnessCapAndBackupM`, lines 625–632). We compute
  `D_i = Currency.discCap` of the recorded witnesses. If some `D_i > F N⁻⁶⁵⁰`, a piece is farther
  than `F N⁻⁶⁵⁰ / 2 > F N⁻⁵⁰⁰⁰` from its reference value (`Currency.discCap_split`,
  `WitnessSplitPost`). Otherwise we mark every payment also on its backup and on the spare, add the
  largest discrepancy of each row as a witness, and check the cap again (`CapOkPost`).
  `backupSwitchM` switches a single payment to its backup, which changes every comparison and
  every shortfall by at most `4 D_i` (`CapOkPost.backup_switch`, via `Currency.backup_switch`).

Every program comes with a `ProgSpec` whose budgets are explicit in `k` and the chart lengths.
With at most `3 k` targets per row and charts of length `O(k²)`, they are `O(k²)` queries and
`O(k⁴)` operations (`templateQ_le`, `templateOps_le`, and so on). Every chart split of the
stage adds at most one segment, i.e., its two halves have at most one more segment than the chart
they come from (`ShortSplitPost.len_sum` and `PrefixCut.len_sum`, the latter for the payment cuts
in `PaymentsPost.pay_cut` and the backup cuts in `CapOkPost.backup_cut`).

## Deviations from the text

* A target of the template is a prefix, which we record as the template interval from
  `startPos`, so reading it for every row takes two queries per row instead of one.
* The physical marks do not form a `Currency.TemplateView` in general, since the reference buyer
  may have plateaus, so the program specs use `NominalTableOK`, which holds for any recorded
  table. The `TemplateView` version is `nominal_matching_templateView`.
* The witness of `alignEdgeOnSpareM` is the first piece whose discrepancy reaches the threshold
  `(v_i(E_{ij}) - g_{ij}) / (8 N)`, and an early split on a witness returns the offending piece
  as a `PieceSrc` (a template or spare interval, or a chart).
-/

set_option maxRecDepth 100000

namespace LeanAlmostCubic.Section4

open Section1 Section1.ChartPos

variable {n : ℕ} {V : Fin n → CakeValuation}

/-! ## Constants as rationals -/

namespace CurrencyProg

/-- `L_s = 20 F N⁻⁸ = 20 N⁻⁹` as a rational. -/
def LsQ (k : ℕ) : ℚ := 20 / (1000 * (k : ℚ)) ^ 9

/-- `L_ℓ = F N⁻³ = N⁻⁴` as a rational. -/
def LlQ (k : ℕ) : ℚ := 1 / (1000 * (k : ℚ)) ^ 4

/-- The witness cap `F N⁻⁶⁵⁰ = N⁻⁶⁵¹` as a rational. -/
def capQ (k : ℕ) : ℚ := 1 / (1000 * (k : ℚ)) ^ 651

/-- The witness divisor `8 N` as a rational. -/
def eightNQ (k : ℕ) : ℚ := 8 * (1000 * (k : ℚ))

theorem LsQ_cast (k : ℕ) : ((LsQ k : ℚ) : ℝ) = Currency.L_short k := by
  rw [Currency.L_short_eq, Currency.N_slots_cast, LsQ]
  push_cast
  rw [div_eq_mul_inv, inv_pow]

theorem LlQ_cast (k : ℕ) : ((LlQ k : ℚ) : ℝ) = Currency.L_long k := by
  rw [Currency.L_long_eq, Currency.N_slots_cast, LlQ]
  push_cast
  rw [one_div, inv_pow]

/-- The witness cap `F N⁻⁶⁵⁰`. -/
noncomputable def capR (k : ℕ) : ℝ := Currency.F_cap k * (Currency.N_slots k : ℝ)⁻¹ ^ 650

theorem capR_eq (k : ℕ) : capR k = Currency.F_cap k * (Currency.N_slots k : ℝ)⁻¹ ^ 650 := rfl

attribute [irreducible] capR

theorem capQ_cast (k : ℕ) : ((capQ k : ℚ) : ℝ) = capR k := by
  rw [capQ, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_natCast, capR_eq, Currency.F_cap_eq, Currency.N_slots_cast]
  generalize (1000 * (k : ℝ)) = x
  rw [one_div, inv_pow, ← mul_inv, ← pow_succ']

theorem eightNQ_cast (k : ℕ) : ((eightNQ k : ℚ) : ℝ) = 8 * (Currency.N_slots k : ℝ) := by
  rw [Currency.N_slots_cast, eightNQ]
  push_cast
  ring

/-! ## Generic tools -/

/-- `tabulateM` with queries: if every call `g x` stays within `q` queries and `op` operations,
the whole table stays within `k q` queries and `k op` operations. -/
theorem tabulateM_specQ {β : Type} [Inhabited β] {k : ℕ} {g : Fin k → ProgM n β}
    {regs : List ℝ} {q op : ℕ} (P : Fin k → β → List ℝ → Prop)
    (hP : ∀ x b regs₁ regs₂, regs₁.IsPrefix regs₂ → P x b regs₁ → P x b regs₂)
    (hg : ∀ x regsCur, regs.IsPrefix regsCur → ProgSpec (g x) V regsCur q op (P x)) :
    ProgSpec (tabulateM k g) V regs (k * q) (k * op) fun f regs' => ∀ x, P x (f x) regs' := by
  unfold tabulateM
  refine ProgSpec.bind_le (ProgSpec.mapM_pointwise (l := List.finRange k) (f := g)
      (fun i b regs' => ∀ h : i < k, P ⟨i, h⟩ b regs') q op
      (fun i b regs₁ regs₂ hp hb h => hP _ _ _ _ hp (hb h)) fun i hi regsCur hp => ?_)
    (fun l regs₁ _ hl => ProgSpec.pure ?_) (q₂ := 0) (op₂ := 0) (by simp) (by simp)
  · have hik : i < k := by simpa using hi
    have hget : (List.finRange k)[i] = ⟨i, hik⟩ := Fin.ext (by simp)
    rw [hget]
    exact (hg _ regsCur hp).weaken fun b regs' _ hb _ => hb
  · intro x
    have hx : (x : ℕ) < l.length := by rw [hl.1, List.length_finRange]; exact x.2
    show P x (l.getD x default) regs₁
    rw [List.getD_eq_getElem _ _ hx]
    exact hl.2 x hx x.2

/-- Scan a list for its first element that passes a register-preserving test. -/
def findFirstM {α : Type} (test : α → ProgM n Bool) : List α → ProgM n (Option α)
  | [] => pure none
  | a :: as => do
    let b ← test a
    if b then pure (some a) else findFirstM test as

theorem findFirstM_spec {α : Type} {test : α → ProgM n Bool} {P : α → Prop} {regs : List ℝ}
    {c : ℕ} (l : List α)
    (ht : ∀ a ∈ l, ProgSpec (test a) V regs 0 c fun b regs' => regs' = regs ∧ (b = true ↔ P a)) :
    ProgSpec (findFirstM test l) V regs 0 (l.length * c) fun o regs' => regs' = regs ∧
      (o = none → ∀ a ∈ l, ¬ P a) ∧ (∀ a, o = some a → a ∈ l ∧ P a) := by
  induction l with
  | nil => exact ProgSpec.pure_le ⟨rfl, fun _ a h => absurd h List.not_mem_nil, fun _ h => by
      cases h⟩
  | cons a as ih =>
    rw [findFirstM]
    refine ProgSpec.bind_sub (ht a List.mem_cons_self) le_rfl
      (by rw [List.length_cons, Nat.succ_mul]; omega) fun b regs₁ _ ⟨hr₁, hb⟩ => ?_
    subst hr₁
    refine ProgSpec.ite' (fun h => ProgSpec.pure_le ⟨rfl, (fun h' => by cases h'), fun a' h' => ?_⟩)
      (fun h => ?_)
    · cases h'
      exact ⟨List.mem_cons_self, hb.mp h⟩
    · refine (ih fun a' ha' => ht a' (List.mem_cons_of_mem _ ha')).mono le_rfl
        (by rw [List.length_cons, Nat.succ_mul, Nat.add_sub_cancel]) fun o regs' _ ⟨hr, hn, hs⟩ =>
          ⟨hr, fun ho a' ha' => ?_, fun a' ho => ?_⟩
      · rcases List.mem_cons.mp ha' with rfl | ha'
        · exact fun hp => h (hb.mpr hp)
        · exact hn ho a' ha'
      · exact ⟨List.mem_cons_of_mem _ (hs a' ho).1, (hs a' ho).2⟩

/-- A list `Forall₂`-related to `List.ofFn f`, read as a function with `getD`. -/
theorem forall₂_ofFn_getD {α β : Type} {R : α → β → Prop} {T : ℕ} {f : Fin T → α} {l : List β}
    (d : β) (h : List.Forall₂ R (List.ofFn f) l) (a : Fin T) : R (f a) (l.getD a d) := by
  obtain ⟨hlen, hR⟩ := List.forall₂_iff_get.mp h
  have h₁ : (a : ℕ) < (List.ofFn f).length := by rw [List.length_ofFn]; exact a.2
  have h₂ : (a : ℕ) < l.length := hlen ▸ h₁
  have := hR a h₁ h₂
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn] at this
  rw [List.getD_eq_getElem _ _ h₂]
  exact this

/-! ## Reading the cake before a position -/

/-- `V_j` of the cake of `C` before `pos`: the recorded readings of the segments before it, plus
one evaluation from the start of its segment to the point. -/
def readPrefixValM (C : Chart n) (pos : ChartPos) (j : Fin n) : ProgM n Reg := do
  let acc ← totalChartValM (C.take pos.segIdx) j
  let e ← emitEval j (chartSeg C pos.segIdx).seg.leftReg pos.ptReg
  emitAdd acc e

section ReadPrefix

variable {regs : List ℝ} {B : Finset (Fin n)} {C : Chart n} {pos : ChartPos}

theorem readPrefixValM_spec (hC : ChartValid regs V B C) (hp : pos.Valid regs C) {j : Fin n}
    (hj : j ∈ B) :
    ProgSpec (readPrefixValM C pos j) V regs 1 (C.length + 2) fun out regs' =>
      RegHolds regs' out ((V j).val (prefixSet regs C pos)) := by
  obtain ⟨hq, hx, hax, hxb⟩ := hp
  have hs := hC.chartSeg_valid hq
  have htake : (C.take pos.segIdx).length + 1 ≤ C.length + 1 := by
    rw [List.length_take]; omega
  refine ProgSpec.bind_sub (totalChartValM_spec (hC.take pos.segIdx) hj) (Nat.zero_le _)
    (by omega) fun acc regs₁ hp₁ ⟨ha, hav⟩ => ?_
  have hl := evalReg_of_isPrefix hp₁ hs.valid.1
  have hxr := evalReg_of_isPrefix hp₁ hx
  have h0 : 0 ≤ segStart regs C pos.segIdx := hC.segStart_nonneg hq
  have h1 : segEnd regs C pos.segIdx ≤ 1 := hC.segEnd_le_one hq
  refine ProgSpec.bind_sub (emitEval_spec j (lt_length_of_isPrefix hp₁ hs.valid.1)
      (lt_length_of_isPrefix hp₁ hx) (by rw [hl]; exact h0) (by rw [hl, hxr]; exact hax)
      (by rw [hxr]; exact hxb.trans h1)) le_rfl (Nat.zero_le _)
    fun e regs₂ hp₂ ⟨he, hev⟩ => ?_
  refine (emitAdd_spec (lt_length_of_isPrefix hp₂ ha) he).mono (by omega) (by omega)
    fun out regs₃ _ ⟨ho, hov⟩ => ⟨ho, ?_⟩
  rw [hov, evalReg_of_isPrefix hp₂ ha, hav, hev, hl, hxr, hC.val_prefixSet ⟨hq, hx, hax, hxb⟩]
  rfl

/-- The normalized value `V_j(prefix) / u` of the cake before `pos`. -/
def readNormM (C : Chart n) (pos : ChartPos) (j : Fin n) (uR : Reg) : ProgM n Reg := do
  let v ← readPrefixValM C pos j
  emitDiv v uR

theorem readNormM_spec (hC : ChartValid regs V B C) (hp : pos.Valid regs C) {j : Fin n}
    (hj : j ∈ B) {uR : Reg} {u : ℝ} (hu : RegHolds regs uR u) (hu0 : u ≠ 0) :
    ProgSpec (readNormM C pos j uR) V regs 1 (C.length + 3) fun out regs' =>
      RegHolds regs' out ((V j).val (prefixSet regs C pos) / u) := by
  refine ProgSpec.bind_sub (readPrefixValM_spec hC hp hj) le_rfl (by omega)
    fun v regs₁ hp₁ hv => ?_
  have hu₁ := hu.mono hp₁
  refine (emitDiv_spec hv.1 hu₁.1 (by rw [hu₁.2]; exact hu0)).mono (Nat.zero_le _) (by omega)
    fun out regs₂ _ ⟨ho, hov⟩ => ⟨ho, by rw [hov, hv.2, hu₁.2]⟩

end ReadPrefix

/-! ## Chart order from values -/

section Order

variable {regs : List ℝ} {B : Finset (Fin n)} {C : Chart n} {p q : ChartPos}

/-- If some buyer values the cake before `p` strictly less than the cake before `q`, then `p` is
at or before `q`. -/
theorem atOrBefore_of_val_lt (hC : ChartValid regs V B C) (hq : q.Valid regs C) {j : Fin n}
    (h : (V j).val (prefixSet regs C p) < (V j).val (prefixSet regs C q)) :
    AtOrBefore regs p q := by
  rcases atOrBefore_total regs p q with h' | h'
  · exact h'
  · exact absurd (hC.val_prefixSet_mono hq h' j) (not_le.mpr h)

/-- If some buyer values the cake before `p` strictly less than the cake before `q`, then every
buyer values it at most as much. -/
theorem val_le_of_val_lt (hC : ChartValid regs V B C) (hp : p.Valid regs C)
    (hq : q.Valid regs C) {j : Fin n}
    (h : (V j).val (prefixSet regs C p) < (V j).val (prefixSet regs C q)) (ℓ : Fin n) :
    (V ℓ).val (prefixSet regs C p) ≤ (V ℓ).val (prefixSet regs C q) :=
  hC.val_prefixSet_mono hp (atOrBefore_of_val_lt hC hq h) ℓ

end Order

/-! ## Marking targets with one endpoint per target

`markOneM` marks a target `x` (in the cutter's `U` units) on a chart. A target `x ≤ 0` gets the
empty prefix at the start of the chart, and a target that was already marked reuses its endpoint,
so equal targets share one endpoint. Otherwise we cut at `x u_c` for the cutter and read the cake
before the mark for the reader, in the reader's `U` units. -/

/-- The start of a chart, whose prefix is empty. -/
def startPos (C : Chart n) : ChartPos := ⟨0, (chartSeg C 0).seg.leftReg⟩

theorem startPos_valid {regs : List ℝ} {B : Finset (Fin n)} {C : Chart n}
    (hC : ChartValid regs V B C) (hne : C ≠ []) : (startPos C).Valid regs C :=
  hC.start_valid (List.length_pos_of_ne_nil hne)

theorem prefixSet_startPos (regs : List ℝ) (C : Chart n) : prefixSet regs C (startPos C) = ∅ := by
  rw [startPos, prefixSet_start, List.take_zero, chartSet_nil]

/-- The facts recorded for a mark: `pos` is a valid position of `C`, the cutter values the cake
before it at `x u_c`, and the reader values it at `v u_r`. -/
def PosFacts (regs : List ℝ) (V : Fin n → CakeValuation) (C : Chart n) (cutter reader : Fin n)
    (uc ur x : ℝ) (pos : ChartPos) (v : ℝ) : Prop :=
  pos.Valid regs C ∧ (V cutter).val (prefixSet regs C pos) = x * uc ∧
    (V reader).val (prefixSet regs C pos) = v * ur

theorem PosFacts.mono {regs regs' : List ℝ} {B : Finset (Fin n)} {C : Chart n}
    {cutter reader : Fin n} {uc ur x : ℝ} {pos : ChartPos} {v : ℝ} (hC : ChartValid regs V B C)
    (h : regs <+: regs') (hp : PosFacts regs V C cutter reader uc ur x pos v) :
    PosFacts regs' V C cutter reader uc ur x pos v := by
  refine ⟨hp.1.of_isPrefix hC h, ?_, ?_⟩
  · rw [hC.prefixSet_of_isPrefix hp.1 h]; exact hp.2.1
  · rw [hC.prefixSet_of_isPrefix hp.1 h]; exact hp.2.2

/-- An entry of the list of marked targets: the target register, the mark and the reader's
value register. -/
abbrev MarkEntry : Type := Reg × ChartPos × Reg

/-- The marked targets are positive, recorded, and pairwise distinct. -/
def DoneOK (regs : List ℝ) (V : Fin n → CakeValuation) (C : Chart n) (cutter reader : Fin n)
    (uc ur : ℝ) (done : List MarkEntry) : Prop :=
  (∀ e ∈ done, e.1 < regs.length ∧ e.2.2 < regs.length ∧ 0 < evalReg regs e.1 ∧
    PosFacts regs V C cutter reader uc ur (evalReg regs e.1) e.2.1 (evalReg regs e.2.2)) ∧
  (done.map fun e => evalReg regs e.1).Nodup

theorem DoneOK.mono {regs regs' : List ℝ} {B : Finset (Fin n)} {C : Chart n}
    {cutter reader : Fin n} {uc ur : ℝ} {done : List MarkEntry} (hC : ChartValid regs V B C)
    (h : regs <+: regs') (hd : DoneOK regs V C cutter reader uc ur done) :
    DoneOK regs' V C cutter reader uc ur done := by
  have hmap : (done.map fun e => evalReg regs' e.1) = done.map fun e => evalReg regs e.1 :=
    List.map_congr_left fun e he => evalReg_of_isPrefix h (hd.1 e he).1
  refine ⟨fun e he => ?_, hmap ▸ hd.2⟩
  obtain ⟨h1, h2, h3, h4⟩ := hd.1 e he
  refine ⟨lt_length_of_isPrefix h h1, lt_length_of_isPrefix h h2, ?_, ?_⟩
  · rw [evalReg_of_isPrefix h h1]; exact h3
  · rw [evalReg_of_isPrefix h h1, evalReg_of_isPrefix h h2]; exact h4.mono hC h

/-- What we know about the mark `o` of a target with value `x`, given the final list `done` of
marked targets. -/
def OutOK (regs : List ℝ) (V : Fin n → CakeValuation) (C : Chart n) (cutter reader : Fin n)
    (uc ur : ℝ) (zeroR : Reg) (x : ℝ) (o : ChartPos × Reg) (done : List MarkEntry) : Prop :=
  o.2 < regs.length ∧ PosFacts regs V C cutter reader uc ur x o.1 (evalReg regs o.2) ∧
    (0 < x → ∃ e ∈ done, evalReg regs e.1 = x ∧ e.2 = o) ∧ (x ≤ 0 → o = (startPos C, zeroR))

theorem OutOK.mono {regs regs' : List ℝ} {B : Finset (Fin n)} {C : Chart n}
    {cutter reader : Fin n} {uc ur : ℝ} {zeroR : Reg} {x : ℝ} {o : ChartPos × Reg}
    {done done' : List MarkEntry} (hC : ChartValid regs V B C) (h : regs <+: regs')
    (hdone : ∀ e ∈ done, e.1 < regs.length) (hsub : ∀ e ∈ done, e ∈ done')
    (ho : OutOK regs V C cutter reader uc ur zeroR x o done) :
    OutOK regs' V C cutter reader uc ur zeroR x o done' := by
  obtain ⟨h1, h2, h3, h4⟩ := ho
  refine ⟨lt_length_of_isPrefix h h1, ?_, fun hx => ?_, h4⟩
  · rw [evalReg_of_isPrefix h h1]; exact h2.mono hC h
  · obtain ⟨e, he, hev, heo⟩ := h3 hx
    exact ⟨e, hsub e he, by rw [evalReg_of_isPrefix h (hdone e he)]; exact hev, heo⟩

/-- **One endpoint per target.** Two marks of the same target value are the same. -/
theorem OutOK.unique {regs : List ℝ} {C : Chart n} {cutter reader : Fin n} {uc ur : ℝ}
    {zeroR : Reg} {x : ℝ} {o₁ o₂ : ChartPos × Reg} {done : List MarkEntry}
    (hd : DoneOK regs V C cutter reader uc ur done)
    (h₁ : OutOK regs V C cutter reader uc ur zeroR x o₁ done)
    (h₂ : OutOK regs V C cutter reader uc ur zeroR x o₂ done) : o₁ = o₂ := by
  rcases le_or_gt x 0 with hx | hx
  · rw [h₁.2.2.2 hx, h₂.2.2.2 hx]
  · obtain ⟨e₁, he₁, hv₁, rfl⟩ := h₁.2.2.1 hx
    obtain ⟨e₂, he₂, hv₂, rfl⟩ := h₂.2.2.1 hx
    rw [List.inj_on_of_nodup_map hd.2 he₁ he₂ (hv₁.trans hv₂.symm)]

/-- **The reader's values are monotone in the targets.** -/
theorem OutOK.reader_mono {regs : List ℝ} {B : Finset (Fin n)} {C : Chart n}
    {cutter reader : Fin n} {uc ur : ℝ} {zeroR : Reg} {x₁ x₂ : ℝ} {o₁ o₂ : ChartPos × Reg}
    {done : List MarkEntry} (hC : ChartValid regs V B C) (huc : 0 < uc) (hur : 0 < ur)
    (hd : DoneOK regs V C cutter reader uc ur done)
    (h₁ : OutOK regs V C cutter reader uc ur zeroR x₁ o₁ done)
    (h₂ : OutOK regs V C cutter reader uc ur zeroR x₂ o₂ done) (hx : x₁ ≤ x₂) :
    evalReg regs o₁.2 ≤ evalReg regs o₂.2 := by
  rcases hx.lt_or_eq with hx | hx
  · have hlt : (V cutter).val (prefixSet regs C o₁.1) < (V cutter).val (prefixSet regs C o₂.1) := by
      rw [h₁.2.1.2.1, h₂.2.1.2.1]
      exact mul_lt_mul_of_pos_right hx huc
    have := val_le_of_val_lt hC h₁.2.1.1 h₂.2.1.1 hlt reader
    rw [h₁.2.1.2.2, h₂.2.1.2.2] at this
    exact le_of_mul_le_mul_right this hur
  · subst hx
    rw [h₁.unique hd h₂]

/-- Mark the target held in `x`, or reuse the empty prefix or an earlier endpoint. -/
def markOneM (C : Chart n) (cutter reader : Fin n) (uCut uRead zeroR x : Reg)
    (done : List MarkEntry) : ProgM n ((ChartPos × Reg) × List MarkEntry) := do
  let isZero ← emitLe x zeroR
  if isZero then pure ((startPos C, zeroR), done) else do
    let found ← findFirstM (fun e : MarkEntry => emitEq x e.1) done
    match found with
    | some e => pure (e.2, done)
    | none => do
      let raw ← emitMul x uCut
      let pos ← markChartAtTargetM C cutter raw
      let vN ← readNormM C pos reader uRead
      pure ((pos, vN), done ++ [(x, pos, vN)])

/-- Mark a list of targets, threading the list of marked targets. -/
def markListM (C : Chart n) (cutter reader : Fin n) (uCut uRead zeroR : Reg) :
    List Reg → List MarkEntry → ProgM n (List (ChartPos × Reg) × List MarkEntry)
  | [], done => pure ([], done)
  | x :: xs, done => do
    let o ← markOneM C cutter reader uCut uRead zeroR x done
    let rest ← markListM C cutter reader uCut uRead zeroR xs o.2
    pure (o.1 :: rest.1, rest.2)

section Mark

variable {regs₀ : List ℝ} {B : Finset (Fin n)} {C : Chart n} {cutter reader : Fin n}
  {uCut uRead zeroR : Reg} {uc ur : ℝ}

/-- The budget of one mark: `2 D` for the scan of the marked targets, and one cut and one read. -/
def markStepOps (D m : ℕ) : ℕ := 2 * D + 7 * m + 20

theorem markOneM_spec {regs : List ℝ} (hC : ChartValid regs V B C) (hne : C ≠ [])
    (hcut : cutter ∈ B) (hread : reader ∈ B) (huc : RegHolds regs uCut uc)
    (hur : RegHolds regs uRead ur) (huc0 : 0 < uc) (hur0 : 0 < ur) (hz : RegHolds regs zeroR 0)
    {x : Reg} (hx : x < regs.length) (hx0 : 0 ≤ evalReg regs x)
    (hxC : evalReg regs x * uc ≤ (V cutter).val (chartSet regs C))
    {done : List MarkEntry} (hdone : DoneOK regs V C cutter reader uc ur done) {D : ℕ}
    (hD : done.length ≤ D) :
    ProgSpec (markOneM C cutter reader uCut uRead zeroR x done) V regs 2
      (markStepOps D C.length) fun out regs' =>
        OutOK regs' V C cutter reader uc ur zeroR (evalReg regs x) out.1 out.2 ∧
        DoneOK regs' V C cutter reader uc ur out.2 ∧ (∀ e ∈ done, e ∈ out.2) ∧
        out.2.length ≤ done.length + 1 := by
  unfold markOneM markStepOps
  refine ProgSpec.bind_sub (emitLe_spec hx hz.1) (Nat.zero_le _) (by omega)
    fun isZero regs₁ _ ⟨hr₁, hle, hgt⟩ => ?_
  subst hr₁
  refine ProgSpec.ite' (fun h => ProgSpec.pure_le ⟨⟨hz.1, ⟨startPos_valid hC hne, ?_, ?_⟩,
      fun hpos => ?_, fun _ => rfl⟩, hdone, fun e he => he, Nat.le_succ _⟩) (fun h => ?_)
  · have hx' : evalReg regs₁ x ≤ 0 := by rw [← hz.2]; exact hle.mp h
    rw [prefixSet_startPos, (V cutter).val_empty, le_antisymm hx' hx0, zero_mul]
  · rw [prefixSet_startPos, (V reader).val_empty, hz.2, zero_mul]
  · have hx' : evalReg regs₁ x ≤ 0 := by rw [← hz.2]; exact hle.mp h
    exact absurd hpos (not_lt.mpr hx')
  have hpos : 0 < evalReg regs₁ x := by
    have := hgt.mp (by simpa using h)
    rwa [hz.2] at this
  refine ProgSpec.bind_sub (findFirstM_spec (P := fun e : MarkEntry =>
      evalReg regs₁ x = evalReg regs₁ e.1) done fun e he => emitEq_spec hx (hdone.1 e he).1)
    (Nat.zero_le _) (by omega) fun found regs₂ _ ⟨hr₂, hnone, hsome⟩ => ?_
  subst hr₂
  cases found with
  | some e =>
    obtain ⟨he, hev⟩ := hsome e rfl
    obtain ⟨h1, h2, _, h4⟩ := hdone.1 e he
    refine ProgSpec.pure_le ?_
    dsimp only
    refine ⟨⟨h2, ?_, fun _ => ⟨e, he, hev.symm, rfl⟩, fun h' => absurd h' (not_le.mpr hpos)⟩,
      hdone, fun e he => he, Nat.le_succ _⟩
    rw [hev]; exact h4
  | none =>
    have hnew : ∀ e ∈ done, evalReg regs₂ e.1 ≠ evalReg regs₂ x :=
      fun e he h' => hnone rfl e he h'.symm
    refine ProgSpec.bind_sub (emitMul_spec hx huc.1) (Nat.zero_le _) (by omega)
      fun raw regs₃ hp₃ ⟨hraw, hrawv⟩ => ?_
    have hC₃ := hC.of_isPrefix hp₃
    have hrawv' : evalReg regs₃ raw = evalReg regs₂ x * uc := by rw [hrawv, huc.2]
    refine ProgSpec.bind_sub (markChartAtTargetM_spec hC₃ hne hcut hraw
        (by rw [hrawv']; positivity)
        (by rw [hrawv', hC.chartSet_of_isPrefix hp₃]; exact hxC)) (by omega) (by omega)
      fun pos regs₄ hp₄ hm => ?_
    have hC₄ := hC₃.of_isPrefix hp₄
    have hur₄ := (hur.mono hp₃).mono hp₄
    refine ProgSpec.bind_sub (readNormM_spec hC₄ hm.valid hread hur₄ hur0.ne') (by omega)
      (by omega) fun vN regs₅ hp₅ hvN => ProgSpec.pure_le ?_
    have hp₃₅ := hp₄.trans hp₅
    have hp₂₅ := hp₃.trans hp₃₅
    have hxv : evalReg regs₅ x = evalReg regs₂ x := evalReg_of_isPrefix hp₂₅ hx
    have hfacts : PosFacts regs₅ V C cutter reader uc ur (evalReg regs₂ x) pos
        (evalReg regs₅ vN) := by
      have hP : PosFacts regs₄ V C cutter reader uc ur (evalReg regs₂ x) pos
          ((V reader).val (prefixSet regs₄ C pos) / ur) :=
        ⟨hm.valid, by rw [hm.val_eq, hrawv'], by field_simp⟩
      rw [hvN.2]
      exact hP.mono hC₄ hp₅
    refine ⟨⟨hvN.1, hfacts, fun _ => ⟨(x, pos, vN), by simp, hxv, rfl⟩,
      fun h' => absurd h' (not_le.mpr hpos)⟩, ⟨fun e he => ?_, ?_⟩, fun e he => by simp [he],
      by simp⟩
    · rcases List.mem_append.mp he with he | he
      · exact ((hdone.mono hC hp₂₅).1 e he)
      · rw [List.mem_singleton] at he
        subst he
        exact ⟨lt_length_of_isPrefix hp₂₅ hx, hvN.1, by rw [hxv]; exact hpos, by
          rw [hxv]; exact hfacts⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨(hdone.mono hC hp₂₅).2, List.nodup_singleton _, fun a ha b hb => ?_⟩
      rw [List.map_singleton, List.mem_singleton] at hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      subst hb
      rw [evalReg_of_isPrefix hp₂₅ (hdone.1 e he).1, hxv]
      exact hnew e he

theorem markListM_spec (hC : ChartValid regs₀ V B C) (hne : C ≠ []) (hcut : cutter ∈ B)
    (hread : reader ∈ B) (huc : RegHolds regs₀ uCut uc) (hur : RegHolds regs₀ uRead ur)
    (huc0 : 0 < uc) (hur0 : 0 < ur) (hz : RegHolds regs₀ zeroR 0) {D : ℕ} :
    ∀ (xs : List Reg) (done : List MarkEntry) (regs : List ℝ), regs₀ <+: regs →
      (∀ x ∈ xs, x < regs.length ∧ 0 ≤ evalReg regs x ∧
        evalReg regs x * uc ≤ (V cutter).val (chartSet regs₀ C)) →
      DoneOK regs V C cutter reader uc ur done → done.length + xs.length ≤ D →
      ProgSpec (markListM C cutter reader uCut uRead zeroR xs done) V regs (2 * xs.length)
        (xs.length * markStepOps D C.length) fun out regs' =>
          List.Forall₂ (fun x o => OutOK regs' V C cutter reader uc ur zeroR (evalReg regs' x) o
            out.2) xs out.1 ∧
          DoneOK regs' V C cutter reader uc ur out.2 ∧ (∀ e ∈ done, e ∈ out.2) := by
  intro xs
  induction xs with
  | nil =>
    intro done regs _ _ hd _
    exact ProgSpec.pure_le ⟨List.Forall₂.nil, hd, fun e he => he⟩
  | cons x xs ih =>
    intro done regs hp hxs hd hD
    have hC' := hC.of_isPrefix hp
    obtain ⟨hx, hx0, hxC⟩ := hxs x List.mem_cons_self
    rw [markListM]
    refine ProgSpec.bind_sub (markOneM_spec hC' hne hcut hread (huc.mono hp) (hur.mono hp) huc0
        hur0 (hz.mono hp) hx hx0 (by rw [hC.chartSet_of_isPrefix hp]; exact hxC) hd
        (D := D) (by simp only [List.length_cons] at hD; omega)) (by simp only [List.length_cons]; omega)
      (by rw [List.length_cons, Nat.succ_mul]; omega)
      fun o regs₁ hp₁ ⟨ho, hd₁, hsub₁, hlen₁⟩ => ?_
    have hxs' : ∀ x' ∈ xs, x' < regs₁.length ∧ 0 ≤ evalReg regs₁ x' ∧
        evalReg regs₁ x' * uc ≤ (V cutter).val (chartSet regs₀ C) := by
      intro x' hx'
      obtain ⟨a, b, c⟩ := hxs x' (List.mem_cons_of_mem _ hx')
      rw [evalReg_of_isPrefix hp₁ a]
      exact ⟨lt_length_of_isPrefix hp₁ a, b, c⟩
    refine ProgSpec.bind_sub (ih o.2 regs₁ (hp.trans hp₁) hxs' hd₁
        (by simp only [List.length_cons] at hD; omega)) (by simp only [List.length_cons]; omega)
      (by rw [List.length_cons, Nat.succ_mul, Nat.add_sub_cancel])
      fun rest regs₂ hp₂ ⟨hrest, hd₂, hsub₂⟩ => ProgSpec.pure_le ⟨?_, hd₂, fun e he =>
        hsub₂ e (hsub₁ e he)⟩
    refine List.Forall₂.cons ?_ hrest
    rw [evalReg_of_isPrefix (hp₁.trans hp₂) hx]
    exact ho.mono (hC'.of_isPrefix hp₁) hp₂ (fun e he => (hd₁.1 e he).1) hsub₂

end Mark

/-! ## List helpers -/

theorem forall₂_getD {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (d₁ : α)
    (d₂ : β) (h : List.Forall₂ R l₁ l₂) {a : ℕ} (ha : a < l₁.length) :
    R (l₁.getD a d₁) (l₂.getD a d₂) := by
  obtain ⟨hlen, hR⟩ := List.forall₂_iff_get.mp h
  have := hR a ha (hlen ▸ ha)
  rw [List.get_eq_getElem, List.get_eq_getElem] at this
  rwa [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ (hlen ▸ ha)]

theorem getD_ofFn {α : Type} {T : ℕ} (f : Fin T → α) (d : α) (a : Fin T) :
    (List.ofFn f).getD a d = f a := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact a.2), List.getElem_ofFn]

/-- Clip every target at the value held in `lr`. No register is written. -/
def clipListM (lr : Reg) : List Reg → ProgM n (List Reg)
  | [] => pure []
  | x :: xs => do
    let c ← emitMin x lr
    let cs ← clipListM lr xs
    pure (c :: cs)

theorem clipListM_spec {regs₀ : List ℝ} {lr : Reg} (hlr : lr < regs₀.length) :
    ∀ (xs : List Reg) (regs : List ℝ), regs₀ <+: regs → (∀ x ∈ xs, x < regs₀.length) →
      ProgSpec (clipListM lr xs) V regs 0 xs.length fun cs regs' =>
        List.Forall₂ (fun x c => RegHolds regs' c (min (evalReg regs₀ x) (evalReg regs₀ lr)))
          xs cs := by
  intro xs
  induction xs with
  | nil => exact fun _ _ _ => ProgSpec.pure_le List.Forall₂.nil
  | cons x xs ih =>
    intro regs hp hxs
    have hx := hxs x List.mem_cons_self
    rw [clipListM]
    refine ProgSpec.bind_sub (emitMin_spec (lt_length_of_isPrefix hp hx)
        (lt_length_of_isPrefix hp hlr)) le_rfl (by simp) fun c regs₁ hp₁ ⟨hc, hcv⟩ => ?_
    refine ProgSpec.bind_sub (ih regs₁ (hp.trans hp₁) fun x' hx' => hxs x'
        (List.mem_cons_of_mem _ hx')) le_rfl (by simp) fun cs regs₂ hp₂ hcs =>
      ProgSpec.pure_le (List.Forall₂.cons ?_ hcs)
    refine (show RegHolds regs₁ c (min (evalReg regs₀ x) (evalReg regs₀ lr)) from ⟨hc, ?_⟩).mono hp₂
    rw [hcv, evalReg_of_isPrefix hp hx, evalReg_of_isPrefix hp hlr]

theorem forall₂_exists_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => cases hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-! ## Consequences of one endpoint per target -/

section OutFacts

variable {regs : List ℝ} {B : Finset (Fin n)} {C : Chart n} {cutter reader : Fin n} {uc ur : ℝ}
  {zeroR : Reg} {done : List MarkEntry}

/-- A marked target is its own output. -/
theorem OutOK.of_mem (hd : DoneOK regs V C cutter reader uc ur done) {e : MarkEntry}
    (he : e ∈ done) : OutOK regs V C cutter reader uc ur zeroR (evalReg regs e.1) e.2 done := by
  obtain ⟨_, h2, h3, h4⟩ := hd.1 e he
  exact ⟨h2, h4, fun _ => ⟨e, he, rfl, rfl⟩, fun h => absurd h (not_le.mpr h3)⟩

/-- The output for the value of a marked target is that target's endpoint. -/
theorem OutOK.eq_of_mem (hd : DoneOK regs V C cutter reader uc ur done) {e : MarkEntry}
    (he : e ∈ done) {o : ChartPos × Reg}
    (ho : OutOK regs V C cutter reader uc ur zeroR (evalReg regs e.1) o done) : o = e.2 :=
  ho.unique hd (OutOK.of_mem hd he)

/-- A target below the value of the cake before `posS` (in the cutter's units) has a reader value
at most that of the cake before `posS`. -/
theorem OutOK.reader_le_of_lt (hC : ChartValid regs V B C) (huc : 0 < uc) (hur : 0 < ur)
    {x S ρ : ℝ} {o : ChartPos × Reg} (ho : OutOK regs V C cutter reader uc ur zeroR x o done)
    {posS : ChartPos} (hS : posS.Valid regs C)
    (hSc : (V cutter).val (prefixSet regs C posS) = S * uc)
    (hSr : (V reader).val (prefixSet regs C posS) = ρ * ur) (hx : x < S) :
    evalReg regs o.2 ≤ ρ := by
  have hlt : (V cutter).val (prefixSet regs C o.1) < (V cutter).val (prefixSet regs C posS) := by
    rw [ho.2.1.2.1, hSc]
    exact mul_lt_mul_of_pos_right hx huc
  have := val_le_of_val_lt hC ho.2.1.1 hS hlt reader
  rw [ho.2.1.2.2, hSr] at this
  exact le_of_mul_le_mul_right this hur

/-- The reader value of every mark is nonnegative. -/
theorem OutOK.reader_nonneg (hur : 0 < ur) {x : ℝ} {o : ChartPos × Reg}
    (ho : OutOK regs V C cutter reader uc ur zeroR x o done) : 0 ≤ evalReg regs o.2 := by
  have h := ho.2.1.2.2
  have h0 := (V reader).val_nonneg (prefixSet regs C o.1)
  rw [h] at h0
  exact nonneg_of_mul_nonneg_left h0 hur

end OutFacts

end CurrencyProg

open CurrencyProg


/-! ## Marking the template (lines 558–584) -/

/-- The recorded template: the short and long prefixes, their values for every row, and for each
row `i` and requested target `a` the clipped target, its mark and its nominal length. -/
structure TemplateMarks (k T : ℕ) where
  posShort : ChartPos
  posLong : ChartPos
  shortN : Fin k → Reg
  longN : Fin k → Reg
  zeroR : Reg
  LlR : Reg
  clip : Fin k → Fin T → Reg
  pos : Fin k → Fin T → ChartPos
  nom : Fin k → Fin T → Reg

/-- The outcome of marking the template: a split on the short prefix, or the recorded template. -/
inductive TemplateOutcome (n k T : ℕ) where
  | earlySplitOnShort (shortChart restTemplate : Chart n)
  | marked (tm : TemplateMarks k T)

/-- One row of the template: clip the targets at the long prefix and mark them, with the long
prefix as the first marked target. -/
def markTemplateRowM (CT : Chart n) (cutter reader : Fin n) (uCut uRead zeroR longR LlR : Reg)
    (posL : ChartPos) {T : ℕ} (tg : Fin T → Reg) : ProgM n (List Reg × List (ChartPos × Reg)) := do
  let cl ← clipListM longR (List.ofFn tg)
  let res ← markListM CT cutter reader uCut uRead zeroR cl [(longR, posL, LlR)]
  pure (cl, res.1)

/-- Find a row whose value of the short prefix is below `L_s / 2`. -/
def firstLowM {k : ℕ} (sN : Fin k → Reg) (halfR : Reg) : ProgM n (Option (Fin k)) :=
  findFirstM (fun i => emitLt (sN i) halfR) (List.finRange k)

/-- **Marking the template and the debits** (lines 558–584). -/
def markTemplateAndDebitsM (CT : Chart n) (B : Finset (Fin n)) {k T : ℕ} (bOf : Fin k → Fin n)
    (r : Fin k) (uR : Fin k → Reg) (tgt : Fin k → Fin T → Reg) :
    ProgM n (TemplateOutcome n k T) := do
  let zeroR ← emitConst 0
  let LsR ← emitConst (LsQ k)
  let LlR ← emitConst (LlQ k)
  let halfR ← emitConst (LsQ k / 2)
  let rawS ← emitMul LsR (uR r)
  let posS ← markChartAtTargetM CT (bOf r) rawS
  let sN ← tabulateM k fun i => readNormM CT posS (bOf i) (uR i)
  let rawL ← emitMul LlR (uR r)
  let posL ← markChartAtTargetM CT (bOf r) rawL
  let lN ← tabulateM k fun i => readNormM CT posL (bOf i) (uR i)
  let low ← firstLowM sN halfR
  match low with
  | some _ => do
    let halves ← splitChartAtPosM CT B posS
    pure (.earlySplitOnShort halves.1 halves.2)
  | none => do
    let rows ← tabulateM k fun i =>
      markTemplateRowM CT (bOf i) (bOf r) (uR i) (uR r) zeroR (lN i) LlR posL (tgt i)
    pure (.marked ⟨posS, posL, sN, lN, zeroR, LlR, fun i a => (rows i).1.getD a 0,
      fun i a => ((rows i).2.getD a (⟨0, 0⟩, 0)).1, fun i a => ((rows i).2.getD a (⟨0, 0⟩, 0)).2⟩)

/-- The query budget of `markTemplateAndDebitsM`: two marks, two reads per row, and at most two
queries per requested target (or a split on the short prefix). -/
def templateQ (k T : ℕ) : ℕ := 2 + 3 * k + k * (2 * T)

/-- The operation budget of `markTemplateAndDebitsM` for a template chart of length `m`. -/
def templateOps (k T m : ℕ) : ℕ :=
  2 * (6 * m + 10) + 2 * (k * (m + 3)) + 3 * k + 20 + k * (T + T * markStepOps (T + 1) m)

section TemplateRow

variable {B : Finset (Fin n)} {CT : Chart n} {cutter reader : Fin n} {uCut uRead zeroR longR LlR : Reg}
  {uc ur L : ℝ} {posL : ChartPos} {T : ℕ}

/-- The outcome of one row of the template: the clipped targets and their marks. -/
def RowPost (regs₀ : List ℝ) (V : Fin n → CakeValuation) (CT : Chart n) (cutter reader : Fin n)
    (uc ur : ℝ) (zeroR longR LlR : Reg) (L : ℝ) (posL : ChartPos) {T : ℕ} (x : Fin T → ℝ)
    (out : List Reg × List (ChartPos × Reg)) (regs' : List ℝ) : Prop :=
  regs₀ <+: regs' ∧ ∃ done : List MarkEntry, DoneOK regs' V CT cutter reader uc ur done ∧
    (longR, posL, LlR) ∈ done ∧ ∀ a : Fin T, RegHolds regs' (out.1.getD a 0) (min (x a) L) ∧
      OutOK regs' V CT cutter reader uc ur zeroR (min (x a) L) (out.2.getD a (⟨0, 0⟩, 0)) done

theorem RowPost.mono {regs₀ regs' regs'' : List ℝ} (hC : ChartValid regs₀ V B CT)
    {x : Fin T → ℝ} {out : List Reg × List (ChartPos × Reg)}
    (h : RowPost regs₀ V CT cutter reader uc ur zeroR longR LlR L posL x out regs')
    (hp : regs' <+: regs'') :
    RowPost regs₀ V CT cutter reader uc ur zeroR longR LlR L posL x out regs'' := by
  obtain ⟨h0, done, hd, hseed, ha⟩ := h
  have hC' := hC.of_isPrefix h0
  refine ⟨h0.trans hp, done, hd.mono hC' hp, hseed, fun a => ⟨(ha a).1.mono hp, ?_⟩⟩
  exact (ha a).2.mono hC' hp (fun e he => (hd.1 e he).1) fun e he => he

theorem markTemplateRowM_spec {regs₀ : List ℝ} (hC : ChartValid regs₀ V B CT) (hne : CT ≠ [])
    (hcut : cutter ∈ B) (hread : reader ∈ B) (huc : RegHolds regs₀ uCut uc)
    (hur : RegHolds regs₀ uRead ur) (huc0 : 0 < uc) (hur0 : 0 < ur) (hz : RegHolds regs₀ zeroR 0)
    (hlong : RegHolds regs₀ longR L) (hL0 : 0 < L)
    (hLC : L * uc ≤ (V cutter).val (chartSet regs₀ CT)) (hLl : LlR < regs₀.length)
    (hseed : PosFacts regs₀ V CT cutter reader uc ur L posL (evalReg regs₀ LlR))
    (tg : Fin T → Reg) (htg : ∀ a, tg a < regs₀.length ∧ 0 ≤ evalReg regs₀ (tg a))
    {regs : List ℝ} (hp : regs₀ <+: regs) :
    ProgSpec (markTemplateRowM CT cutter reader uCut uRead zeroR longR LlR posL tg) V regs
      (2 * T) (T + T * markStepOps (T + 1) CT.length)
      (RowPost regs₀ V CT cutter reader uc ur zeroR longR LlR L posL
        fun a => evalReg regs₀ (tg a)) := by
  unfold markTemplateRowM
  have hmem : ∀ x ∈ List.ofFn tg, x < regs₀.length := by
    intro x hx
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
    exact (htg a).1
  refine ProgSpec.bind_sub (clipListM_spec hlong.1 (List.ofFn tg) regs hp hmem) (Nat.zero_le _)
    (by rw [List.length_ofFn]; omega) fun cl regs₁ hp₁ hcl => ?_
  have hp01 := hp.trans hp₁
  have hC₁ := hC.of_isPrefix hp01
  have hcl' : ∀ c ∈ cl, c < regs₁.length ∧ 0 ≤ evalReg regs₁ c ∧
      evalReg regs₁ c * uc ≤ (V cutter).val (chartSet regs₀ CT) := by
    intro c hc
    obtain ⟨x, hx, hxc⟩ := forall₂_exists_left hcl hc
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
    rw [hxc.2, hlong.2]
    refine ⟨hxc.1, le_min (htg a).2 hL0.le, ?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) huc0.le).trans hLC
  have hseed₁ : DoneOK regs₁ V CT cutter reader uc ur [(longR, posL, LlR)] := by
    refine ⟨fun e he => ?_, List.nodup_singleton _⟩
    rw [List.mem_singleton] at he
    subst he
    have hl := hlong.mono hp01
    refine ⟨hl.1, lt_length_of_isPrefix hp01 hLl, by rw [hl.2]; exact hL0, ?_⟩
    rw [hl.2, evalReg_of_isPrefix hp01 hLl]
    exact hseed.mono hC hp01
  have hlen : cl.length = T := by rw [← hcl.length_eq, List.length_ofFn]
  refine ProgSpec.bind_sub (markListM_spec (D := T + 1) hC₁ hne hcut hread (huc.mono hp01)
      (hur.mono hp01) huc0 hur0 (hz.mono hp01) cl _ regs₁ (List.prefix_refl _)
      (fun c hc => by
        obtain ⟨a, b, c'⟩ := hcl' c hc
        exact ⟨a, b, by rw [hC.chartSet_of_isPrefix hp01]; exact c'⟩) hseed₁
      (by rw [hlen]; simp; omega)) (by rw [hlen]; omega)
      (by rw [hlen, List.length_ofFn]; omega)
    fun res regs₂ hp₂ ⟨hmk, hd₂, hsub₂⟩ => ProgSpec.pure_le ?_
  refine ⟨hp01.trans hp₂, res.2, hd₂, hsub₂ _ List.mem_cons_self, fun a => ?_⟩
  have ha₁ : (a : ℕ) < (List.ofFn tg).length := by rw [List.length_ofFn]; exact a.2
  have hrc := forall₂_getD 0 0 hcl ha₁
  rw [getD_ofFn] at hrc
  have hac : (a : ℕ) < cl.length := by rw [hlen]; exact a.2
  have hro := forall₂_getD 0 (⟨0, 0⟩, 0) hmk hac
  have hcv : evalReg regs₂ (cl.getD a 0) = min (evalReg regs₀ (tg a)) L := by
    rw [evalReg_of_isPrefix hp₂ hrc.1, hrc.2, hlong.2]
  rw [hcv] at hro
  refine ⟨?_, hro⟩
  rw [← hlong.2]
  exact hrc.mono hp₂

end TemplateRow

section TemplatePosts

variable {k T : ℕ}

/-- The value of the cake of `CT` before `pos` to row `i`, in `U` units. -/
noncomputable def nval (regs : List ℝ) (V : Fin n → CakeValuation) (CT : Chart n)
    (bOf : Fin k → Fin n) (u : Fin k → ℝ) (i : Fin k) (pos : ChartPos) : ℝ :=
  (V (bOf i)).val (prefixSet regs CT pos) / u i

/-- The split on the short prefix: the short prefix `Cl` has reference length `L_s`, and some
row values it below `L_s / 2`, so the normalized values differ by more than
`L_s / 2 = 10 F N⁻⁸ > F N⁻⁵⁰⁰⁰` (`Currency.short_prefix_split`). The split adds at most one
segment, i.e., the two halves have at most `CT.length + 1` segments in total (`len_sum`). -/
structure ShortSplitPost (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (CT : Chart n) (bOf : Fin k → Fin n) (r : Fin k) (u : Fin k → ℝ) (Cl Cr : Chart n)
    (regs' : List ℝ) : Prop where
  left_valid : ChartValid regs' V B Cl
  right_valid : ChartValid regs' V B Cr
  disjoint : Disjoint (chartSet regs' Cl) (chartSet regs' Cr)
  union_eq : chartSet regs' Cl ∪ chartSet regs' Cr = chartSet regs CT
  ref_eq : (V (bOf r)).val (chartSet regs' Cl) / u r = Currency.L_short k
  split : ∃ i, (V (bOf i)).val (chartSet regs' Cl) / u i < Currency.L_short k / 2 ∧
    Currency.L_short k / 2 <
      (V (bOf r)).val (chartSet regs' Cl) / u r - (V (bOf i)).val (chartSet regs' Cl) / u i ∧
    Currency.L_short k / 2 = 10 * Currency.F_cap k * (Currency.N_slots k : ℝ)⁻¹ ^ 8 ∧
    Currency.F_cap k * (Currency.N_slots k : ℝ)⁻¹ ^ 5000 < Currency.L_short k / 2
  len_sum : Cl.length + Cr.length ≤ CT.length + 1

/-- The recorded template. Here `x i a` is the requested target `a` of row `i`, the long prefix is
worth `nval … posLong` to row `i`, and the targets are clipped at it. The mark of `a` is worth the
clipped target to row `i` and its nominal length to the reference row `r`. The nominal lengths
are a monotone function of the targets, a clipped target has nominal length exactly `L_ℓ`, the
target `0` has the empty prefix, and every nominal length lies in `[0, L_ℓ]`. A target below the
row's value of the short prefix has nominal length at most `L_s`. -/
structure TemplatePost (regs : List ℝ) (V : Fin n → CakeValuation) (CT : Chart n)
    (bOf : Fin k → Fin n) (r : Fin k) (u : Fin k → ℝ) (x : Fin k → Fin T → ℝ)
    (tm : TemplateMarks k T) (regs' : List ℝ) : Prop where
  chart_valid : ∀ B : Finset (Fin n), ChartValid regs V B CT → ChartValid regs' V B CT
  short_valid : tm.posShort.Valid regs' CT
  short_ref : (V (bOf r)).val (prefixSet regs' CT tm.posShort) = Currency.L_short k * u r
  long_valid : tm.posLong.Valid regs' CT
  long_ref : (V (bOf r)).val (prefixSet regs' CT tm.posLong) = Currency.L_long k * u r
  short_reg : ∀ i, RegHolds regs' (tm.shortN i) (nval regs' V CT bOf u i tm.posShort)
  long_reg : ∀ i, RegHolds regs' (tm.longN i) (nval regs' V CT bOf u i tm.posLong)
  short_ok : ∀ i, Currency.L_short k / 2 ≤ nval regs' V CT bOf u i tm.posShort
  zero_reg : RegHolds regs' tm.zeroR 0
  Ll_reg : RegHolds regs' tm.LlR (Currency.L_long k)
  clip_reg : ∀ i a, RegHolds regs' (tm.clip i a) (min (x i a) (nval regs' V CT bOf u i tm.posLong))
  nom_lt : ∀ i a, tm.nom i a < regs'.length
  mark : ∀ i a, PosFacts regs' V CT (bOf i) (bOf r) (u i) (u r)
    (min (x i a) (nval regs' V CT bOf u i tm.posLong)) (tm.pos i a) (evalReg regs' (tm.nom i a))
  unique : ∀ i a b, x i a = x i b → tm.pos i a = tm.pos i b ∧ tm.nom i a = tm.nom i b
  clipped : ∀ i a, nval regs' V CT bOf u i tm.posLong ≤ x i a →
    tm.pos i a = tm.posLong ∧ tm.nom i a = tm.LlR
  zero : ∀ i a, x i a ≤ 0 → tm.pos i a = startPos CT ∧ tm.nom i a = tm.zeroR
  nom_nonneg : ∀ i a, 0 ≤ evalReg regs' (tm.nom i a)
  nom_le_long : ∀ i a, evalReg regs' (tm.nom i a) ≤ Currency.L_long k
  nom_small : ∀ i a, x i a < nval regs' V CT bOf u i tm.posShort →
    evalReg regs' (tm.nom i a) ≤ Currency.L_short k
  mono : ∀ i a b, x i a ≤ x i b → evalReg regs' (tm.nom i a) ≤ evalReg regs' (tm.nom i b)

/-- The postcondition of `markTemplateAndDebitsM`. -/
def TemplateOutcome.Post (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (CT : Chart n) (bOf : Fin k → Fin n) (r : Fin k) (u : Fin k → ℝ) (x : Fin k → Fin T → ℝ) :
    TemplateOutcome n k T → List ℝ → Prop
  | .earlySplitOnShort Cl Cr, regs' => ShortSplitPost regs V B CT bOf r u Cl Cr regs'
  | .marked tm, regs' => TemplatePost regs V CT bOf r u x tm regs'

end TemplatePosts

section TemplateSpec

variable {k T : ℕ}

theorem RegHolds.of_const {regs : List ℝ} {r : Reg} {q : ℚ} {a : ℝ}
    (h : r < regs.length ∧ evalReg regs r = (q : ℝ)) (hq : (q : ℝ) = a) : RegHolds regs r a :=
  ⟨h.1, h.2.trans hq⟩

/-- **Marking the template and the debits** (lines 558–584). Started with the template chart
`CT` valid for the group `B ∋ bOf i`, positive `U` values `u i` in `uR i`, a long prefix that fits
in the template for the reference row, and nonnegative targets, `markTemplateAndDebitsM` uses at
most `templateQ k T = 2 + 3 k + 2 k T` queries and `templateOps k T m` operations. It either splits
off the short prefix with a measured split (`ShortSplitPost`), or records the template
(`TemplatePost`). -/
theorem markTemplateAndDebitsM_spec (hk : 2 ≤ k) {regs : List ℝ} {B : Finset (Fin n)}
    {CT : Chart n} (hC : ChartValid regs V B CT) {bOf : Fin k → Fin n} (hB : ∀ i, bOf i ∈ B)
    (hBk : B.card ≤ k) {r : Fin k} {uR : Fin k → Reg} {u : Fin k → ℝ}
    (hu : ∀ i, RegHolds regs (uR i) (u i)) (hu0 : ∀ i, 0 < u i)
    (hfit : Currency.L_long k * u r ≤ (V (bOf r)).val (chartSet regs CT))
    {tgt : Fin k → Fin T → Reg}
    (htgt : ∀ i a, tgt i a < regs.length ∧ 0 ≤ evalReg regs (tgt i a)) :
    ProgSpec (markTemplateAndDebitsM CT B bOf r uR tgt) V regs (templateQ k T)
      (templateOps k T CT.length)
      (TemplateOutcome.Post regs V B CT bOf r u fun i a => evalReg regs (tgt i a)) := by
  have hLl0 := Currency.L_long_pos hk
  have hLs0 := Currency.L_short_pos hk
  have hLsl := Currency.L_short_lt_L_long hk
  have hne : CT ≠ [] := by
    rintro rfl
    rw [chartSet_nil, (V (bOf r)).val_empty] at hfit
    have := mul_pos hLl0 (hu0 r)
    linarith
  unfold markTemplateAndDebitsM templateQ templateOps
  -- The constants.
  refine ProgSpec.bind_sub (emitConst_spec 0) (Nat.zero_le _) (by omega)
    fun zeroR regs₁ hp₁ hz => ?_
  replace hz : RegHolds regs₁ zeroR 0 := RegHolds.of_const hz (by simp)
  refine ProgSpec.bind_sub (emitConst_spec (LsQ k)) (Nat.zero_le _) (by omega)
    fun LsR regs₂ hp₂ hLs => ?_
  replace hLs : RegHolds regs₂ LsR (Currency.L_short k) := RegHolds.of_const hLs (LsQ_cast k)
  refine ProgSpec.bind_sub (emitConst_spec (LlQ k)) (Nat.zero_le _) (by omega)
    fun LlR regs₃ hp₃ hLl => ?_
  replace hLl : RegHolds regs₃ LlR (Currency.L_long k) := RegHolds.of_const hLl (LlQ_cast k)
  refine ProgSpec.bind_sub (emitConst_spec (LsQ k / 2)) (Nat.zero_le _) (by omega)
    fun halfR regs₄ hp₄ hhalf => ?_
  replace hhalf : RegHolds regs₄ halfR (Currency.L_short k / 2) :=
    RegHolds.of_const hhalf (by rw [Rat.cast_div, LsQ_cast, Rat.cast_ofNat])
  have hp04 : regs <+: regs₄ := hp₁.trans (hp₂.trans (hp₃.trans hp₄))
  -- The short prefix.
  have hur₄ := (hu r).mono hp04
  refine ProgSpec.bind_sub (emitMul_spec ((hLs.mono hp₃).mono hp₄).1 hur₄.1) (Nat.zero_le _)
    (by omega) fun rawS regs₅ hp₅ ⟨hrS, hrSv⟩ => ?_
  rw [((hLs.mono hp₃).mono hp₄).2, hur₄.2] at hrSv
  have hp05 := hp04.trans hp₅
  have hC₅ := hC.of_isPrefix hp05
  refine ProgSpec.bind_sub (markChartAtTargetM_spec hC₅ hne (hB r) hrS
      (by rw [hrSv]; exact (mul_pos hLs0 (hu0 r)).le)
      (by
        rw [hrSv, hC.chartSet_of_isPrefix hp05]
        exact (mul_le_mul_of_nonneg_right hLsl.le (hu0 r).le).trans hfit)) (by omega) (by omega)
    fun posS regs₆ hp₆ hmS => ?_
  rw [hrSv] at hmS
  have hp06 := hp05.trans hp₆
  have hC₆ := hC.of_isPrefix hp06
  have hSv := hmS.valid
  have hSr := hmS.val_eq
  refine ProgSpec.bind_sub (tabulateM_specQ (q := 1) (op := CT.length + 3)
      (fun i b regsX => regs₆ <+: regsX ∧ RegHolds regsX b (nval regs₆ V CT bOf u i posS))
      (fun _ _ _ _ hp h => ⟨h.1.trans hp, h.2.mono hp⟩) fun i regsX hpX => ?_)
    (by omega) (by omega) fun sN regs₇ hp₇ hsN => ?_
  · refine (readNormM_spec (hC₆.of_isPrefix hpX) (hSv.of_isPrefix hC₆ hpX) (hB i)
      ((hu i).mono (hp06.trans hpX)) (hu0 i).ne').weaken fun out regs' hp' ho => ⟨hpX.trans hp', ?_⟩
    rw [hC₆.prefixSet_of_isPrefix hSv hpX] at ho
    exact ho
  -- The long prefix.
  have hp07 := hp06.trans hp₇
  have hur₇ := (hu r).mono hp07
  have hLl₇ := hLl.mono (hp₄.trans (hp₅.trans (hp₆.trans hp₇)))
  refine ProgSpec.bind_sub (emitMul_spec hLl₇.1 hur₇.1) (Nat.zero_le _) (by omega)
    fun rawL regs₈ hp₈ ⟨hrL, hrLv⟩ => ?_
  rw [hLl₇.2, hur₇.2] at hrLv
  have hp08 := hp07.trans hp₈
  have hC₈ := hC.of_isPrefix hp08
  refine ProgSpec.bind_sub (markChartAtTargetM_spec hC₈ hne (hB r) hrL
      (by rw [hrLv]; exact (mul_pos hLl0 (hu0 r)).le)
      (by rw [hrLv, hC.chartSet_of_isPrefix hp08]; exact hfit)) (by omega) (by omega)
    fun posL regs₉ hp₉ hmL => ?_
  rw [hrLv] at hmL
  have hp09 := hp08.trans hp₉
  have hC₉ := hC.of_isPrefix hp09
  have hLv := hmL.valid
  have hLr := hmL.val_eq
  refine ProgSpec.bind_sub (tabulateM_specQ (q := 1) (op := CT.length + 3)
      (fun i b regsX => regs₉ <+: regsX ∧ RegHolds regsX b (nval regs₉ V CT bOf u i posL))
      (fun _ _ _ _ hp h => ⟨h.1.trans hp, h.2.mono hp⟩) fun i regsX hpX => ?_)
    (by omega) (by omega) fun lN regs₁₀ hp₁₀ hlN => ?_
  · refine (readNormM_spec (hC₉.of_isPrefix hpX) (hLv.of_isPrefix hC₉ hpX) (hB i)
      ((hu i).mono (hp09.trans hpX)) (hu0 i).ne').weaken fun out regs' hp' ho => ⟨hpX.trans hp', ?_⟩
    rw [hC₉.prefixSet_of_isPrefix hLv hpX] at ho
    exact ho
  have hp010 := hp09.trans hp₁₀
  have hC₁₀ := hC.of_isPrefix hp010
  have hp610 : regs₆ <+: regs₁₀ := hp₇.trans (hp₈.trans (hp₉.trans hp₁₀))
  -- The short prefix lies before the long prefix.
  have hSv₁₀ := hSv.of_isPrefix hC₆ hp610
  have hLv₁₀ := hLv.of_isPrefix hC₉ hp₁₀
  have hSr₁₀ : (V (bOf r)).val (prefixSet regs₁₀ CT posS) = Currency.L_short k * u r := by
    rw [hC₆.prefixSet_of_isPrefix hSv hp610, hSr]
  have hLr₁₀ : (V (bOf r)).val (prefixSet regs₁₀ CT posL) = Currency.L_long k * u r := by
    rw [hC₉.prefixSet_of_isPrefix hLv hp₁₀, hLr]
  have hS₆ : ∀ i, nval regs₆ V CT bOf u i posS = nval regs₁₀ V CT bOf u i posS := fun i => by
    rw [nval, nval, hC₆.prefixSet_of_isPrefix hSv hp610]
  have hL₉ : ∀ i, nval regs₉ V CT bOf u i posL = nval regs₁₀ V CT bOf u i posL := fun i => by
    rw [nval, nval, hC₉.prefixSet_of_isPrefix hLv hp₁₀]
  have hSL : ∀ i, nval regs₁₀ V CT bOf u i posS ≤ nval regs₁₀ V CT bOf u i posL := fun i => by
    have hlt : (V (bOf r)).val (prefixSet regs₁₀ CT posS) <
        (V (bOf r)).val (prefixSet regs₁₀ CT posL) := by
      rw [hSr₁₀, hLr₁₀]
      exact mul_lt_mul_of_pos_right hLsl (hu0 r)
    exact div_le_div_of_nonneg_right (val_le_of_val_lt hC₁₀ hSv₁₀ hLv₁₀ hlt (bOf i))
      (hu0 i).le
  -- The short-prefix test.
  have hsN₁₀ : ∀ i, RegHolds regs₁₀ (sN i) (nval regs₁₀ V CT bOf u i posS) := fun i => by
    rw [← hS₆]; exact (hsN i).2.mono (hp₈.trans (hp₉.trans hp₁₀))
  have hhalf₁₀ := hhalf.mono (hp₅.trans (hp₆.trans hp610))
  refine ProgSpec.bind_sub (findFirstM_spec (c := 1) (P := fun i => evalReg regs₁₀ (sN i) <
      evalReg regs₁₀ halfR) (List.finRange k) fun i _ =>
        (emitLt_spec (hsN₁₀ i).1 hhalf₁₀.1).weaken fun _ _ _ h => ⟨h.1, h.2.1⟩)
    (Nat.zero_le _) (by rw [List.length_finRange]; omega) fun low regs₁₁ _ ⟨hr₁₁, hnone, hsome⟩ => ?_
  subst regs₁₁
  rw [List.length_finRange]
  cases low with
  | some i =>
    -- Some row values the short prefix below `L_s / 2`: split it off.
    obtain ⟨-, hlow⟩ := hsome i rfl
    rw [(hsN₁₀ i).2, hhalf₁₀.2] at hlow
    refine ProgSpec.bind_sub (splitChartAtPosM_spec_le hC₁₀ hSv₁₀ (qc := B.card) (Or.inl le_rfl))
      (by omega) (by omega) fun halves regs₁₂ hp₁₂ hs => ProgSpec.pure_le ?_
    have hCl : chartSet regs₁₂ halves.1 = prefixSet regs₁₀ CT posS := hs.left_eq
    have href : (V (bOf r)).val (chartSet regs₁₂ halves.1) / u r = Currency.L_short k := by
      rw [hCl, hSr₁₀]; field_simp [(hu0 r).ne']
    have hlow' : (V (bOf i)).val (chartSet regs₁₂ halves.1) / u i < Currency.L_short k / 2 := by
      rw [hCl]; exact hlow
    obtain ⟨h1, h2, h3⟩ := Currency.short_prefix_split hk href hlow'
    exact ⟨hs.left_valid, hs.right_valid, hs.disjoint,
      hs.union_eq.trans (hC.chartSet_of_isPrefix hp010), href, ⟨i, hlow', h1, h2, h3⟩,
      hs.length_le⟩
  | none =>
    -- Every row values the short prefix at least `L_s / 2`: mark the targets row by row.
    have hok : ∀ i, Currency.L_short k / 2 ≤ nval regs₁₀ V CT bOf u i posS := fun i => by
      have := hnone rfl i (List.mem_finRange i)
      rw [(hsN₁₀ i).2, hhalf₁₀.2] at this
      exact not_lt.mp this
    have hlN₁₀ : ∀ i, RegHolds regs₁₀ (lN i) (nval regs₁₀ V CT bOf u i posL) := fun i => by
      rw [← hL₉]; exact (hlN i).2
    have hL0 : ∀ i, 0 < nval regs₁₀ V CT bOf u i posL := fun i =>
      lt_of_lt_of_le (by linarith) ((hok i).trans (hSL i))
    have hLu : ∀ i, nval regs₁₀ V CT bOf u i posL * u i =
        (V (bOf i)).val (prefixSet regs₁₀ CT posL) := fun i => by
      rw [nval]; field_simp [(hu0 i).ne']
    have hLl₁₀ := hLl₇.mono (hp₈.trans (hp₉.trans hp₁₀))
    have hx : ∀ i, (fun a => evalReg regs₁₀ (tgt i a)) = fun a => evalReg regs (tgt i a) :=
      fun i => funext fun a => evalReg_of_isPrefix hp010 (htgt i a).1
    refine ProgSpec.bind_sub (tabulateM_specQ (q := 2 * T)
        (op := T + T * markStepOps (T + 1) CT.length) (fun i out regsX => RowPost regs₁₀ V CT (bOf i)
        (bOf r) (u i) (u r) zeroR (lN i) LlR (nval regs₁₀ V CT bOf u i posL) posL
        (fun a => evalReg regs (tgt i a)) out regsX)
        (fun _ _ _ _ hp h => h.mono hC₁₀ hp) fun i regsX hpX => ?_)
      (by omega) (by omega) fun rows regs' hp' hrows => ProgSpec.pure_le ?_
    · have hspec := markTemplateRowM_spec (V := V) hC₁₀ hne (hB i) (hB r)
        ((hu i).mono hp010) ((hu r).mono hp010) (hu0 i) (hu0 r)
        (hz.mono (hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans (hp₆.trans hp610))))))
        (hlN₁₀ i) (hL0 i)
        (by rw [hLu]; exact (V (bOf i)).val_mono (hC₁₀.prefixSet_subset_chartSet hLv₁₀))
        hLl₁₀.1 ⟨hLv₁₀, (hLu i).symm, by rw [hLl₁₀.2, hLr₁₀]⟩ (tgt i)
        (fun a => ⟨lt_length_of_isPrefix hp010 (htgt i a).1, by
          rw [evalReg_of_isPrefix hp010 (htgt i a).1]; exact (htgt i a).2⟩) hpX
      rw [hx i] at hspec
      exact hspec
    -- Collect the template.
    have hC' := hC₁₀.of_isPrefix hp'
    have hSv' := hSv₁₀.of_isPrefix hC₁₀ hp'
    have hLv' := hLv₁₀.of_isPrefix hC₁₀ hp'
    have hSp : prefixSet regs' CT posS = prefixSet regs₁₀ CT posS :=
      hC₁₀.prefixSet_of_isPrefix hSv₁₀ hp'
    have hLp : prefixSet regs' CT posL = prefixSet regs₁₀ CT posL :=
      hC₁₀.prefixSet_of_isPrefix hLv₁₀ hp'
    have hS' : ∀ i, nval regs' V CT bOf u i posS = nval regs₁₀ V CT bOf u i posS := fun i => by
      rw [nval, nval, hSp]
    have hL' : ∀ i, nval regs' V CT bOf u i posL = nval regs₁₀ V CT bOf u i posL := fun i => by
      rw [nval, nval, hLp]
    have hz' := hz.mono (hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans (hp₆.trans
      (hp610.trans hp'))))))
    have hLl' := hLl₁₀.mono hp'
    have hlN' : ∀ i, RegHolds regs' (lN i) (nval regs₁₀ V CT bOf u i posL) :=
      fun i => (hlN₁₀ i).mono hp'
    choose done hd hseed hfa using fun i => (hrows i).2
    show TemplatePost regs V CT bOf r u (fun i a => evalReg regs (tgt i a))
      ⟨posS, posL, sN, lN, zeroR, LlR, _, _, _⟩ regs'
    refine
      { chart_valid := fun B' h => h.of_isPrefix (hp010.trans hp')
        short_valid := hSv'
        short_ref := by rw [hSp, hSr₁₀]
        long_valid := hLv'
        long_ref := by rw [hLp, hLr₁₀]
        short_reg := fun i => by rw [hS']; exact (hsN₁₀ i).mono hp'
        long_reg := fun i => by rw [hL']; exact hlN' i
        short_ok := fun i => by rw [hS']; exact hok i
        zero_reg := hz'
        Ll_reg := hLl'
        clip_reg := fun i a => by rw [hL']; exact (hfa i a).1
        nom_lt := fun i a => (hfa i a).2.1
        mark := fun i a => by rw [hL']; exact (hfa i a).2.2.1
        unique := fun i a b hab => ?_
        clipped := fun i a h => ?_
        zero := fun i a h => ?_
        nom_nonneg := fun i a => (hfa i a).2.reader_nonneg (hu0 r)
        nom_le_long := fun i a => ?_
        nom_small := fun i a h => ?_
        mono := fun i a b h => (hfa i a).2.reader_mono hC' (hu0 i) (hu0 r) (hd i) (hfa i b).2
          (min_le_min_right _ h) }
    · have hb := (hfa i b).2
      dsimp only at hb hab
      rw [← hab] at hb
      have := (hfa i a).2.unique (hd i) hb
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    · rw [hL'] at h
      have ho := (hfa i a).2
      rw [min_eq_right h, ← (hlN' i).2] at ho
      have := ho.eq_of_mem (hd i) (hseed i)
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    · have := (hfa i a).2.2.2.2 ((min_le_left _ _).trans h)
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    · have hs := OutOK.of_mem (zeroR := zeroR) (hd i) (hseed i)
      have := (hfa i a).2.reader_mono hC' (hu0 i) (hu0 r) (hd i) hs
        (by rw [(hlN' i).2]; exact min_le_right _ _)
      rw [hLl'.2] at this
      exact this
    · rw [hS'] at h
      refine (hfa i a).2.reader_le_of_lt hC' (hu0 i) (hu0 r) hSv' (S := nval regs₁₀ V CT bOf u i posS)
        ?_ (by rw [hSp, hSr₁₀]) ((min_le_left _ _).trans_lt h)
      rw [hSp, nval]
      field_simp [(hu0 i).ne']

end TemplateSpec

/-! ## The nominal matching and its credits (lines 585–588) -/

section NominalMatching

variable {k : ℕ}

/-- A nominal table: the negative of nonnegative nominal costs `c` on the open edges, with an
entry matching `Me` of total nominal cost at most `3 k L_s`. -/
structure NominalTableOK (G : Fin k → Fin k → Bool) (TN : Fin k → Fin k → ℝ)
    (c : Fin k → Fin k → ℝ) (Me : Equiv.Perm (Fin k)) : Prop where
  table_eq : ∀ i j, TN i j = -c i j
  cost_nonneg : ∀ i j, G i j = true → 0 ≤ c i j
  entry_open : ∀ i, G i (Me i) = true
  entry_cost : ∑ i, c i (Me i) ≤ 3 * (k : ℝ) * Currency.L_short k

theorem isMaxWeight_of_facts {G : Fin k → Fin k → Bool} {T : Fin k → Fin k → ℝ}
    {M : Equiv.Perm (Fin k)} {p : Fin k → ℝ} {slack : Fin k → Fin k → ℝ}
    (h : MatchingCreditsFacts G T M p slack) :
    Currency.IsMaxWeight (fun i j => G i j = true) T M :=
  ⟨h.isOpen, fun M' hM' => h.maximizes M' hM'⟩

theorem isLeastCredits_of_facts {G : Fin k → Fin k → Bool} {T : Fin k → Fin k → ℝ}
    {M : Equiv.Perm (Fin k)} {p : Fin k → ℝ} {slack : Fin k → Fin k → ℝ}
    (h : MatchingCreditsFacts G T M p slack) :
    Currency.IsLeastCredits (fun i j => G i j = true) T M p :=
  ⟨h.credits_nonneg, h.supported, h.credits_least⟩

/-- **The nominal matching** (lines 585–588). For a maximum-weight matching `M` of a nominal table
with its least credits `p`, every row's nominal cost at `M` is at most `3 k L_s < L_ℓ`, so `M` uses
no clipped term (whose nominal length is `L_ℓ`), and `0 ≤ p_j ≤ 3 k L_s`. -/
theorem nominal_matching_bounds (hk : 2 ≤ k) {G : Fin k → Fin k → Bool}
    {TN c : Fin k → Fin k → ℝ} {Me : Equiv.Perm (Fin k)} (hN : NominalTableOK G TN c Me)
    {M : Equiv.Perm (Fin k)} {p : Fin k → ℝ} {slack : Fin k → Fin k → ℝ}
    (h : MatchingCreditsFacts G TN M p slack) :
    (∀ i, c i (M i) ≤ 3 * (k : ℝ) * Currency.L_short k ∧ c i (M i) < Currency.L_long k) ∧
      ∀ j, 0 ≤ p j ∧ p j ≤ 3 * (k : ℝ) * Currency.L_short k := by
  have hsum : ∑ i, c i (M i) ≤ ∑ i, c i (Me i) := by
    have := h.maximizes Me hN.entry_open
    simp only [hN.table_eq, Finset.sum_neg_distrib] at this
    linarith
  have hlt := Currency.three_k_L_short_lt hk
  have hrow : ∀ i, c i (M i) ≤ 3 * (k : ℝ) * Currency.L_short k := fun i =>
    ((Finset.single_le_sum (fun j _ => hN.cost_nonneg j (M j) (h.isOpen j))
      (Finset.mem_univ i)).trans hsum).trans hN.entry_cost
  refine ⟨fun i => ⟨hrow i, (hrow i).trans_lt hlt⟩, fun j => ⟨h.credits_nonneg j, ?_⟩⟩
  have harc : ∀ i ℓ, G i ℓ = true → TN i ℓ - TN i (M i) ≤ c i (M i) := fun i ℓ hℓ => by
    rw [hN.table_eq, hN.table_eq]
    have := hN.cost_nonneg i ℓ hℓ
    linarith
  exact (Currency.least_credits_le_sum (isLeastCredits_of_facts h)
    (fun i => hN.cost_nonneg i (M i) (h.isOpen i)) harc j).trans (hsum.trans hN.entry_cost)

/-- **The nominal matching for a template view** (lines 585–588), via `Currency.maxWeight_nom`
and `Currency.nom_credits_le`: for the nominal table of template views `Tm` with background
debits `bg` and foreground terms `fg`, the matching uses no clipped background debit and its
credits lie in `[0, 3 k L_s]`. The table is also a `NominalTableOK`. -/
theorem nominal_matching_templateView (hk : 2 ≤ k) {G : Fin k → Fin k → Bool}
    {Tm : Fin k → Currency.TemplateView k} {bg : Fin k → Fin k → ℝ} {fg : Fin k → Fin k → List ℝ}
    (hshort : ∀ i, Currency.L_short k / 2 ≤ (Tm i).tv (Currency.L_short k))
    (hbg0 : ∀ i ℓ, G i ℓ = true → 0 ≤ bg i ℓ)
    (hfg : ∀ i ℓ, (fg i ℓ).length ≤ 2 ∧
      ∀ c ∈ fg i ℓ, 0 ≤ c ∧ c ≤ Currency.F_cap k * (Currency.N_slots k : ℝ)⁻¹ ^ 5000)
    {Me : Equiv.Perm (Fin k)} (hMe : ∀ i, G i (Me i) = true)
    (hentry : ∀ i, bg i (Me i) < 3 * Currency.F_cap k * (Currency.N_slots k : ℝ)⁻¹ ^ 8)
    {M : Equiv.Perm (Fin k)} {p : Fin k → ℝ} {slack : Fin k → Fin k → ℝ}
    (h : MatchingCreditsFacts G (Currency.nomTable Tm bg fg) M p slack) :
    NominalTableOK G (Currency.nomTable Tm bg fg) (Currency.nomCost Tm bg fg) Me ∧
    (∀ i, Currency.nomCost Tm bg fg i (M i) ≤ 3 * (k : ℝ) * Currency.L_short k ∧
      bg i (M i) < (Tm i).tv (Currency.L_long k) ∧ (Tm i).clip (bg i (M i)) = bg i (M i)) ∧
    ∀ j, 0 ≤ p j ∧ p j ≤ 3 * (k : ℝ) * Currency.L_short k := by
  have hW := Currency.maxWeight_nom hk hshort hbg0 hfg hMe hentry (isMaxWeight_of_facts h)
  refine ⟨⟨fun _ _ => rfl, fun i ℓ hℓ => Currency.nomCostRow_nonneg (hbg0 i ℓ hℓ)
      fun c hc => ((hfg i ℓ).2 c hc).1, hMe, hW.2.1⟩, hW.2.2.2,
    Currency.nom_credits_le hk hshort hbg0 hfg hMe hentry (isMaxWeight_of_facts h)
      (isLeastCredits_of_facts h)⟩

end NominalMatching

/-! ## Cyclic transfers in registers (lines 589–597) -/

namespace CurrencyProg

/-- The register of `p_m` for `m < k`, and a register holding `0` otherwise. -/
def pRegN {k : ℕ} (pR : Fin k → Reg) (zeroR : Reg) (m : ℕ) : Reg :=
  if h : m < k then pR ⟨m, h⟩ else zeroR

theorem sum_range_list (f : ℕ → ℝ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ m ∈ Finset.range N, f m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- Folding `emitMin` over registers gives a value that is at most every one of them and equal to
one of them. -/
theorem foldlM_emitMin_spec {regs : List ℝ} (rs : List Reg) (st : Reg) (hs : st < regs.length)
    (hrs : ∀ r ∈ rs, r < regs.length) :
    ProgSpec (rs.foldlM (emitMin (n := n)) st) V regs 0 rs.length fun out regs' =>
      out < regs'.length ∧ evalReg regs' out ≤ evalReg regs st ∧
      (∀ r ∈ rs, evalReg regs' out ≤ evalReg regs r) ∧
      (evalReg regs' out = evalReg regs st ∨ ∃ r ∈ rs, evalReg regs' out = evalReg regs r) := by
  induction rs generalizing regs st with
  | nil => exact ProgSpec.pure_le ⟨hs, le_rfl, fun _ h => absurd h List.not_mem_nil, Or.inl rfl⟩
  | cons r rs ih =>
    have hr : r < regs.length := hrs r List.mem_cons_self
    rw [List.foldlM_cons]
    refine ProgSpec.bind_le (emitMin_spec hs hr) (fun a regs₁ hp₁ ⟨ha, hav⟩ => ?_)
      (q₂ := 0) (op₂ := rs.length) le_rfl (by simp only [List.length_cons]; omega)
    have hrs' : ∀ r' ∈ rs, r' < regs.length := fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')
    refine (ih a ha fun r' hr' => lt_length_of_isPrefix hp₁ (hrs' r' hr')).weaken
      fun out regs₂ _ ⟨ho, hle, hall, hatt⟩ => ⟨ho, ?_, ?_, ?_⟩
    · rw [hav] at hle; exact hle.trans (min_le_left _ _)
    · intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · rw [hav] at hle; exact hle.trans (min_le_right _ _)
      · rw [← evalReg_of_isPrefix hp₁ (hrs' r' hr')]; exact hall r' hr'
    · rcases hatt with h | ⟨r', hr', h⟩
      · rw [h, hav]
        rcases min_choice (evalReg regs st) (evalReg regs r) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨r, List.mem_cons_self, e⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', by
          rw [h, evalReg_of_isPrefix hp₁ (hrs' r' hr')]⟩

/-- The cyclic transfers `y = Currency.transferY p`: the mean `p̄`, the unnormalized transfers
`z_j = (j + 1) p̄ - ∑_{m ≤ j} p_m`, their minimum, and `y_j = z_j - min z`. -/
def transfersM {k : ℕ} (pR : Fin k → Reg) (j₀ : Fin k) : ProgM n (Fin k → Reg) := do
  let zeroR ← emitConst 0
  let S ← (List.ofFn pR).foldlM emitAdd zeroR
  let kR ← emitNat k
  let pbarR ← emitDiv S kR
  let z ← tabulateM k fun j => do
    let cum ← ((List.range (j.val + 1)).map (pRegN pR zeroR)).foldlM emitAdd zeroR
    let cR ← emitNat (j.val + 1)
    let t ← emitMul cR pbarR
    emitSub t cum
  let mn ← (List.ofFn z).foldlM emitMin (z j₀)
  tabulateM k fun j => emitSub (z j) mn

/-- The operations of `transfersM`. -/
def transfersOps (k : ℕ) : ℕ := 3 + k + k * (k + 3) + k + k * 1

theorem transfersM_spec {k : ℕ} {regs : List ℝ} {pR : Fin k → Reg} {p : Fin k → ℝ}
    (hp : ∀ j, RegHolds regs (pR j) (p j)) (j₀ : Fin k) :
    ProgSpec (transfersM pR j₀) V regs 0 (transfersOps k) fun yR regs' =>
      ∀ j, RegHolds regs' (yR j) (Currency.transferY p j) := by
  have hk0 : 0 < k := j₀.pos
  have : Nonempty (Fin k) := ⟨j₀⟩
  unfold transfersM transfersOps
  refine ProgSpec.bind_sub (emitConst_spec 0) (Nat.zero_le _) (by omega)
    fun zeroR regs₁ hp₁ hz => ?_
  replace hz : RegHolds regs₁ zeroR 0 := ⟨hz.1, by rw [hz.2]; simp⟩
  have hp₁' : ∀ j, RegHolds regs₁ (pR j) (p j) := fun j => (hp j).mono hp₁
  refine ProgSpec.bind_sub (foldlM_emitAdd_spec (List.ofFn pR) zeroR hz.1 fun r hr => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact (hp₁' j).1) (Nat.zero_le _)
    (by rw [List.length_ofFn]; omega) fun S regs₂ hp₂ ⟨hS, hSv⟩ => ?_
  rw [List.length_ofFn]
  have hSv' : evalReg regs₂ S = ∑ j, p j := by
    rw [hSv, hz.2, zero_add, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun j _ => (hp₁' j).2
  refine ProgSpec.bind_sub (emitNat_spec k) (Nat.zero_le _) (by omega)
    fun kR regs₃ hp₃ ⟨hkR, hkv⟩ => ?_
  refine ProgSpec.bind_sub (emitDiv_spec (lt_length_of_isPrefix hp₃ hS) hkR
      (by rw [hkv]; exact_mod_cast hk0.ne')) (Nat.zero_le _) (by omega)
    fun pbarR regs₄ hp₄ ⟨hpb, hpbv⟩ => ?_
  rw [evalReg_of_isPrefix hp₃ hS, hSv', hkv] at hpbv
  have hp14 : regs₁ <+: regs₄ := hp₂.trans (hp₃.trans hp₄)
  have hpbar : RegHolds regs₄ pbarR (Currency.pbar p) := ⟨hpb, hpbv⟩
  -- The unnormalized transfers.
  refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := k + 3)
      (fun j r regsX => RegHolds regsX r (Currency.zpre p j))
      (fun _ _ _ _ hp h => h.mono hp) fun j regsX hpX => ?_) (Nat.zero_le _) (by omega)
    fun z regs₅ hp₅ hz₅ => ?_
  · have hp1X := hp14.trans hpX
    have hregN : ∀ m, RegHolds regsX (pRegN pR zeroR m) (Currency.pext p m) := fun m => by
      unfold pRegN Currency.pext
      split_ifs with h
      · exact (hp₁' _).mono hp1X
      · exact hz.mono hp1X
    have hlen : ((List.range (j.val + 1)).map (pRegN pR zeroR)).length = j.val + 1 := by simp
    refine ProgSpec.bind_sub (foldlM_emitAdd_spec _ zeroR (hz.mono hp1X).1 fun r hr => by
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr; exact (hregN m).1) (Nat.zero_le _)
      (by rw [hlen]; have := j.2; omega) fun cum regs₆ hp₆ ⟨hc, hcv⟩ => ?_
    rw [(hz.mono hp1X).2, zero_add, List.map_map] at hcv
    have hcv' : evalReg regs₆ cum = ∑ m ∈ Finset.range (j.val + 1), Currency.pext p m := by
      rw [hcv, ← sum_range_list]
      exact congrArg List.sum (List.map_congr_left fun m _ => (hregN m).2)
    refine ProgSpec.bind_sub (emitNat_spec (j.val + 1)) (Nat.zero_le _) (by omega)
      fun cR regs₇ hp₇ ⟨hcR, hcRv⟩ => ?_
    have hpb₇ := (hpbar.mono hpX).mono (hp₆.trans hp₇)
    refine ProgSpec.bind_sub (emitMul_spec hcR hpb₇.1) (Nat.zero_le _) (by omega)
      fun t regs₈ hp₈ ⟨ht, htv⟩ => ?_
    refine (emitSub_spec ht (lt_length_of_isPrefix (hp₇.trans hp₈) hc)).mono le_rfl (by omega)
      fun out regs₉ _ ⟨ho, hov⟩ => ⟨ho, ?_⟩
    rw [hov, htv, hcRv, hpb₇.2, evalReg_of_isPrefix (hp₇.trans hp₈) hc, hcv', Currency.zpre]
  -- The minimum.
  have hz₅' : ∀ j, RegHolds regs₅ (z j) (Currency.zpre p j) := hz₅
  refine ProgSpec.bind_sub (foldlM_emitMin_spec (List.ofFn z) (z j₀) (hz₅' j₀).1 fun r hr => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact (hz₅' j).1) (Nat.zero_le _)
    (by rw [List.length_ofFn]; omega) fun mn regs₆ hp₆ ⟨hmn, _, hall, hatt⟩ => ?_
  rw [List.length_ofFn]
  have hmin : evalReg regs₆ mn = ⨅ m, Currency.zpre p m := by
    have hle : ∀ m, evalReg regs₆ mn ≤ Currency.zpre p m := fun m => by
      have := hall (z m) (List.mem_ofFn.mpr ⟨m, rfl⟩)
      rwa [(hz₅' m).2] at this
    refine le_antisymm (le_ciInf hle) ?_
    have hbdd : BddBelow (Set.range (Currency.zpre p)) := (Set.finite_range _).bddBelow
    rcases hatt with h | ⟨r, hr, h⟩
    · rw [h, (hz₅' j₀).2]; exact ciInf_le hbdd j₀
    · obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hr
      rw [h, (hz₅' m).2]; exact ciInf_le hbdd m
  refine (tabulateM_specQ (q := 0) (op := 1)
      (fun j r regsX => RegHolds regsX r (Currency.transferY p j))
      (fun _ _ _ _ hp h => h.mono hp) fun j regsX hpX => ?_).mono (Nat.zero_le _) (by omega)
    fun _ _ _ h => h
  have hzj := (hz₅' j).mono (hp₆.trans hpX)
  refine (emitSub_spec hzj.1 (lt_length_of_isPrefix hpX hmn)).weaken
    fun out regs' _ ⟨ho, hov⟩ => ⟨ho, ?_⟩
  rw [hov, hzj.2, evalReg_of_isPrefix hpX hmn, hmin, Currency.transferY]

/-- The normalized value `V_j(C) / u` of a whole chart, with no query. -/
def readChartNormM (C : Chart n) (j : Fin n) (uR : Reg) : ProgM n Reg := do
  let v ← totalChartValM C j
  emitDiv v uR

theorem readChartNormM_spec {regs : List ℝ} {B : Finset (Fin n)} {C : Chart n}
    (hC : ChartValid regs V B C) {j : Fin n} (hj : j ∈ B) {uR : Reg} {u : ℝ}
    (hu : RegHolds regs uR u) (hu0 : u ≠ 0) :
    ProgSpec (readChartNormM C j uR) V regs 0 (C.length + 2) fun out regs' =>
      RegHolds regs' out ((V j).val (chartSet regs C) / u) := by
  refine ProgSpec.bind_sub (totalChartValM_spec hC hj) le_rfl (by omega)
    fun v regs₁ hp₁ hv => ?_
  have hu₁ := hu.mono hp₁
  refine (emitDiv_spec hv.1 hu₁.1 (by rw [hu₁.2]; exact hu0)).mono le_rfl (by omega)
    fun out regs₂ _ ⟨ho, hov⟩ => ⟨ho, by rw [hov, hv.2, hu₁.2]⟩

/-- A prefix cut off a chart `C`: two valid charts that partition the cake of `C`, the left one
being the cake of `C` before some position. -/
structure PrefixCut (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (C Cl Cr : Chart n) (regs' : List ℝ) : Prop where
  base : regs <+: regs'
  left_valid : ChartValid regs' V B Cl
  right_valid : ChartValid regs' V B Cr
  disjoint : Disjoint (chartSet regs' Cl) (chartSet regs' Cr)
  union_eq : chartSet regs' Cl ∪ chartSet regs' Cr = chartSet regs C
  is_prefix : ∃ pos : ChartPos, pos.Valid regs' C ∧ chartSet regs' Cl = prefixSet regs' C pos
  length_le : Cl.length + Cr.length ≤ C.length + 1

theorem PrefixCut.mono {regs regs' regs'' : List ℝ} {B : Finset (Fin n)} {C Cl Cr : Chart n}
    (hC : ChartValid regs V B C) (h : PrefixCut regs V B C Cl Cr regs')
    (hp : regs' <+: regs'') : PrefixCut regs V B C Cl Cr regs'' := by
  obtain ⟨hb, hl, hr, hd, hu, ⟨pos, hpos, hset⟩, hlen⟩ := h
  have hC' := hC.of_isPrefix hb
  refine ⟨hb.trans hp, hl.of_isPrefix hp, hr.of_isPrefix hp, ?_, ?_,
    ⟨pos, hpos.of_isPrefix hC' hp, ?_⟩, hlen⟩
  · rw [hl.chartSet_of_isPrefix hp, hr.chartSet_of_isPrefix hp]; exact hd
  · rw [hl.chartSet_of_isPrefix hp, hr.chartSet_of_isPrefix hp]; exact hu
  · rw [hl.chartSet_of_isPrefix hp, hC'.prefixSet_of_isPrefix hpos hp]; exact hset

/-- A prefix cut adds at most one segment, i.e., the two charts have at most `C.length + 1`
segments in total. This is the field `length_le`, under the name `len_sum` that `ShortSplitPost`
uses. Through `PaymentsPost.pay_cut` and `CapOkPost.backup_cut`, it bounds the payment and backup
cuts of Section 4.3. -/
theorem PrefixCut.len_sum {regs regs' : List ℝ} {B : Finset (Fin n)} {C Cl Cr : Chart n}
    (h : PrefixCut regs V B C Cl Cr regs') : Cl.length + Cr.length ≤ C.length + 1 :=
  h.length_le

/-- Cut off a prefix of reference length `y` (held in `yR`) from the chart `C`, and read the new
end for the group `B`. -/
def cutRefPrefixM (C : Chart n) (B : Finset (Fin n)) (cutter : Fin n) (yR uRr : Reg) :
    ProgM n (Chart n × Chart n) := do
  let t ← emitMul yR uRr
  cutAndSplitChartM C B cutter t

theorem cutRefPrefixM_spec {regs : List ℝ} {B : Finset (Fin n)} {C : Chart n}
    (hC : ChartValid regs V B C) (hne : C ≠ []) {cutter : Fin n} (hcut : cutter ∈ B)
    {yR uRr : Reg} {y ur : ℝ} (hy : RegHolds regs yR y) (hur : RegHolds regs uRr ur)
    (hy0 : 0 ≤ y) (hur0 : 0 < ur) (hfit : y * ur ≤ (V cutter).val (chartSet regs C))
    {qc mC : ℕ} (hqc : 1 + B.card ≤ qc) (hm : 6 * C.length + 2 * B.card + 21 ≤ mC) :
    ProgSpec (cutRefPrefixM C B cutter yR uRr) V regs qc mC fun out regs' =>
      PrefixCut regs V B C out.1 out.2 regs' ∧ (V cutter).val (chartSet regs' out.1) = y * ur := by
  refine ProgSpec.bind_sub (emitMul_spec hy.1 hur.1) (Nat.zero_le _) (by omega)
    fun t regs₁ hp₁ ⟨ht, htv⟩ => ?_
  rw [hy.2, hur.2] at htv
  have hC₁ := hC.of_isPrefix hp₁
  refine (cutAndSplitChartM_spec_le hC₁ hne hcut ht (by rw [htv]; positivity)
      (by rw [htv, hC.chartSet_of_isPrefix hp₁]; exact hfit) (qc := qc - 0) (Or.inl (by omega))).mono
    le_rfl (by omega) fun out regs' hp' hc => ⟨⟨hp₁.trans hp', hc.left_valid, hc.right_valid,
      hc.disjoint, hc.union_eq.trans (hC.chartSet_of_isPrefix hp₁), hc.left_eq, hc.length_le⟩,
      by rw [hc.val_left, htv]⟩

end CurrencyProg

/-! ## Realizing the nominal credits (lines 585–600) -/

/-- The outcome of realizing the credits of a placement: the matching `M`, the registers of its
least credits and nominal slacks, the transfers `y_j`, the payment prefixes `P_j` cut off the
payment charts with what remains of them, the normalized values `v_i(P_j) / u_i`, the paid table
and its gaps. -/
structure PaymentsOut (n k : ℕ) where
  M : Equiv.Perm (Fin k)
  pR : Fin k → Reg
  slackR : Fin k → Fin k → Reg
  yR : Fin k → Reg
  pay : Fin k → Chart n
  rest : Fin k → Chart n
  payN : Fin k → Fin k → Reg
  paidR : Fin k → Fin k → Reg
  gapR : Fin k → Fin k → Reg

/-- **Realizing the nominal credits of a placement** (lines 585–600). -/
def realizeNominalPlacementPaymentsM (B : Finset (Fin n)) {k : ℕ} (bOf : Fin k → Fin n)
    (r : Fin k) (uR : Fin k → Reg) (G : Fin k → Fin k → Bool) (TNomR TBaseR : Fin k → Fin k → Reg)
    (PC : Fin k → Chart n) : ProgM n (PaymentsOut n k) := do
  let sol ← solveMaxMatchingCreditsM k G TNomR
  let yR ← transfersM sol.2.1 r
  let cuts ← tabulateM k fun j => cutRefPrefixM (PC j) B (bOf r) (yR j) (uR r)
  let payN ← tabulateM k fun i => tabulateM k fun j => readChartNormM (cuts j).1 (bOf i) (uR i)
  let paid ← tabulateM k fun i => tabulateM k fun ℓ => do
    let a ← emitAdd (TBaseR i ℓ) (payN i (Currency.prevL ℓ))
    emitSub a (payN i ℓ)
  let gap ← tabulateM k fun i => tabulateM k fun j => emitSub (paid i (sol.1 i)) (paid i j)
  pure ⟨sol.1, sol.2.1, sol.2.2, yR, fun j => (cuts j).1, fun j => (cuts j).2, payN, paid, gap⟩

/-- The query budget of `realizeNominalPlacementPaymentsM`: one cut and `|B| ≤ k` reads per label. -/
def paymentsQ (k : ℕ) : ℕ := k * (1 + k)

/-- The operation budget of `realizeNominalPlacementPaymentsM` for payment charts of length at most
`mP`. -/
def paymentsOps (k mP : ℕ) : ℕ :=
  C_match * (k + 1) ^ 4 + transfersOps k + k * (6 * mP + 2 * k + 21) + k * (k * (mP + 3)) +
    k * (k * 2) + k * (k * 1)

section Payments

variable {k : ℕ}

/-- What `realizeNominalPlacementPaymentsM` establishes. Here `TN` is the nominal table, `c` its
nominal costs, `base` the table before the payments, and `payV i j = v_i(P_j) / u_i`. -/
structure PaymentsPost (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (bOf : Fin k → Fin n) (r : Fin k) (u : Fin k → ℝ) (G : Fin k → Fin k → Bool)
    (TN c base : Fin k → Fin k → ℝ) (PC : Fin k → Chart n) (out : PaymentsOut n k)
    (regs' : List ℝ) : Prop where
  facts : MatchingCreditsFacts G TN out.M (fun j => evalReg regs' (out.pR j))
    (fun i j => evalReg regs' (out.slackR i j))
  p_lt : ∀ j, out.pR j < regs'.length
  slack_lt : ∀ i j, out.slackR i j < regs'.length
  no_clip : ∀ i, c i (out.M i) ≤ 3 * (k : ℝ) * Currency.L_short k ∧
    c i (out.M i) < Currency.L_long k
  credits : ∀ j, 0 ≤ evalReg regs' (out.pR j) ∧
    evalReg regs' (out.pR j) ≤ 3 * (k : ℝ) * Currency.L_short k
  y_reg : ∀ j, RegHolds regs' (out.yR j) (Currency.transferY (fun j => evalReg regs' (out.pR j)) j)
  y_cyc : ∀ j, Currency.transferY (fun j => evalReg regs' (out.pR j)) (Currency.prevL j)
      - Currency.transferY (fun j => evalReg regs' (out.pR j)) j
    = evalReg regs' (out.pR j) - Currency.pbar (fun j => evalReg regs' (out.pR j))
  y_bounds : ∀ j, 0 ≤ evalReg regs' (out.yR j) ∧
    evalReg regs' (out.yR j) ≤ 3 * (k : ℝ) ^ 2 * Currency.L_short k
  pay_cut : ∀ j, PrefixCut regs V B (PC j) (out.pay j) (out.rest j) regs'
  pay_ref : ∀ j, (V (bOf r)).val (chartSet regs' (out.pay j)) = evalReg regs' (out.yR j) * u r
  payN_reg : ∀ i j, RegHolds regs' (out.payN i j) ((V (bOf i)).val (chartSet regs' (out.pay j)) / u i)
  paid_reg : ∀ i ℓ, RegHolds regs' (out.paidR i ℓ)
    (Currency.payRow (base i) (fun j => (V (bOf i)).val (chartSet regs' (out.pay j)) / u i) ℓ)
  gap_reg : ∀ i j, RegHolds regs' (out.gapR i j)
    (evalReg regs' (out.paidR i (out.M i)) - evalReg regs' (out.paidR i j))

/-- **Realizing the nominal credits of a placement** (lines 585–600). Given registers `TNomR`
holding a nominal table with nonnegative costs `c` and an entry matching of nominal cost at most
`3 k L_s`, registers `TBaseR` holding the table before the payments, and payment charts that fit
`3 k² L_s` in reference length, `realizeNominalPlacementPaymentsM` uses at most `k (1 + k)` queries
and `paymentsOps k mP = O(k⁴ + k² mP)` operations (`PaymentsPost`). -/
theorem realizeNominalPlacementPaymentsM_spec (hk : 2 ≤ k) {regs : List ℝ} {B : Finset (Fin n)}
    {bOf : Fin k → Fin n} (hB : ∀ i, bOf i ∈ B) (hBk : B.card ≤ k) {r : Fin k}
    {uR : Fin k → Reg} {u : Fin k → ℝ} (hu : ∀ i, RegHolds regs (uR i) (u i))
    (hu0 : ∀ i, 0 < u i) {G : Fin k → Fin k → Bool} {TNomR TBaseR : Fin k → Fin k → Reg}
    {c : Fin k → Fin k → ℝ} {Me : Equiv.Perm (Fin k)} (hTN : ∀ i j, TNomR i j < regs.length)
    (hNom : NominalTableOK G (fun i j => evalReg regs (TNomR i j)) c Me)
    (hTB : ∀ i j, TBaseR i j < regs.length) {PC : Fin k → Chart n}
    (hPC : ∀ j, ChartValid regs V B (PC j))
    (hPfit : ∀ j, 3 * (k : ℝ) ^ 2 * Currency.L_short k * u r ≤
      (V (bOf r)).val (chartSet regs (PC j)))
    {mP : ℕ} (hmP : ∀ j, (PC j).length ≤ mP) :
    ProgSpec (realizeNominalPlacementPaymentsM B bOf r uR G TNomR TBaseR PC) V regs (paymentsQ k)
      (paymentsOps k mP) fun out regs' =>
        PaymentsPost regs V B bOf r u G (fun i j => evalReg regs (TNomR i j)) c
          (fun i j => evalReg regs (TBaseR i j)) PC out regs' := by
  have hLs0 := Currency.L_short_pos hk
  have hne : ∀ j, PC j ≠ [] := fun j h => by
    have := hPfit j
    rw [h, chartSet_nil, (V (bOf r)).val_empty] at this
    have : 0 < 3 * (k : ℝ) ^ 2 * Currency.L_short k * u r := by
      have := hu0 r; positivity
    linarith
  unfold realizeNominalPlacementPaymentsM paymentsQ paymentsOps
  -- The matching and its credits.
  refine ProgSpec.bind_sub (solveMaxMatchingCreditsM_spec' G TNomR hTN ⟨Me, hNom.entry_open⟩)
    (Nat.zero_le _) (by omega) fun sol regs₁ hp₁ ⟨hpR, hsR, _, hfacts⟩ => ?_
  obtain ⟨hnoclip, hcred⟩ := nominal_matching_bounds hk hNom hfacts
  set p : Fin k → ℝ := fun j => evalReg regs₁ (sol.2.1 j) with hpdef
  have hp₁' : ∀ j, RegHolds regs₁ (sol.2.1 j) (p j) := fun j => ⟨hpR j, rfl⟩
  -- The transfers.
  refine ProgSpec.bind_sub (transfersM_spec hp₁' r) (Nat.zero_le _) (by omega)
    fun yR regs₂ hp₂ hy => ?_
  have hyb := fun j => Currency.transfers_fit hk hcred j
  have hp02 := hp₁.trans hp₂
  -- The payment prefixes.
  refine ProgSpec.bind_sub (tabulateM_specQ (q := 1 + k) (op := 6 * mP + 2 * k + 21)
      (fun j (out : Chart n × Chart n) regsX => regs₂ <+: regsX ∧
        PrefixCut regs V B (PC j) out.1 out.2 regsX ∧
        (V (bOf r)).val (chartSet regsX out.1) = Currency.transferY p j * u r)
      (fun j out regsA regsB hp h => ⟨h.1.trans hp, PrefixCut.mono (hPC j) h.2.1 hp, by
        rw [h.2.1.left_valid.chartSet_of_isPrefix hp]; exact h.2.2⟩) fun j regsX hpX => ?_)
    (by omega) (by omega) fun cuts regs₃ hp₃ hcuts => ?_
  · have hp0X := hp02.trans hpX
    have hCX := (hPC j).of_isPrefix hp0X
    refine (cutRefPrefixM_spec hCX (hne j) (hB r) ((hy j).mono hpX) ((hu r).mono hp0X)
        (hyb j).1 (hu0 r) ?_ (by omega) (by have := hmP j; omega)).weaken
      fun out regs' hp' ⟨hc, hv⟩ => ⟨hpX.trans hp', ?_, hv⟩
    · rw [(hPC j).chartSet_of_isPrefix hp0X]
      refine (mul_le_mul_of_nonneg_right (hyb j).2.1 (hu0 r).le).trans ?_
      exact hPfit j
    · obtain ⟨hb, hl, hr', hd, hun, hpre, hlen⟩ := hc
      exact ⟨hp0X.trans hb, hl, hr', hd, hun.trans ((hPC j).chartSet_of_isPrefix hp0X), hpre, hlen⟩
  have hp03 := hp02.trans hp₃
  -- The values of the payments for every row.
  have hlenP : ∀ j, (cuts j).1.length + 2 ≤ mP + 3 := fun j => by
    have := (hcuts j).2.1.length_le; have := hmP j; omega
  refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := k * (mP + 3))
      (fun i (f : Fin k → Reg) regsX => ∀ j, RegHolds regsX (f j)
        ((V (bOf i)).val (chartSet regs₃ (cuts j).1) / u i))
      (fun _ _ _ _ hp h j => (h j).mono hp) fun i regsX hpX => ?_)
    (by omega) (by omega) fun payN regs₄ hp₄ hpayN => ?_
  · refine tabulateM_specQ (q := 0) (op := mP + 3)
      (fun j rr regsY => RegHolds regsY rr ((V (bOf i)).val (chartSet regs₃ (cuts j).1) / u i))
      (fun _ _ _ _ hp h => h.mono hp) fun j regsY hpY => ?_
    have hCl := (hcuts j).2.1.left_valid.of_isPrefix (hpX.trans hpY)
    refine (readChartNormM_spec hCl (hB i) ((hu i).mono (hp03.trans (hpX.trans hpY)))
      (hu0 i).ne').mono le_rfl (hlenP j) fun out regs' _ ho => ?_
    rw [(hcuts j).2.1.left_valid.chartSet_of_isPrefix (hpX.trans hpY)] at ho
    exact ho
  have hp04 := hp03.trans hp₄
  -- The paid table.
  refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := k * 2)
      (fun i (f : Fin k → Reg) regsX => ∀ ℓ, RegHolds regsX (f ℓ)
        (Currency.payRow (fun ℓ => evalReg regs (TBaseR i ℓ))
          (fun j => (V (bOf i)).val (chartSet regs₃ (cuts j).1) / u i) ℓ))
      (fun _ _ _ _ hp h ℓ => (h ℓ).mono hp) fun i regsX hpX => ?_)
    (by omega) (by omega) fun paid regs₅ hp₅ hpaid => ?_
  · refine tabulateM_specQ (q := 0) (op := 2)
      (fun ℓ rr regsY => RegHolds regsY rr (Currency.payRow (fun ℓ => evalReg regs (TBaseR i ℓ))
          (fun j => (V (bOf i)).val (chartSet regs₃ (cuts j).1) / u i) ℓ))
      (fun _ _ _ _ hp h => h.mono hp) fun ℓ regsY hpY => ?_
    have hpY' := hp04.trans (hpX.trans hpY)
    have h₁ := (hpayN i (Currency.prevL ℓ)).mono (hpX.trans hpY)
    refine ProgSpec.bind_sub (emitAdd_spec (lt_length_of_isPrefix hpY' (hTB i ℓ)) h₁.1)
      (Nat.zero_le _) (by omega) fun a regsZ hpZ ⟨ha, hav⟩ => ?_
    have h₂ := ((hpayN i ℓ).mono (hpX.trans hpY)).mono hpZ
    refine (emitSub_spec ha h₂.1).mono le_rfl (by omega) fun out regs' _ ⟨ho, hov⟩ => ⟨ho, ?_⟩
    rw [hov, hav, h₂.2, h₁.2, evalReg_of_isPrefix hpY' (hTB i ℓ)]
    rfl
  -- The gaps.
  refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := k * 1)
      (fun i (f : Fin k → Reg) regsX => ∀ j, RegHolds regsX (f j)
        (evalReg regs₅ (paid i (sol.1 i)) - evalReg regs₅ (paid i j)))
      (fun _ _ _ _ hp h j => (h j).mono hp) fun i regsX hpX => ?_)
    (by omega) (by omega) fun gap regs₆ hp₆ hgap => ProgSpec.pure_le ?_
  · refine tabulateM_specQ (q := 0) (op := 1)
      (fun j rr regsY => RegHolds regsY rr
        (evalReg regs₅ (paid i (sol.1 i)) - evalReg regs₅ (paid i j)))
      (fun _ _ _ _ hp h => h.mono hp) fun j regsY hpY => ?_
    have h₁ := ((hpaid i (sol.1 i)).mono (hpX.trans hpY))
    have h₂ := ((hpaid i j).mono (hpX.trans hpY))
    refine (emitSub_spec h₁.1 h₂.1).weaken fun out regs' _ ⟨ho, hov⟩ => ⟨ho, ?_⟩
    rw [hov, evalReg_of_isPrefix (hpX.trans hpY) (hpaid i (sol.1 i)).1,
      evalReg_of_isPrefix (hpX.trans hpY) (hpaid i j).1]
  -- Collect the facts.
  have hp16 : regs₁ <+: regs₆ := hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans hp₆)))
  have hp36 : regs₃ <+: regs₆ := hp₄.trans (hp₅.trans hp₆)
  have hpv : (fun j => evalReg regs₆ (sol.2.1 j)) = p :=
    funext fun j => evalReg_of_isPrefix hp16 (hpR j)
  have hsv : (fun i j => evalReg regs₆ (sol.2.2 i j)) = fun i j => evalReg regs₁ (sol.2.2 i j) :=
    funext fun i => funext fun j => evalReg_of_isPrefix hp16 (hsR i j)
  have hset : ∀ j, chartSet regs₆ (cuts j).1 = chartSet regs₃ (cuts j).1 := fun j =>
    (hcuts j).2.1.left_valid.chartSet_of_isPrefix hp36
  have hy₆ : ∀ j, RegHolds regs₆ (yR j) (Currency.transferY p j) :=
    fun j => (hy j).mono (hp₃.trans hp36)
  refine
    { facts := by dsimp only; rw [hpv, hsv]; exact hfacts
      p_lt := fun j => lt_length_of_isPrefix hp16 (hpR j)
      slack_lt := fun i j => lt_length_of_isPrefix hp16 (hsR i j)
      no_clip := hnoclip
      credits := fun j => by dsimp only; rw [evalReg_of_isPrefix hp16 (hpR j)]; exact hcred j
      y_reg := fun j => by dsimp only; rw [hpv]; exact hy₆ j
      y_cyc := fun j => by
        dsimp only
        rw [hpv, evalReg_of_isPrefix hp16 (hpR j)]
        exact (Currency.cyclic_transfers hk (fun j => (hcred j).1) (fun j => (hcred j).2)).1 j
      y_bounds := fun j => by dsimp only; rw [(hy₆ j).2]; exact ⟨(hyb j).1, (hyb j).2.1⟩
      pay_cut := fun j => (hcuts j).2.1.mono (hPC j) hp36
      pay_ref := fun j => by dsimp only; rw [hset, (hcuts j).2.2, (hy₆ j).2]
      payN_reg := fun i j => by dsimp only; rw [hset]; exact (hpayN i j).mono (hp₅.trans hp₆)
      paid_reg := fun i ℓ => by
        have := (hpaid i ℓ).mono hp₆
        dsimp only
        simp only [hset]
        exact this
      gap_reg := fun i j => by
        have := (hgap i j)
        dsimp only
        rw [← evalReg_of_isPrefix hp₆ (hpaid i (sol.1 i)).1,
          ← evalReg_of_isPrefix hp₆ (hpaid i j).1] at this
        exact this }

end Payments

/-! ## Physical pieces -/

/-- A physical piece: an interval of the template or of the spare between two positions, or a
whole chart (a payment or backup prefix). A template prefix is the template interval from
`startPos`. -/
inductive PieceSrc (n : ℕ) where
  | tmpl (lo hi : ChartPos)
  | spare (lo hi : ChartPos)
  | chart (C : Chart n)

/-- The cake of `C` between the positions `lo` and `hi`. -/
def intervalSet (regs : List ℝ) (C : Chart n) (lo hi : ChartPos) : Set ℝ :=
  prefixSet regs C hi \ prefixSet regs C lo

/-- Two valid positions in chart order. -/
def IntervalValid (regs : List ℝ) (C : Chart n) (lo hi : ChartPos) : Prop :=
  lo.Valid regs C ∧ hi.Valid regs C ∧ AtOrBefore regs lo hi

/-- The cake of a piece. -/
def PieceSrc.set (regs : List ℝ) (CT CS : Chart n) : PieceSrc n → Set ℝ
  | .tmpl lo hi => intervalSet regs CT lo hi
  | .spare lo hi => intervalSet regs CS lo hi
  | .chart C => chartSet regs C

/-- A piece is valid: its positions are valid and in order, or its chart is valid. -/
def PieceSrc.Valid (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (CT CS : Chart n) : PieceSrc n → Prop
  | .tmpl lo hi => IntervalValid regs CT lo hi
  | .spare lo hi => IntervalValid regs CS lo hi
  | .chart C => ChartValid regs V B C

/-- The length of the chart that we read to evaluate a piece. -/
def PieceSrc.len (CT CS : Chart n) : PieceSrc n → ℕ
  | .tmpl _ _ => CT.length
  | .spare _ _ => CS.length
  | .chart C => C.length

namespace CurrencyProg

section Pieces

variable {regs regs' : List ℝ} {B : Finset (Fin n)} {C CT CS : Chart n} {lo hi : ChartPos}

theorem measurableSet_prefixSet (hC : ChartValid regs V B C) (p : ChartPos) :
    MeasurableSet (prefixSet regs C p) :=
  (hC.take _).measurableSet.union measurableSet_Ico

theorem val_intervalSet (hC : ChartValid regs V B C) (h : IntervalValid regs C lo hi)
    (v : CakeValuation) :
    v.val (intervalSet regs C lo hi) = v.val (prefixSet regs C hi) - v.val (prefixSet regs C lo) :=
  MeasureTheory.measureReal_sdiff (hC.prefixSet_mono h.1 h.2.2)
    (measurableSet_prefixSet hC lo)

theorem IntervalValid.mono (hC : ChartValid regs V B C) (h : IntervalValid regs C lo hi)
    (hp : regs <+: regs') : IntervalValid regs' C lo hi := by
  refine ⟨h.1.of_isPrefix hC hp, h.2.1.of_isPrefix hC hp, ?_⟩
  rcases h.2.2 with h' | ⟨h₁, h₂⟩
  · exact Or.inl h'
  · refine Or.inr ⟨h₁, ?_⟩
    rw [evalReg_of_isPrefix hp h.1.2.1, evalReg_of_isPrefix hp h.2.1.2.1]
    exact h₂

theorem intervalSet_of_isPrefix (hC : ChartValid regs V B C) (h : IntervalValid regs C lo hi)
    (hp : regs <+: regs') : intervalSet regs' C lo hi = intervalSet regs C lo hi := by
  rw [intervalSet, intervalSet, hC.prefixSet_of_isPrefix h.1 hp, hC.prefixSet_of_isPrefix h.2.1 hp]

theorem PieceSrc.Valid.mono (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS)
    {z : PieceSrc n} (h : z.Valid regs V B CT CS) (hp : regs <+: regs') :
    z.Valid regs' V B CT CS := by
  cases z with
  | tmpl lo hi => exact IntervalValid.mono hCT h hp
  | spare lo hi => exact IntervalValid.mono hCS h hp
  | chart C => exact ChartValid.of_isPrefix h hp

theorem PieceSrc.set_of_isPrefix (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS)
    {z : PieceSrc n} (h : z.Valid regs V B CT CS) (hp : regs <+: regs') :
    z.set regs' CT CS = z.set regs CT CS := by
  cases z with
  | tmpl lo hi => exact intervalSet_of_isPrefix hCT h hp
  | spare lo hi => exact intervalSet_of_isPrefix hCS h hp
  | chart C => exact ChartValid.chartSet_of_isPrefix h hp

/-- The normalized value of the cake of `C` between two positions: two reads and a subtraction. -/
def readIntervalNormM (C : Chart n) (lo hi : ChartPos) (j : Fin n) (uR : Reg) : ProgM n Reg := do
  let a ← readPrefixValM C hi j
  let b ← readPrefixValM C lo j
  let d ← emitSub a b
  emitDiv d uR

theorem readIntervalNormM_spec (hC : ChartValid regs V B C) (h : IntervalValid regs C lo hi)
    {j : Fin n} (hj : j ∈ B) {uR : Reg} {u : ℝ} (hu : RegHolds regs uR u) (hu0 : u ≠ 0) :
    ProgSpec (readIntervalNormM C lo hi j uR) V regs 2 (2 * C.length + 6) fun out regs' =>
      RegHolds regs' out ((V j).val (intervalSet regs C lo hi) / u) := by
  refine ProgSpec.bind_sub (readPrefixValM_spec hC h.2.1 hj) (by omega) (by omega)
    fun a regs₁ hp₁ ha => ?_
  have hC₁ := hC.of_isPrefix hp₁
  refine ProgSpec.bind_sub (readPrefixValM_spec hC₁ (h.1.of_isPrefix hC hp₁) hj) (by omega)
    (by omega) fun b regs₂ hp₂ hb => ?_
  refine ProgSpec.bind_sub (emitSub_spec (ha.mono hp₂).1 hb.1) (Nat.zero_le _) (by omega)
    fun d regs₃ hp₃ ⟨hd, hdv⟩ => ?_
  have hu₃ := ((hu.mono hp₁).mono hp₂).mono hp₃
  refine (emitDiv_spec hd hu₃.1 (by rw [hu₃.2]; exact hu0)).mono (Nat.zero_le _) (by omega)
    fun out regs₄ _ ⟨ho, hov⟩ => ⟨ho, ?_⟩
  rw [hov, hdv, hu₃.2, (ha.mono hp₂).2, hb.2, hC.prefixSet_of_isPrefix h.1 hp₁,
    val_intervalSet hC h]

/-- The normalized value of a piece for buyer `j`. -/
def readPieceNormM (CT CS : Chart n) : PieceSrc n → Fin n → Reg → ProgM n Reg
  | .tmpl lo hi, j, uR => readIntervalNormM CT lo hi j uR
  | .spare lo hi, j, uR => readIntervalNormM CS lo hi j uR
  | .chart C, j, uR => readChartNormM C j uR

theorem readPieceNormM_spec (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS)
    {z : PieceSrc n} (hz : z.Valid regs V B CT CS) {m : ℕ} (hm : z.len CT CS ≤ m) {j : Fin n}
    (hj : j ∈ B) {uR : Reg} {u : ℝ} (hu : RegHolds regs uR u) (hu0 : u ≠ 0) :
    ProgSpec (readPieceNormM CT CS z j uR) V regs 2 (2 * m + 6) fun out regs' =>
      RegHolds regs' out ((V j).val (z.set regs CT CS) / u) := by
  cases z with
  | tmpl lo hi =>
    exact (readIntervalNormM_spec hCT hz hj hu hu0).mono le_rfl
      (by simp only [PieceSrc.len] at hm; omega) fun _ _ _ h => h
  | spare lo hi =>
    exact (readIntervalNormM_spec hCS hz hj hu hu0).mono le_rfl
      (by simp only [PieceSrc.len] at hm; omega) fun _ _ _ h => h
  | chart C =>
    exact (readChartNormM_spec hz hj hu hu0).mono (Nat.zero_le _)
      (by simp only [PieceSrc.len] at hm; omega) fun _ _ _ h => h

/-- Read a piece for every row. -/
def readPieceAllM (CT CS : Chart n) {k : ℕ} (bOf : Fin k → Fin n) (uR : Fin k → Reg)
    (z : PieceSrc n) : ProgM n (Fin k → Reg) :=
  tabulateM k fun j => readPieceNormM CT CS z (bOf j) (uR j)

theorem readPieceAllM_spec {k : ℕ} (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS)
    {z : PieceSrc n} (hz : z.Valid regs V B CT CS) {m : ℕ} (hm : z.len CT CS ≤ m)
    {bOf : Fin k → Fin n} (hB : ∀ j, bOf j ∈ B) {uR : Fin k → Reg} {u : Fin k → ℝ}
    (hu : ∀ j, RegHolds regs (uR j) (u j)) (hu0 : ∀ j, 0 < u j) :
    ProgSpec (readPieceAllM CT CS bOf uR z) V regs (k * 2) (k * (2 * m + 6)) fun zR regs' =>
      ∀ j, RegHolds regs' (zR j) ((V (bOf j)).val (z.set regs CT CS) / u j) :=
  tabulateM_specQ (fun j rr regsX => RegHolds regsX rr ((V (bOf j)).val (z.set regs CT CS) / u j))
    (fun _ _ _ _ hp h => h.mono hp) fun j regsX hpX => by
      have := readPieceNormM_spec (hCT.of_isPrefix hpX) (hCS.of_isPrefix hpX)
        (PieceSrc.Valid.mono hCT hCS hz hpX)
        hm (hB j) ((hu j).mono hpX) (hu0 j).ne'
      rwa [PieceSrc.set_of_isPrefix hCT hCS hz hpX] at this

end Pieces

/-! ## Cumulative targets and spare mates -/

/-- The running sums `s + ρ₁, s + ρ₁ + ρ₂, …`. -/
def cumVals : ℝ → List ℝ → List ℝ
  | _, [] => []
  | s, ρ :: ρs => (s + ρ) :: cumVals (s + ρ) ρs

theorem cumVals_length (s : ℝ) (ρs : List ℝ) : (cumVals s ρs).length = ρs.length := by
  induction ρs generalizing s with
  | nil => rfl
  | cons ρ ρs ih => simp [cumVals, ih]

theorem cumVals_bounds {s : ℝ} {ρs : List ℝ} (hρ : ∀ ρ ∈ ρs, 0 ≤ ρ) :
    ∀ v ∈ cumVals s ρs, s ≤ v ∧ v ≤ s + ρs.sum := by
  induction ρs generalizing s with
  | nil => intro v hv; cases hv
  | cons ρ ρs ih =>
    intro v hv
    have hρ0 := hρ ρ List.mem_cons_self
    have hρs : ∀ ρ' ∈ ρs, 0 ≤ ρ' := fun ρ' h => hρ ρ' (List.mem_cons_of_mem _ h)
    have hsum := List.sum_nonneg hρs
    rcases List.mem_cons.mp hv with rfl | hv
    · simp only [List.sum_cons]; constructor <;> linarith
    · obtain ⟨h1, h2⟩ := ih hρs v hv
      simp only [List.sum_cons]; constructor <;> linarith

theorem cumVals_getLastD (s : ℝ) (ρs : List ℝ) :
    (cumVals s ρs).getLastD s = s + ρs.sum := by
  induction ρs generalizing s with
  | nil => simp [cumVals]
  | cons ρ ρs ih =>
    rw [cumVals, List.getLastD_cons, ih, List.sum_cons]
    ring

/-- Running sums of registers. -/
def cumRegsM : List Reg → Reg → ProgM n (List Reg)
  | [], _ => pure []
  | ρ :: ρs, s => do
    let s' ← emitAdd s ρ
    let rest ← cumRegsM ρs s'
    pure (s' :: rest)

theorem cumRegsM_spec {regs₀ : List ℝ} :
    ∀ (ρs : List Reg) (s : Reg) (regs : List ℝ), regs₀ <+: regs → s < regs.length →
      (∀ ρ ∈ ρs, ρ < regs₀.length) →
      ProgSpec (cumRegsM ρs s) V regs 0 ρs.length fun cs regs' =>
        (∀ c ∈ cs, c < regs'.length) ∧
        cs.map (evalReg regs') = cumVals (evalReg regs s) (ρs.map (evalReg regs₀)) := by
  intro ρs
  induction ρs with
  | nil => exact fun _ _ _ _ _ => ProgSpec.pure_le ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | cons ρ ρs ih =>
    intro s regs hp hs hρs
    have hρ := hρs ρ List.mem_cons_self
    rw [cumRegsM]
    refine ProgSpec.bind_sub (emitAdd_spec hs (lt_length_of_isPrefix hp hρ)) le_rfl (by simp)
      fun s' regs₁ hp₁ ⟨hs', hs'v⟩ => ?_
    refine ProgSpec.bind_sub (ih s' regs₁ (hp.trans hp₁) hs' fun ρ' h => hρs ρ'
      (List.mem_cons_of_mem _ h)) le_rfl (by simp) fun rest regs₂ hp₂ ⟨hlt, hval⟩ =>
        ProgSpec.pure_le ⟨fun c hc => ?_, ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact lt_length_of_isPrefix hp₂ hs'
      · exact hlt c hc
    · rw [List.map_cons, hval, evalReg_of_isPrefix hp₂ hs', hs'v, List.map_cons, cumVals,
        evalReg_of_isPrefix hp hρ]

/-- The value of the reader at the recorded endpoint of a target, read off the marked targets. -/
noncomputable def markVal (regs : List ℝ) (done : List MarkEntry) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else
    match done.find? (fun e => decide (evalReg regs e.1 = s)) with
    | some e => evalReg regs e.2.2
    | none => 0

theorem OutOK.markVal_eq {regs : List ℝ} {C : Chart n} {cutter reader : Fin n} {uc ur : ℝ}
    {zeroR : Reg} {done : List MarkEntry} (hd : DoneOK regs V C cutter reader uc ur done)
    (hz : evalReg regs zeroR = 0) {x : ℝ} {o : ChartPos × Reg}
    (ho : OutOK regs V C cutter reader uc ur zeroR x o done) :
    markVal regs done x = evalReg regs o.2 := by
  unfold markVal
  rcases le_or_gt x 0 with hx | hx
  · rw [ite_eq_left hx, ho.2.2.2 hx, hz]
  · rw [ite_eq_right (not_le.mpr hx)]
    obtain ⟨e, he, hev, rfl⟩ := ho.2.2.1 hx
    cases hf : done.find? (fun e => decide (evalReg regs e.1 = x)) with
    | none =>
      exact absurd (by simpa using hev) (List.find?_eq_none.mp hf e he)
    | some e' =>
      have he' := List.mem_of_find?_eq_some hf
      have hv : evalReg regs e'.1 = x := by simpa using List.find?_some hf
      rw [List.inj_on_of_nodup_map hd.2 he' he (hv.trans hev.symm)]

/-- The recorded spare mates of the pieces of reference lengths `ρs`, aligned from a mark of
value `s`, are `Currency.mateVals`. -/
theorem mates_eq (w : ℝ → ℝ) (val : ChartPos × Reg → ℝ) :
    ∀ (ρs : List ℝ) (s : ℝ) (z0 : ChartPos × Reg) (marks : List (ChartPos × Reg)),
      val z0 = w s → List.Forall₂ (fun v o => val o = w v) (cumVals s ρs) marks →
      ((z0 :: marks).zip marks).map (fun q => val q.2 - val q.1) = Currency.mateVals w s ρs := by
  intro ρs
  induction ρs with
  | nil =>
    intro s z0 marks _ h
    cases h
    rfl
  | cons ρ ρs ih =>
    intro s z0 marks hz h
    cases h with
    | cons hho hrest =>
      rename_i o marks'
      simp only [List.zip_cons_cons, List.map_cons, Currency.mateVals]
      rw [ih (s + ρ) o marks' hho hrest, hho, hz]

theorem forall₂_getLastD {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {d₁ : α} {d₂ : β} (hd : R d₁ d₂) :
    R (l₁.getLastD d₁) (l₂.getLastD d₂) := by
  induction h generalizing d₁ d₂ with
  | nil => exact hd
  | cons hab _ ih => rw [List.getLastD_cons, List.getLastD_cons]; exact ih hab

/-- A piece of a list to align: its source, and registers holding its reference length and its
value to the tested row (both in `U` units). -/
structure AlignPiece (n : ℕ) where
  src : PieceSrc n
  refR : Reg
  valR : Reg

/-- A piece together with the spare marks at the start and the end of its mate. -/
abbrev MateElem (n : ℕ) : Type := AlignPiece n × (ChartPos × Reg) × (ChartPos × Reg)

/-- The pieces of a list with their mates: the mate of the `q`-th piece runs from the mark of the
`(q-1)`-st cumulative target (or `z0`) to the mark of the `q`-th one. -/
def mateElems (z0 : ChartPos × Reg) (L : List (AlignPiece n)) (marks : List (ChartPos × Reg)) :
    List (MateElem n) :=
  L.zip ((z0 :: marks).zip marks)

/-- **The spare mates** (lines 609–614). Every mate is an interval of the spare in chart order,
whose reference length (the cutter's value in `U` units) is that of its piece, and the reader's
values of its two ends are recorded. -/
theorem mateElems_ok {regs : List ℝ} {B : Finset (Fin n)} {CS : Chart n} {cutter reader : Fin n}
    {uc ur : ℝ} {zeroR : Reg} {done : List MarkEntry} (hC : ChartValid regs V B CS)
    (huc : 0 < uc) (hd : DoneOK regs V CS cutter reader uc ur done) (ref : AlignPiece n → ℝ) :
    ∀ (L : List (AlignPiece n)) (s : ℝ) (z0 : ChartPos × Reg) (marks : List (ChartPos × Reg)),
      (∀ z ∈ L, 0 ≤ ref z) → OutOK regs V CS cutter reader uc ur zeroR s z0 done →
      List.Forall₂ (fun v o => OutOK regs V CS cutter reader uc ur zeroR v o done)
        (cumVals s (L.map ref)) marks →
      ∀ e ∈ mateElems z0 L marks, IntervalValid regs CS e.2.1.1 e.2.2.1 ∧
        (V cutter).val (prefixSet regs CS e.2.2.1) - (V cutter).val (prefixSet regs CS e.2.1.1)
          = ref e.1 * uc ∧
        (V reader).val (prefixSet regs CS e.2.2.1) = evalReg regs e.2.2.2 * ur ∧
        (V reader).val (prefixSet regs CS e.2.1.1) = evalReg regs e.2.1.2 * ur := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ _ e he; simp [mateElems] at he
  | cons z L ih =>
    intro s z0 marks href hz0 h
    rw [List.map_cons, cumVals] at h
    cases h with
    | cons ho hrest =>
      rename_i o marks'
      intro e he
      have hsplit : mateElems z0 (z :: L) (o :: marks') = (z, z0, o) :: mateElems o L marks' := rfl
      rw [hsplit] at he
      rcases List.mem_cons.mp he with rfl | he
      · have hr := href z List.mem_cons_self
        refine ⟨⟨hz0.2.1.1, ho.2.1.1, ?_⟩, ?_, ho.2.1.2.2, hz0.2.1.2.2⟩
        · rcases hr.lt_or_eq with hr | hr
          · refine atOrBefore_of_val_lt hC ho.2.1.1 (j := cutter) ?_
            rw [hz0.2.1.2.1, ho.2.1.2.1]
            exact mul_lt_mul_of_pos_right (by linarith) huc
          · rw [← hr, add_zero] at ho
            rw [ho.unique hd hz0]
            exact atOrBefore_refl _ _
        · rw [hz0.2.1.2.1, ho.2.1.2.1]; ring
      · exact ih (s + ref z) o marks' (fun z' h => href z' (List.mem_cons_of_mem _ h)) ho hrest e he

/-- **A positive excess yields a witness** (lines 615–621), via `Currency.alignment_witness`: if
the values of the two lists differ by at most `g` and `w(∑ ρ₁) - w(∑ ρ₂) - g > 0`, some piece and
its recorded mate differ by at least this excess divided by `8 N`. -/
theorem align_witness_exists {k : ℕ} (hk : 2 ≤ k) (ref val : AlignPiece n → ℝ)
    (valM : ChartPos × Reg → ℝ) (w : ℝ → ℝ) (L1 L2 : List (AlignPiece n)) (z0 : ChartPos × Reg)
    (m1 m2 : List (ChartPos × Reg)) (hz0 : valM z0 = w 0)
    (h1 : List.Forall₂ (fun v o => valM o = w v) (cumVals 0 (L1.map ref)) m1)
    (h2 : List.Forall₂ (fun v o => valM o = w v) (cumVals 0 (L2.map ref)) m2) {g : ℝ}
    (hval : (L1.map val).sum - (L2.map val).sum ≤ g) (hlen : L1.length + L2.length ≤ 10)
    (hpos : 0 < (w (L1.map ref).sum - w (L2.map ref).sum) - g) :
    ∃ e ∈ mateElems z0 L1 m1 ++ mateElems z0 L2 m2,
      ((w (L1.map ref).sum - w (L2.map ref).sum) - g) / (8 * (Currency.N_slots k : ℝ)) ≤
        |val e.1 - (valM e.2.2 - valM e.2.1)| := by
  set L1' := L1.map fun z => (ref z, val z)
  set L2' := L2.map fun z => (ref z, val z)
  have hf1 : L1'.map Prod.fst = L1.map ref := by simp [L1']
  have hf2 : L2'.map Prod.fst = L2.map ref := by simp [L2']
  have hs1 : L1'.map Prod.snd = L1.map val := by simp [L1']
  have hs2 : L2'.map Prod.snd = L2.map val := by simp [L2']
  have hR1 : Currency.refSum L1' = (L1.map ref).sum := by rw [Currency.refSum, hf1]
  have hR2 : Currency.refSum L2' = (L2.map ref).sum := by rw [Currency.refSum, hf2]
  obtain ⟨q, hq, -, hge⟩ := Currency.alignment_witness hk L1' L2' w (g := g)
    (by rw [Currency.valSum, Currency.valSum, hs1, hs2]; exact hval)
    (by simp [L1', L2']; exact hlen) (by rw [hR1, hR2]; exact hpos)
  rw [hR1, hR2] at hge
  set φ : MateElem n → ℝ × ℝ := fun e => (val e.1, valM e.2.2 - valM e.2.1)
  have hz : ∀ (L : List (AlignPiece n)) (m : List (ChartPos × Reg)),
      List.Forall₂ (fun v o => valM o = w v) (cumVals 0 (L.map ref)) m →
      ((L.map fun z => (ref z, val z)).map Prod.snd).zip
        (Currency.mateVals w 0 ((L.map fun z => (ref z, val z)).map Prod.fst)) =
      (mateElems z0 L m).map φ := by
    intro L m h
    rw [List.map_map, List.map_map]
    have hm := mates_eq w valM (L.map ref) 0 z0 m hz0 h
    have hcomp : (Prod.fst ∘ fun z : AlignPiece n => (ref z, val z)) = ref := rfl
    have hcomp' : (Prod.snd ∘ fun z : AlignPiece n => (ref z, val z)) = val := rfl
    rw [hcomp, hcomp', ← hm, List.zip_map]
    rfl
  rw [hz L1 m1 h1, hz L2 m2 h2, ← List.map_append] at hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact ⟨e, he, hge⟩

/-- The discrepancy `|v_i(Z) - v_i(Z')|` of a piece and its mate, in `U` units. -/
def discM (zeroR : Reg) (e : MateElem n) : ProgM n (MateElem n × Reg) := do
  let m ← emitSub e.2.2.2 e.2.1.2
  let d ← emitSub e.1.valR m
  let a ← emitAbs d zeroR
  pure (e, a)

/-- The discrepancies of a list of pieces with their mates. -/
def discListM (zeroR : Reg) : List (MateElem n) → ProgM n (List (MateElem n × Reg))
  | [] => pure []
  | e :: es => do
    let d ← discM zeroR e
    let ds ← discListM zeroR es
    pure (d :: ds)

theorem discM_spec {regs : List ℝ} {zeroR : Reg} (hz : RegHolds regs zeroR 0) {e : MateElem n}
    (hv : e.1.valR < regs.length) (hlo : e.2.1.2 < regs.length) (hhi : e.2.2.2 < regs.length) :
    ProgSpec (discM zeroR e) V regs 0 4 fun d regs' => d.1 = e ∧ RegHolds regs' d.2
      |evalReg regs e.1.valR - (evalReg regs e.2.2.2 - evalReg regs e.2.1.2)| := by
  unfold discM
  refine ProgSpec.bind_sub (emitSub_spec hhi hlo) le_rfl (by omega)
    fun m regs₁ hp₁ ⟨hm, hmv⟩ => ?_
  refine ProgSpec.bind_sub (emitSub_spec (lt_length_of_isPrefix hp₁ hv) hm) le_rfl
    (by omega) fun dd regs₂ hp₂ ⟨hdd, hddv⟩ => ?_
  have hz₂ := hz.mono (hp₁.trans hp₂)
  refine ProgSpec.bind_sub (emitAbs_spec hdd hz₂.1 hz₂.2) le_rfl (by omega)
    fun a regs₃ hp₃ ⟨ha, hav⟩ => ProgSpec.pure_le ⟨rfl, ha, ?_⟩
  rw [hav, hddv, hmv, evalReg_of_isPrefix hp₁ hv]

theorem discListM_spec {regs₀ : List ℝ} {zeroR : Reg} (hz : RegHolds regs₀ zeroR 0) :
    ∀ (es : List (MateElem n)) (regs : List ℝ), regs₀ <+: regs →
      (∀ e ∈ es, e.1.valR < regs₀.length ∧ e.2.1.2 < regs₀.length ∧ e.2.2.2 < regs₀.length) →
      ProgSpec (discListM zeroR es) V regs 0 (4 * es.length) fun ds regs' =>
        ds.map Prod.fst = es ∧ ∀ d ∈ ds, RegHolds regs' d.2
          |evalReg regs₀ d.1.1.valR - (evalReg regs₀ d.1.2.2.2 - evalReg regs₀ d.1.2.1.2)| := by
  intro es
  induction es with
  | nil => exact fun _ _ _ => ProgSpec.pure_le ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons e es ih =>
    intro regs hp hes
    obtain ⟨hv, hlo, hhi⟩ := hes e List.mem_cons_self
    rw [discListM]
    refine ProgSpec.bind_sub (discM_spec (hz.mono hp) (lt_length_of_isPrefix hp hv)
        (lt_length_of_isPrefix hp hlo) (lt_length_of_isPrefix hp hhi)) le_rfl
      (by simp only [List.length_cons]; omega) fun d regs₁ hp₁ ⟨hd1, hd2⟩ => ?_
    refine ProgSpec.bind_sub (ih regs₁ (hp.trans hp₁) fun e' h => hes e'
      (List.mem_cons_of_mem _ h)) le_rfl (by simp only [List.length_cons]; omega)
      fun ds regs₂ hp₂ ⟨hds1, hds2⟩ => ProgSpec.pure_le ⟨by rw [List.map_cons, hds1, hd1], ?_⟩
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | hd'
    · rw [hd1, ← evalReg_of_isPrefix hp hv, ← evalReg_of_isPrefix hp hhi,
        ← evalReg_of_isPrefix hp hlo]
      exact hd2.mono hp₂
    · exact hds2 d' hd'

theorem markStepOps_mono {D D' m m' : ℕ} (hD : D ≤ D') (hm : m ≤ m') :
    markStepOps D m ≤ markStepOps D' m' := by
  unfold markStepOps; omega

end CurrencyProg

/-! ## Turning a failed comparison into a pair (lines 601–621) -/

/-- A witness found by the alignment: a piece, its spare mate, and both read for every row. -/
structure AlignWit (n k : ℕ) where
  piece : PieceSrc n
  mate : PieceSrc n
  zR : Fin k → Reg
  zpR : Fin k → Reg

/-- The outcome of aligning two lists on the spare: the spare marks of the two list ends with the
row's values, the value `v_i(E)` of the interval `E` between them, the excess `v_i(E) - g`, and a
witness when the excess is positive. -/
structure AlignOut (n k : ℕ) where
  end1 : ChartPos × Reg
  end2 : ChartPos × Reg
  vER : Reg
  excessR : Reg
  wit : Option (AlignWit n k)

/-- **Aligning the two lists of a tested edge on the spare** (lines 601–621). -/
def alignEdgeOnSpareM (CT CS : Chart n) {k : ℕ} (bOf : Fin k → Fin n) (r i : Fin k)
    (uR : Fin k → Reg) (gR : Reg) (L1 L2 : List (AlignPiece n)) : ProgM n (AlignOut n k) := do
  let zeroR ← emitConst 0
  let c1 ← cumRegsM (L1.map (·.refR)) zeroR
  let c2 ← cumRegsM (L2.map (·.refR)) zeroR
  let mk ← markListM CS (bOf r) (bOf i) (uR r) (uR i) zeroR (c1 ++ c2) []
  let vE ← emitSub ((mk.1.take L1.length).getLastD (startPos CS, zeroR)).2
    ((mk.1.drop L1.length).getLastD (startPos CS, zeroR)).2
  let ex ← emitSub vE gR
  let pos ← emitLt zeroR ex
  if pos then do
    let eightN ← emitConst (eightNQ k)
    let thr ← emitDiv ex eightN
    let ds ← discListM zeroR (mateElems (startPos CS, zeroR) L1 (mk.1.take L1.length) ++
      mateElems (startPos CS, zeroR) L2 (mk.1.drop L1.length))
    let found ← findFirstM (fun d => emitLe thr d.2) ds
    match found with
    | none => pure ⟨(mk.1.take L1.length).getLastD (startPos CS, zeroR),
        (mk.1.drop L1.length).getLastD (startPos CS, zeroR), vE, ex, none⟩
    | some d => do
      let zR ← readPieceAllM CT CS bOf uR d.1.1.src
      let zpR ← readPieceAllM CT CS bOf uR (.spare d.1.2.1.1 d.1.2.2.1)
      pure ⟨(mk.1.take L1.length).getLastD (startPos CS, zeroR),
        (mk.1.drop L1.length).getLastD (startPos CS, zeroR), vE, ex,
        some ⟨d.1.1.src, .spare d.1.2.1.1 d.1.2.2.1, zR, zpR⟩⟩
  else pure ⟨(mk.1.take L1.length).getLastD (startPos CS, zeroR),
    (mk.1.drop L1.length).getLastD (startPos CS, zeroR), vE, ex, none⟩

/-- The query budget of the alignment: at most `10` marks with one cut and one read each, and two
pieces read for every row. -/
def alignQ (k : ℕ) : ℕ := 20 + k * 2 + k * 2

/-- The operation budget of the alignment, for charts of length at most `m`. -/
def alignOps (k m : ℕ) : ℕ := 100 + 10 * markStepOps 10 m + k * (2 * m + 6) + k * (2 * m + 6)

section Align

variable {k : ℕ}

/-- A piece of a list is valid, holds its reference length and its value to row `i`. -/
def AlignPieceOK (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (CT CS : Chart n) (bOf : Fin k → Fin n) (r i : Fin k) (u : Fin k → ℝ) (z : AlignPiece n) :
    Prop :=
  z.src.Valid regs V B CT CS ∧
    RegHolds regs z.refR ((V (bOf r)).val (z.src.set regs CT CS) / u r) ∧
    RegHolds regs z.valR ((V (bOf i)).val (z.src.set regs CT CS) / u i)

/-- What we know about a witness of the alignment: a piece of the lists and its spare mate, of
equal reference length, read for every row, whose values to row `i` differ by at least the
excess divided by `8 N`. -/
structure AlignWitPost (regs' : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (CT CS : Chart n) (bOf : Fin k → Fin n) (r i : Fin k) (u : Fin k → ℝ)
    (L1 L2 : List (AlignPiece n)) (excess : ℝ) (W : AlignWit n k) : Prop where
  piece_mem : ∃ z ∈ L1 ++ L2, z.src = W.piece
  piece_valid : W.piece.Valid regs' V B CT CS
  mate_spare : ∃ lo hi, W.mate = .spare lo hi
  mate_valid : W.mate.Valid regs' V B CT CS
  ref_eq : (V (bOf r)).val (W.mate.set regs' CT CS) = (V (bOf r)).val (W.piece.set regs' CT CS)
  z_reg : ∀ j, RegHolds regs' (W.zR j) ((V (bOf j)).val (W.piece.set regs' CT CS) / u j)
  zp_reg : ∀ j, RegHolds regs' (W.zpR j) ((V (bOf j)).val (W.mate.set regs' CT CS) / u j)
  disc : excess / (8 * (Currency.N_slots k : ℝ)) ≤
    |(V (bOf i)).val (W.piece.set regs' CT CS) / u i - (V (bOf i)).val (W.mate.set regs' CT CS) / u i|

/-- What `alignEdgeOnSpareM` establishes. Here `ref` and `val` are the reference lengths and the
values to row `i` of the pieces, and `g` is the gap. -/
structure AlignPost (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (CT CS : Chart n) (bOf : Fin k → Fin n) (r i : Fin k) (u : Fin k → ℝ) (g : ℝ)
    (L1 L2 : List (AlignPiece n)) (out : AlignOut n k) (regs' : List ℝ) : Prop where
  end1_valid : out.end1.1.Valid regs' CS
  end1_ref : (V (bOf r)).val (prefixSet regs' CS out.end1.1) =
    (L1.map fun z => evalReg regs z.refR).sum * u r
  end1_val : RegHolds regs' out.end1.2 ((V (bOf i)).val (prefixSet regs' CS out.end1.1) / u i)
  end2_valid : out.end2.1.Valid regs' CS
  end2_ref : (V (bOf r)).val (prefixSet regs' CS out.end2.1) =
    (L2.map fun z => evalReg regs z.refR).sum * u r
  end2_val : RegHolds regs' out.end2.2 ((V (bOf i)).val (prefixSet regs' CS out.end2.1) / u i)
  order : (L2.map fun z => evalReg regs z.refR).sum ≤ (L1.map fun z => evalReg regs z.refR).sum →
    IntervalValid regs' CS out.end2.1 out.end1.1
  vE_reg : RegHolds regs' out.vER (evalReg regs' out.end1.2 - evalReg regs' out.end2.2)
  excess_reg : RegHolds regs' out.excessR (evalReg regs' out.vER - g)
  none_of_le : evalReg regs' out.excessR ≤ 0 → out.wit = none
  some_of_pos : (L1.map fun z => evalReg regs z.valR).sum - (L2.map fun z => evalReg regs z.valR).sum
      ≤ g → 0 < evalReg regs' out.excessR → out.wit.isSome
  wit : ∀ W, out.wit = some W →
    AlignWitPost regs' V B CT CS bOf r i u L1 L2 (evalReg regs' out.excessR) W

theorem mem_mateElems {z0 : ChartPos × Reg} {L : List (AlignPiece n)}
    {marks : List (ChartPos × Reg)} {e : MateElem n} (he : e ∈ mateElems z0 L marks) :
    e.1 ∈ L ∧ (e.2.1 = z0 ∨ e.2.1 ∈ marks) ∧ e.2.2 ∈ marks := by
  have h := List.of_mem_zip (a := e.1) (b := e.2) he
  have h' := List.of_mem_zip (a := e.2.1) (b := e.2.2) h.2
  exact ⟨h.1, List.mem_cons.mp h'.1, h'.2⟩

theorem length_mateElems_le (z0 : ChartPos × Reg) (L : List (AlignPiece n))
    (marks : List (ChartPos × Reg)) : (mateElems z0 L marks).length ≤ L.length := by
  unfold mateElems
  rw [List.length_zip]
  exact min_le_left _ _

/-- **Aligning the two lists of a tested edge** (lines 601–621). Started with valid template and
spare charts, pieces that hold their reference lengths and values to row `i`, two lists of at most
ten pieces in total whose reference lengths fit in the spare, and the gap `g` in `gR`,
`alignEdgeOnSpareM` uses at most `alignQ k = 20 + 4 k` queries and `alignOps k m` operations
(`AlignPost`). -/
theorem alignEdgeOnSpareM_spec (hk : 2 ≤ k) {regs : List ℝ} {B : Finset (Fin n)}
    {CT CS : Chart n} (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS)
    (hneS : CS ≠ []) {bOf : Fin k → Fin n} (hB : ∀ j, bOf j ∈ B) {r i : Fin k}
    {uR : Fin k → Reg} {u : Fin k → ℝ} (hu : ∀ j, RegHolds regs (uR j) (u j))
    (hu0 : ∀ j, 0 < u j) {gR : Reg} {g : ℝ} (hg : RegHolds regs gR g)
    {L1 L2 : List (AlignPiece n)} {m : ℕ}
    (hL : ∀ z ∈ L1 ++ L2, AlignPieceOK regs V B CT CS bOf r i u z ∧ z.src.len CT CS ≤ m)
    (hmS : CS.length ≤ m) (hlen : L1.length + L2.length ≤ 10)
    (hfit1 : (L1.map fun z => evalReg regs z.refR).sum * u r ≤
      (V (bOf r)).val (chartSet regs CS))
    (hfit2 : (L2.map fun z => evalReg regs z.refR).sum * u r ≤
      (V (bOf r)).val (chartSet regs CS)) :
    ProgSpec (alignEdgeOnSpareM CT CS bOf r i uR gR L1 L2) V regs (alignQ k) (alignOps k m)
      (AlignPost regs V B CT CS bOf r i u g L1 L2) := by
  set ref : AlignPiece n → ℝ := fun z => evalReg regs z.refR with href
  have hrefnn : ∀ z ∈ L1 ++ L2, 0 ≤ ref z := fun z hz => by
    simp only [href]
    rw [(hL z hz).1.2.1.2]
    exact div_nonneg ((V _).val_nonneg _) (hu0 r).le
  have hrefR : ∀ z ∈ L1 ++ L2, z.refR < regs.length := fun z hz => (hL z hz).1.2.1.1
  have hvalR : ∀ z ∈ L1 ++ L2, z.valR < regs.length := fun z hz => (hL z hz).1.2.2.1
  have hmk : (L1.length + L2.length) * markStepOps (L1.length + L2.length) CS.length ≤
      10 * markStepOps 10 m := Nat.mul_le_mul hlen (markStepOps_mono hlen hmS)
  unfold alignEdgeOnSpareM alignQ alignOps
  -- The cumulative targets.
  refine ProgSpec.bind_sub (emitConst_spec 0) (Nat.zero_le _) (by omega)
    fun zeroR regs₁ hp₁ hz => ?_
  replace hz : RegHolds regs₁ zeroR 0 := RegHolds.of_const hz (by simp)
  refine ProgSpec.bind_sub (cumRegsM_spec (regs₀ := regs) (L1.map (·.refR)) zeroR regs₁ hp₁ hz.1
      (by intro ρ hρ; obtain ⟨z, hz', rfl⟩ := List.mem_map.mp hρ
          exact hrefR z (List.mem_append_left _ hz'))) (Nat.zero_le _)
    (by rw [List.length_map]; omega) fun c1 regs₂ hp₂ ⟨hc1lt, hc1v⟩ => ?_
  rw [List.length_map]
  rw [hz.2, List.map_map] at hc1v
  have hc1len : c1.length = L1.length := by
    have := congrArg List.length hc1v
    rwa [List.length_map, cumVals_length, List.length_map] at this
  have hz₂ := hz.mono hp₂
  refine ProgSpec.bind_sub (cumRegsM_spec (regs₀ := regs) (L2.map (·.refR)) zeroR regs₂
      (hp₁.trans hp₂) hz₂.1
      (by intro ρ hρ; obtain ⟨z, hz', rfl⟩ := List.mem_map.mp hρ
          exact hrefR z (List.mem_append_right _ hz'))) (Nat.zero_le _)
    (by rw [List.length_map]; omega) fun c2 regs₃ hp₃ ⟨hc2lt, hc2v⟩ => ?_
  rw [List.length_map]
  rw [hz₂.2, List.map_map] at hc2v
  have hc2len : c2.length = L2.length := by
    have := congrArg List.length hc2v
    rwa [List.length_map, cumVals_length, List.length_map] at this
  have hcomp : (evalReg regs ∘ fun x : AlignPiece n => x.refR) = ref := rfl
  rw [hcomp] at hc1v hc2v
  have hp03 : regs <+: regs₃ := hp₁.trans (hp₂.trans hp₃)
  have hCS₃ := hCS.of_isPrefix hp03
  have hd0 : DoneOK regs₃ V CS (bOf r) (bOf i) (u r) (u i) [] :=
    ⟨fun e he => absurd he List.not_mem_nil, List.nodup_nil⟩
  have hz₃ := hz₂.mono hp₃
  -- The marks on the spare.
  have hcb : ∀ (L : List (AlignPiece n)) (cs : List Reg) (regsA : List ℝ),
      (∀ z ∈ L, 0 ≤ ref z) → cs.map (evalReg regsA) = cumVals 0 (L.map ref) →
      (L.map ref).sum * u r ≤ (V (bOf r)).val (chartSet regs CS) →
      ∀ x ∈ cs, 0 ≤ evalReg regsA x ∧ evalReg regsA x * u r ≤ (V (bOf r)).val (chartSet regs CS) := by
    intro L cs regsA hnn hcs hfit x hx
    have hmem : evalReg regsA x ∈ cumVals 0 (L.map ref) := hcs ▸ List.mem_map_of_mem hx
    have hb := cumVals_bounds (s := 0) (ρs := L.map ref) (fun ρ hρ => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hρ; exact hnn z hz) _ hmem
    refine ⟨hb.1, (mul_le_mul_of_nonneg_right (by linarith [hb.2]) (hu0 r).le).trans hfit⟩
  have hc1v' : c1.map (evalReg regs₃) = cumVals 0 (L1.map ref) := by
    rw [← hc1v]; exact List.map_congr_left fun c hc => evalReg_of_isPrefix hp₃ (hc1lt c hc)
  have hc2v' : c2.map (evalReg regs₃) = cumVals 0 (L2.map ref) := hc2v
  refine ProgSpec.bind_sub (markListM_spec (regs₀ := regs₃) (D := L1.length + L2.length) hCS₃ hneS
      (hB r) (hB i) ((hu r).mono hp03) ((hu i).mono hp03) (hu0 r) (hu0 i) hz₃ (c1 ++ c2) []
      regs₃ (List.prefix_refl _) (fun x hx => ?_) hd0 (by simp [hc1len, hc2len]))
    (by rw [List.length_append, hc1len, hc2len]; omega)
    (by rw [List.length_append, hc1len, hc2len]; omega) fun mk regs₄ hp₄ ⟨hmkF, hd₄, _⟩ => ?_
  · rw [hCS.chartSet_of_isPrefix hp03]
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨lt_length_of_isPrefix hp₃ (hc1lt x hx), hcb L1 c1 regs₃
        (fun z hz => hrefnn z (List.mem_append_left _ hz)) hc1v' hfit1 x hx⟩
    · exact ⟨hc2lt x hx, hcb L2 c2 regs₃ (fun z hz => hrefnn z (List.mem_append_right _ hz))
        hc2v' hfit2 x hx⟩
  rw [List.length_append, hc1len, hc2len]
  have hCS₄ := hCS₃.of_isPrefix hp₄
  have hp04 : regs <+: regs₄ := hp03.trans hp₄
  have hz₄ := hz₃.mono hp₄
  set R : ℝ → ChartPos × Reg → Prop := fun v o =>
    OutOK regs₄ V CS (bOf r) (bOf i) (u r) (u i) zeroR v o mk.2 with hR
  have hc1v'' : c1.map (evalReg regs₄) = cumVals 0 (L1.map ref) := by
    rw [← hc1v']
    exact List.map_congr_left fun c hc => evalReg_of_isPrefix hp₄ (lt_length_of_isPrefix hp₃ (hc1lt c hc))
  have hc2v'' : c2.map (evalReg regs₄) = cumVals 0 (L2.map ref) := by
    rw [← hc2v']
    exact List.map_congr_left fun c hc => evalReg_of_isPrefix hp₄ (hc2lt c hc)
  have hF1 : List.Forall₂ R (cumVals 0 (L1.map ref)) (mk.1.take L1.length) := by
    have h := List.forall₂_take L1.length hmkF
    rw [List.take_left' hc1len] at h
    rw [← hc1v'', List.forall₂_map_left_iff]
    exact h
  have hF2 : List.Forall₂ R (cumVals 0 (L2.map ref)) (mk.1.drop L1.length) := by
    have h := List.forall₂_drop L1.length hmkF
    rw [List.drop_left' hc1len] at h
    rw [← hc2v'', List.forall₂_map_left_iff]
    exact h
  have hz0 : R 0 (startPos CS, zeroR) :=
    ⟨hz₄.1, ⟨startPos_valid hCS₄ hneS, by rw [prefixSet_startPos, (V _).val_empty, zero_mul],
      by rw [prefixSet_startPos, (V _).val_empty, hz₄.2, zero_mul]⟩,
      fun h => absurd h (lt_irrefl 0), fun _ => rfl⟩
  have he1 : R (L1.map ref).sum ((mk.1.take L1.length).getLastD (startPos CS, zeroR)) := by
    have := forall₂_getLastD hF1 hz0
    rwa [cumVals_getLastD, zero_add] at this
  have he2 : R (L2.map ref).sum ((mk.1.drop L1.length).getLastD (startPos CS, zeroR)) := by
    have := forall₂_getLastD hF2 hz0
    rwa [cumVals_getLastD, zero_add] at this
  have hmark1 : ∀ o ∈ mk.1.take L1.length, o.2 < regs₄.length := fun o ho => by
    obtain ⟨v, _, hv⟩ := forall₂_exists_left hF1 ho; exact hv.1
  have hmark2 : ∀ o ∈ mk.1.drop L1.length, o.2 < regs₄.length := fun o ho => by
    obtain ⟨v, _, hv⟩ := forall₂_exists_left hF2 ho; exact hv.1
  -- The interval `E` and the excess.
  refine ProgSpec.bind_sub (emitSub_spec he1.1 he2.1) (Nat.zero_le _) (by omega)
    fun vE regs₅ hp₅ ⟨hvE, hvEv⟩ => ?_
  have hg₅ := hg.mono (hp03.trans (hp₄.trans hp₅))
  refine ProgSpec.bind_sub (emitSub_spec hvE hg₅.1) (Nat.zero_le _) (by omega)
    fun ex regs₆ hp₆ ⟨hex, hexv⟩ => ?_
  have hz₆ := (hz₄.mono hp₅).mono hp₆
  refine ProgSpec.bind_sub (emitLt_spec hz₆.1 hex) (Nat.zero_le _) (by omega)
    fun pos regs₇ _ ⟨hr₇, hpt, hpf⟩ => ?_
  subst regs₇
  rw [hz₆.2] at hpt hpf
  have hp46 : regs₄ <+: regs₆ := hp₅.trans hp₆
  have hbase : ∀ (regs' : List ℝ) (wit : Option (AlignWit n k)), regs₆ <+: regs' →
      (evalReg regs' ex ≤ 0 → wit = none) →
      ((L1.map fun z => evalReg regs z.valR).sum - (L2.map fun z => evalReg regs z.valR).sum ≤ g →
        0 < evalReg regs' ex → wit.isSome) →
      (∀ W, wit = some W → AlignWitPost regs' V B CT CS bOf r i u L1 L2 (evalReg regs' ex) W) →
      AlignPost regs V B CT CS bOf r i u g L1 L2
        ⟨(mk.1.take L1.length).getLastD (startPos CS, zeroR),
          (mk.1.drop L1.length).getLastD (startPos CS, zeroR), vE, ex, wit⟩ regs' := by
    intro regs' wit hp' h1 h2 h3
    have hp4' := hp46.trans hp'
    have hP1 := he1.2.1.mono hCS₄ hp4'
    have hP2 := he2.2.1.mono hCS₄ hp4'
    have hv1 := evalReg_of_isPrefix hp4' he1.1
    have hv2 := evalReg_of_isPrefix hp4' he2.1
    refine
      { end1_valid := hP1.1
        end1_ref := hP1.2.1
        end1_val := ⟨lt_length_of_isPrefix hp4' he1.1, by
          rw [hP1.2.2, hv1]; field_simp [(hu0 i).ne']⟩
        end2_valid := hP2.1
        end2_ref := hP2.2.1
        end2_val := ⟨lt_length_of_isPrefix hp4' he2.1, by
          rw [hP2.2.2, hv2]; field_simp [(hu0 i).ne']⟩
        order := fun hS => ?_
        vE_reg := ⟨lt_length_of_isPrefix hp' (lt_length_of_isPrefix hp₆ hvE), by
          rw [evalReg_of_isPrefix (hp₆.trans hp') hvE, hvEv, hv1, hv2]⟩
        excess_reg := ⟨lt_length_of_isPrefix hp' hex, by
          rw [evalReg_of_isPrefix hp' hex, hexv, hg₅.2, evalReg_of_isPrefix (hp₆.trans hp') hvE]⟩
        none_of_le := h1
        some_of_pos := h2
        wit := h3 }
    have hIV : IntervalValid regs₄ CS ((mk.1.drop L1.length).getLastD (startPos CS, zeroR)).1
        ((mk.1.take L1.length).getLastD (startPos CS, zeroR)).1 := by
      refine ⟨he2.2.1.1, he1.2.1.1, ?_⟩
      rcases hS.lt_or_eq with h | h
      · refine atOrBefore_of_val_lt hCS₄ he1.2.1.1 (j := bOf r) ?_
        rw [he2.2.1.2.1, he1.2.1.2.1]
        exact mul_lt_mul_of_pos_right h (hu0 r)
      · have he2' := he2
        rw [h] at he2'
        rw [he2'.unique hd₄ he1]
        exact atOrBefore_refl _ _
    exact IntervalValid.mono hCS₄ hIV hp4'
  refine ProgSpec.ite' (fun hpos => ?_) (fun hpos => ProgSpec.pure_le (hbase regs₆ none
    (List.prefix_refl _) (fun _ => rfl) (fun _ hlt => absurd hlt (not_lt.mpr
      (hpf.mp (by simpa using hpos)))) fun W h => by cases h))
  -- A positive excess: look for a witness.
  have hexpos : 0 < evalReg regs₆ ex := hpt.mp hpos
  refine ProgSpec.bind_sub (emitConst_spec (eightNQ k)) (Nat.zero_le _) (by omega)
    fun eN regs₈ hp₈ heN => ?_
  replace heN : RegHolds regs₈ eN (8 * (Currency.N_slots k : ℝ)) :=
    RegHolds.of_const heN (eightNQ_cast k)
  have hN0 : (0 : ℝ) < 8 * (Currency.N_slots k : ℝ) := by
    have := Currency.N_cast_pos hk; positivity
  refine ProgSpec.bind_sub (emitDiv_spec (lt_length_of_isPrefix hp₈ hex) heN.1
      (by rw [heN.2]; exact hN0.ne')) (Nat.zero_le _) (by omega)
    fun thr regs₉ hp₉ ⟨hthr, hthrv⟩ => ?_
  rw [evalReg_of_isPrefix hp₈ hex, heN.2] at hthrv
  have hp49 : regs₄ <+: regs₉ := hp46.trans (hp₈.trans hp₉)
  have hel : ∀ e ∈ mateElems (startPos CS, zeroR) L1 (mk.1.take L1.length) ++
      mateElems (startPos CS, zeroR) L2 (mk.1.drop L1.length),
      e.1 ∈ L1 ++ L2 ∧ e.2.1.2 < regs₄.length ∧ e.2.2.2 < regs₄.length := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨h1, h2, h3⟩ := mem_mateElems he
      refine ⟨List.mem_append_left _ h1, ?_, hmark1 _ h3⟩
      rcases h2 with h2 | h2
      · rw [h2]; exact hz₄.1
      · exact hmark1 _ h2
    · obtain ⟨h1, h2, h3⟩ := mem_mateElems he
      refine ⟨List.mem_append_right _ h1, ?_, hmark2 _ h3⟩
      rcases h2 with h2 | h2
      · rw [h2]; exact hz₄.1
      · exact hmark2 _ h2
  have hellen : (mateElems (startPos CS, zeroR) L1 (mk.1.take L1.length) ++
      mateElems (startPos CS, zeroR) L2 (mk.1.drop L1.length)).length ≤ L1.length + L2.length := by
    rw [List.length_append]
    have := length_mateElems_le (startPos CS, zeroR) L1 (mk.1.take L1.length)
    have := length_mateElems_le (startPos CS, zeroR) L2 (mk.1.drop L1.length)
    omega
  refine ProgSpec.bind_sub (discListM_spec (regs₀ := regs₉) (hz₆.mono (hp₈.trans hp₉)) _ regs₉
      (List.prefix_refl _) fun e he => ⟨lt_length_of_isPrefix (hp04.trans hp49)
        (hvalR _ (hel e he).1), lt_length_of_isPrefix hp49 (hel e he).2.1,
        lt_length_of_isPrefix hp49 (hel e he).2.2⟩) (Nat.zero_le _) (by omega)
    fun ds regs₁₀ hp₁₀ ⟨hds1, hds2⟩ => ?_
  have hdslen : ds.length ≤ L1.length + L2.length := by
    rw [← List.length_map (f := Prod.fst), hds1]; exact hellen
  refine ProgSpec.bind_sub (findFirstM_spec (c := 1) (P := fun d =>
      evalReg regs₁₀ thr ≤ evalReg regs₁₀ d.2) ds fun d hd =>
        (emitLe_spec (lt_length_of_isPrefix hp₁₀ hthr) (hds2 d hd).1).weaken
          fun _ _ _ h => ⟨h.1, h.2.1⟩) (Nat.zero_le _) (by omega)
    fun found regs₁₁ _ ⟨hr₁₁, hnone, hsome⟩ => ?_
  subst regs₁₁
  have hp6₁₀ : regs₆ <+: regs₁₀ := hp₈.trans (hp₉.trans hp₁₀)
  have hthr₁₀ : evalReg regs₁₀ thr = evalReg regs₆ ex / (8 * (Currency.N_slots k : ℝ)) := by
    rw [evalReg_of_isPrefix hp₁₀ hthr, hthrv]
  have hex₁₀ : evalReg regs₁₀ ex = evalReg regs₆ ex := evalReg_of_isPrefix hp6₁₀ hex
  -- The value of the discrepancy register of an element.
  have hdv : ∀ d ∈ ds, evalReg regs₁₀ d.2 = |evalReg regs d.1.1.valR -
      (evalReg regs₄ d.1.2.2.2 - evalReg regs₄ d.1.2.1.2)| := by
    intro d hd
    have hde : d.1 ∈ mateElems (startPos CS, zeroR) L1 (mk.1.take L1.length) ++
        mateElems (startPos CS, zeroR) L2 (mk.1.drop L1.length) := by
      rw [← hds1]; exact List.mem_map_of_mem hd
    obtain ⟨h1, h2, h3⟩ := hel _ hde
    rw [(hds2 d hd).2, evalReg_of_isPrefix (hp04.trans hp49) (hvalR _ h1),
      evalReg_of_isPrefix hp49 h2, evalReg_of_isPrefix hp49 h3]
  cases found with
  | none =>
    refine ProgSpec.pure_le (hbase regs₁₀ none hp6₁₀ (fun _ => rfl) (fun hval hex' => ?_)
      fun W h => by cases h)
    exfalso
    have hzw : evalReg regs₄ (startPos CS, zeroR).2 = markVal regs₄ mk.2 0 := by
      simp [markVal, hz₄.2]
    have h1' := hF1.imp fun v o (ho : R v o) => (ho.markVal_eq hd₄ hz₄.2).symm
    have h2' := hF2.imp fun v o (ho : R v o) => (ho.markVal_eq hd₄ hz₄.2).symm
    have hexv' : evalReg regs₆ ex = (markVal regs₄ mk.2 (L1.map ref).sum -
        markVal regs₄ mk.2 (L2.map ref).sum) - g := by
      rw [hexv, hg₅.2, hvEv, he1.markVal_eq hd₄ hz₄.2, he2.markVal_eq hd₄ hz₄.2]
    obtain ⟨e, he, hge⟩ := align_witness_exists hk ref (fun z => evalReg regs z.valR)
      (fun o => evalReg regs₄ o.2) (markVal regs₄ mk.2) L1 L2 _ _ _ hzw h1' h2' hval hlen
      (by rw [← hexv', ← hex₁₀]; exact hex')
    rw [← hds1] at he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    refine hnone rfl d hd ?_
    show evalReg regs₁₀ thr ≤ evalReg regs₁₀ d.2
    rw [hthr₁₀, hdv d hd, hexv']
    exact hge
  | some d =>
    obtain ⟨hdm, hdP⟩ := hsome d rfl
    have hde : d.1 ∈ mateElems (startPos CS, zeroR) L1 (mk.1.take L1.length) ++
        mateElems (startPos CS, zeroR) L2 (mk.1.drop L1.length) := by
      rw [← hds1]; exact List.mem_map_of_mem hdm
    have hz1 := (hel _ hde).1
    have hok : IntervalValid regs₄ CS d.1.2.1.1 d.1.2.2.1 ∧
        (V (bOf r)).val (prefixSet regs₄ CS d.1.2.2.1) -
          (V (bOf r)).val (prefixSet regs₄ CS d.1.2.1.1) = ref d.1.1 * u r ∧
        (V (bOf i)).val (prefixSet regs₄ CS d.1.2.2.1) = evalReg regs₄ d.1.2.2.2 * u i ∧
        (V (bOf i)).val (prefixSet regs₄ CS d.1.2.1.1) = evalReg regs₄ d.1.2.1.2 * u i := by
      rcases List.mem_append.mp hde with h | h
      · exact mateElems_ok hCS₄ (hu0 r) hd₄ ref L1 0 _ _
          (fun z hz => hrefnn z (List.mem_append_left _ hz)) hz0 hF1 d.1 h
      · exact mateElems_ok hCS₄ (hu0 r) hd₄ ref L2 0 _ _
          (fun z hz => hrefnn z (List.mem_append_right _ hz)) hz0 hF2 d.1 h
    obtain ⟨hIV, hrefd, hhi, hlo⟩ := hok
    obtain ⟨⟨hpv, hpref, hpval⟩, hplen⟩ := hL d.1.1 hz1
    have hp0₁₀ : regs <+: regs₁₀ := hp04.trans (hp49.trans hp₁₀)
    refine ProgSpec.bind_sub (readPieceAllM_spec (hCT.of_isPrefix hp0₁₀) (hCS.of_isPrefix hp0₁₀)
        (PieceSrc.Valid.mono hCT hCS hpv hp0₁₀) hplen hB (fun j => (hu j).mono hp0₁₀) hu0)
      (by omega) (by omega) fun zR regs₁₂ hp₁₂ hzR => ?_
    have hp4₁₂ : regs₄ <+: regs₁₂ := hp49.trans (hp₁₀.trans hp₁₂)
    have hp0₁₂ := hp0₁₀.trans hp₁₂
    refine ProgSpec.bind_sub (readPieceAllM_spec (z := .spare d.1.2.1.1 d.1.2.2.1)
        (hCT.of_isPrefix hp0₁₂) (hCS.of_isPrefix hp0₁₂) (IntervalValid.mono hCS₄ hIV hp4₁₂)
        hmS hB (fun j => (hu j).mono hp0₁₂) hu0) (by omega) (by omega)
      fun zpR regs₁₃ hp₁₃ hzpR => ProgSpec.pure_le (hbase regs₁₃ _
        (hp6₁₀.trans (hp₁₂.trans hp₁₃))
        (fun hle => absurd (lt_of_lt_of_le hexpos (by
          rw [← evalReg_of_isPrefix (hp6₁₀.trans (hp₁₂.trans hp₁₃)) hex]; exact hle))
          (lt_irrefl 0))
        (fun _ _ => rfl) fun W hW => ?_)
    cases hW
    have hp0₁₃ := hp0₁₂.trans hp₁₃
    have hp4₁₃ := hp4₁₂.trans hp₁₃
    have hpset : d.1.1.src.set regs₁₃ CT CS = d.1.1.src.set regs CT CS :=
      PieceSrc.set_of_isPrefix hCT hCS hpv hp0₁₃
    have hmset : intervalSet regs₁₃ CS d.1.2.1.1 d.1.2.2.1 = intervalSet regs₄ CS d.1.2.1.1 d.1.2.2.1 :=
      intervalSet_of_isPrefix hCS₄ hIV hp4₁₃
    have hmval : ∀ ℓ, (V ℓ).val (intervalSet regs₄ CS d.1.2.1.1 d.1.2.2.1) =
        (V ℓ).val (prefixSet regs₄ CS d.1.2.2.1) - (V ℓ).val (prefixSet regs₄ CS d.1.2.1.1) :=
      fun ℓ => val_intervalSet hCS₄ hIV (V ℓ)
    refine
      { piece_mem := ⟨d.1.1, hz1, rfl⟩
        piece_valid := PieceSrc.Valid.mono hCT hCS hpv hp0₁₃
        mate_spare := ⟨_, _, rfl⟩
        mate_valid := IntervalValid.mono hCS₄ hIV hp4₁₃
        ref_eq := ?_
        z_reg := fun j => ?_
        zp_reg := fun j => ?_
        disc := ?_ }
    · show (V (bOf r)).val (intervalSet regs₁₃ CS d.1.2.1.1 d.1.2.2.1) = _
      rw [hmset, hmval, hrefd, hpset]
      have := hpref.2
      simp only [href] at this ⊢
      rw [this]
      field_simp [(hu0 r).ne']
    · have := (hzR j).mono hp₁₃
      rw [PieceSrc.set_of_isPrefix hCT hCS hpv hp0₁₀] at this
      rw [hpset]; exact this
    · have := hzpR j
      show RegHolds regs₁₃ (zpR j) ((V (bOf j)).val (intervalSet regs₁₃ CS d.1.2.1.1 d.1.2.2.1) / u j)
      rw [hmset]
      rw [show (PieceSrc.spare d.1.2.1.1 d.1.2.2.1 : PieceSrc n).set regs₁₂ CT CS =
        intervalSet regs₁₂ CS d.1.2.1.1 d.1.2.2.1 from rfl,
        intervalSet_of_isPrefix hCS₄ hIV hp4₁₂] at this
      exact this
    · show _ ≤ |(V (bOf i)).val (d.1.1.src.set regs₁₃ CT CS) / u i -
        (V (bOf i)).val (intervalSet regs₁₃ CS d.1.2.1.1 d.1.2.2.1) / u i|
      rw [hpset, hmset, hmval, hhi, hlo, ← hpval.2,
        evalReg_of_isPrefix (hp6₁₀.trans (hp₁₂.trans hp₁₃)) hex]
      have hdP' : evalReg regs₁₀ thr ≤ evalReg regs₁₀ d.2 := hdP
      rw [hthr₁₀, hdv d hdm] at hdP'
      have : (evalReg regs₄ d.1.2.2.2 * u i - evalReg regs₄ d.1.2.1.2 * u i) / u i =
          evalReg regs₄ d.1.2.2.2 - evalReg regs₄ d.1.2.1.2 := by
        field_simp [(hu0 i).ne']
      rw [this]
      exact hdP'

end Align

/-! ## The two lists of a tested edge (lines 601–606) -/

theorem startPos_atOrBefore {regs : List ℝ} {B : Finset (Fin n)} {C : Chart n}
    (hC : ChartValid regs V B C) (hne : C ≠ []) {p : ChartPos} (hp : p.Valid regs C) :
    IntervalValid regs C (startPos C) p := by
  refine ⟨startPos_valid hC hne, hp, ?_⟩
  rcases Nat.eq_zero_or_pos p.segIdx with h | h
  · refine Or.inr ⟨h.symm, ?_⟩
    have := hp.2.2.1
    rw [h] at this
    exact this
  · exact Or.inl h

theorem intervalSet_startPos (regs : List ℝ) (C : Chart n) (p : ChartPos) :
    intervalSet regs C (startPos C) p = prefixSet regs C p := by
  rw [intervalSet, prefixSet_startPos, Set.sdiff_empty]


section EdgeLists

variable {k T : ℕ}

/-- The template prefix recorded for target `t` of row `i`. -/
def tmplPiece (CT : Chart n) (tm : TemplateMarks k T) (i : Fin k) (t : Fin T) : AlignPiece n :=
  ⟨.tmpl (startPos CT) (tm.pos i t), tm.nom i t, tm.clip i t⟩

/-- The payment prefix `P_ℓ`, valued by row `i`. -/
def payPiece (po : PaymentsOut n k) (i ℓ : Fin k) : AlignPiece n :=
  ⟨.chart (po.pay ℓ), po.yR ℓ, po.payN i ℓ⟩

/-- **List 1** of the tested edge `ij` with `a = M(i)`: the template prefixes for the debits of
`j` in row `i` (the targets `terms i j`), the payment entering `a` and the payment leaving `j`. -/
def edgeList1 (CT : Chart n) (tm : TemplateMarks k T) (po : PaymentsOut n k)
    (terms : Fin k → Fin k → List (Fin T)) (i j : Fin k) : List (AlignPiece n) :=
  (terms i j).map (tmplPiece CT tm i) ++
    [payPiece po i (Currency.prevL (po.M i)), payPiece po i j]

/-- **List 2** of the tested edge `ij` with `a = M(i)`: the template prefixes for the debits of
`a`, the payment entering `j` and the payment leaving `a`. -/
def edgeList2 (CT : Chart n) (tm : TemplateMarks k T) (po : PaymentsOut n k)
    (terms : Fin k → Fin k → List (Fin T)) (i j : Fin k) : List (AlignPiece n) :=
  (terms i (po.M i)).map (tmplPiece CT tm i) ++
    [payPiece po i (Currency.prevL j), payPiece po i (po.M i)]

theorem sum_le_of_mem_le {l : List ℝ} {b : ℝ} (h : ∀ x ∈ l, x ≤ b) :
    l.sum ≤ l.length * b := by
  have := List.sum_le_length_nsmul l b h
  rwa [nsmul_eq_mul] at this

/-- **The two lists of a tested edge** (lines 601–612). Take the recorded template of
`markTemplateAndDebitsM` and the payments of `realizeNominalPlacementPaymentsM`, where the
nominal cost of label `ℓ` in row `i` is the sum of the nominal lengths of its targets
`terms i ℓ` (at most three), and the table before the payments is a row constant minus the
targets. Then the pieces of the two lists hold their reference lengths and values, each list has
at most five pieces and reference length at most `5 L_ℓ`, the reference lengths differ by the
nominal supported slack `s(i, j)`, and the values to row `i` differ by at most the gap `g_{ij}`,
since `M` uses no clipped term (line 606). -/
theorem edgeLists_facts (hk : 2 ≤ k) {regs₀ regsA regs₁ regsB regs' : List ℝ}
    {B : Finset (Fin n)} {CT CS : Chart n} (hCT : ChartValid regs₀ V B CT)
    {bOf : Fin k → Fin n} {r : Fin k} {u : Fin k → ℝ} (hu0 : ∀ j, 0 < u j)
    {x : Fin k → Fin T → ℝ} {tm : TemplateMarks k T}
    (hTP : TemplatePost regs₀ V CT bOf r u x tm regsA) (hAz : regsA <+: regs')
    {G : Fin k → Fin k → Bool} {TN c base : Fin k → Fin k → ℝ} {PC : Fin k → Chart n}
    {po : PaymentsOut n k} (hPP : PaymentsPost regs₁ V B bOf r u G TN c base PC po regsB)
    (hBz : regsB <+: regs') {terms : Fin k → Fin k → List (Fin T)}
    (hterms : ∀ i ℓ, (terms i ℓ).length ≤ 3) (hTN : ∀ i ℓ, TN i ℓ = -c i ℓ)
    (hcost : ∀ i ℓ, c i ℓ = ((terms i ℓ).map fun t => evalReg regsA (tm.nom i t)).sum)
    {C : Fin k → ℝ} (hbase : ∀ i ℓ, base i ℓ = C i - ((terms i ℓ).map (x i)).sum) (i j : Fin k) :
    (∀ z ∈ edgeList1 CT tm po terms i j ++ edgeList2 CT tm po terms i j,
      AlignPieceOK regs' V B CT CS bOf r i u z) ∧
    (edgeList1 CT tm po terms i j).length ≤ 5 ∧ (edgeList2 CT tm po terms i j).length ≤ 5 ∧
    ((edgeList1 CT tm po terms i j).map fun z => evalReg regs' z.refR).sum -
        ((edgeList2 CT tm po terms i j).map fun z => evalReg regs' z.refR).sum =
      TN i (po.M i) + evalReg regs' (po.pR (po.M i)) - evalReg regs' (po.pR j) - TN i j ∧
    ((edgeList1 CT tm po terms i j).map fun z => evalReg regs' z.refR).sum ≤
      5 * Currency.L_long k ∧
    ((edgeList2 CT tm po terms i j).map fun z => evalReg regs' z.refR).sum ≤
      5 * Currency.L_long k ∧
    ((edgeList1 CT tm po terms i j).map fun z => evalReg regs' z.valR).sum -
        ((edgeList2 CT tm po terms i j).map fun z => evalReg regs' z.valR).sum ≤
      evalReg regs' (po.paidR i (po.M i)) - evalReg regs' (po.paidR i j) := by
  set a := po.M i with ha
  have hCTA := hTP.chart_valid B hCT
  have hCTz := hCTA.of_isPrefix hAz
  -- Values of the template pieces.
  set longV := nval regsA V CT bOf u i tm.posLong
  have hnom : ∀ t, evalReg regs' (tm.nom i t) = evalReg regsA (tm.nom i t) := fun t =>
    evalReg_of_isPrefix hAz (hTP.nom_lt i t)
  have hclipv : ∀ t, evalReg regs' (tm.clip i t) = min (x i t) longV := fun t => by
    rw [evalReg_of_isPrefix hAz (hTP.clip_reg i t).1, (hTP.clip_reg i t).2]
  have htOK : ∀ t, AlignPieceOK regs' V B CT CS bOf r i u (tmplPiece CT tm i t) := fun t => by
    have hm := hTP.mark i t
    have hpv := hm.1.of_isPrefix hCTA hAz
    have hne : CT ≠ [] := fun h => by have := hm.1.1; rw [h] at this; exact Nat.not_lt_zero _ this
    have hset : (tmplPiece CT tm i t).src.set regs' CT CS =
        prefixSet regsA CT (tm.pos i t) := by
      show intervalSet regs' CT (startPos CT) (tm.pos i t) = _
      rw [intervalSet_startPos, hCTA.prefixSet_of_isPrefix hm.1 hAz]
    refine ⟨startPos_atOrBefore hCTz hne hpv, ?_, ?_⟩
    · show RegHolds regs' (tm.nom i t) _
      rw [hset, hm.2.2]
      refine ⟨lt_length_of_isPrefix hAz (hTP.nom_lt i t), ?_⟩
      rw [hnom]; field_simp [(hu0 r).ne']
    · show RegHolds regs' (tm.clip i t) _
      rw [hset, hm.2.1]
      refine ⟨lt_length_of_isPrefix hAz (hTP.clip_reg i t).1, ?_⟩
      rw [hclipv]; field_simp [(hu0 i).ne']; rfl
  -- Values of the payment pieces.
  have hyv : ∀ ℓ, evalReg regs' (po.yR ℓ) =
      Currency.transferY (fun j => evalReg regsB (po.pR j)) ℓ := fun ℓ => by
    rw [evalReg_of_isPrefix hBz (hPP.y_reg ℓ).1, (hPP.y_reg ℓ).2]
  have hpOK : ∀ ℓ, AlignPieceOK regs' V B CT CS bOf r i u (payPiece po i ℓ) := fun ℓ => by
    have hcl := (hPP.pay_cut ℓ).left_valid
    have hset : (payPiece po i ℓ).src.set regs' CT CS =
        chartSet regsB (po.pay ℓ) := hcl.chartSet_of_isPrefix hBz
    refine ⟨hcl.of_isPrefix hBz, ?_, ?_⟩
    · show RegHolds regs' (po.yR ℓ) _
      rw [hset, hPP.pay_ref ℓ]
      refine ⟨lt_length_of_isPrefix hBz (hPP.y_reg ℓ).1, ?_⟩
      rw [evalReg_of_isPrefix hBz (hPP.y_reg ℓ).1]; field_simp [(hu0 r).ne']
    · show RegHolds regs' (po.payN i ℓ) _
      rw [hset]; exact (hPP.payN_reg i ℓ).mono hBz
  have hpayV : ∀ ℓ, evalReg regs' (po.payN i ℓ) = (V (bOf i)).val (chartSet regsB (po.pay ℓ)) / u i :=
    fun ℓ => by rw [evalReg_of_isPrefix hBz (hPP.payN_reg i ℓ).1, (hPP.payN_reg i ℓ).2]
  have hpR : ∀ ℓ, evalReg regs' (po.pR ℓ) = evalReg regsB (po.pR ℓ) := fun ℓ =>
    evalReg_of_isPrefix hBz (hPP.p_lt ℓ)
  -- Sums over the template targets.
  have hrefT : ∀ ℓ, (((terms i ℓ).map (tmplPiece CT tm i)).map fun z => evalReg regs' z.refR).sum
      = c i ℓ := fun ℓ => by
    rw [List.map_map, hcost]
    exact congrArg List.sum (List.map_congr_left fun t _ => hnom t)
  have hvalT : ∀ ℓ, (((terms i ℓ).map (tmplPiece CT tm i)).map fun z => evalReg regs' z.valR).sum
      = ((terms i ℓ).map fun t => min (x i t) longV).sum := fun ℓ => by
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun t _ => hclipv t)
  have hcyc := hPP.y_cyc
  have hLl := Currency.L_long_nonneg k
  have hyle : ∀ ℓ, evalReg regs' (po.yR ℓ) ≤ Currency.L_long k := fun ℓ => by
    rw [evalReg_of_isPrefix hBz (hPP.y_reg ℓ).1]
    exact (hPP.y_bounds ℓ).2.trans (Currency.three_k_sq_L_short_le hk)
  have hcle : ∀ ℓ, c i ℓ ≤ 3 * Currency.L_long k := fun ℓ => by
    rw [hcost]
    refine (sum_le_of_mem_le (b := Currency.L_long k) fun v hv => ?_).trans ?_
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv; exact hTP.nom_le_long i t
    · rw [List.length_map]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hterms i ℓ) hLl
  -- The terms of `a = M(i)` are not clipped.
  have hunclip : ∀ t ∈ terms i a, min (x i t) longV = x i t := fun t ht => by
    refine min_eq_left (le_of_lt (not_le.mp fun hle => ?_))
    have hcl := (hTP.clipped i t hle).2
    have hνt : evalReg regsA (tm.nom i t) = Currency.L_long k := by rw [hcl]; exact hTP.Ll_reg.2
    have hsingle : evalReg regsA (tm.nom i t) ≤ c i a := by
      rw [hcost]
      exact List.single_le_sum (fun v hv => by
        obtain ⟨t', _, rfl⟩ := List.mem_map.mp hv; exact hTP.nom_nonneg i t')
        _ (List.mem_map_of_mem ht)
    have := (hPP.no_clip i).2
    linarith
  refine ⟨fun z hz => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [edgeList1, edgeList2, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with ((⟨t, _, rfl⟩ | rfl | rfl) | (⟨t, _, rfl⟩ | rfl | rfl))
    all_goals first | exact htOK t | exact hpOK _
  · simp only [edgeList1, List.length_append, List.length_map, List.length_cons, List.length_nil]
    have := hterms i j; omega
  · simp only [edgeList2, List.length_append, List.length_map, List.length_cons, List.length_nil]
    have := hterms i (po.M i); omega
  · simp only [edgeList1, edgeList2, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    rw [hrefT, hrefT]
    simp only [payPiece, hyv, hTN, hpR]
    have h1 := hcyc a
    have h2 := hcyc j
    linarith
  · simp only [edgeList1, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [hrefT]
    simp only [payPiece]
    linarith [hcle j, hyle (Currency.prevL a), hyle j]
  · simp only [edgeList2, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [hrefT]
    simp only [payPiece]
    linarith [hcle a, hyle (Currency.prevL j), hyle a]
  · simp only [edgeList1, edgeList2, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    rw [hvalT, hvalT]
    simp only [payPiece, hpayV]
    have hpaid : ∀ ℓ, evalReg regs' (po.paidR i ℓ) = Currency.payRow (base i)
        (fun j => (V (bOf i)).val (chartSet regsB (po.pay j)) / u i) ℓ := fun ℓ => by
      rw [evalReg_of_isPrefix hBz (hPP.paid_reg i ℓ).1, (hPP.paid_reg i ℓ).2]
    rw [hpaid, hpaid]
    simp only [Currency.payRow, hbase]
    have hj : ((terms i j).map fun t => min (x i t) longV).sum ≤ ((terms i j).map (x i)).sum :=
      Currency.list_sum_map_le _ fun t _ => min_le_left _ _
    have ha' : ((terms i a).map fun t => min (x i t) longV).sum = ((terms i a).map (x i)).sum :=
      congrArg List.sum (List.map_congr_left hunclip)
    linarith

end EdgeLists

/-! ## Aligning a tested edge -/

/-- **Aligning a tested edge** (lines 601–621): build the two lists of the edge `ij` from the
recorded template and payments, and align them on the spare against the gap `g_{ij}`. -/
def alignTestedEdgeM (CT CS : Chart n) {k T : ℕ} (bOf : Fin k → Fin n) (r : Fin k)
    (uR : Fin k → Reg) (tm : TemplateMarks k T) (po : PaymentsOut n k)
    (terms : Fin k → Fin k → List (Fin T)) (i j : Fin k) : ProgM n (AlignOut n k) :=
  alignEdgeOnSpareM CT CS bOf r i uR (po.gapR i j) (edgeList1 CT tm po terms i j)
    (edgeList2 CT tm po terms i j)

section TestedEdge

variable {k T : ℕ}

/-- **Aligning a tested edge** (lines 601–621). With the hypotheses of `edgeLists_facts`, chart
lengths at most `m`, and a spare that holds `5 L_ℓ` in reference length, `alignTestedEdgeM` uses
at most `alignQ k = 20 + 4 k` queries. Its outcome satisfies `AlignPost` for the gap `g_{ij}`. For
an open edge, the interval `E_{ij}` between the two ends has reference length equal to the
nominal supported slack `s(i, j)`, and a positive `v_i(E_{ij}) - g_{ij}` always yields a witness. -/
theorem alignTestedEdgeM_spec (hk : 2 ≤ k) {regs₀ regsA regs₁ regsB regs : List ℝ}
    {B : Finset (Fin n)} {CT CS : Chart n} (hCT : ChartValid regs₀ V B CT)
    (hCS : ChartValid regs V B CS) (hneS : CS ≠ []) {bOf : Fin k → Fin n} (hB : ∀ j, bOf j ∈ B)
    {r : Fin k} {uR : Fin k → Reg} {u : Fin k → ℝ} (hu : ∀ j, RegHolds regs (uR j) (u j))
    (hu0 : ∀ j, 0 < u j) {x : Fin k → Fin T → ℝ} {tm : TemplateMarks k T}
    (hTP : TemplatePost regs₀ V CT bOf r u x tm regsA) (hAz : regsA <+: regs)
    {G : Fin k → Fin k → Bool} {TN c base : Fin k → Fin k → ℝ} {PC : Fin k → Chart n}
    {po : PaymentsOut n k} (hPP : PaymentsPost regs₁ V B bOf r u G TN c base PC po regsB)
    (hBz : regsB <+: regs) {terms : Fin k → Fin k → List (Fin T)}
    (hterms : ∀ i ℓ, (terms i ℓ).length ≤ 3) (hTN : ∀ i ℓ, TN i ℓ = -c i ℓ)
    (hcost : ∀ i ℓ, c i ℓ = ((terms i ℓ).map fun t => evalReg regsA (tm.nom i t)).sum)
    {C : Fin k → ℝ} (hbase : ∀ i ℓ, base i ℓ = C i - ((terms i ℓ).map (x i)).sum) {m : ℕ}
    (hmT : CT.length ≤ m) (hmS : CS.length ≤ m) (hmP : ∀ ℓ, (po.pay ℓ).length ≤ m)
    (hSfit : 5 * Currency.L_long k * u r ≤ (V (bOf r)).val (chartSet regs CS)) (i j : Fin k) :
    ProgSpec (alignTestedEdgeM CT CS bOf r uR tm po terms i j) V regs (alignQ k) (alignOps k m)
      fun out regs' =>
        AlignPost regs V B CT CS bOf r i u (evalReg regs (po.gapR i j))
          (edgeList1 CT tm po terms i j) (edgeList2 CT tm po terms i j) out regs' ∧
        (G i j = true → IntervalValid regs' CS out.end2.1 out.end1.1 ∧
          (V (bOf r)).val (intervalSet regs' CS out.end2.1 out.end1.1) / u r =
            TN i (po.M i) + evalReg regs (po.pR (po.M i)) - evalReg regs (po.pR j) - TN i j) ∧
        (0 < evalReg regs' out.excessR → out.wit.isSome) := by
  obtain ⟨hok, hl1, hl2, hslack, hf1, hf2, hval⟩ :=
    edgeLists_facts (CS := CS) hk hCT hu0 hTP hAz hPP hBz hterms hTN hcost hbase i j
  have hgap : evalReg regs (po.gapR i j) =
      evalReg regs (po.paidR i (po.M i)) - evalReg regs (po.paidR i j) := by
    rw [evalReg_of_isPrefix hBz (hPP.gap_reg i j).1, (hPP.gap_reg i j).2,
      evalReg_of_isPrefix hBz (hPP.paid_reg i (po.M i)).1,
      evalReg_of_isPrefix hBz (hPP.paid_reg i j).1]
  have hfit : ∀ (L : List (AlignPiece n)), (L.map fun z => evalReg regs z.refR).sum ≤
      5 * Currency.L_long k → (L.map fun z => evalReg regs z.refR).sum * u r ≤
        (V (bOf r)).val (chartSet regs CS) := fun L h =>
    (mul_le_mul_of_nonneg_right h (hu0 r).le).trans hSfit
  have hlen : ∀ z ∈ edgeList1 CT tm po terms i j ++ edgeList2 CT tm po terms i j,
      z.src.len CT CS ≤ m := by
    intro z hz
    simp only [edgeList1, edgeList2, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with ((⟨t, _, rfl⟩ | rfl | rfl) | (⟨t, _, rfl⟩ | rfl | rfl))
    all_goals first | exact hmT | exact hmP _
  refine (alignEdgeOnSpareM_spec hk ((hTP.chart_valid B hCT).of_isPrefix hAz) hCS hneS hB hu hu0
      (g := evalReg regs (po.gapR i j)) ⟨lt_length_of_isPrefix hBz (hPP.gap_reg i j).1, rfl⟩
      (m := m) (fun z hz => ⟨hok z hz, hlen z hz⟩) hmS (by omega) (hfit _ hf1)
      (hfit _ hf2)).weaken fun out regs' hp' hpost => ⟨hpost, fun hG => ?_, fun hpos =>
        hpost.some_of_pos (by rw [hgap]; exact hval) hpos⟩
  have hsup := hPP.facts.supported i j hG
  have hpR : ∀ ℓ, evalReg regsB (po.pR ℓ) = evalReg regs (po.pR ℓ) := fun ℓ =>
    (evalReg_of_isPrefix hBz (hPP.p_lt ℓ)).symm
  simp only [hpR] at hsup
  have hle : ((edgeList2 CT tm po terms i j).map fun z => evalReg regs z.refR).sum ≤
      ((edgeList1 CT tm po terms i j).map fun z => evalReg regs z.refR).sum := by linarith
  have hIV := hpost.order hle
  have hCS' := hCS.of_isPrefix hp'
  refine ⟨hIV, ?_⟩
  rw [val_intervalSet hCS' hIV, hpost.end1_ref, hpost.end2_ref, ← sub_mul,
    mul_div_cancel_right₀ _ (hu0 r).ne', hslack]

end TestedEdge

/-! ## Witness records -/

/-- A recorded witness in one row: two pieces of equal reference length, a register holding that
reference length, and registers holding the two values to the row (in `U` units). -/
structure WitRec (n : ℕ) where
  p₁ : PieceSrc n
  p₂ : PieceSrc n
  refR : Reg
  v₁R : Reg
  v₂R : Reg

/-- The witness of `CurrencyMath` recorded by a witness record. -/
noncomputable def WitRec.toW (regs : List ℝ) (w : WitRec n) : Currency.Witness :=
  ⟨evalReg regs w.refR, evalReg regs w.v₁R, evalReg regs w.v₂R⟩

section Witnesses

variable {k : ℕ}

/-- A witness record of row `i` is valid: both pieces are valid and of equal reference length,
and the registers hold the reference length and the two values to row `i`. -/
structure WitOK (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (CT CS : Chart n) (bOf : Fin k → Fin n) (r : Fin k) (u : Fin k → ℝ) (i : Fin k)
    (w : WitRec n) : Prop where
  p₁_valid : w.p₁.Valid regs V B CT CS
  p₂_valid : w.p₂.Valid regs V B CT CS
  ref_reg : RegHolds regs w.refR ((V (bOf r)).val (w.p₁.set regs CT CS) / u r)
  ref_eq : (V (bOf r)).val (w.p₂.set regs CT CS) = (V (bOf r)).val (w.p₁.set regs CT CS)
  v₁_reg : RegHolds regs w.v₁R ((V (bOf i)).val (w.p₁.set regs CT CS) / u i)
  v₂_reg : RegHolds regs w.v₂R ((V (bOf i)).val (w.p₂.set regs CT CS) / u i)

theorem WitOK.mono {regs regs' : List ℝ} {B : Finset (Fin n)} {CT CS : Chart n}
    {bOf : Fin k → Fin n} {r : Fin k} {u : Fin k → ℝ} {i : Fin k} {w : WitRec n}
    (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS)
    (h : WitOK regs V B CT CS bOf r u i w) (hp : regs <+: regs') :
    WitOK regs' V B CT CS bOf r u i w := by
  have h1 := PieceSrc.set_of_isPrefix hCT hCS h.p₁_valid hp
  have h2 := PieceSrc.set_of_isPrefix hCT hCS h.p₂_valid hp
  exact ⟨PieceSrc.Valid.mono hCT hCS h.p₁_valid hp, PieceSrc.Valid.mono hCT hCS h.p₂_valid hp,
    by rw [h1]; exact h.ref_reg.mono hp, by rw [h1, h2]; exact h.ref_eq,
    by rw [h1]; exact h.v₁_reg.mono hp, by rw [h2]; exact h.v₂_reg.mono hp⟩

/-- The recorded reference length is the reference length of the second piece too. -/
theorem WitOK.ref₂ {regs : List ℝ} {B : Finset (Fin n)} {CT CS : Chart n}
    {bOf : Fin k → Fin n} {r : Fin k} {u : Fin k → ℝ} {i : Fin k} {w : WitRec n}
    (h : WitOK regs V B CT CS bOf r u i w) :
    evalReg regs w.refR = (V (bOf r)).val (w.p₂.set regs CT CS) / u r := by
  rw [h.ref_reg.2, h.ref_eq]

end Witnesses

/-! ## Aligning a single template interval (lines 621–622) -/

/-- The outcome of aligning a template interval with a spare prefix: the spare mark with the row's
value, the witness record of the two pieces, and their readings for every row if retained. -/
structure IntervalAlignOut (n k : ℕ) where
  spare : ChartPos × Reg
  wit : WitRec n
  reads : Option ((Fin k → Reg) × (Fin k → Reg))

/-- **Aligning a single interval between two template marks with a spare prefix**
(lines 621–622): mark the spare prefix of the same reference length for the reference row, read it
for row `i`, and, if the pair is retained, read both pieces for every row. -/
def alignTemplateIntervalOnSpareM (CT CS : Chart n) {k : ℕ} (bOf : Fin k → Fin n) (r i : Fin k)
    (uR : Fin k → Reg) (lo hi : ChartPos) (refR valR : Reg) (retain : Bool) :
    ProgM n (IntervalAlignOut n k) := do
  let zeroR ← emitConst 0
  let o ← markOneM CS (bOf r) (bOf i) (uR r) (uR i) zeroR refR []
  let w : WitRec n := ⟨.tmpl lo hi, .spare (startPos CS) o.1.1, refR, valR, o.1.2⟩
  if retain then do
    let zR ← readPieceAllM CT CS bOf uR w.p₁
    let zpR ← readPieceAllM CT CS bOf uR w.p₂
    pure ⟨o.1, w, some (zR, zpR)⟩
  else pure ⟨o.1, w, none⟩

section IntervalAlign

variable {k : ℕ}

/-- What `alignTemplateIntervalOnSpareM` establishes: the record is a valid witness of row `i`,
and if the pair is retained, both pieces are read for every row. -/
structure IntervalAlignPost (regs' : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (CT CS : Chart n) (bOf : Fin k → Fin n) (r i : Fin k) (u : Fin k → ℝ) (lo hi : ChartPos)
    (refR valR : Reg) (retain : Bool) (out : IntervalAlignOut n k) : Prop where
  wit_eq : out.wit = ⟨.tmpl lo hi, .spare (startPos CS) out.spare.1, refR, valR, out.spare.2⟩
  wit_ok : WitOK regs' V B CT CS bOf r u i out.wit
  reads_some : retain = true → out.reads.isSome
  reads : ∀ zs, out.reads = some zs →
    (∀ j, RegHolds regs' (zs.1 j) ((V (bOf j)).val (out.wit.p₁.set regs' CT CS) / u j)) ∧
    ∀ j, RegHolds regs' (zs.2 j) ((V (bOf j)).val (out.wit.p₂.set regs' CT CS) / u j)

/-- `alignTemplateIntervalOnSpareM` uses at most `2 + 4 k` queries. -/
theorem alignTemplateIntervalOnSpareM_spec {regs : List ℝ} {B : Finset (Fin n)}
    {CT CS : Chart n} (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS)
    (hneS : CS ≠ []) {bOf : Fin k → Fin n} (hB : ∀ j, bOf j ∈ B) {r i : Fin k}
    {uR : Fin k → Reg} {u : Fin k → ℝ} (hu : ∀ j, RegHolds regs (uR j) (u j))
    (hu0 : ∀ j, 0 < u j) {lo hi : ChartPos} (hI : IntervalValid regs CT lo hi) {refR valR : Reg}
    (href : RegHolds regs refR ((V (bOf r)).val (intervalSet regs CT lo hi) / u r))
    (hval : RegHolds regs valR ((V (bOf i)).val (intervalSet regs CT lo hi) / u i))
    (hfit : (V (bOf r)).val (intervalSet regs CT lo hi) ≤ (V (bOf r)).val (chartSet regs CS))
    (retain : Bool) {m : ℕ} (hm : CT.length ≤ m ∧ CS.length ≤ m) :
    ProgSpec (alignTemplateIntervalOnSpareM CT CS bOf r i uR lo hi refR valR retain) V regs
      (2 + (k * 2 + k * 2)) (1 + markStepOps 0 CS.length + (k * (2 * m + 6) + k * (2 * m + 6)))
      fun out regs' => IntervalAlignPost regs' V B CT CS bOf r i u lo hi refR valR retain out := by
  unfold alignTemplateIntervalOnSpareM
  refine ProgSpec.bind_sub (emitConst_spec 0) (Nat.zero_le _) (by omega)
    fun zeroR regs₁ hp₁ hz => ?_
  replace hz : RegHolds regs₁ zeroR 0 := RegHolds.of_const hz (by simp)
  have hCS₁ := hCS.of_isPrefix hp₁
  have hd0 : DoneOK regs₁ V CS (bOf r) (bOf i) (u r) (u i) [] :=
    ⟨fun e he => absurd he List.not_mem_nil, List.nodup_nil⟩
  have href₁ := href.mono hp₁
  have hx0 : 0 ≤ evalReg regs₁ refR := by
    rw [href₁.2]; exact div_nonneg ((V _).val_nonneg _) (hu0 r).le
  refine ProgSpec.bind_sub (markOneM_spec (D := 0) hCS₁ hneS (hB r) (hB i) ((hu r).mono hp₁)
      ((hu i).mono hp₁) (hu0 r) (hu0 i) hz href₁.1 hx0 (by
        rw [href₁.2, hCS.chartSet_of_isPrefix hp₁, div_mul_cancel₀ _ (hu0 r).ne']
        exact hfit) hd0 le_rfl) (by omega) (by omega)
    fun o regs₂ hp₂ ⟨ho, hd₂, _, _⟩ => ?_
  have hp02 := hp₁.trans hp₂
  have hCT₂ := hCT.of_isPrefix hp02
  have hCS₂ := hCS.of_isPrefix hp02
  have hneT : CT ≠ [] := fun h => by
    have := hI.1.1; rw [h] at this; exact Nat.not_lt_zero _ this
  have hIs : IntervalValid regs₂ CS (startPos CS) o.1.1 := startPos_atOrBefore hCS₂ hneS ho.2.1.1
  have hIt : IntervalValid regs₂ CT lo hi := IntervalValid.mono hCT hI hp02
  have hset₂ : intervalSet regs₂ CT lo hi = intervalSet regs CT lo hi :=
    intervalSet_of_isPrefix hCT hI hp02
  have hwok : WitOK regs₂ V B CT CS bOf r u i
      ⟨.tmpl lo hi, .spare (startPos CS) o.1.1, refR, valR, o.1.2⟩ := by
    refine ⟨hIt, hIs, ?_, ?_, ?_, ?_⟩
    · show RegHolds regs₂ refR ((V (bOf r)).val (intervalSet regs₂ CT lo hi) / u r)
      rw [hset₂]; exact href.mono hp02
    · show (V (bOf r)).val (intervalSet regs₂ CS (startPos CS) o.1.1) =
        (V (bOf r)).val (intervalSet regs₂ CT lo hi)
      rw [intervalSet_startPos, ho.2.1.2.1, href₁.2, hset₂, div_mul_cancel₀ _ (hu0 r).ne']
    · show RegHolds regs₂ valR ((V (bOf i)).val (intervalSet regs₂ CT lo hi) / u i)
      rw [hset₂]; exact hval.mono hp02
    · show RegHolds regs₂ o.1.2 ((V (bOf i)).val (intervalSet regs₂ CS (startPos CS) o.1.1) / u i)
      rw [intervalSet_startPos, ho.2.1.2.2]
      exact ⟨ho.1, by field_simp [(hu0 i).ne']⟩
  refine ProgSpec.ite' (fun hret => ?_) (fun hret => ProgSpec.pure_le
    ⟨rfl, hwok, fun h => absurd h hret, fun zs h => by cases h⟩)
  refine ProgSpec.bind_sub (readPieceAllM_spec hCT₂ hCS₂ hwok.p₁_valid (m := m)
      (by simp only [PieceSrc.len]; exact hm.1) hB (fun j => (hu j).mono hp02) hu0)
    (by omega) (by omega) fun zR regs₃ hp₃ hzR => ?_
  have hCT₃ := hCT₂.of_isPrefix hp₃
  have hCS₃ := hCS₂.of_isPrefix hp₃
  refine ProgSpec.bind_sub (readPieceAllM_spec hCT₃ hCS₃
      (PieceSrc.Valid.mono hCT₂ hCS₂ hwok.p₂_valid hp₃)
      (m := m) (by simp only [PieceSrc.len]; exact hm.2) hB
      (fun j => (hu j).mono (hp02.trans hp₃)) hu0) (by omega) (by omega)
    fun zpR regs₄ hp₄ hzpR => ProgSpec.pure_le
      ⟨rfl, (hwok.mono hCT₂ hCS₂ hp₃).mono hCT₃ hCS₃ hp₄, fun _ => rfl, fun zs h => ?_⟩
  cases h
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [PieceSrc.set_of_isPrefix hCT₂ hCS₂ hwok.p₁_valid (hp₃.trans hp₄)]
    exact (hzR j).mono hp₄
  · rw [PieceSrc.set_of_isPrefix hCT₂ hCS₂ hwok.p₂_valid (hp₃.trans hp₄)]
    have := hzpR j
    rwa [PieceSrc.set_of_isPrefix hCT₂ hCS₂ hwok.p₂_valid hp₃] at this

end IntervalAlign

/-! ## The witness cap (lines 625–632) -/

namespace CurrencyProg

/-- The discrepancy register `|v₁ - v₂|` of every witness record. -/
def discRegsM (zeroR : Reg) : List (WitRec n) → ProgM n (List (WitRec n × Reg))
  | [] => pure []
  | w :: ws => do
    let d ← emitSub w.v₁R w.v₂R
    let a ← emitAbs d zeroR
    let rest ← discRegsM zeroR ws
    pure ((w, a) :: rest)

theorem discRegsM_spec {regs₀ : List ℝ} {zeroR : Reg} (hz : RegHolds regs₀ zeroR 0) :
    ∀ (ws : List (WitRec n)) (regs : List ℝ), regs₀ <+: regs →
      (∀ w ∈ ws, w.v₁R < regs₀.length ∧ w.v₂R < regs₀.length) →
      ProgSpec (discRegsM zeroR ws) V regs 0 (3 * ws.length) fun ds regs' =>
        ds.map Prod.fst = ws ∧ ∀ d ∈ ds, RegHolds regs' d.2 (d.1.toW regs₀).disc := by
  intro ws
  induction ws with
  | nil => exact fun _ _ _ => ProgSpec.pure_le ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons w ws ih =>
    intro regs hp hws
    obtain ⟨h1, h2⟩ := hws w List.mem_cons_self
    rw [discRegsM]
    refine ProgSpec.bind_sub (emitSub_spec (lt_length_of_isPrefix hp h1)
        (lt_length_of_isPrefix hp h2)) le_rfl (by simp only [List.length_cons]; omega)
      fun d regs₁ hp₁ ⟨hd, hdv⟩ => ?_
    have hz₁ := (hz.mono hp).mono hp₁
    refine ProgSpec.bind_sub (emitAbs_spec hd hz₁.1 hz₁.2) le_rfl
      (by simp only [List.length_cons]; omega) fun a regs₂ hp₂ ⟨ha, hav⟩ => ?_
    refine ProgSpec.bind_sub (ih regs₂ (hp.trans (hp₁.trans hp₂)) fun w' h => hws w'
        (List.mem_cons_of_mem _ h)) le_rfl (by simp only [List.length_cons]; omega)
      fun rest regs₃ hp₃ ⟨hr1, hr2⟩ => ProgSpec.pure_le ⟨by rw [List.map_cons, hr1], ?_⟩
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | hd'
    · refine ⟨lt_length_of_isPrefix hp₃ ha, ?_⟩
      rw [evalReg_of_isPrefix hp₃ ha, hav, hdv, evalReg_of_isPrefix hp h1,
        evalReg_of_isPrefix hp h2]
      rfl
    · exact hr2 d' hd'

/-- The largest value held by the registers of a list, or `0` for the empty list. -/
def maxRegsM {α : Type} (zeroR : Reg) : List (α × Reg) → ProgM n Reg
  | [] => pure zeroR
  | d :: ds => do
    let rest ← maxRegsM zeroR ds
    emitMax d.2 rest

theorem maxRegsM_spec {α : Type} {regs : List ℝ} {zeroR : Reg} (hz : RegHolds regs zeroR 0) :
    ∀ (ds : List (α × Reg)), (∀ d ∈ ds, d.2 < regs.length) →
      ProgSpec (maxRegsM zeroR ds) V regs 0 ds.length fun out regs' =>
        RegHolds regs' out ((ds.map fun d => evalReg regs d.2).foldr max 0) := by
  intro ds
  induction ds with
  | nil => exact fun _ => ProgSpec.pure_le hz
  | cons d ds ih =>
    intro hds
    rw [maxRegsM]
    refine ProgSpec.bind_sub (ih fun d' h => hds d' (List.mem_cons_of_mem _ h)) le_rfl
      (by simp only [List.length_cons]; omega) fun rest regs₁ hp₁ hr => ?_
    have hd := hds d List.mem_cons_self
    refine (emitMax_spec (lt_length_of_isPrefix hp₁ hd) hr.1).mono le_rfl
      (by simp only [List.length_cons]; omega) fun out regs₂ _ ⟨ho, hov⟩ => ⟨ho, ?_⟩
    rw [hov, hr.2, evalReg_of_isPrefix hp₁ hd, List.map_cons, List.foldr_cons]

/-- The largest discrepancy of witness records is `Currency.discCap`. -/
theorem foldr_max_eq_discCap {regs regs₀ : List ℝ} {ds : List (WitRec n × Reg)}
    (h : ∀ d ∈ ds, evalReg regs d.2 = (d.1.toW regs₀).disc) :
    (ds.map fun d => evalReg regs d.2).foldr max 0 =
      Currency.discCap ((ds.map Prod.fst).map (WitRec.toW regs₀)) := by
  rw [Currency.discCap, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left h

theorem discCap_append_singleton (l : List Currency.Witness) (w : Currency.Witness) :
    Currency.discCap (l ++ [w]) = max (Currency.discCap l) w.disc := by
  induction l with
  | nil =>
    simp only [Currency.discCap, List.nil_append, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil]
    exact max_comm _ _
  | cons z l ih =>
    simp only [Currency.discCap, List.cons_append, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, max_assoc]

/-- The maximum of a nonempty list of nonnegative values is one of them. -/
theorem foldr_max_mem {l : List ℝ} (hne : l ≠ []) (h0 : ∀ x ∈ l, 0 ≤ x) :
    l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x l ih =>
    rw [List.foldr_cons]
    rcases l with _ | ⟨y, l⟩
    · simp [max_eq_left (h0 x List.mem_cons_self)]
    · have := ih (List.cons_ne_nil _ _) fun z hz => h0 z (List.mem_cons_of_mem _ hz)
      rcases max_choice x ((y :: l).foldr max 0) with e | e
      · rw [e]; exact List.mem_cons_self
      · rw [e]; exact List.mem_cons_of_mem _ this

theorem le_foldr_max {l : List ℝ} {x : ℝ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

/-- Find a witness record whose discrepancy exceeds the cap, and the piece of it that is farther
than half the cap from its reference value. -/
def offendingM (capR halfR zeroR : Reg) (ds : List (WitRec n × Reg)) :
    ProgM n (Option (PieceSrc n)) := do
  let f ← findFirstM (fun d => emitLt capR d.2) ds
  match f with
  | none => pure none
  | some d => do
    let s ← emitSub d.1.v₁R d.1.refR
    let a ← emitAbs s zeroR
    let b ← emitLt halfR a
    if b then pure (some d.1.p₁) else pure (some d.1.p₂)

end CurrencyProg

open CurrencyProg

section Cap

variable {k : ℕ}

/-- A measured split on a piece: it is valid, and its value to row `i` differs from its reference
value by more than half the cap `F N⁻⁶⁵⁰`, which is more than `F N⁻⁵⁰⁰⁰`. -/
structure WitnessSplitPost (regs' : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (CT CS : Chart n) (bOf : Fin k → Fin n) (r : Fin k) (u : Fin k → ℝ) (i : Fin k)
    (p : PieceSrc n) : Prop where
  valid : p.Valid regs' V B CT CS
  far : capR k / 2 <
    |(V (bOf i)).val (p.set regs' CT CS) / u i - (V (bOf r)).val (p.set regs' CT CS) / u r|

/-- Half the cap exceeds the measured-split threshold: `F N⁻⁵⁰⁰⁰ < F N⁻⁶⁵⁰ / 2`
(`Currency.discCap_split`). -/
theorem half_cap_measured (hk : 2 ≤ k) :
    Currency.F_cap k * (Currency.N_slots k : ℝ)⁻¹ ^ 5000 < capR k / 2 := by
  rw [capR_eq]; exact Currency.half_gap_gen hk (by norm_num)

theorem offendingM_spec {regs : List ℝ} {B : Finset (Fin n)} {CT CS : Chart n}
    (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS) {bOf : Fin k → Fin n} {r : Fin k} {u : Fin k → ℝ} {i : Fin k} {capR' halfR zeroR : Reg}
    (hcap : RegHolds regs capR' (capR k)) (hhalf : RegHolds regs halfR (capR k / 2))
    (hz : RegHolds regs zeroR 0) {ds : List (WitRec n × Reg)}
    (hok : ∀ d ∈ ds, WitOK regs V B CT CS bOf r u i d.1)
    (hds : ∀ d ∈ ds, RegHolds regs d.2 (d.1.toW regs).disc) :
    ProgSpec (offendingM capR' halfR zeroR ds) V regs 0 (ds.length + 4) fun o regs' =>
      regs <+: regs' ∧ ((∃ d ∈ ds, capR k < (d.1.toW regs).disc) → ∃ p, o = some p ∧
        WitnessSplitPost regs' V B CT CS bOf r u i p) := by
  unfold offendingM
  refine ProgSpec.bind_sub (findFirstM_spec (c := 1) (P := fun d =>
      evalReg regs capR' < evalReg regs d.2) ds fun d hd =>
        (emitLt_spec hcap.1 (hds d hd).1).weaken fun _ _ _ h => ⟨h.1, h.2.1⟩) (Nat.zero_le _)
    (by omega) fun f regs₁ _ ⟨hr₁, hnone, hsome⟩ => ?_
  subst regs₁
  cases f with
  | none =>
    refine ProgSpec.pure_le ⟨List.prefix_refl _, fun ⟨d, hd, hlt⟩ => absurd ?_ (hnone rfl d hd)⟩
    show evalReg regs capR' < evalReg regs d.2
    rw [hcap.2, (hds d hd).2]; exact hlt
  | some d =>
    obtain ⟨hd, hlt⟩ := hsome d rfl
    have hlt' : capR k < (d.1.toW regs).disc := by
      have : evalReg regs capR' < evalReg regs d.2 := hlt
      rwa [hcap.2, (hds d hd).2] at this
    have hw := hok d hd
    refine ProgSpec.bind_sub (emitSub_spec hw.v₁_reg.1 hw.ref_reg.1) (Nat.zero_le _) (by omega)
      fun s regs₂ hp₂ ⟨hs, hsv⟩ => ?_
    have hz₂ := hz.mono hp₂
    refine ProgSpec.bind_sub (emitAbs_spec hs hz₂.1 hz₂.2) (Nat.zero_le _) (by omega)
      fun a regs₃ hp₃ ⟨ha, hav⟩ => ?_
    have hh₃ := (hhalf.mono hp₂).mono hp₃
    refine ProgSpec.bind_sub (emitLt_spec hh₃.1 ha) (Nat.zero_le _) (by omega)
      fun b regs₄ _ ⟨hr₄, hbt, hbf⟩ => ?_
    subst regs₄
    rw [hh₃.2, hav, hsv] at hbt hbf
    have hp03 := hp₂.trans hp₃
    have hsplit := Currency.split_of_disc (d.1.toW regs) hlt'
    have h1 := PieceSrc.set_of_isPrefix hCT hCS hw.p₁_valid hp03
    have h2 := PieceSrc.set_of_isPrefix hCT hCS hw.p₂_valid hp03
    refine ProgSpec.ite' (fun hb => ProgSpec.pure_le ⟨hp03, fun _ => ⟨d.1.p₁, rfl,
      PieceSrc.Valid.mono hCT hCS hw.p₁_valid hp03, ?_⟩⟩)
      (fun hb => ProgSpec.pure_le ⟨hp03, fun _ => ⟨d.1.p₂, rfl,
        PieceSrc.Valid.mono hCT hCS hw.p₂_valid hp03, ?_⟩⟩)
    · rw [h1, ← hw.v₁_reg.2, ← hw.ref_reg.2]
      exact hbt.mp hb
    · rw [h2, ← hw.v₂_reg.2, ← hw.ref₂]
      have hle := hbf.mp (by simpa using hb)
      rcases hsplit with h | h
      · exact absurd h (not_lt.mpr hle)
      · exact h

/-- The new witness of a row: the candidate of largest discrepancy. -/
def newWitM (zeroR : Reg) (cands : List (WitRec n)) : ProgM n (Option (WitRec n × Reg)) := do
  let ds ← discRegsM zeroR cands
  let mx ← maxRegsM zeroR ds
  findFirstM (fun d => emitLe mx d.2) ds

theorem newWitM_spec {regs : List ℝ} {zeroR : Reg} (hz : RegHolds regs zeroR 0)
    (cands : List (WitRec n)) (hc : ∀ w ∈ cands, w.v₁R < regs.length ∧ w.v₂R < regs.length)
    (hne : cands ≠ []) :
    ProgSpec (newWitM zeroR cands) V regs 0 (3 * cands.length + cands.length + cands.length * 1)
      fun o regs' => regs <+: regs' ∧ ∃ w a, o = some (w, a) ∧ w ∈ cands ∧
        RegHolds regs' a (w.toW regs).disc ∧ ∀ w' ∈ cands, (w'.toW regs).disc ≤ (w.toW regs).disc := by
  unfold newWitM
  refine ProgSpec.bind_sub (discRegsM_spec hz cands regs (List.prefix_refl _) hc) le_rfl (by omega)
    fun ds regs₁ hp₁ ⟨hds1, hds2⟩ => ?_
  have hdlen : ds.length = cands.length := by rw [← hds1, List.length_map]
  have hmxs := maxRegsM_spec (V := V) (hz.mono hp₁) ds fun d hd => (hds2 d hd).1
  refine ProgSpec.bind_sub hmxs le_rfl (by omega) fun mx regs₂ hp₂ hmx => ?_
  have hval : ∀ d ∈ ds, evalReg regs₂ d.2 = (d.1.toW regs).disc := fun d hd => by
    rw [evalReg_of_isPrefix hp₂ (hds2 d hd).1, (hds2 d hd).2]
  have hmx' : evalReg regs₂ mx = (ds.map fun d => evalReg regs₂ d.2).foldr max 0 := by
    rw [hmx.2]
    congr 1
    exact List.map_congr_left fun d hd => (evalReg_of_isPrefix hp₂ (hds2 d hd).1).symm
  have hfs := findFirstM_spec (V := V) (test := fun d : WitRec n × Reg => emitLe mx d.2)
    (c := 1) (P := fun d => evalReg regs₂ mx ≤ evalReg regs₂ d.2) ds fun d hd =>
      (emitLe_spec hmx.1 (lt_length_of_isPrefix hp₂ (hds2 d hd).1)).weaken
        fun _ _ _ h => ⟨h.1, h.2.1⟩
  refine hfs.mono (Nat.zero_le _) (by rw [hdlen]; omega)
    fun o regs₃ _ ⟨hr₃, hnone, hsome⟩ => ?_
  subst regs₃
  have hdsne : ds.map (fun d => evalReg regs₂ d.2) ≠ [] := by
    intro h
    rw [List.map_eq_nil_iff] at h
    rw [h] at hds1
    exact hne hds1.symm
  have hmem := foldr_max_mem hdsne fun x hx => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    rw [hval d hd]; exact abs_nonneg _
  cases o with
  | none =>
    exfalso
    obtain ⟨d, hd, hdv⟩ := List.mem_map.mp hmem
    exact hnone rfl d hd (by show evalReg regs₂ mx ≤ evalReg regs₂ d.2; rw [hmx', hdv])
  | some d =>
    obtain ⟨hd, hle⟩ := hsome d rfl
    have hdc : d.1 ∈ cands := by rw [← hds1]; exact List.mem_map_of_mem hd
    refine ⟨hp₁.trans hp₂, d.1, d.2, rfl, hdc,
      ⟨lt_length_of_isPrefix hp₂ (hds2 d hd).1, hval d hd⟩, ?_⟩
    intro w' hw'
    rw [← hds1] at hw'
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hw'
    have h1 : evalReg regs₂ d'.2 ≤ evalReg regs₂ mx := by
      rw [hmx']; exact le_foldr_max (List.mem_map_of_mem hd')
    have h2 : evalReg regs₂ mx ≤ evalReg regs₂ d.2 := hle
    rw [← hval d' hd', ← hval d hd]
    exact h1.trans h2

/-- The candidates of row `i` for the new witness: every payment prefix `P_j` and every backup
prefix `B_j` against the spare prefix of reference length `y_j`. -/
def backupCands (CS : Chart n) {k : ℕ} (pay bk : Fin k → Chart n) (sp : Fin k → ChartPos)
    (yR : Fin k → Reg) (payN bN sN : Fin k → Fin k → Reg) (i : Fin k) : List (WitRec n) :=
  (List.finRange k).flatMap fun j =>
    [⟨.chart (pay j), .spare (startPos CS) (sp j), yR j, payN i j, sN i j⟩,
     ⟨.chart (bk j), .spare (startPos CS) (sp j), yR j, bN i j, sN i j⟩]

theorem length_backupCands (CS : Chart n) {k : ℕ} (pay bk : Fin k → Chart n)
    (sp : Fin k → ChartPos) (yR : Fin k → Reg) (payN bN sN : Fin k → Fin k → Reg) (i : Fin k) :
    (backupCands CS pay bk sp yR payN bN sN i).length = 2 * k := by
  rw [backupCands, List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.length_finRange,
    List.sum_replicate, smul_eq_mul]
  ring

/-- A spare mark recorded as a position. -/
instance instInhabitedChartPosCurrencyProg : Inhabited ChartPos := ⟨⟨0, 0⟩⟩

/-- The checked witnesses: the updated caps `D_i`, the backup prefixes cut off the backup charts,
the spare marks of reference lengths `y_j`, the normalized values of the backup and spare
prefixes, and the new witness of every row. -/
structure CapOk (n k : ℕ) where
  D : Fin k → Reg
  backup : Fin k → Chart n
  backupRest : Fin k → Chart n
  spareMark : Fin k → ChartPos
  bN : Fin k → Fin k → Reg
  sN : Fin k → Fin k → Reg
  newWit : Fin k → WitRec n

/-- The outcome of the witness cap: a measured split on a piece, or the checked witnesses. -/
inductive CapOutcome (n k : ℕ) where
  | earlySplitOnWitness (i : Fin k) (piece : PieceSrc n)
  | ok (res : CapOk n k)

/-- A default witness record, never used on a run that meets the hypotheses. -/
def defaultWit (zeroR : Reg) : WitRec n := ⟨.chart [], .chart [], zeroR, zeroR, zeroR⟩

/-- **The witness cap and the backups** (lines 625–632). -/
def checkWitnessCapAndBackupM (CS : Chart n) (B : Finset (Fin n)) {k : ℕ}
    (bOf : Fin k → Fin n) (r : Fin k) (uR : Fin k → Reg) (W : Fin k → List (WitRec n))
    (yR : Fin k → Reg) (pay : Fin k → Chart n) (payN : Fin k → Fin k → Reg)
    (BC : Fin k → Chart n) : ProgM n (CapOutcome n k) := do
  let zeroR ← emitConst 0
  let capR' ← emitConst (capQ k)
  let halfR ← emitConst (capQ k / 2)
  let ds ← tabulateM k fun i => discRegsM zeroR (W i)
  let D ← tabulateM k fun i => maxRegsM zeroR (ds i)
  let bad ← findFirstM (fun i => emitLt capR' (D i)) (List.finRange k)
  match bad with
  | some i => do
    let p ← offendingM capR' halfR zeroR (ds i)
    pure (.earlySplitOnWitness i (p.getD (.chart [])))
  | none => do
    let bk ← tabulateM k fun j => cutRefPrefixM (BC j) B (bOf r) (yR j) (uR r)
    let bN ← tabulateM k fun i => tabulateM k fun j => readChartNormM (bk j).1 (bOf i) (uR i)
    let sp ← tabulateM k fun j => do
      let raw ← emitMul (yR j) (uR r)
      markChartAtTargetM CS (bOf r) raw
    let sN ← tabulateM k fun i => tabulateM k fun j => readNormM CS (sp j) (bOf i) (uR i)
    let nw ← tabulateM k fun i =>
      newWitM zeroR (backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i)
    let D' ← tabulateM k fun i => emitMax (D i) (((nw i).map Prod.snd).getD zeroR)
    let bad' ← findFirstM (fun i => emitLt capR' (D' i)) (List.finRange k)
    match bad' with
    | some i => do
      let p ← offendingM capR' halfR zeroR (ds i ++ (nw i).toList)
      pure (.earlySplitOnWitness i (p.getD (.chart [])))
    | none => pure (.ok ⟨D', fun j => (bk j).1, fun j => (bk j).2, sp, bN, sN,
        fun i => ((nw i).map Prod.fst).getD (defaultWit zeroR)⟩)

/-- The query budget of the witness cap: a cut and `|B| ≤ k` reads for every backup, and a mark
and `k` reads for every spare prefix. -/
def capCheckQ (k : ℕ) : ℕ := k * (1 + k) + k * 1 + k * (k * 1)

/-- The operation budget of the witness cap, for at most `nW` recorded witnesses per row, backup
charts of length at most `mB`, and a spare chart of length at most `mS`. -/
def capCheckOps (k nW mB mS : ℕ) : ℕ :=
  3 + k * (3 * nW) + k * nW + k * 1 + (nW + 5) +
    (k * (6 * mB + 2 * k + 21) + k * (k * (mB + 3)) + k * (6 * mS + 11) + k * (k * (mS + 3)) +
      k * (3 * (2 * k) + 2 * k + 2 * k * 1) + k * 1 + k * 1)

theorem WitRec.toW_of_isPrefix {regs regs' : List ℝ} (h : regs <+: regs') {w : WitRec n}
    (h1 : w.refR < regs.length) (h2 : w.v₁R < regs.length) (h3 : w.v₂R < regs.length) :
    w.toW regs' = w.toW regs := by
  simp only [WitRec.toW, evalReg_of_isPrefix h h1, evalReg_of_isPrefix h h2,
    evalReg_of_isPrefix h h3]

theorem WitOK.toW_of_isPrefix {regs regs' : List ℝ} {B : Finset (Fin n)} {CT CS : Chart n}
    {bOf : Fin k → Fin n} {r : Fin k} {u : Fin k → ℝ} {i : Fin k} {w : WitRec n}
    (hw : WitOK regs V B CT CS bOf r u i w) (h : regs <+: regs') : w.toW regs' = w.toW regs :=
  WitRec.toW_of_isPrefix h hw.ref_reg.1 hw.v₁_reg.1 hw.v₂_reg.1

theorem mem_backupCands {CS : Chart n} {pay bk : Fin k → Chart n} {sp : Fin k → ChartPos}
    {yR : Fin k → Reg} {payN bN sN : Fin k → Fin k → Reg} {i : Fin k} {w : WitRec n}
    (hw : w ∈ backupCands CS pay bk sp yR payN bN sN i) :
    ∃ j, w = ⟨.chart (pay j), .spare (startPos CS) (sp j), yR j, payN i j, sN i j⟩ ∨
      w = ⟨.chart (bk j), .spare (startPos CS) (sp j), yR j, bN i j, sN i j⟩ := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  exact ⟨j, hj⟩

theorem pay_mem_backupCands (CS : Chart n) (pay bk : Fin k → Chart n) (sp : Fin k → ChartPos)
    (yR : Fin k → Reg) (payN bN sN : Fin k → Fin k → Reg) (i j : Fin k) :
    (⟨.chart (pay j), .spare (startPos CS) (sp j), yR j, payN i j, sN i j⟩ : WitRec n) ∈
      backupCands CS pay bk sp yR payN bN sN i :=
  List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_cons_self⟩

theorem bk_mem_backupCands (CS : Chart n) (pay bk : Fin k → Chart n) (sp : Fin k → ChartPos)
    (yR : Fin k → Reg) (payN bN sN : Fin k → Fin k → Reg) (i j : Fin k) :
    (⟨.chart (bk j), .spare (startPos CS) (sp j), yR j, bN i j, sN i j⟩ : WitRec n) ∈
      backupCands CS pay bk sp yR payN bN sN i :=
  List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- What the witness cap establishes when no piece is far from its reference value: every row's
cap `D_i` is that of its witnesses with the new one, at most `F N⁻⁶⁵⁰`, and at least the
discrepancy of every payment and backup prefix with the corresponding spare prefix. -/
structure CapOkPost (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (CT CS : Chart n) (bOf : Fin k → Fin n) (r : Fin k) (u : Fin k → ℝ)
    (W : Fin k → List (WitRec n)) (y : Fin k → ℝ) (pay BC : Fin k → Chart n) (res : CapOk n k)
    (regs' : List ℝ) : Prop where
  D_reg : ∀ i, RegHolds regs' (res.D i)
    (Currency.discCap ((W i ++ [res.newWit i]).map (WitRec.toW regs')))
  D_le : ∀ i, evalReg regs' (res.D i) ≤ capR k
  wit_ok : ∀ i, ∀ w ∈ W i ++ [res.newWit i], WitOK regs' V B CT CS bOf r u i w
  backup_cut : ∀ j, PrefixCut regs V B (BC j) (res.backup j) (res.backupRest j) regs'
  backup_ref : ∀ j, (V (bOf r)).val (chartSet regs' (res.backup j)) = y j * u r
  spare_valid : ∀ j, (res.spareMark j).Valid regs' CS
  spare_ref : ∀ j, (V (bOf r)).val (prefixSet regs' CS (res.spareMark j)) = y j * u r
  bN_reg : ∀ i j, RegHolds regs' (res.bN i j)
    ((V (bOf i)).val (chartSet regs' (res.backup j)) / u i)
  sN_reg : ∀ i j, RegHolds regs' (res.sN i j)
    ((V (bOf i)).val (prefixSet regs' CS (res.spareMark j)) / u i)
  pay_close : ∀ i j, |(V (bOf i)).val (chartSet regs' (pay j)) / u i -
    evalReg regs' (res.sN i j)| ≤ evalReg regs' (res.D i)
  backup_close : ∀ i j, |evalReg regs' (res.bN i j) - evalReg regs' (res.sN i j)| ≤
    evalReg regs' (res.D i)

/-- The postcondition of `checkWitnessCapAndBackupM`. -/
def CapOutcome.Post (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (CT CS : Chart n) (bOf : Fin k → Fin n) (r : Fin k) (u : Fin k → ℝ)
    (W : Fin k → List (WitRec n)) (y : Fin k → ℝ) (pay BC : Fin k → Chart n) :
    CapOutcome n k → List ℝ → Prop
  | .earlySplitOnWitness i p, regs' => WitnessSplitPost regs' V B CT CS bOf r u i p
  | .ok res, regs' => CapOkPost regs V B CT CS bOf r u W y pay BC res regs'

/-- **The witness cap and the backups** (lines 625–632). Started with valid witnesses of every
row, transfers `y_j` held in `yR`, payment prefixes `P_j` of reference length `y_j` read for every
row in `payN`, and backup charts and a spare in which `y_j` fits, `checkWitnessCapAndBackupM` uses
at most `capCheckQ k = O(k²)` queries and `capCheckOps k nW mB mS` operations
(`CapOutcome.Post`). -/
theorem checkWitnessCapAndBackupM_spec (hk : 2 ≤ k) {regs : List ℝ} {B : Finset (Fin n)}
    {CT CS : Chart n} (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS)
    (hneS : CS ≠ []) {bOf : Fin k → Fin n} (hB : ∀ j, bOf j ∈ B) (hBk : B.card ≤ k) {r : Fin k}
    {uR : Fin k → Reg} {u : Fin k → ℝ} (hu : ∀ j, RegHolds regs (uR j) (u j))
    (hu0 : ∀ j, 0 < u j) {W : Fin k → List (WitRec n)}
    (hW : ∀ i, ∀ w ∈ W i, WitOK regs V B CT CS bOf r u i w) {nW : ℕ}
    (hnW : ∀ i, (W i).length ≤ nW) {yR : Fin k → Reg} {y : Fin k → ℝ}
    (hy : ∀ j, RegHolds regs (yR j) (y j)) (hy0 : ∀ j, 0 ≤ y j) {pay : Fin k → Chart n}
    (hpay : ∀ j, ChartValid regs V B (pay j))
    (hpayref : ∀ j, (V (bOf r)).val (chartSet regs (pay j)) = y j * u r)
    {payN : Fin k → Fin k → Reg}
    (hpayN : ∀ i j, RegHolds regs (payN i j) ((V (bOf i)).val (chartSet regs (pay j)) / u i))
    {BC : Fin k → Chart n} (hBC : ∀ j, ChartValid regs V B (BC j)) (hBCne : ∀ j, BC j ≠ [])
    (hBCfit : ∀ j, y j * u r ≤ (V (bOf r)).val (chartSet regs (BC j)))
    (hSfit : ∀ j, y j * u r ≤ (V (bOf r)).val (chartSet regs CS)) {mB mS : ℕ}
    (hmB : ∀ j, (BC j).length ≤ mB) (hmS : CS.length ≤ mS) :
    ProgSpec (checkWitnessCapAndBackupM CS B bOf r uR W yR pay payN BC) V regs (capCheckQ k)
      (capCheckOps k nW mB mS) (CapOutcome.Post regs V B CT CS bOf r u W y pay BC) := by
  have hk0 : 0 < k := by omega
  unfold checkWitnessCapAndBackupM capCheckQ capCheckOps
  refine ProgSpec.bind_sub (emitConst_spec 0) (Nat.zero_le _) (by omega)
    fun zeroR regs₁ hp₁ hz => ?_
  replace hz : RegHolds regs₁ zeroR 0 := RegHolds.of_const hz (by simp)
  refine ProgSpec.bind_sub (emitConst_spec (capQ k)) (Nat.zero_le _) (by omega)
    fun capR' regs₂ hp₂ hcap => ?_
  replace hcap : RegHolds regs₂ capR' (capR k) := RegHolds.of_const hcap (capQ_cast k)
  refine ProgSpec.bind_sub (emitConst_spec (capQ k / 2)) (Nat.zero_le _) (by omega)
    fun halfR regs₃ hp₃ hhalf => ?_
  replace hhalf : RegHolds regs₃ halfR (capR k / 2) :=
    RegHolds.of_const hhalf (by rw [Rat.cast_div, capQ_cast, Rat.cast_ofNat])
  have hp03 : regs <+: regs₃ := hp₁.trans (hp₂.trans hp₃)
  have hz₃ := (hz.mono hp₂).mono hp₃
  -- The discrepancies of the recorded witnesses.
  refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := 3 * nW)
      (fun i (dsi : List (WitRec n × Reg)) regsX => regs₃ <+: regsX ∧ dsi.map Prod.fst = W i ∧
        ∀ d ∈ dsi, RegHolds regsX d.2 (d.1.toW regs).disc)
      (fun _ _ _ _ hp h => ⟨h.1.trans hp, h.2.1, fun d hd => (h.2.2 d hd).mono hp⟩)
      fun i regsX hpX => ?_) (Nat.zero_le _) (by omega) fun ds regs₄ hp₄ hds => ?_
  · have hp0X := hp03.trans hpX
    refine (discRegsM_spec (regs₀ := regsX) (hz₃.mono hpX) (W i) regsX (List.prefix_refl _)
      fun w hw => ⟨lt_length_of_isPrefix hp0X (hW i w hw).v₁_reg.1,
        lt_length_of_isPrefix hp0X (hW i w hw).v₂_reg.1⟩).mono le_rfl
      (by have := hnW i; omega) fun dsi regs' hp' ⟨h1, h2⟩ => ⟨hpX.trans hp', h1, fun d hd => ?_⟩
    have hdW : d.1 ∈ W i := by rw [← h1]; exact List.mem_map_of_mem hd
    rw [← (hW i d.1 hdW).toW_of_isPrefix hp0X]
    exact h2 d hd
  have hp04 := hp03.trans hp₄
  have hz₄ := hz₃.mono hp₄
  -- The caps `D_i`.
  refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := nW)
      (fun i rr regsX => RegHolds regsX rr (Currency.discCap ((W i).map (WitRec.toW regs))))
      (fun _ _ _ _ hp h => h.mono hp) fun i regsX hpX => ?_) (Nat.zero_le _) (by omega)
    fun D regs₅ hp₅ hD => ?_
  · obtain ⟨_, hds1, hds2⟩ := hds i
    have hlen : (ds i).length ≤ nW := by
      rw [← List.length_map (f := Prod.fst), hds1]; exact hnW i
    have hmx := maxRegsM_spec (V := V) (hz₄.mono hpX) (ds i)
      fun d hd => lt_length_of_isPrefix hpX (hds2 d hd).1
    refine hmx.mono le_rfl hlen fun out regs' _ ho => ⟨ho.1, ?_⟩
    rw [ho.2, ← hds1, ← foldr_max_eq_discCap (regs := regsX)]
    · exact fun d hd => by rw [evalReg_of_isPrefix hpX (hds2 d hd).1, (hds2 d hd).2]
  have hp05 := hp04.trans hp₅
  have hcap₅ := (hcap.mono hp₃).mono (hp₄.trans hp₅)
  refine ProgSpec.bind_sub (findFirstM_spec (c := 1) (P := fun i =>
      evalReg regs₅ capR' < evalReg regs₅ (D i)) (List.finRange k) fun i _ =>
        (emitLt_spec hcap₅.1 (hD i).1).weaken fun _ _ _ h => ⟨h.1, h.2.1⟩) (Nat.zero_le _)
    (by rw [List.length_finRange]; omega) fun bad regs₆ _ ⟨hr₆, hnone, hsome⟩ => ?_
  subst regs₆
  rw [List.length_finRange]
  have hCT₅ := hCT.of_isPrefix hp05
  have hCS₅ := hCS.of_isPrefix hp05
  have hdsW : ∀ i, ∀ d ∈ ds i, WitOK regs₅ V B CT CS bOf r u i d.1 := fun i d hd => by
    have hdW : d.1 ∈ W i := by rw [← (hds i).2.1]; exact List.mem_map_of_mem hd
    exact (hW i d.1 hdW).mono hCT hCS hp05
  have hdsv : ∀ i, ∀ d ∈ ds i, RegHolds regs₅ d.2 (d.1.toW regs₅).disc := fun i d hd => by
    rw [(hdsW i d hd).toW_of_isPrefix (List.prefix_refl _)]
    have hdW : d.1 ∈ W i := by rw [← (hds i).2.1]; exact List.mem_map_of_mem hd
    rw [(hW i d.1 hdW).toW_of_isPrefix hp05]
    exact ((hds i).2.2 d hd).mono hp₅
  have hdslen : ∀ i, (ds i).length ≤ nW := fun i => by
    rw [← List.length_map (f := Prod.fst), (hds i).2.1]; exact hnW i
  cases bad with
  | some i =>
    -- A recorded witness is too large: split on one of its pieces.
    obtain ⟨-, hlt⟩ := hsome i rfl
    rw [hcap₅.2, (hD i).2] at hlt
    obtain ⟨Z, hZ, hZd⟩ := Currency.exists_of_lt_discCap (by rw [capR_eq]; exact
      (mul_pos (Currency.F_cap_pos hk) (pow_pos (Currency.invN_pos hk) _)).le) hlt
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hZ
    rw [← (hds i).2.1] at hw
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hw
    have hoff := offendingM_spec (V := V) hCT₅ hCS₅ (i := i) hcap₅ ((hhalf.mono hp₄).mono hp₅)
      (hz₄.mono hp₅) (hdsW i) (hdsv i)
    refine ProgSpec.bind_sub hoff (Nat.zero_le _) (by have := hdslen i; omega)
      fun o regs₇ hp₇ ⟨_, ho⟩ => ?_
    have hdW : d.1 ∈ W i := by rw [← (hds i).2.1]; exact List.mem_map_of_mem hd
    obtain ⟨p, rfl, hpost⟩ := ho ⟨d, hd, by rw [(hW i d.1 hdW).toW_of_isPrefix hp05]; exact hZd⟩
    exact ProgSpec.pure_le hpost
  | none =>
    have hDle : ∀ i, Currency.discCap ((W i).map (WitRec.toW regs)) ≤ capR k := fun i => by
      have := hnone rfl i (List.mem_finRange i)
      rw [hcap₅.2, (hD i).2] at this
      exact not_lt.mp this
    -- The backup prefixes.
    refine ProgSpec.bind_sub (tabulateM_specQ (q := 1 + k) (op := 6 * mB + 2 * k + 21)
        (fun j (out : Chart n × Chart n) regsX => regs₅ <+: regsX ∧
          PrefixCut regs V B (BC j) out.1 out.2 regsX ∧
          (V (bOf r)).val (chartSet regsX out.1) = y j * u r)
        (fun j out regsA regsB hp h => ⟨h.1.trans hp, PrefixCut.mono (hBC j) h.2.1 hp, by
          rw [h.2.1.left_valid.chartSet_of_isPrefix hp]; exact h.2.2⟩) fun j regsX hpX => ?_)
      (by omega) (by omega) fun bk regs₇ hp₇ hbk => ?_
    · have hp0X := hp05.trans hpX
      have hCX := (hBC j).of_isPrefix hp0X
      refine (cutRefPrefixM_spec hCX (hBCne j) (hB r) ((hy j).mono hp0X) ((hu r).mono hp0X)
        (hy0 j) (hu0 r) (by rw [(hBC j).chartSet_of_isPrefix hp0X]; exact hBCfit j) (by omega)
        (by have := hmB j; omega)).weaken fun out regs' hp' ⟨hc, hv⟩ => ⟨hpX.trans hp', ?_, hv⟩
      obtain ⟨hb, hl, hr', hd, hun, hpre, hlen⟩ := hc
      exact ⟨hp0X.trans hb, hl, hr', hd, hun.trans ((hBC j).chartSet_of_isPrefix hp0X), hpre, hlen⟩
    have hp07 := hp05.trans hp₇
    have hlenB : ∀ j, (bk j).1.length + 2 ≤ mB + 3 := fun j => by
      have := (hbk j).2.1.length_le; have := hmB j; omega
    -- The values of the backup prefixes.
    refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := k * (mB + 3))
        (fun i (f : Fin k → Reg) regsX => ∀ j, RegHolds regsX (f j)
          ((V (bOf i)).val (chartSet regs₇ (bk j).1) / u i))
        (fun _ _ _ _ hp h j => (h j).mono hp) fun i regsX hpX => ?_)
      (by omega) (by omega) fun bN regs₈ hp₈ hbN => ?_
    · refine tabulateM_specQ (q := 0) (op := mB + 3) (fun j rr regsY => RegHolds regsY rr
        ((V (bOf i)).val (chartSet regs₇ (bk j).1) / u i)) (fun _ _ _ _ hp h => h.mono hp)
        fun j regsY hpY => ?_
      have hCl := (hbk j).2.1.left_valid.of_isPrefix (hpX.trans hpY)
      refine (readChartNormM_spec hCl (hB i) ((hu i).mono (hp07.trans (hpX.trans hpY)))
        (hu0 i).ne').mono le_rfl (hlenB j) fun out regs' _ ho => ?_
      rw [(hbk j).2.1.left_valid.chartSet_of_isPrefix (hpX.trans hpY)] at ho
      exact ho
    have hp08 := hp07.trans hp₈
    -- The spare prefixes of reference lengths `y_j`.
    refine ProgSpec.bind_sub (tabulateM_specQ (q := 1) (op := 6 * mS + 11)
        (fun j (pos : ChartPos) regsX => regs₈ <+: regsX ∧ pos.Valid regsX CS ∧
          (V (bOf r)).val (prefixSet regsX CS pos) = y j * u r)
        (fun j pos regsA regsB hp h => ⟨h.1.trans hp,
          h.2.1.of_isPrefix (hCS.of_isPrefix (hp08.trans h.1)) hp, by
            rw [(hCS.of_isPrefix (hp08.trans h.1)).prefixSet_of_isPrefix h.2.1 hp]; exact h.2.2⟩)
        fun j regsX hpX => ?_)
      (by omega) (by omega) fun sp regs₉ hp₉ hsp => ?_
    · have hp0X := hp08.trans hpX
      have hCSX := hCS.of_isPrefix hp0X
      have hyX := (hy j).mono hp0X
      have huX := (hu r).mono hp0X
      refine ProgSpec.bind_sub (emitMul_spec hyX.1 huX.1) (Nat.zero_le _) (by omega)
        fun raw regsY hpY ⟨hraw, hrawv⟩ => ?_
      rw [hyX.2, huX.2] at hrawv
      refine (markChartAtTargetM_spec (hCSX.of_isPrefix hpY) hneS (hB r) hraw
        (by rw [hrawv]; exact mul_nonneg (hy0 j) (hu0 r).le)
        (by rw [hrawv, hCS.chartSet_of_isPrefix (hp0X.trans hpY)]; exact hSfit j)).mono le_rfl
        (by omega) fun pos regs' hp' hm => ⟨hpX.trans (hpY.trans hp'), hm.valid, by
          rw [hm.val_eq, hrawv]⟩
    have hp09 := hp08.trans hp₉
    have hCS₉ := hCS.of_isPrefix hp09
    -- The values of the spare prefixes.
    refine ProgSpec.bind_sub (tabulateM_specQ (q := k * 1) (op := k * (mS + 3))
        (fun i (f : Fin k → Reg) regsX => ∀ j, RegHolds regsX (f j)
          ((V (bOf i)).val (prefixSet regs₉ CS (sp j)) / u i))
        (fun _ _ _ _ hp h j => (h j).mono hp) fun i regsX hpX => ?_)
      (by omega) (by omega) fun sN regs₁₀ hp₁₀ hsN => ?_
    · refine tabulateM_specQ (q := 1) (op := mS + 3) (fun j rr regsY => RegHolds regsY rr
        ((V (bOf i)).val (prefixSet regs₉ CS (sp j)) / u i)) (fun _ _ _ _ hp h => h.mono hp)
        fun j regsY hpY => ?_
      have hpXY := hpX.trans hpY
      refine (readNormM_spec (hCS₉.of_isPrefix hpXY) ((hsp j).2.1.of_isPrefix hCS₉ hpXY) (hB i)
        ((hu i).mono (hp09.trans hpXY)) (hu0 i).ne').mono le_rfl (by omega)
        fun out regs' _ ho => ?_
      rw [hCS₉.prefixSet_of_isPrefix (hsp j).2.1 hpXY] at ho
      exact ho
    have hp010 := hp09.trans hp₁₀
    have hCS₁₀ := hCS.of_isPrefix hp010
    have hspv : ∀ j, (sp j).Valid regs₁₀ CS := fun j => (hsp j).2.1.of_isPrefix hCS₉ hp₁₀
    have hspset : ∀ j, prefixSet regs₁₀ CS (sp j) = prefixSet regs₉ CS (sp j) := fun j =>
      hCS₉.prefixSet_of_isPrefix (hsp j).2.1 hp₁₀
    have hbkset : ∀ j, chartSet regs₁₀ (bk j).1 = chartSet regs₇ (bk j).1 := fun j =>
      (hbk j).2.1.left_valid.chartSet_of_isPrefix (hp₈.trans (hp₉.trans hp₁₀))
    have hpayset : ∀ j, chartSet regs₁₀ (pay j) = chartSet regs (pay j) := fun j =>
      (hpay j).chartSet_of_isPrefix hp010
    -- The candidates are valid witnesses.
    have hcandOK : ∀ i, ∀ w ∈ backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i,
        WitOK regs₁₀ V B CT CS bOf r u i w := by
      intro i w hw
      obtain ⟨j, rfl | rfl⟩ := mem_backupCands hw
      · refine ⟨(hpay j).of_isPrefix hp010, startPos_atOrBefore hCS₁₀ hneS (hspv j), ?_, ?_, ?_, ?_⟩
        · show RegHolds regs₁₀ (yR j) ((V (bOf r)).val (chartSet regs₁₀ (pay j)) / u r)
          rw [hpayset, hpayref j, mul_div_cancel_right₀ _ (hu0 r).ne']
          exact (hy j).mono hp010
        · show (V (bOf r)).val (intervalSet regs₁₀ CS (startPos CS) (sp j)) =
            (V (bOf r)).val (chartSet regs₁₀ (pay j))
          rw [intervalSet_startPos, hspset, (hsp j).2.2, hpayset, hpayref j]
        · show RegHolds regs₁₀ (payN i j) ((V (bOf i)).val (chartSet regs₁₀ (pay j)) / u i)
          rw [hpayset]; exact (hpayN i j).mono hp010
        · show RegHolds regs₁₀ (sN i j)
            ((V (bOf i)).val (intervalSet regs₁₀ CS (startPos CS) (sp j)) / u i)
          rw [intervalSet_startPos, hspset]; exact hsN i j
      · refine ⟨(hbk j).2.1.left_valid.of_isPrefix (hp₈.trans (hp₉.trans hp₁₀)),
          startPos_atOrBefore hCS₁₀ hneS (hspv j), ?_, ?_, ?_, ?_⟩
        · show RegHolds regs₁₀ (yR j) ((V (bOf r)).val (chartSet regs₁₀ (bk j).1) / u r)
          rw [hbkset, (hbk j).2.2, mul_div_cancel_right₀ _ (hu0 r).ne']
          exact (hy j).mono hp010
        · show (V (bOf r)).val (intervalSet regs₁₀ CS (startPos CS) (sp j)) =
            (V (bOf r)).val (chartSet regs₁₀ (bk j).1)
          rw [intervalSet_startPos, hspset, (hsp j).2.2, hbkset, (hbk j).2.2]
        · show RegHolds regs₁₀ (bN i j) ((V (bOf i)).val (chartSet regs₁₀ (bk j).1) / u i)
          rw [hbkset]; exact (hbN i j).mono (hp₉.trans hp₁₀)
        · show RegHolds regs₁₀ (sN i j)
            ((V (bOf i)).val (intervalSet regs₁₀ CS (startPos CS) (sp j)) / u i)
          rw [intervalSet_startPos, hspset]; exact hsN i j
    have hcne : ∀ i, backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i ≠ [] := fun i h => by
      have := length_backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i
      rw [h, List.length_nil] at this
      omega
    have hz₁₀ := hz₄.mono (hp₅.trans (hp₇.trans (hp₈.trans (hp₉.trans hp₁₀))))
    -- The new witnesses.
    refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := 3 * (2 * k) + 2 * k + 2 * k * 1)
        (fun i (o : Option (WitRec n × Reg)) regsX => regs₁₀ <+: regsX ∧ ∃ w a, o = some (w, a) ∧
          w ∈ backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i ∧
          RegHolds regsX a (w.toW regs₁₀).disc ∧
          ∀ w' ∈ backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i,
            (w'.toW regs₁₀).disc ≤ (w.toW regs₁₀).disc)
        (fun _ _ _ _ hp h => ⟨h.1.trans hp, by
          obtain ⟨w, a, h1, h2, h3, h4⟩ := h.2; exact ⟨w, a, h1, h2, h3.mono hp, h4⟩⟩)
        fun i regsX hpX => ?_) (by omega) (by omega) fun nw regs₁₁ hp₁₁ hnw => ?_
    · have hspec := newWitM_spec (V := V) (hz₁₀.mono hpX)
        (backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i)
        (fun w hw => ⟨lt_length_of_isPrefix hpX (hcandOK i w hw).v₁_reg.1,
          lt_length_of_isPrefix hpX (hcandOK i w hw).v₂_reg.1⟩) (hcne i)
      rw [length_backupCands] at hspec
      refine hspec.weaken fun o regs' _ ⟨hp'', w, a, h1, h2, h3, h4⟩ => ⟨hpX.trans hp'', w, a, h1,
        h2, ?_, fun w' hw' => ?_⟩
      · rw [← (hcandOK i w h2).toW_of_isPrefix hpX]; exact h3
      · rw [← (hcandOK i w h2).toW_of_isPrefix hpX, ← (hcandOK i w' hw').toW_of_isPrefix hpX]
        exact h4 w' hw'
    choose wN aN hnwE hwmem haN hmax using fun i => (hnw i).2
    have hp011 := hp010.trans hp₁₁
    -- The updated caps.
    refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := 1)
        (fun i rr regsX => RegHolds regsX rr (max (Currency.discCap ((W i).map (WitRec.toW regs)))
          ((wN i).toW regs₁₀).disc))
        (fun _ _ _ _ hp h => h.mono hp) fun i regsX hpX => ?_) (by omega) (by omega)
      fun D' regs₁₂ hp₁₂ hD' => ?_
    · rw [hnwE i]
      simp only [Option.map_some, Option.getD_some]
      have h1 := (hD i).mono (hp₇.trans (hp₈.trans (hp₉.trans (hp₁₀.trans (hp₁₁.trans hpX)))))
      have h2 := (haN i).mono hpX
      exact (emitMax_spec h1.1 h2.1).weaken fun out regs' _ ⟨ho, hov⟩ => ⟨ho, by
        rw [hov, h1.2, h2.2]⟩
    have hp012 := hp011.trans hp₁₂
    have hcap₁₂ := hcap₅.mono (hp₇.trans (hp₈.trans (hp₉.trans (hp₁₀.trans (hp₁₁.trans hp₁₂)))))
    refine ProgSpec.bind_sub (findFirstM_spec (c := 1) (P := fun i =>
        evalReg regs₁₂ capR' < evalReg regs₁₂ (D' i)) (List.finRange k) fun i _ =>
          (emitLt_spec hcap₁₂.1 (hD' i).1).weaken fun _ _ _ h => ⟨h.1, h.2.1⟩) (Nat.zero_le _)
      (by rw [List.length_finRange]; omega) fun bad' regs₁₃ _ ⟨hr₁₃, hnone', hsome'⟩ => ?_
    subst regs₁₃
    rw [List.length_finRange]
    have hp₁₀₁₂ := hp₁₁.trans hp₁₂
    have hnewOK : ∀ i, WitOK regs₁₂ V B CT CS bOf r u i (wN i) := fun i =>
      (hcandOK i (wN i) (hwmem i)).mono (hCT.of_isPrefix hp010) hCS₁₀ hp₁₀₁₂
    have hWOK : ∀ i, ∀ w ∈ W i, WitOK regs₁₂ V B CT CS bOf r u i w := fun i w hw =>
      (hW i w hw).mono hCT hCS hp012
    have hWtoW : ∀ i, (W i).map (WitRec.toW regs₁₂) = (W i).map (WitRec.toW regs) := fun i =>
      List.map_congr_left fun w hw => (hW i w hw).toW_of_isPrefix hp012
    have hnewtoW : ∀ i, (wN i).toW regs₁₂ = (wN i).toW regs₁₀ := fun i =>
      (hcandOK i (wN i) (hwmem i)).toW_of_isPrefix hp₁₀₁₂
    cases bad' with
    | some i =>
      -- The new witness of row `i` is too large: split on one of its pieces.
      obtain ⟨-, hlt⟩ := hsome' i rfl
      rw [hcap₁₂.2, (hD' i).2] at hlt
      have hlt' : capR k < ((wN i).toW regs₁₂).disc := by
        rw [hnewtoW]
        rcases lt_max_iff.mp hlt with h | h
        · exact absurd h (not_lt.mpr (hDle i))
        · exact h
      dsimp only
      rw [hnwE i]
      simp only [Option.toList_some]
      have hok : ∀ d ∈ ds i ++ [(wN i, aN i)], WitOK regs₁₂ V B CT CS bOf r u i d.1 := by
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact (hdsW i d hd).mono hCT₅ hCS₅ (hp₇.trans (hp₈.trans (hp₉.trans
            (hp₁₀.trans hp₁₀₁₂))))
        · rw [List.mem_singleton] at hd; subst hd; exact hnewOK i
      have hdsv' : ∀ d ∈ ds i ++ [(wN i, aN i)], RegHolds regs₁₂ d.2 (d.1.toW regs₁₂).disc := by
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · have hp5₁₂ : regs₅ <+: regs₁₂ := hp₇.trans (hp₈.trans (hp₉.trans (hp₁₀.trans hp₁₀₁₂)))
          rw [(hdsW i d hd).toW_of_isPrefix hp5₁₂]
          exact (hdsv i d hd).mono hp5₁₂
        · rw [List.mem_singleton] at hd; subst hd
          rw [hnewtoW]; exact (haN i).mono hp₁₂
      have hoff := offendingM_spec (V := V) (hCT.of_isPrefix hp012) (hCS.of_isPrefix hp012)
        (i := i) hcap₁₂ (((hhalf.mono hp₄).mono hp₅).mono (hp₇.trans (hp₈.trans (hp₉.trans
          (hp₁₀.trans hp₁₀₁₂))))) (hz₁₀.mono hp₁₀₁₂) hok hdsv'
      refine ProgSpec.bind_sub hoff (Nat.zero_le _) (by
        have := hdslen i; simp only [List.length_append, List.length_singleton]; omega)
        fun o regs₁₄ hp₁₄ ⟨_, ho⟩ => ?_
      obtain ⟨p, rfl, hpost⟩ := ho ⟨(wN i, aN i), List.mem_append_right _ List.mem_cons_self, hlt'⟩
      exact ProgSpec.pure_le hpost
    | none =>
      have hD'le : ∀ i, evalReg regs₁₂ (D' i) ≤ capR k := fun i => by
        have := hnone' rfl i (List.mem_finRange i)
        rw [hcap₁₂.2] at this
        exact not_lt.mp this
      refine ProgSpec.pure_le ?_
      show CapOkPost regs V B CT CS bOf r u W y pay BC ⟨D', fun j => (bk j).1, fun j => (bk j).2, sp,
        bN, sN, fun i => ((nw i).map Prod.fst).getD (defaultWit zeroR)⟩ regs₁₂
      have hnewW : ∀ i, ((nw i).map Prod.fst).getD (defaultWit zeroR) = wN i := fun i => by
        rw [hnwE i]; rfl
      have hp7₁₂ : regs₇ <+: regs₁₂ := hp₈.trans (hp₉.trans (hp₁₀.trans hp₁₀₁₂))
      have hp9₁₂ : regs₉ <+: regs₁₂ := hp₁₀.trans hp₁₀₁₂
      have hDv : ∀ i, evalReg regs₁₂ (D' i) = max (Currency.discCap ((W i).map (WitRec.toW regs)))
          ((wN i).toW regs₁₀).disc := fun i => (hD' i).2
      have hclose : ∀ i, ∀ w ∈ backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i,
          (w.toW regs₁₀).disc ≤ evalReg regs₁₂ (D' i) := fun i w hw => by
        rw [hDv]; exact (hmax i w hw).trans (le_max_right _ _)
      refine
        { D_reg := fun i => ⟨(hD' i).1, ?_⟩
          D_le := hD'le
          wit_ok := fun i w hw => ?_
          backup_cut := fun j => (hbk j).2.1.mono (hBC j) hp7₁₂
          backup_ref := fun j => by
            show (V (bOf r)).val (chartSet regs₁₂ (bk j).1) = y j * u r
            rw [(hbk j).2.1.left_valid.chartSet_of_isPrefix hp7₁₂]; exact (hbk j).2.2
          spare_valid := fun j => (hsp j).2.1.of_isPrefix hCS₉ hp9₁₂
          spare_ref := fun j => by
            show (V (bOf r)).val (prefixSet regs₁₂ CS (sp j)) = y j * u r
            rw [hCS₉.prefixSet_of_isPrefix (hsp j).2.1 hp9₁₂]; exact (hsp j).2.2
          bN_reg := fun i j => by
            show RegHolds regs₁₂ (bN i j) ((V (bOf i)).val (chartSet regs₁₂ (bk j).1) / u i)
            rw [(hbk j).2.1.left_valid.chartSet_of_isPrefix hp7₁₂]
            exact (hbN i j).mono (hp₉.trans hp9₁₂)
          sN_reg := fun i j => by
            show RegHolds regs₁₂ (sN i j) ((V (bOf i)).val (prefixSet regs₁₂ CS (sp j)) / u i)
            rw [hCS₉.prefixSet_of_isPrefix (hsp j).2.1 hp9₁₂]
            exact (hsN i j).mono hp₁₀₁₂
          pay_close := fun i j => ?_
          backup_close := fun i j => ?_ }
      · show evalReg regs₁₂ (D' i) = Currency.discCap
          ((W i ++ [((nw i).map Prod.fst).getD (defaultWit zeroR)]).map (WitRec.toW regs₁₂))
        rw [hnewW, List.map_append, List.map_singleton, discCap_append_singleton, hWtoW, hnewtoW,
          hDv]
      · change w ∈ W i ++ [((nw i).map Prod.fst).getD (defaultWit zeroR)] at hw
        rw [hnewW] at hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hWOK i w hw
        · rw [List.mem_singleton] at hw; subst hw; exact hnewOK i
      · have h := hclose i _ (pay_mem_backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i j)
        simp only [WitRec.toW, Currency.Witness.disc] at h
        rw [((hpayN i j).mono hp010).2, ← hpayset] at h
        show |(V (bOf i)).val (chartSet regs₁₂ (pay j)) / u i - evalReg regs₁₂ (sN i j)| ≤
          evalReg regs₁₂ (D' i)
        rw [(hpay j).chartSet_of_isPrefix hp012, ← hpayset,
          evalReg_of_isPrefix hp₁₀₁₂ (hsN i j).1]
        exact h
      · have h := hclose i _ (bk_mem_backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i j)
        simp only [WitRec.toW, Currency.Witness.disc] at h
        show |evalReg regs₁₂ (bN i j) - evalReg regs₁₂ (sN i j)| ≤ evalReg regs₁₂ (D' i)
        rw [evalReg_of_isPrefix hp₁₀₁₂ ((hbN i j).mono (hp₉.trans hp₁₀)).1,
          evalReg_of_isPrefix hp₁₀₁₂ (hsN i j).1]
        exact h

/-- **The scaled cap fits** (line 627): `K D_i ≤ F N⁻⁵⁰` (`Currency.discCap_small`). -/
theorem CapOkPost.scaled (hk : 2 ≤ k) {regs regs' : List ℝ} {B : Finset (Fin n)}
    {CT CS : Chart n} {bOf : Fin k → Fin n} {r : Fin k} {u : Fin k → ℝ}
    {W : Fin k → List (WitRec n)} {y : Fin k → ℝ} {pay BC : Fin k → Chart n} {res : CapOk n k}
    (h : CapOkPost regs V B CT CS bOf r u W y pay BC res regs') (i : Fin k) :
    Currency.K_scale k * evalReg regs' (res.D i) ≤
      Currency.F_cap k * (Currency.N_slots k : ℝ)⁻¹ ^ 50 := by
  have hle := h.D_le i
  rw [(h.D_reg i).2, capR_eq] at hle
  rw [(h.D_reg i).2]
  exact (Currency.discCap_small hk hle).1

end Cap

/-! ## Switching a payment to its backup (lines 633–636) -/

/-- **The backup switch**: the paid table with the single payment `j` switched to its backup. -/
def backupSwitchM {k : ℕ} (TBaseR payN bN : Fin k → Fin k → Reg) (j : Fin k) :
    ProgM n (Fin k → Fin k → Reg) :=
  tabulateM k fun i => tabulateM k fun ℓ => do
    let a ← emitAdd (TBaseR i ℓ) (Function.update (payN i) j (bN i j) (Currency.prevL ℓ))
    emitSub a (Function.update (payN i) j (bN i j) ℓ)

section BackupSwitch

variable {k : ℕ}

theorem backupSwitchM_spec {regs : List ℝ} {TBaseR payN bN : Fin k → Fin k → Reg}
    {base payV bV : Fin k → Fin k → ℝ} (hT : ∀ i ℓ, RegHolds regs (TBaseR i ℓ) (base i ℓ))
    (hp : ∀ i ℓ, RegHolds regs (payN i ℓ) (payV i ℓ)) (hb : ∀ i ℓ, RegHolds regs (bN i ℓ) (bV i ℓ))
    (j : Fin k) :
    ProgSpec (backupSwitchM TBaseR payN bN j) V regs 0 (k * (k * 2)) fun out regs' =>
      ∀ i ℓ, RegHolds regs' (out i ℓ)
        (Currency.payRow (base i) (Function.update (payV i) j (bV i j)) ℓ) := by
  have hupd : ∀ (regsX : List ℝ), regs <+: regsX → ∀ i m,
      RegHolds regsX (Function.update (payN i) j (bN i j) m)
        (Function.update (payV i) j (bV i j) m) := fun regsX hpX i m => by
    by_cases hm : m = j
    · subst hm; simp only [Function.update_self]; exact (hb i m).mono hpX
    · simp only [Function.update_of_ne hm]; exact (hp i m).mono hpX
  refine tabulateM_specQ (q := 0) (op := k * 2)
    (fun i (f : Fin k → Reg) regsX => ∀ ℓ, RegHolds regsX (f ℓ)
      (Currency.payRow (base i) (Function.update (payV i) j (bV i j)) ℓ))
    (fun _ _ _ _ hpr h ℓ => (h ℓ).mono hpr) fun i regsX hpX => ?_
  refine tabulateM_specQ (q := 0) (op := 2) (fun ℓ rr regsY => RegHolds regsY rr
    (Currency.payRow (base i) (Function.update (payV i) j (bV i j)) ℓ))
    (fun _ _ _ _ hpr h => h.mono hpr) fun ℓ regsY hpY => ?_
  have hpXY := hpX.trans hpY
  have h₁ := hupd regsY hpXY i (Currency.prevL ℓ)
  refine ProgSpec.bind_sub (emitAdd_spec ((hT i ℓ).mono hpXY).1 h₁.1) le_rfl (by omega)
    fun a regsZ hpZ ⟨ha, hav⟩ => ?_
  have h₂ := hupd regsZ (hpXY.trans hpZ) i ℓ
  refine (emitSub_spec ha h₂.1).mono le_rfl (by omega) fun out regs' _ ⟨ho, hov⟩ => ⟨ho, ?_⟩
  rw [hov, hav, h₂.2, h₁.2, ((hT i ℓ).mono hpXY).2]
  rfl

/-- **The backup switch changes every comparison and every shortfall by at most `4 D_i`**
(lines 633–636). When the witness cap passes, switching payment `j` alone to its backup changes
every label of row `i` by at most `2 D_i`, every comparison by at most `4 D_i`
(`Currency.backup_switch`), and every shortfall by at most `4 D_i`
(`Currency.backup_switch_shortfall`). -/
theorem CapOkPost.backup_switch (hk : 2 ≤ k) {regs regs' : List ℝ} {B : Finset (Fin n)}
    {CT CS : Chart n} {bOf : Fin k → Fin n} {r : Fin k} {u : Fin k → ℝ}
    {W : Fin k → List (WitRec n)} {y : Fin k → ℝ} {pay BC : Fin k → Chart n} {res : CapOk n k}
    (h : CapOkPost regs V B CT CS bOf r u W y pay BC res regs') (base : Fin k → Fin k → ℝ)
    (i j : Fin k) :
    let payV : Fin k → ℝ := fun ℓ => (V (bOf i)).val (chartSet regs' (pay ℓ)) / u i
    let vB := evalReg regs' (res.bN i j)
    let D := evalReg regs' (res.D i)
    (∀ ℓ, |Currency.payRow (base i) (Function.update payV j vB) ℓ -
      Currency.payRow (base i) payV ℓ| ≤ 2 * D) ∧
    (∀ ℓ ℓ', |(Currency.payRow (base i) (Function.update payV j vB) ℓ -
        Currency.payRow (base i) (Function.update payV j vB) ℓ') -
      (Currency.payRow (base i) payV ℓ - Currency.payRow (base i) payV ℓ')| ≤ 4 * D) ∧
    ∀ (O : Fin k → Prop) (m : Fin k), O m →
      |(Currency.openMax O (Currency.payRow (base i) (Function.update payV j vB)) -
          Currency.payRow (base i) (Function.update payV j vB) m) -
        (Currency.openMax O (Currency.payRow (base i) payV) - Currency.payRow (base i) payV m)|
        ≤ 4 * D := by
  intro payV vB D
  have hP : |payV j - evalReg regs' (res.sN i j)| ≤ D := h.pay_close i j
  have hB : |vB - evalReg regs' (res.sN i j)| ≤ D := h.backup_close i j
  have hsw := Currency.backup_switch hk (base i) payV j hP hB
  exact ⟨hsw.2.2.2.2.1, hsw.2.2.2.2.2, fun O m hm =>
    Currency.backup_switch_shortfall hk (base i) payV j hP hB O hm⟩

end BackupSwitch

/-! ## Budgets: `O(k²)` queries and `O(k⁴)` operations

With at most `3 k` targets per row, at most `(k + 1)²` recorded witnesses per row, and charts of
length at most `(k + 1)²`, every operation of this file uses `O(k²)` queries and `O(k⁴)`
operations. -/

section Budgets

variable {k : ℕ}

theorem templateQ_le {T : ℕ} (hT : T ≤ 3 * k) : templateQ k T ≤ 11 * (k + 1) ^ 2 := by
  unfold templateQ
  nlinarith [Nat.mul_le_mul_left k (show 2 * T ≤ 6 * k by omega)]

theorem paymentsQ_le : paymentsQ k ≤ (k + 1) ^ 2 := by
  unfold paymentsQ; nlinarith

theorem alignQ_le : alignQ k ≤ 24 * (k + 1) ^ 2 := by
  unfold alignQ; nlinarith

theorem capCheckQ_le : capCheckQ k ≤ 3 * (k + 1) ^ 2 := by
  unfold capCheckQ; nlinarith

theorem templateOps_le {T m : ℕ} (hT : T ≤ 3 * k) (hm : m ≤ (k + 1) ^ 2) :
    templateOps k T m ≤ 200 * (k + 1) ^ 4 := by
  unfold templateOps markStepOps
  have hK : 1 ≤ k + 1 := by omega
  have hk : k ≤ k + 1 := by omega
  have hT' : T ≤ 3 * (k + 1) := by omega
  have e1 : 1 ≤ (k + 1) ^ 4 := Nat.one_le_pow _ _ hK
  have e2 : (k + 1) ^ 2 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right hK (by norm_num)
  have e3 : (k + 1) ^ 3 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right hK (by norm_num)
  have e4 : k + 1 ≤ (k + 1) ^ 4 := by
    calc k + 1 = (k + 1) ^ 1 := (pow_one _).symm
      _ ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right hK (by norm_num)
  have hkT : k * T ≤ 3 * (k + 1) ^ 2 := by
    calc k * T ≤ (k + 1) * (3 * (k + 1)) := Nat.mul_le_mul hk hT'
      _ = 3 * (k + 1) ^ 2 := by ring
  have hkTT : k * T * T ≤ 9 * (k + 1) ^ 3 := by
    calc k * T * T ≤ (k + 1) * (3 * (k + 1)) * (3 * (k + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hk hT') hT'
      _ = 9 * (k + 1) ^ 3 := by ring
  have hkm : k * m ≤ (k + 1) ^ 3 := by
    calc k * m ≤ (k + 1) * (k + 1) ^ 2 := Nat.mul_le_mul hk hm
      _ = (k + 1) ^ 3 := by ring
  have hkTm : k * T * m ≤ 3 * (k + 1) ^ 4 := by
    calc k * T * m ≤ (k + 1) * (3 * (k + 1)) * (k + 1) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hk hT') hm
      _ = 3 * (k + 1) ^ 4 := by ring
  have hexp : 2 * (6 * m + 10) + 2 * (k * (m + 3)) + 3 * k + 20 +
      k * (T + T * (2 * (T + 1) + 7 * m + 20)) =
      12 * m + 40 + 2 * (k * m) + 9 * k + 23 * (k * T) + 2 * (k * T * T) + 7 * (k * T * m) := by
    ring
  rw [hexp]
  omega

theorem paymentsOps_le {mP : ℕ} (hm : mP ≤ (k + 1) ^ 2) :
    paymentsOps k mP ≤ 100 * (k + 1) ^ 4 := by
  unfold paymentsOps transfersOps C_match
  have hK : 1 ≤ k + 1 := by omega
  nlinarith [hm, hK, Nat.mul_le_mul_left k hm, Nat.mul_le_mul_left (k * k) hm]

theorem alignOps_le {m : ℕ} (hm : m ≤ (k + 1) ^ 2) : alignOps k m ≤ 600 * (k + 1) ^ 4 := by
  unfold alignOps markStepOps
  have hK : 1 ≤ k + 1 := by omega
  have hk : k ≤ k + 1 := by omega
  have e1 : 1 ≤ (k + 1) ^ 4 := Nat.one_le_pow _ _ hK
  have e2 : (k + 1) ^ 2 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right hK (by norm_num)
  have e4 : k + 1 ≤ (k + 1) ^ 4 := by
    calc k + 1 = (k + 1) ^ 1 := (pow_one _).symm
      _ ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right hK (by norm_num)
  have hkm : k * m ≤ (k + 1) ^ 4 := by
    calc k * m ≤ (k + 1) * (k + 1) ^ 2 := Nat.mul_le_mul hk hm
      _ = (k + 1) ^ 3 := by ring
      _ ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right hK (by norm_num)
  have hexp : 100 + 10 * (2 * 10 + 7 * m + 20) + k * (2 * m + 6) + k * (2 * m + 6) =
      500 + 70 * m + 4 * (k * m) + 12 * k := by ring
  rw [hexp]
  omega

theorem capCheckOps_le {nW mB mS : ℕ} (hn : nW ≤ (k + 1) ^ 2) (hb : mB ≤ (k + 1) ^ 2)
    (hs : mS ≤ (k + 1) ^ 2) : capCheckOps k nW mB mS ≤ 100 * (k + 1) ^ 4 := by
  unfold capCheckOps
  have hK : 1 ≤ k + 1 := by omega
  nlinarith [hn, hb, hs, hK, Nat.mul_le_mul_left k hn, Nat.mul_le_mul_left k hb,
    Nat.mul_le_mul_left k hs, Nat.mul_le_mul_left (k * k) hb, Nat.mul_le_mul_left (k * k) hs]

end Budgets

end LeanAlmostCubic.Section4
