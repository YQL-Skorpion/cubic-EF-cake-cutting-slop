import LeanAlmostCubic.ProgM
import LeanAlmostCubic.ProgSortMedian
import LeanAlmostCubic.Section1.MatchingProg
import LeanAlmostCubic.Section1.ChartsProg
import LeanAlmostCubic.Section3.ElementaryAndZ
import LeanAlmostCubic.Section4.SplitsAndPayMath

/-!
# Section 4.1 as programs: splitting the group or paying the slacks

This file runs the four operations of Section 4.1 of `good_docs/near_cubic.tex` (lines 458–499,
PDF pp. 8–9) inside `ProgM n`, and proves with `ProgSpec` what each one returns and what it
costs. The numerical facts come from `SplitsAndPayMath.lean`. The `k` members of the group are
the buyers `buyer i`, and they read every chart (`grpSet buyer`).

* `DivPlanInput` and `DivPlanInput.Valid`: what a division of Section 2 receives from a program,
  namely recorded cells that partition the bank, rate registers, registers that hold `S` and
  `β`, and a `MeasuredSplit` in units of the bank.
* `buildMeasuredSplitPlanM`: the measured split at a largest gap. The program reads every
  buyer's value of `T` in units of the bank, sorts the values with `sortRegsByM`, cuts at the
  midpoint of a largest consecutive gap (`gapCutM`), and computes the rates on `T` and on the
  rest of the bank, `S = 3s/4`, the range `D` of the values, and `β = s D / (1000 k^2)`
  (`buildMeasuredSplitPlanM_spec`). The scan picks the first largest gap in sorted order, so
  `measuredSplit_of_cut` restates `measuredSplit_of_gap` for any cut that keeps every value at
  least `d / (2 (k - 1))` away from it.
* `buildEntryMeasuredSplitOnUM`: the same split on a part of the entry bank, with a
  maximum-weight open matching of the entry table and its least credits, so that `E = 0`,
  `s ≥ 3/4`, and `β ≥ N^{-5100}` for a range at least `N^{-5001}`.
* `buildNullSeparationPlanM`: the credits alone as constant rates, with one initial group and
  `β = s/2`.
* `checkAndSplitNonElementaryM`: reachability in the digraph contracted along the entry matching
  decides whether the open graph is elementary (`reachFrom`, `isElementary_of_sinkStart_none`,
  `sink_of_sinkStart_some`). Otherwise the program splits the group into a sink and its
  complement with `β = N^{-5}`.
* The companion specs `*_cells_len` of the four constructors also count the segments of the
  cells. The two cells of a measured split are `T` and `R`, with `|T| + |R|` segments, and the one
  cell of the null separation and of the sink split is the bank chart itself.
* `payTheSlacksM`: the reference buyer cuts the grants with `cutAndSplitChartM`, using at most
  `k (k + 1)` queries, and every buyer reads every piece. The program then undoes the grants and
  splits the bank at an offending piece, or it retires the marks (`PayPost`). The program
  `payCoreM` leaves the outcome to the caller, and `payCoreM_spec` proves both
  `payTheSlacksM_spec` and `payTheSlacksChartM_spec`.
* `payTheSlacksChartM`: the same program on a `ChartStageState`, whose labels are charts. On
  retirement each label chart gets its grant appended as a chart, and `ChartRetired` records that
  the new label charts are valid charts for the group, pairwise disjoint and disjoint from the new
  bank, that together with the new bank they cover the old bank, and that the charts have at most
  `2k` more segments in total. After a split, the two cells have at most `2k` more segments than
  the bank.

Large powers `N^{-e}` are written `nInvPow k e`, which is irreducible. On this toolchain,
elaborating an application to a hypothesis about `x ^ 5001` for a real `x` exceeds the maximum
recursion depth.
-/

namespace LeanAlmostCubic.Section4

open Section1 (Chart ChartValid chartSet chartSegs RegHolds tabulateM tabulateM_spec progSpec_bind0
  foldlM_sim totalChartValM totalChartValM_spec)

variable {n k : ℕ}

/-! ### The input of a division, as returned by a program -/

/-- The buyers `buyer i` of the `k` members of the group, who read every chart of the stage. -/
def grpSet (buyer : Fin k → Fin n) : Finset (Fin n) := Finset.univ.image buyer

lemma mem_grpSet (buyer : Fin k → Fin n) (i : Fin k) : buyer i ∈ grpSet buyer :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma card_grpSet_le (buyer : Fin k → Fin n) : (grpSet buyer).card ≤ k := by
  unfold grpSet
  simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := buyer)

/-- Buyer `i`'s value of `X` in units of the bank. -/
noncomputable def unitVal (V : Fin n → CakeValuation) (buyer : Fin k → Fin n) (bank : Set ℝ)
    (X : Set ℝ) (i : Fin k) : ℝ :=
  (V (buyer i)).val X / (V (buyer i)).val bank

/-- The input of a division of Section 2, as a program returns it: `c` recorded cells of the bank,
a register for the rate of every label on every cell, registers for the unspent rate `S` and the
margin `β`, the positive buyers, the side of every buyer, and the matching. -/
structure DivPlanInput (n k c : ℕ) where
  cells : Fin c → Chart n
  rateReg : Fin c → Fin k → Reg
  SReg : Reg
  betaReg : Reg
  pos : Finset (Fin k)
  side : Fin k → Bool
  M : Equiv.Perm (Fin k)

/-- A plan is valid for the bank: its cells are valid charts for the group that partition the
bank, its registers hold the rates, `S` and `β`, and the plan is a measured split
(`MeasuredSplit`) for the open graph `G` and the values `pre` before the division, in units of
the bank. -/
structure DivPlanInput.Valid {c : ℕ} (regs : List ℝ) (V : Fin n → CakeValuation)
    (buyer : Fin k → Fin n) (bank : Set ℝ) (G : Fin k → Fin k → Prop)
    (pre : Fin k → Fin k → ℝ) (plan : DivPlanInput n k c) (S β : ℝ) : Prop where
  cells_valid : ∀ a, ChartValid regs V (grpSet buyer) (plan.cells a)
  cells_disjoint : ∀ a b, a ≠ b →
    Disjoint (chartSet regs (plan.cells a)) (chartSet regs (plan.cells b))
  cells_cover : ∀ x, x ∈ bank ↔ ∃ a, x ∈ chartSet regs (plan.cells a)
  rate_lt : ∀ a ℓ, plan.rateReg a ℓ < regs.length
  S_holds : RegHolds regs plan.SReg S
  beta_holds : RegHolds regs plan.betaReg β
  split : MeasuredSplit G plan.M plan.pos plan.side pre
    (fun i a => unitVal V buyer bank (chartSet regs (plan.cells a)) i)
    (fun a ℓ => evalReg regs (plan.rateReg a ℓ)) S β

/-- A measured split depends on the cell values only for positive buyers, on the rates only
through their values, and on the groups only through which buyers share a group. -/
theorem MeasuredSplit.congr {c : ℕ} {ι₁ ι₂ : Type*} {G : Fin k → Fin k → Prop}
    {M : Equiv.Perm (Fin k)} {pos : Finset (Fin k)} {grp₁ : Fin k → ι₁} {grp₂ : Fin k → ι₂}
    {pre : Fin k → Fin k → ℝ} {w₁ w₂ : Fin k → Fin c → ℝ} {rate₁ rate₂ : Fin c → Fin k → ℝ}
    {S β : ℝ} (h : MeasuredSplit G M pos grp₁ pre w₁ rate₁ S β)
    (hgrp : ∀ a b, grp₂ a = grp₂ b ↔ grp₁ a = grp₁ b)
    (hw : ∀ i ∈ pos, ∀ a, w₂ i a = w₁ i a) (hrate : ∀ a ℓ, rate₂ a ℓ = rate₁ a ℓ) :
    MeasuredSplit G M pos grp₂ pre w₂ rate₂ S β := by
  obtain rfl : rate₂ = rate₁ := funext fun a => funext (hrate a)
  have hpv : ∀ i ∈ pos, ∀ j, plannedVal pre w₂ rate₂ i j = plannedVal pre w₁ rate₂ i j := by
    intro i hi j
    unfold plannedVal
    rw [Finset.sum_congr rfl fun a _ => by rw [hw i hi a]]
  refine ⟨fun i hi a => (hw i hi a).symm ▸ h.cell_nonneg i hi a,
    fun i hi => by rw [Finset.sum_congr rfl fun a _ => hw i hi a]; exact h.cell_sum i hi,
    h.rate_nonneg, h.unspent, h.beta_pos, h.beta_le, ?_, ?_, h.null_fav, ?_⟩
  · intro i hi j hG hg
    rw [hpv i hi, hpv i hi]
    exact h.within i hi j hG ((hgrp _ _).mp hg)
  · intro i hi j hG hg
    rw [hpv i hi, hpv i hi]
    exact h.across i hi j hG fun h' => hg ((hgrp _ _).mpr h')
  · obtain ⟨i, hi, i', hi'⟩ := h.two_groups
    refine ⟨i, hi, i', hi'.imp id fun h' => ⟨h'.1, fun e => h'.2 ((hgrp _ _).mp e)⟩⟩

/-- **Splitting the group at any cut.** This generalizes `measuredSplit_of_gap` from the midpoint
of the lowest largest gap to any cut `m` with high side `H` such that every value lies at least
`d / (2 (k - 1))` away from `m`. The proof assembles the items of Section 4.1 in the same way. -/
theorem measuredSplit_of_cut (hk : 2 ≤ k) (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k))
    (vT : Fin k → ℝ) (hv : ∀ i, 0 ≤ vT i ∧ vT i ≤ 1) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {m : ℝ} (hm : 0 ≤ m ∧ m ≤ 1) (H : Finset (Fin k)) (hH0 : 0 < H.card) (hHk : H.card < k)
    (hHi : ∀ i ∈ H, d / (2 * ((k : ℝ) - 1)) ≤ vT i - m)
    (hLo : ∀ i ∉ H, d / (2 * ((k : ℝ) - 1)) ≤ m - vT i)
    (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j) {s : ℝ} (hsdef : s = 1 - ∑ j, p j) (hs : 0 < s)
    (pre : Fin k → Fin k → ℝ) {E : ℝ}
    (hE : ∀ i j, G i j → (pre i j + p j) - (pre i (M i) + p (M i)) ≤ E)
    (hEτ : E ≤ tau k * (s * d / (1000 * (k : ℝ) ^ 2))) :
    MeasuredSplit G M Finset.univ (fun i => decide (i ∈ H)) pre (splitW vT)
      (splitRates M p s m H) (3 * s / 4) (s * d / (1000 * (k : ℝ) ^ 2)) := by
  have hk0 : 0 < k := by omega
  obtain ⟨hβS, hβ4⟩ := split_beta (by omega) hs.le hd.le hd1 hEτ
  refine ⟨?_, ?_, ?_, ?_, ?_, hβS, ?_, ?_, ?_, ?_⟩
  · intro i _ c
    fin_cases c
    · exact (hv i).1
    · show (0 : ℝ) ≤ 1 - vT i; linarith [(hv i).2]
  · intro i _
    simp [splitW, Fin.sum_univ_two]
  · intro c ℓ
    fin_cases c
    · exact splitRate_nonneg M p hp hs.le hm _ (Or.inr rfl) ℓ
    · exact splitRate_nonneg M p hp hs.le hm _ (Or.inl rfl) ℓ
  · intro c
    fin_cases c
    · show ∑ ℓ, splitRate M p s m H 1 ℓ = 1 - 3 * s / 4
      exact splitRate_sum M hk0 p hsdef _ _ _
    · show ∑ ℓ, splitRate M p s m H 0 ℓ = 1 - 3 * s / 4
      exact splitRate_sum M hk0 p hsdef _ _ _
  · positivity
  · intro i _ j hG hgrp
    have hside : i ∈ H ↔ M.symm j ∈ H := (decide_eq_decide.mp hgrp).symm
    have h := split_within M p s m H vT pre (E := E) i (M.symm j) hside
      (by rw [Equiv.apply_symm_apply]; exact hE i j hG)
    rw [Equiv.apply_symm_apply] at h
    linarith
  · intro i _ j hG hgrp
    have hside : ¬ (i ∈ H ↔ M.symm j ∈ H) := fun h => hgrp (decide_eq_decide.mpr h.symm)
    have h := split_across M p hs.le m H vT pre (E := E) hHi hLo i (M.symm j) hside
      (by rw [Equiv.apply_symm_apply]; exact hE i j hG)
    rw [Equiv.apply_symm_apply] at h
    have hg := split_gain_ge hk hs.le hd.le
    linarith
  · intro i hi; exact absurd (Finset.mem_univ i) hi
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp hH0
    obtain ⟨i', hi'⟩ : ∃ i', i' ∉ H := by
      by_contra hcon
      push Not at hcon
      have : H = Finset.univ := Finset.eq_univ_iff_forall.mpr hcon
      rw [this, Finset.card_univ, Fintype.card_fin] at hHk
      exact lt_irrefl _ hHk
    refine ⟨i, Finset.mem_univ _, i', Or.inr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [hi, hi']

/-! ### Small programs -/

section Helpers

variable {V : Fin n → CakeValuation}

/-- The unspent rate `1 - ∑_j p_j` of the credits held in `pR`. -/
def unspentM (pR : Fin k → Reg) : ProgM n Reg := do
  let one ← emitConst 1
  (List.finRange k).foldlM (fun acc j => emitSub acc (pR j)) one

lemma foldl_sub_eq_sub_sum {α : Type*} (g : α → ℝ) :
    ∀ (l : List α) (a : ℝ), l.foldl (fun a x => a - g x) a = a - (l.map g).sum
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_sub_eq_sub_sum g l, List.map_cons, List.sum_cons]
    ring

theorem unspentM_spec {regs : List ℝ} {pR : Fin k → Reg} (hpR : ∀ j, pR j < regs.length) :
    ProgSpec (unspentM (n := n) pR) V regs 0 (k + 1) fun out regs' =>
      RegHolds regs' out (1 - ∑ j, evalReg regs (pR j)) := by
  unfold unspentM
  refine progSpec_bind0 (emitConst_spec 1) (by omega) fun one regs₁ hp₁ hone => ?_
  have h := foldlM_sim (V := V) (fM := fun acc j => emitSub acc (pR j))
    (f := fun a j => a - evalReg regs (pR j)) (fun accR regs' acc => RegHolds regs' accR acc)
    (opStep := 1) (regs := regs₁) ?_ (List.finRange k) one 1 regs₁ (List.prefix_refl _)
    ⟨hone.1, by rw [hone.2]; simp⟩
  · rw [List.length_finRange, mul_one, show k + 1 - 1 = k by omega] at *
    refine h.weaken fun out regs' _ hout => ?_
    rwa [foldl_sub_eq_sub_sum, ← Fin.sum_univ_def] at hout
  · intro j accR acc regsCur hp hacc
    have hj : pR j < regsCur.length := lt_length_of_isPrefix (hp₁.trans hp) (hpR j)
    refine (emitSub_spec hacc.1 hj).weaken fun out regs' _ hout => ⟨hout.1, ?_⟩
    rw [hout.2, hacc.2, evalReg_of_isPrefix (hp₁.trans hp) (hpR j)]

/-- Buyer `b`'s value of the chart `Tc` in units of the bank `Tc ∪ Rc`, from the recorded
readings. -/
def normValM (Tc Rc : Chart n) (b : Fin n) : ProgM n Reg := do
  let a ← totalChartValM Tc b
  let c ← totalChartValM Rc b
  let tot ← emitAdd a c
  emitDiv a tot

theorem normValM_spec {regs : List ℝ} {B : Finset (Fin n)} {Tc Rc : Chart n}
    (hT : ChartValid regs V B Tc) (hR : ChartValid regs V B Rc)
    (hdisj : Disjoint (chartSet regs Tc) (chartSet regs Rc)) {b : Fin n} (hb : b ∈ B)
    (hpos : 0 < (V b).val (chartSet regs Tc ∪ chartSet regs Rc)) :
    ProgSpec (normValM Tc Rc b) V regs 0 (Tc.length + Rc.length + 4) fun out regs' =>
      RegHolds regs' out ((V b).val (chartSet regs Tc) /
        (V b).val (chartSet regs Tc ∪ chartSet regs Rc)) := by
  unfold normValM
  have hsum : (V b).val (chartSet regs Tc ∪ chartSet regs Rc) =
      (V b).val (chartSet regs Tc) + (V b).val (chartSet regs Rc) :=
    (V b).val_union_disjoint hdisj hR.measurableSet
  refine progSpec_bind0 (totalChartValM_spec hT hb) (by omega) fun a regs₁ hp₁ ha => ?_
  refine progSpec_bind0 (totalChartValM_spec (hR.of_isPrefix hp₁) hb) (by omega)
    fun c regs₂ hp₂ hc => ?_
  have ha₂ : RegHolds regs₂ a ((V b).val (chartSet regs Tc)) :=
    (show RegHolds regs₁ a _ from ha).mono hp₂
  rw [hR.chartSet_of_isPrefix hp₁] at hc
  refine progSpec_bind0 (emitAdd_spec ha₂.1 hc.1) (by omega) fun tot regs₃ hp₃ htot => ?_
  have ha₃ := ha₂.mono hp₃
  have htot' : evalReg regs₃ tot ≠ 0 := by
    rw [htot.2, ha₂.2, hc.2, ← hsum]; exact hpos.ne'
  refine (emitDiv_spec ha₃.1 htot.1 htot').mono le_rfl (by omega) fun out regs₄ _ hout =>
    ⟨hout.1, ?_⟩
  rw [hout.2, ha₃.2, htot.2, ha₂.2, hc.2, hsum]

/-- The first position `t < L` that maximizes `g t`, scanning from position `0`. -/
noncomputable def argmaxPos (g : ℕ → ℝ) (L : ℕ) : ℕ :=
  (List.range L).foldl (fun b t => if g b < g t then t else b) 0

lemma foldl_argmaxPos (g : ℕ → ℝ) : ∀ (l : List ℕ) (b : ℕ),
    g b ≤ g (l.foldl (fun b t => if g b < g t then t else b) b) ∧
    (∀ t ∈ l, g t ≤ g (l.foldl (fun b t => if g b < g t then t else b) b)) ∧
    (l.foldl (fun b t => if g b < g t then t else b) b = b ∨
      l.foldl (fun b t => if g b < g t then t else b) b ∈ l)
  | [], b => by simp
  | t :: l, b => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := foldl_argmaxPos g l (if g b < g t then t else b)
    have hb : g b ≤ g (if g b < g t then t else b) := by split_ifs with h <;> linarith
    have ht : g t ≤ g (if g b < g t then t else b) := by
      split_ifs with h
      · exact le_rfl
      · exact not_lt.mp h
    refine ⟨hb.trans h1, fun t' ht' => ?_, ?_⟩
    · rcases List.mem_cons.mp ht' with rfl | ht'
      · exact ht.trans h1
      · exact h2 t' ht'
    · rcases h3 with h3 | h3
      · rw [h3]
        split_ifs
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h3)

lemma argmaxPos_spec (g : ℕ → ℝ) (L : ℕ) :
    (∀ t < L, g t ≤ g (argmaxPos g L)) ∧ (argmaxPos g L = 0 ∨ argmaxPos g L < L) := by
  obtain ⟨-, h2, h3⟩ := foldl_argmaxPos g (List.range L) 0
  exact ⟨fun t ht => h2 t (List.mem_range.mpr ht), h3.imp id List.mem_range.mp⟩

/-- `argmaxPos` on registers: one comparison per position. -/
def argmaxPosM (gR : ℕ → Reg) (L : ℕ) : ProgM n ℕ :=
  (List.range L).foldlM (fun b t => do
    let c ← emitLt (gR b) (gR t)
    pure (if c then t else b)) 0

theorem argmaxPosM_spec {regs : List ℝ} {gR : ℕ → Reg} (hg : ∀ t, gR t < regs.length) (L : ℕ) :
    ProgSpec (argmaxPosM (n := n) gR L) V regs 0 L fun b _ =>
      b = argmaxPos (fun t => evalReg regs (gR t)) L := by
  unfold argmaxPosM
  have h := foldlM_sim (V := V)
    (fM := fun b t => do
      let c ← emitLt (gR b) (gR t)
      pure (if c then t else b))
    (f := fun b t => if evalReg regs (gR b) < evalReg regs (gR t) then t else b)
    (fun b (_ : List ℝ) b' => b = b') (opStep := 1) (regs := regs) ?_ (List.range L) 0 0 regs
    (List.prefix_refl _) rfl
  · rw [List.length_range, mul_one] at h
    exact h
  · intro t b b' regsCur hp hb
    subst hb
    refine progSpec_bind0 (emitLt_spec (lt_length_of_isPrefix hp (hg b))
      (lt_length_of_isPrefix hp (hg t))) le_rfl fun c regs₁ _ hc => ProgSpec.pure_le ?_
    obtain ⟨rfl, hlt, hge⟩ := hc
    rw [evalReg_of_isPrefix hp (hg b), evalReg_of_isPrefix hp (hg t)] at hlt hge
    cases c
    · simp [not_lt.mpr (hge.mp rfl)]
    · simp [hlt.mp rfl]

end Helpers

/-! ### The largest gap of the sorted values -/

section GapCut

variable {V : Fin n → CakeValuation}

/-- The register at position `t` of a sorted list of tagged registers, or `z` past its end. -/
def posReg (out : List (Fin k × Reg)) (z : Reg) (t : ℕ) : Reg := (out.map Prod.snd).getD t z

/-- The register of the gap after position `t`, or `z` past the last gap. -/
def gapReg (gaps : Fin (k - 1) → Reg) (z : Reg) (t : ℕ) : Reg :=
  if h : t < k - 1 then gaps ⟨t, h⟩ else z

/-- The buyers whose values come after position `best` of the sorted list: the high side. -/
def highSet (out : List (Fin k × Reg)) (best : ℕ) : Finset (Fin k) :=
  ((out.drop (best + 1)).map Prod.fst).toFinset

/-- Sort the values held in `vTR`, and find the position `best` of a largest consecutive gap:
the gap between positions `best` and `best + 1` is at least every other consecutive gap. -/
def gapCutM (vTR : Fin k → Reg) (z : Reg) : ProgM n (ℕ × List (Fin k × Reg)) := do
  let out ← sortRegsByM (List.ofFn fun i => (i, vTR i))
  let gaps ← tabulateM (k - 1) fun t => emitSub (posReg out z (t.val + 1)) (posReg out z t.val)
  let best ← argmaxPosM (gapReg gaps z) (k - 1)
  pure (best, out)

/-- What `gapCutM` establishes for the values `x`: the sorted values sit at the positions
`0, …, k - 1`, the high side lies at or above position `best + 1` and the rest at or below
position `best`, the range of the values is the difference of the last and first positions, and
the gap at `best` is a largest one, so it is at least the range divided by `k - 1`. -/
structure GapCutPost (regs' : List ℝ) (x : Fin k → ℝ) (z : Reg) (best : ℕ)
    (out : List (Fin k × Reg)) : Prop where
  best_lt : best + 1 < k
  pos_lt : ∀ t < k, posReg out z t < regs'.length
  pos_val : ∀ t < k, ∃ i, evalReg regs' (posReg out z t) = x i
  high : ∀ i ∈ highSet out best, evalReg regs' (posReg out z (best + 1)) ≤ x i
  low : ∀ i ∉ highSet out best, x i ≤ evalReg regs' (posReg out z best)
  range : ∀ a b, x b - x a ≤
    evalReg regs' (posReg out z (k - 1)) - evalReg regs' (posReg out z 0)
  gap : evalReg regs' (posReg out z (k - 1)) - evalReg regs' (posReg out z 0) ≤
    ((k : ℝ) - 1) * (evalReg regs' (posReg out z (best + 1)) - evalReg regs' (posReg out z best))
  high_pos : 0 < (highSet out best).card
  high_lt : (highSet out best).card < k

theorem gapCutM_spec (hk : 2 ≤ k) {regs : List ℝ} {vTR : Fin k → Reg}
    (hv : ∀ i, vTR i < regs.length) {z : Reg} (hz : z < regs.length) :
    ProgSpec (gapCutM (n := n) vTR z) V regs 0 (k ^ 2 + 2 * (k - 1)) fun res regs' =>
      GapCutPost regs' (fun i => evalReg regs (vTR i)) z res.1 res.2 := by
  set x : Fin k → ℝ := fun i => evalReg regs (vTR i) with hx
  have hitems : ∀ y ∈ List.ofFn (fun i : Fin k => (i, vTR i)), y.2 < regs.length := by
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact hv i
  unfold gapCutM
  refine progSpec_bind0 ((sortRegsByM_eq _ hitems).mono (op₂ := k ^ 2) le_rfl (by simp)
    fun _ _ _ h => h) (by omega) fun out regs₁ _ ⟨hr₁, hout⟩ => ?_
  subst regs₁
  rw [insertionSort_ofFn_eq] at hout
  set σ := sortIdx regs vTR with hσ
  have hσlen : σ.length = k := sortIdx_length regs vTR
  have hσnd : σ.Nodup := sortIdx_nodup regs vTR
  have hσmem : ∀ i, i ∈ σ := fun i =>
    (sortIdx_perm regs vTR).mem_iff.mpr (List.mem_finRange i)
  have hσsort : σ.Pairwise fun i j => x i ≤ x j := sortIdx_pairwise regs vTR
  have hsnd : out.map Prod.snd = σ.map vTR := by rw [hout, List.map_map]; rfl
  have hfst : ∀ t, (out.drop t).map Prod.fst = σ.drop t := by
    intro t; rw [hout, ← List.map_drop, List.map_map]; exact List.map_id _
  -- The registers at the positions.
  have hposR : ∀ t (ht : t < σ.length), posReg out z t = vTR σ[t] := by
    intro t ht
    rw [posReg, hsnd, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map]
  have hposlt : ∀ t, posReg out z t < regs.length := by
    intro t
    by_cases ht : t < σ.length
    · rw [hposR t ht]; exact hv _
    · rw [posReg, List.getD_eq_default _ _ (by rw [hsnd, List.length_map]; omega)]; exact hz
  set yv : ℕ → ℝ := fun t => evalReg regs (posReg out z t) with hyv
  have hyvσ : ∀ t (ht : t < σ.length), yv t = x σ[t] := by
    intro t ht; simp only [hyv, hx, hposR t ht]
  have hmono : ∀ t t', t ≤ t' → t' < k → yv t ≤ yv t' := by
    intro t t' htt' ht'
    rw [hyvσ t (by omega), hyvσ t' (by omega)]
    rcases htt'.lt_or_eq with h | rfl
    · exact List.pairwise_iff_getElem.mp hσsort t t' (by omega) (by omega) h
    · exact le_rfl
  -- The gaps.
  refine progSpec_bind0 (tabulateM_spec (op := 1)
      (fun (t : Fin (k - 1)) r regs' => RegHolds regs' r (yv (t.val + 1) - yv t.val))
      (fun _ _ _ _ hp h => h.mono hp) fun t regsCur hp => ?_) (by omega)
    fun gaps regs₂ hp₂ hgaps => ?_
  · refine (emitSub_spec (lt_length_of_isPrefix hp (hposlt _))
      (lt_length_of_isPrefix hp (hposlt _))).mono le_rfl le_rfl fun r regs' _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, evalReg_of_isPrefix hp (hposlt _), evalReg_of_isPrefix hp (hposlt _)]
  have hgR : ∀ t, gapReg gaps z t < regs₂.length := by
    intro t
    unfold gapReg
    split_ifs with h
    · exact (hgaps ⟨t, h⟩).1
    · exact lt_length_of_isPrefix hp₂ hz
  refine progSpec_bind0 (argmaxPosM_spec hgR (k - 1)) (by omega)
    fun best regs₃ hp₃ hbest => ProgSpec.pure_le ?_
  set g : ℕ → ℝ := fun t => evalReg regs₂ (gapReg gaps z t) with hg
  have hgt : ∀ t < k - 1, g t = yv (t + 1) - yv t := by
    intro t ht
    simp only [hg, gapReg, dite_eq_left ht]
    exact (hgaps ⟨t, ht⟩).2
  obtain ⟨hmax, hbest'⟩ := argmaxPos_spec g (k - 1)
  rw [← hbest] at hmax hbest'
  have hblt : best + 1 < k := by omega
  have hev : ∀ t, evalReg regs₃ (posReg out z t) = yv t := fun t =>
    evalReg_of_isPrefix (hp₂.trans hp₃) (hposlt t)
  have hH : highSet out best = (σ.drop (best + 1)).toFinset := by rw [highSet, hfst]
  -- Membership in the high side by position.
  have hmemH : ∀ (p : ℕ) (hp : p < σ.length), σ[p] ∈ highSet out best ↔ best + 1 ≤ p := by
    intro p hp
    rw [hH, List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨j, hj, hje⟩
      rw [List.getElem_drop] at hje
      have := (hσnd.getElem_inj_iff).mp hje
      omega
    · intro hle
      refine ⟨p - (best + 1), by rw [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]
      congr 1
      omega
  have hpos : ∀ i, ∃ (p : ℕ) (hp : p < σ.length), σ[p] = i := fun i =>
    List.mem_iff_getElem.mp (hσmem i)
  refine ⟨hblt, fun t _ => lt_length_of_isPrefix (hp₂.trans hp₃) (hposlt t), fun t ht => ?_,
    fun i hi => ?_, fun i hi => ?_, fun a b => ?_, ?_, ?_, ?_⟩
  · exact ⟨σ[t]'(by omega), by rw [hev, hyvσ t (by omega)]⟩
  · obtain ⟨p, hp, rfl⟩ := hpos i
    have := (hmemH p hp).mp hi
    rw [hev, ← hyvσ p hp]
    exact hmono _ _ this (by omega)
  · obtain ⟨p, hp, rfl⟩ := hpos i
    have : p ≤ best := by
      by_contra hcon
      exact hi ((hmemH p hp).mpr (by omega))
    rw [hev, ← hyvσ p hp]
    exact hmono _ _ this (by omega)
  · obtain ⟨pa, hpa, rfl⟩ := hpos a
    obtain ⟨pb, hpb, rfl⟩ := hpos b
    rw [hev, hev, ← hyvσ pa hpa, ← hyvσ pb hpb]
    have := hmono 0 pa (Nat.zero_le _) (by omega)
    have := hmono pb (k - 1) (by omega) (by omega)
    linarith
  · rw [hev, hev, hev, hev]
    have htel := Finset.sum_range_sub yv (k - 1)
    have hle : ∑ t ∈ Finset.range (k - 1), (yv (t + 1) - yv t) ≤
        ∑ _t ∈ Finset.range (k - 1), (yv (best + 1) - yv best) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      rw [← hgt t ht', ← hgt best (by omega)]
      exact hmax t ht'
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hle
    linarith
  · exact Finset.card_pos.mpr ⟨σ[best + 1]'(by omega), (hmemH _ _).mpr le_rfl⟩
  · have h0 : σ[0]'(by omega) ∉ highSet out best := fun h => by
      have := (hmemH 0 (by omega)).mp h
      omega
    calc (highSet out best).card < (Finset.univ : Finset (Fin k)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun h => h0 (h ▸ Finset.mem_univ _)⟩)
      _ = k := by simp

end GapCut

/-! ### The measured split at a largest gap -/

section MeasuredSplitPlan

variable {V : Fin n → CakeValuation}

lemma unitVal_nonneg (buyer : Fin k → Fin n) (bank X : Set ℝ) (i : Fin k) :
    0 ≤ unitVal V buyer bank X i :=
  div_nonneg ((V _).val_nonneg _) ((V _).val_nonneg _)

lemma unitVal_le_one (buyer : Fin k → Fin n) {bank X : Set ℝ} (hX : X ⊆ bank) (i : Fin k) :
    unitVal V buyer bank X i ≤ 1 := by
  unfold unitVal
  rcases ((V (buyer i)).val_nonneg bank).lt_or_eq with h | h
  · rw [div_le_one h]; exact (V _).val_mono hX
  · rw [← h, div_zero]; exact zero_le_one

lemma unitVal_self (buyer : Fin k → Fin n) {bank : Set ℝ} {i : Fin k}
    (hpos : 0 < (V (buyer i)).val bank) : unitVal V buyer bank bank i = 1 :=
  div_self hpos.ne'

/-- If `T` and `R` partition the bank, their values in units of the bank add up to `1`. -/
lemma unitVal_add (buyer : Fin k → Fin n) {T R bank : Set ℝ} (hdisj : Disjoint T R)
    (hR : MeasurableSet R) (hunion : T ∪ R = bank) {i : Fin k}
    (hpos : 0 < (V (buyer i)).val bank) :
    unitVal V buyer bank T i + unitVal V buyer bank R i = 1 := by
  unfold unitVal
  rw [← add_div, ← (V _).val_union_disjoint hdisj hR, hunion, div_self hpos.ne']

/-- The rates of the measured split on `T` and on the rest of the bank, for the credits held in
`pR`, the unspent rate `s` held in `sR`, the cut `m` held in `mR`, and the high side `H`. -/
def splitRatesM (M : Equiv.Perm (Fin k)) (pR : Fin k → Reg) (H : Finset (Fin k)) (sR mR : Reg) :
    ProgM n (Fin k → Reg × Reg) := do
  let oneR ← emitConst 1
  let omR ← emitSub oneR mR
  let zR ← emitConst 0
  let nmR ← emitSub zR mR
  let q4 ← emitConst (1 / (4 * (k : ℚ)))
  let c4 ← emitMul sR q4
  let q8 ← emitConst (1 / (8 * (k : ℚ)))
  let c8 ← emitMul sR q8
  tabulateM k fun ℓ => do
    let coef ← emitConst ((if M.symm ℓ ∈ H then 1 else 0) - (H.card : ℚ) / k)
    let t1 ← emitMul c8 coef
    let base ← emitAdd (pR ℓ) c4
    let a ← emitMul t1 omR
    let onR ← emitAdd base a
    let b ← emitMul t1 nmR
    let offR ← emitAdd base b
    pure (onR, offR)

theorem splitRatesM_spec {regs : List ℝ} (M : Equiv.Perm (Fin k)) {pR : Fin k → Reg}
    (hpR : ∀ j, pR j < regs.length) (H : Finset (Fin k)) {sR mR : Reg}
    (hsR : sR < regs.length) (hmR : mR < regs.length) :
    ProgSpec (splitRatesM (n := n) M pR H sR mR) V regs 0 (7 * k + 8) fun rates regs' =>
      ∀ ℓ, RegHolds regs' (rates ℓ).1 (rateOnT M (fun j => evalReg regs (pR j))
          (evalReg regs sR) (evalReg regs mR) H ℓ) ∧
        RegHolds regs' (rates ℓ).2 (rateOffT M (fun j => evalReg regs (pR j))
          (evalReg regs sR) (evalReg regs mR) H ℓ) := by
  unfold splitRatesM
  have hs : RegHolds regs sR (evalReg regs sR) := ⟨hsR, rfl⟩
  have hm : RegHolds regs mR (evalReg regs mR) := ⟨hmR, rfl⟩
  refine progSpec_bind0 (emitConst_spec 1) (by omega) fun oneR r₁ hp₁ hone => ?_
  refine progSpec_bind0 (emitSub_spec hone.1 (hm.mono hp₁).1) (by omega)
    fun omR r₂ hp₂ hom => ?_
  have hom' : RegHolds r₂ omR (1 - evalReg regs mR) :=
    ⟨hom.1, by rw [hom.2, hone.2, (hm.mono hp₁).2]; simp⟩
  have hp₂' := hp₁.trans hp₂
  refine progSpec_bind0 (emitConst_spec 0) (by omega) fun zR r₃ hp₃ hz => ?_
  refine progSpec_bind0 (emitSub_spec hz.1 (hm.mono (hp₂'.trans hp₃)).1) (by omega)
    fun nmR r₄ hp₄ hnm => ?_
  have hnm' : RegHolds r₄ nmR (0 - evalReg regs mR) :=
    ⟨hnm.1, by rw [hnm.2, hz.2, (hm.mono (hp₂'.trans hp₃)).2]; simp⟩
  have hp₄' := hp₂'.trans (hp₃.trans hp₄)
  refine progSpec_bind0 (emitConst_spec (1 / (4 * (k : ℚ)))) (by omega) fun q4 r₅ hp₅ hq4 => ?_
  refine progSpec_bind0 (emitMul_spec (hs.mono (hp₄'.trans hp₅)).1 hq4.1) (by omega)
    fun c4 r₆ hp₆ hc4 => ?_
  have hc4' : RegHolds r₆ c4 (evalReg regs sR / (4 * k)) :=
    ⟨hc4.1, by rw [hc4.2, hq4.2, (hs.mono (hp₄'.trans hp₅)).2]; push_cast; ring⟩
  have hp₆' := hp₄'.trans (hp₅.trans hp₆)
  refine progSpec_bind0 (emitConst_spec (1 / (8 * (k : ℚ)))) (by omega) fun q8 r₇ hp₇ hq8 => ?_
  refine progSpec_bind0 (emitMul_spec (hs.mono (hp₆'.trans hp₇)).1 hq8.1) (by omega)
    fun c8 r₈ hp₈ hc8 => ?_
  have hc8' : RegHolds r₈ c8 (evalReg regs sR / (8 * k)) :=
    ⟨hc8.1, by rw [hc8.2, hq8.2, (hs.mono (hp₆'.trans hp₇)).2]; push_cast; ring⟩
  have hp₈' := hp₆'.trans (hp₇.trans hp₈)
  have hom₈ := hom'.mono ((hp₃.trans hp₄).trans (hp₅.trans hp₆) |>.trans (hp₇.trans hp₈))
  have hnm₈ := hnm'.mono ((hp₅.trans hp₆).trans (hp₇.trans hp₈))
  have hc4₈ := hc4'.mono (hp₇.trans hp₈)
  refine (tabulateM_spec (op := 7)
      (fun ℓ (r : Reg × Reg) regs' =>
        RegHolds regs' r.1 (rateOnT M (fun j => evalReg regs (pR j)) (evalReg regs sR)
          (evalReg regs mR) H ℓ) ∧
        RegHolds regs' r.2 (rateOffT M (fun j => evalReg regs (pR j)) (evalReg regs sR)
          (evalReg regs mR) H ℓ))
      (fun _ _ _ _ hp h => ⟨h.1.mono hp, h.2.mono hp⟩) fun ℓ regsC hpC => ?_).mono le_rfl
      (by omega) fun _ _ _ h => h
  have hpl : RegHolds regsC (pR ℓ) (evalReg regs (pR ℓ)) :=
    ⟨lt_length_of_isPrefix (hp₈'.trans hpC) (hpR ℓ), evalReg_of_isPrefix (hp₈'.trans hpC) (hpR ℓ)⟩
  set cf : ℝ := (if M.symm ℓ ∈ H then 1 else 0) - (H.card : ℝ) / k with hcf
  refine progSpec_bind0 (emitConst_spec ((if M.symm ℓ ∈ H then 1 else 0) - (H.card : ℚ) / k))
    (by omega) fun coef q₁ hq₁ hcoef => ?_
  have hcoef' : RegHolds q₁ coef cf :=
    ⟨hcoef.1, by rw [hcoef.2, hcf]; split_ifs <;> push_cast <;> ring⟩
  have hc8C := hc8'.mono (hpC.trans hq₁)
  refine progSpec_bind0 (emitMul_spec hc8C.1 hcoef'.1) (by omega) fun t1 q₂ hq₂ ht1 => ?_
  have ht1' : RegHolds q₂ t1 (evalReg regs sR / (8 * k) * cf) :=
    ⟨ht1.1, by rw [ht1.2, hc8C.2, hcoef'.2]⟩
  have hpq₂ := hq₁.trans hq₂
  refine progSpec_bind0 (emitAdd_spec (hpl.mono hpq₂).1 (hc4₈.mono (hpC.trans hpq₂)).1) (by omega)
    fun base q₃ hq₃ hbase => ?_
  have hbase' : RegHolds q₃ base (evalReg regs (pR ℓ) + evalReg regs sR / (4 * k)) :=
    ⟨hbase.1, by rw [hbase.2, (hpl.mono hpq₂).2, (hc4₈.mono (hpC.trans hpq₂)).2]⟩
  have hom₃ := hom₈.mono (hpC.trans (hpq₂.trans hq₃))
  refine progSpec_bind0 (emitMul_spec (ht1'.mono hq₃).1 hom₃.1) (by omega)
    fun a q₄ hq₄ ha => ?_
  refine progSpec_bind0 (emitAdd_spec (hbase'.mono hq₄).1 ha.1) (by omega)
    fun onR q₅ hq₅ hon => ?_
  have hnm₅ := hnm₈.mono (hpC.trans (hpq₂.trans (hq₃.trans (hq₄.trans hq₅))))
  have ht1₅ := ht1'.mono (hq₃.trans (hq₄.trans hq₅))
  refine progSpec_bind0 (emitMul_spec ht1₅.1 hnm₅.1) (by omega) fun b q₆ hq₆ hb => ?_
  have hbase₆ := hbase'.mono (hq₄.trans (hq₅.trans hq₆))
  refine progSpec_bind0 (emitAdd_spec hbase₆.1 hb.1) (by omega)
    fun offR q₇ hq₇ hoff => ProgSpec.pure_le ⟨⟨?_, ?_⟩, ⟨hoff.1, ?_⟩⟩
  · exact lt_length_of_isPrefix (hq₆.trans hq₇) hon.1
  · rw [evalReg_of_isPrefix (hq₆.trans hq₇) hon.1, hon.2, (hbase'.mono hq₄).2, ha.2,
      (ht1'.mono hq₃).2, hom₃.2, rateOnT, splitRate, hcf]
  · rw [hoff.2, hbase₆.2, hb.2, ht1₅.2, hnm₅.2, rateOffT, splitRate, hcf]

/-- The two-cell plan of a measured split. -/
def splitPlan (Tc Rc : Chart n) (rates : Fin k → Reg × Reg) (SR betaR : Reg)
    (H : Finset (Fin k)) (M : Equiv.Perm (Fin k)) : DivPlanInput n k 2 where
  cells := ![Tc, Rc]
  rateReg := ![fun ℓ => (rates ℓ).1, fun ℓ => (rates ℓ).2]
  SReg := SR
  betaReg := betaR
  pos := Finset.univ
  side := fun i => decide (i ∈ H)
  M := M

@[simp]
lemma splitPlan_cells (Tc Rc : Chart n) (rates : Fin k → Reg × Reg) (SR betaR : Reg)
    (H : Finset (Fin k)) (M : Equiv.Perm (Fin k)) :
    (splitPlan Tc Rc rates SR betaR H M).cells = ![Tc, Rc] := rfl

/-- A plan with the two cells `T` and `R` has `|T| + |R|` segments in its cells. -/
lemma cells_length_two {plan : DivPlanInput n k 2} {Tc Rc : Chart n}
    (h : plan.cells = ![Tc, Rc]) :
    ∑ x : Fin 2, (plan.cells x).length = Tc.length + Rc.length := by
  rw [h, Fin.sum_univ_two]
  rfl

/-- **Splitting the group at a largest gap.** For the bank `T ∪ R`, the program reads every
buyer's value of `T` in units of the bank, computes the unspent rate `s = 1 - ∑ p` of the credits
held in `pR`, sorts the values, cuts at the midpoint `m` of a largest consecutive gap with high
side `H`, and computes the rates of the measured split on `T` and on `R`, the unspent rate
`S = 3s/4`, the range `D` of the values, and `β = s D / (1000 k^2)`. -/
def buildMeasuredSplitPlanM (buyer : Fin k → Fin n) (Tc Rc : Chart n) (M : Equiv.Perm (Fin k))
    (pR : Fin k → Reg) : ProgM n (DivPlanInput n k 2) := do
  let vTR ← tabulateM k fun i => normValM Tc Rc (buyer i)
  let sR ← unspentM pR
  let res ← gapCutM vTR sR
  let sumR ← emitAdd (posReg res.2 sR res.1) (posReg res.2 sR (res.1 + 1))
  let halfR ← emitConst (1 / 2)
  let mR ← emitMul sumR halfR
  let rates ← splitRatesM M pR (highSet res.2 res.1) sR mR
  let q34 ← emitConst (3 / 4)
  let SR ← emitMul sR q34
  let dR ← emitSub (posReg res.2 sR (k - 1)) (posReg res.2 sR 0)
  let sd ← emitMul sR dR
  let qb ← emitConst (1 / (1000 * (k : ℚ) ^ 2))
  let betaR ← emitMul sd qb
  pure (splitPlan Tc Rc rates SR betaR (highSet res.2 res.1) M)

/-- The operations of `buildMeasuredSplitPlanM` on charts with `mT` and `mR` segments. -/
def splitPlanOps (k mT mR : ℕ) : ℕ := k * (mT + mR + 4) + k ^ 2 + 10 * k + 20

/-- **The measured split at a largest gap is a valid plan.** Let the recorded charts `T` and `R`
partition the bank, on which all `k ≥ 2` buyers are positive, and let the credits `p ≥ 0` held in
`pR` leave `s = 1 - ∑ p > 0` unspent, with supported shortfalls at most `E` at the matching `M`
for the values `pre` before the division. If the values `v_i(T)` in units of the bank have range
at least `d₀ > 0` and `E ≤ τ_k s d₀ / (1000 k^2)`, then `buildMeasuredSplitPlanM` uses no query
and `splitPlanOps k |T| |R| = O(k^2)` operations on charts of bounded length, and it returns a
valid two-cell plan with `S = 3s/4` and `β = s D / (1000 k^2)`, where `D ≥ d₀` is the range of
the values. -/
theorem buildMeasuredSplitPlanM_spec (hk : 2 ≤ k) (buyer : Fin k → Fin n) {regs : List ℝ}
    {Tc Rc : Chart n} {bank : Set ℝ} (hT : ChartValid regs V (grpSet buyer) Tc)
    (hR : ChartValid regs V (grpSet buyer) Rc)
    (hdisj : Disjoint (chartSet regs Tc) (chartSet regs Rc))
    (hunion : chartSet regs Tc ∪ chartSet regs Rc = bank)
    (hpos : ∀ i, 0 < (V (buyer i)).val bank) (M : Equiv.Perm (Fin k)) {pR : Fin k → Reg}
    (hpR : ∀ j, pR j < regs.length) (hp : ∀ j, 0 ≤ evalReg regs (pR j))
    (hs : 0 < 1 - ∑ j, evalReg regs (pR j)) (G : Fin k → Fin k → Prop)
    (pre : Fin k → Fin k → ℝ) {E : ℝ}
    (hE : ∀ i j, G i j →
      (pre i j + evalReg regs (pR j)) - (pre i (M i) + evalReg regs (pR (M i))) ≤ E)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hab : ∃ a b, d₀ ≤ unitVal V buyer bank (chartSet regs Tc) b -
      unitVal V buyer bank (chartSet regs Tc) a)
    (hEτ : E ≤ tau k * ((1 - ∑ j, evalReg regs (pR j)) * d₀ / (1000 * (k : ℝ) ^ 2))) :
    ProgSpec (buildMeasuredSplitPlanM buyer Tc Rc M pR) V regs 0
      (splitPlanOps k Tc.length Rc.length) fun plan regs' =>
      plan.cells = ![Tc, Rc] ∧ plan.M = M ∧ plan.pos = Finset.univ ∧
      ∃ D : ℝ, d₀ ≤ D ∧ D ≤ 1 ∧
        plan.Valid regs' V buyer bank G pre (3 * (1 - ∑ j, evalReg regs (pR j)) / 4)
          ((1 - ∑ j, evalReg regs (pR j)) * D / (1000 * (k : ℝ) ^ 2)) := by
  set p : Fin k → ℝ := fun j => evalReg regs (pR j) with hpdef
  set s : ℝ := 1 - ∑ j, p j with hsdef
  set vT : Fin k → ℝ := unitVal V buyer bank (chartSet regs Tc) with hvT
  have hTsub : chartSet regs Tc ⊆ bank := hunion ▸ Set.subset_union_left
  have hv01 : ∀ i, 0 ≤ vT i ∧ vT i ≤ 1 := fun i =>
    ⟨unitVal_nonneg buyer bank _ i, unitVal_le_one buyer hTsub i⟩
  unfold buildMeasuredSplitPlanM
  -- The values of `T` in units of the bank.
  refine progSpec_bind0 (tabulateM_spec (op := Tc.length + Rc.length + 4)
      (fun i r regs' => RegHolds regs' r (vT i)) (fun _ _ _ _ hp h => h.mono hp)
      fun i regsC hpC => ?_) (by unfold splitPlanOps; omega) fun vTR r₁ hp₁ hvTR => ?_
  · have h := normValM_spec (hT.of_isPrefix hpC) (hR.of_isPrefix hpC)
      (by rwa [hT.chartSet_of_isPrefix hpC, hR.chartSet_of_isPrefix hpC]) (mem_grpSet buyer i)
      (by rw [hT.chartSet_of_isPrefix hpC, hR.chartSet_of_isPrefix hpC, hunion]; exact hpos i)
    rw [hT.chartSet_of_isPrefix hpC, hR.chartSet_of_isPrefix hpC, hunion] at h
    exact h
  -- The unspent rate.
  have hpR₁ : ∀ j, pR j < r₁.length := fun j => lt_length_of_isPrefix hp₁ (hpR j)
  refine progSpec_bind0 (unspentM_spec hpR₁) (by unfold splitPlanOps; omega)
    fun sR r₂ hp₂ hsR => ?_
  have hsR' : RegHolds r₂ sR s := by
    refine ⟨hsR.1, ?_⟩
    rw [hsR.2, hsdef]
    simp only [hpdef, evalReg_of_isPrefix hp₁ (hpR _)]
  have hvTR₂ : ∀ i, RegHolds r₂ (vTR i) (vT i) := fun i => (hvTR i).mono hp₂
  -- The largest gap.
  refine progSpec_bind0 (gapCutM_spec hk (fun i => (hvTR₂ i).1) hsR'.1)
    (by unfold splitPlanOps; omega) fun res r₃ hp₃ hcut => ?_
  have hx : (fun i => evalReg r₂ (vTR i)) = vT := funext fun i => (hvTR₂ i).2
  rw [hx] at hcut
  obtain ⟨best, out⟩ := res
  set H := highSet out best with hH
  set lo := evalReg r₃ (posReg out sR best) with hlo
  set hi := evalReg r₃ (posReg out sR (best + 1)) with hhi
  set D := evalReg r₃ (posReg out sR (k - 1)) - evalReg r₃ (posReg out sR 0) with hD
  have hbk := hcut.best_lt
  obtain ⟨ilo, hilo⟩ := hcut.pos_val best (by omega)
  obtain ⟨ihi, hihi⟩ := hcut.pos_val (best + 1) hbk
  obtain ⟨ilast, hilast⟩ := hcut.pos_val (k - 1) (by omega)
  obtain ⟨ifirst, hifirst⟩ := hcut.pos_val 0 (by omega)
  have hlo01 := hv01 ilo
  have hhi01 := hv01 ihi
  have hD1 : D ≤ 1 := by
    rw [hD, hilast, hifirst]; linarith [(hv01 ilast).2, (hv01 ifirst).1]
  have hdD : d₀ ≤ D := by
    obtain ⟨a, b, hab⟩ := hab
    exact hab.trans (hcut.range a b)
  have hDpos : 0 < D := lt_of_lt_of_le hd₀ hdD
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hgap : D ≤ ((k : ℝ) - 1) * (hi - lo) := hcut.gap
  -- The midpoint.
  have hsR₃ := hsR'.mono hp₃
  refine progSpec_bind0 (emitAdd_spec (hcut.pos_lt best (by omega)) (hcut.pos_lt (best + 1) hbk))
    (by unfold splitPlanOps; omega) fun sumR r₄ hp₄ hsum => ?_
  refine progSpec_bind0 (emitConst_spec (1 / 2)) (by unfold splitPlanOps; omega)
    fun halfR r₅ hp₅ hhalf => ?_
  refine progSpec_bind0 (emitMul_spec (lt_length_of_isPrefix hp₅ hsum.1) hhalf.1)
    (by unfold splitPlanOps; omega) fun mR r₆ hp₆ hmR => ?_
  set m := (lo + hi) / 2 with hm
  have hmR' : RegHolds r₆ mR m := by
    refine ⟨hmR.1, ?_⟩
    rw [hmR.2, hhalf.2, evalReg_of_isPrefix hp₅ hsum.1, hsum.2]
    push_cast; ring
  have hp₆' : regs.IsPrefix r₆ := hp₁.trans (hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans hp₆))))
  have hsR₆ := hsR₃.mono (hp₄.trans (hp₅.trans hp₆))
  -- The rates.
  refine progSpec_bind0 (splitRatesM_spec M (fun j => lt_length_of_isPrefix hp₆' (hpR j)) H
    hsR₆.1 hmR'.1) (by unfold splitPlanOps; omega) fun rates r₇ hp₇ hrates => ?_
  simp only [evalReg_of_isPrefix hp₆' (hpR _), hsR₆.2, hmR'.2] at hrates
  have hsR₇ := hsR₆.mono hp₇
  refine progSpec_bind0 (emitConst_spec (3 / 4)) (by unfold splitPlanOps; omega)
    fun q34 r₈ hp₈ hq34 => ?_
  refine progSpec_bind0 (emitMul_spec (hsR₇.mono hp₈).1 hq34.1)
    (by unfold splitPlanOps; omega) fun SR r₉ hp₉ hSR => ?_
  have hp₃₉ : r₃.IsPrefix r₉ :=
    hp₄.trans (hp₅.trans (hp₆.trans (hp₇.trans (hp₈.trans hp₉))))
  refine progSpec_bind0 (emitSub_spec (lt_length_of_isPrefix hp₃₉ (hcut.pos_lt (k - 1) (by omega)))
    (lt_length_of_isPrefix hp₃₉ (hcut.pos_lt 0 (by omega)))) (by unfold splitPlanOps; omega)
    fun dR r₁₀ hp₁₀ hdR => ?_
  have hdR' : RegHolds r₁₀ dR D := by
    refine ⟨hdR.1, ?_⟩
    rw [hdR.2, evalReg_of_isPrefix hp₃₉ (hcut.pos_lt (k - 1) (by omega)),
      evalReg_of_isPrefix hp₃₉ (hcut.pos_lt 0 (by omega))]
  have hsR₁₀ := hsR₇.mono (hp₈.trans (hp₉.trans hp₁₀))
  refine progSpec_bind0 (emitMul_spec hsR₁₀.1 hdR'.1) (by unfold splitPlanOps; omega)
    fun sd r₁₁ hp₁₁ hsd => ?_
  refine progSpec_bind0 (emitConst_spec (1 / (1000 * (k : ℚ) ^ 2)))
    (by unfold splitPlanOps; omega) fun qb r₁₂ hp₁₂ hqb => ?_
  refine progSpec_bind0 (emitMul_spec (lt_length_of_isPrefix hp₁₂ hsd.1) hqb.1)
    (by unfold splitPlanOps; omega) fun betaR r₁₃ hp₁₃ hbeta => ProgSpec.pure_le ?_
  -- The plan.
  have hp₇₁₃ : r₇.IsPrefix r₁₃ :=
    hp₈.trans (hp₉.trans (hp₁₀.trans (hp₁₁.trans (hp₁₂.trans hp₁₃))))
  have hpF : regs.IsPrefix r₁₃ := hp₆'.trans (hp₇.trans hp₇₁₃)
  have hS : RegHolds r₁₃ SR (3 * s / 4) := by
    refine ⟨lt_length_of_isPrefix (hp₁₀.trans (hp₁₁.trans (hp₁₂.trans hp₁₃))) hSR.1, ?_⟩
    rw [evalReg_of_isPrefix (hp₁₀.trans (hp₁₁.trans (hp₁₂.trans hp₁₃))) hSR.1, hSR.2,
      hq34.2, (hsR₇.mono hp₈).2]
    push_cast; ring
  have hβ : RegHolds r₁₃ betaR (s * D / (1000 * (k : ℝ) ^ 2)) := by
    refine ⟨hbeta.1, ?_⟩
    rw [hbeta.2, hqb.2, evalReg_of_isPrefix hp₁₂ hsd.1, hsd.2, hsR₁₀.2, hdR'.2]
    push_cast; ring
  have hrate₁₃ : ∀ ℓ, RegHolds r₁₃ (rates ℓ).1 (rateOnT M p s m H ℓ) ∧
      RegHolds r₁₃ (rates ℓ).2 (rateOffT M p s m H ℓ) := fun ℓ =>
    ⟨(hrates ℓ).1.mono hp₇₁₃, (hrates ℓ).2.mono hp₇₁₃⟩
  have hTF := hT.chartSet_of_isPrefix hpF
  have hRF := hR.chartSet_of_isPrefix hpF
  -- The cut leaves every value at least `D / (2 (k - 1))` from the midpoint.
  have hδ : D / (2 * ((k : ℝ) - 1)) ≤ (hi - lo) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hHi : ∀ i ∈ H, D / (2 * ((k : ℝ) - 1)) ≤ vT i - m := by
    intro i hi'
    have := hcut.high i hi'
    rw [hm]
    linarith
  have hLo : ∀ i ∉ H, D / (2 * ((k : ℝ) - 1)) ≤ m - vT i := by
    intro i hi'
    have := hcut.low i hi'
    rw [hm]
    linarith
  have hm01 : 0 ≤ m ∧ m ≤ 1 := by
    rw [hm, ← hilo, ← hihi] at *
    constructor <;> linarith [hlo01.1, hlo01.2, hhi01.1, hhi01.2]
  have hEτ' : E ≤ tau k * (s * D / (1000 * (k : ℝ) ^ 2)) := by
    refine hEτ.trans (mul_le_mul_of_nonneg_left ?_ (tau_nonneg k))
    have : 0 < 1000 * (k : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff_of_pos_right this]
    exact mul_le_mul_of_nonneg_left hdD hs.le
  have hsplit := measuredSplit_of_cut hk G M vT hv01 hDpos hD1 hm01 H hcut.high_pos hcut.high_lt
    hHi hLo p hp rfl hs pre hE hEτ'
  refine ⟨rfl, rfl, rfl, D, hdD, hD1, ?_, ?_, ?_, ?_, hS, hβ, ?_⟩
  · intro a
    fin_cases a
    · exact hT.of_isPrefix hpF
    · exact hR.of_isPrefix hpF
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · show Disjoint (chartSet r₁₃ Tc) (chartSet r₁₃ Rc)
      rw [hTF, hRF]; exact hdisj
    · show Disjoint (chartSet r₁₃ Rc) (chartSet r₁₃ Tc)
      rw [hTF, hRF]; exact hdisj.symm
    · exact absurd rfl hab
  · intro y
    rw [← hunion, Fin.exists_fin_two]
    show y ∈ chartSet regs Tc ∪ chartSet regs Rc ↔
      y ∈ chartSet r₁₃ Tc ∨ y ∈ chartSet r₁₃ Rc
    rw [hTF, hRF, Set.mem_union]
  · intro a ℓ
    fin_cases a
    · exact (hrate₁₃ ℓ).1.1
    · exact (hrate₁₃ ℓ).2.1
  · refine hsplit.congr (fun _ _ => Iff.rfl) (fun i _ a => ?_) (fun a ℓ => ?_)
    · fin_cases a
      · show unitVal V buyer bank (chartSet r₁₃ Tc) i = vT i
        rw [hTF]
      · show unitVal V buyer bank (chartSet r₁₃ Rc) i = 1 - vT i
        rw [hRF, hvT, ← unitVal_add buyer hdisj hR.measurableSet hunion (hpos i)]
        ring
    · fin_cases a
      · exact (hrate₁₃ ℓ).1.2
      · exact (hrate₁₃ ℓ).2.2

/-- **The cells of the measured split.** The cells of `buildMeasuredSplitPlanM` are `T` and `R`
themselves, so they have `|T| + |R|` segments, and the rest is `buildMeasuredSplitPlanM_spec`. -/
theorem buildMeasuredSplitPlanM_cells_len (hk : 2 ≤ k) (buyer : Fin k → Fin n) {regs : List ℝ}
    {Tc Rc : Chart n} {bank : Set ℝ} (hT : ChartValid regs V (grpSet buyer) Tc)
    (hR : ChartValid regs V (grpSet buyer) Rc)
    (hdisj : Disjoint (chartSet regs Tc) (chartSet regs Rc))
    (hunion : chartSet regs Tc ∪ chartSet regs Rc = bank)
    (hpos : ∀ i, 0 < (V (buyer i)).val bank) (M : Equiv.Perm (Fin k)) {pR : Fin k → Reg}
    (hpR : ∀ j, pR j < regs.length) (hp : ∀ j, 0 ≤ evalReg regs (pR j))
    (hs : 0 < 1 - ∑ j, evalReg regs (pR j)) (G : Fin k → Fin k → Prop)
    (pre : Fin k → Fin k → ℝ) {E : ℝ}
    (hE : ∀ i j, G i j →
      (pre i j + evalReg regs (pR j)) - (pre i (M i) + evalReg regs (pR (M i))) ≤ E)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hab : ∃ a b, d₀ ≤ unitVal V buyer bank (chartSet regs Tc) b -
      unitVal V buyer bank (chartSet regs Tc) a)
    (hEτ : E ≤ tau k * ((1 - ∑ j, evalReg regs (pR j)) * d₀ / (1000 * (k : ℝ) ^ 2))) :
    ProgSpec (buildMeasuredSplitPlanM buyer Tc Rc M pR) V regs 0
      (splitPlanOps k Tc.length Rc.length) fun plan regs' =>
      ∑ x : Fin 2, (plan.cells x).length = Tc.length + Rc.length ∧
      plan.cells = ![Tc, Rc] ∧ plan.M = M ∧ plan.pos = Finset.univ ∧
      ∃ D : ℝ, d₀ ≤ D ∧ D ≤ 1 ∧
        plan.Valid regs' V buyer bank G pre (3 * (1 - ∑ j, evalReg regs (pR j)) / 4)
          ((1 - ∑ j, evalReg regs (pR j)) * D / (1000 * (k : ℝ) ^ 2)) :=
  (buildMeasuredSplitPlanM_spec hk buyer hT hR hdisj hunion hpos M hpR hp hs G pre hE hd₀ hab
    hEτ).weaken fun _ _ _ h => ⟨cells_length_two h.1, h⟩

end MeasuredSplitPlan

/-! ### Bounds on the margin -/

section Bounds

/-- `N^{-e}`. It is irreducible: elaborating a hypothesis about `x ^ 5001` for a real `x`
exceeds the maximum recursion depth on this toolchain. -/
noncomputable irreducible_def nInvPow (k e : ℕ) : ℝ := ((N_scale k : ℝ))⁻¹ ^ e

lemma N_scale_inv_pos (hk : 1 ≤ k) : 0 < ((N_scale k : ℝ))⁻¹ := by
  rw [N_scale_cast]
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

lemma N_scale_inv_le (hk : 1 ≤ k) : ((N_scale k : ℝ))⁻¹ ≤ 1 / 1000 := by
  rw [N_scale_cast]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num
  exact hk

lemma nInvPow_pos (hk : 1 ≤ k) (e : ℕ) : 0 < nInvPow k e := by
  rw [nInvPow_def]
  exact pow_pos (N_scale_inv_pos hk) e

lemma nInvPow_anti (hk : 1 ≤ k) {e e' : ℕ} (h : e ≤ e') : nInvPow k e' ≤ nInvPow k e := by
  rw [nInvPow_def, nInvPow_def]
  exact pow_le_pow_of_le_one (N_scale_inv_pos hk).le ((N_scale_inv_le hk).trans (by norm_num)) h

lemma nInvPow_add (a b : ℕ) : nInvPow k (a + b) = nInvPow k a * nInvPow k b := by
  rw [nInvPow_def, nInvPow_def, nInvPow_def, pow_add]

/-- `1 / (1000 k^2) = 1000 N^{-2}`. -/
lemma inv_thousand_ksq (hk : 1 ≤ k) :
    1 / (1000 * (k : ℝ) ^ 2) = 1000 * ((N_scale k : ℝ))⁻¹ ^ 2 := by
  rw [N_scale_cast]
  have : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp

lemma beta_ge_aux (hk : 1 ≤ k) {s D : ℝ} (e : ℕ) (hs : 3 / 4 ≤ s) (hD : nInvPow k e ≤ D) :
    nInvPow k (e + 2) ≤ s * D / (1000 * (k : ℝ) ^ 2) := by
  rw [nInvPow_def] at hD ⊢
  set x := ((N_scale k : ℝ))⁻¹ with hx
  have hx0 : 0 < x := N_scale_inv_pos hk
  have h2 : x ^ (e + 2) = x ^ e * x ^ 2 := pow_add x e 2
  have hxe : 0 ≤ x ^ e := by positivity
  have hx2 : 0 ≤ x ^ 2 := by positivity
  rw [div_eq_mul_one_div, inv_thousand_ksq hk, ← hx, h2]
  have hsD : 3 / 4 * x ^ e ≤ s * D := by nlinarith
  nlinarith

/-- With `s ≥ 3/4` and a range `D ≥ N^{-e}` for `e + 2 ≤ 5100`, the margin `β = s D/(1000 k^2)`
of a measured split is at least `N^{-5100}`. -/
lemma beta_ge (hk : 1 ≤ k) {s D : ℝ} (e : ℕ) (he : e + 2 ≤ 5100) (hs : 3 / 4 ≤ s)
    (hD : nInvPow k e ≤ D) : nInvPow k 5100 ≤ s * D / (1000 * (k : ℝ) ^ 2) :=
  (nInvPow_anti hk he).trans (beta_ge_aux hk e hs hD)

/-- The tolerance `τ_k h / 200` of the grants is at least `N^{-3176}` when `h ≥ N^{-3163}`. -/
lemma tol_ge (hk : 1 ≤ k) {h : ℝ} (hh : nInvPow k 3163 ≤ h) :
    nInvPow k 3176 ≤ tau k * h / 200 := by
  have hsplit : nInvPow k 3176 = nInvPow k 12 * nInvPow k 3163 * nInvPow k 1 := by
    rw [← nInvPow_add, ← nInvPow_add]
  have htau : tau k = nInvPow k 12 := by rw [nInvPow_def, tau_eq]
  have h1 : nInvPow k 1 ≤ 1 / 200 := by
    rw [nInvPow_def, pow_one]
    exact (N_scale_inv_le hk).trans (by norm_num)
  have h12 := nInvPow_pos hk 12
  have hp : 0 ≤ nInvPow k 12 * nInvPow k 3163 := (mul_pos h12 (nInvPow_pos hk _)).le
  have hle : nInvPow k 12 * nInvPow k 3163 ≤ nInvPow k 12 * h :=
    mul_le_mul_of_nonneg_left hh h12.le
  rw [hsplit, htau]
  calc nInvPow k 12 * nInvPow k 3163 * nInvPow k 1
      ≤ nInvPow k 12 * nInvPow k 3163 * (1 / 200) := mul_le_mul_of_nonneg_left h1 hp
    _ ≤ nInvPow k 12 * h * (1 / 200) := mul_le_mul_of_nonneg_right hle (by norm_num)
    _ = nInvPow k 12 * h / 200 := by ring

/-- The margin `N^{-5}` of the sink split is at least `N^{-5100}`. -/
lemma sink_beta_ge (hk : 1 ≤ k) : nInvPow k 5100 ≤ ((1000 * (k : ℝ)))⁻¹ ^ 5 := by
  have h5 : nInvPow k 5 = ((1000 * (k : ℝ)))⁻¹ ^ 5 := by rw [nInvPow_def, N_scale_cast]
  rw [← h5]
  exact nInvPow_anti hk (by norm_num)

end Bounds

/-! ### Splitting on a part of the entry bank -/

section EntrySplit

variable {V : Fin n → CakeValuation}

/-- The open graph `G` as a Boolean table. -/
def openB (G : Finset (Fin k × Fin k)) (i j : Fin k) : Bool := decide ((i, j) ∈ G)

lemma openB_eq_true {G : Finset (Fin k × Fin k)} {i j : Fin k} :
    openB G i j = true ↔ (i, j) ∈ G := by
  simp [openB]

/-- A pointwise bound on the open comparisons bounds the shortfall. -/
lemma shortfall_le_of_forall {G : Fin k → Fin k → Prop} [DecidableRel G]
    {T : Fin k → Fin k → ℝ} {M : Equiv.Perm (Fin k)} {E : ℝ} (hM : ∀ i, G i (M i))
    (h : ∀ i j, G i j → T i j - T i (M i) ≤ E) (i : Fin k) :
    Section1.shortfall G T M i ≤ E := by
  obtain ⟨j, hj, heq⟩ := Section1.exists_rowMax_eq (T := T) ⟨M i, hM i⟩
  unfold Section1.shortfall
  rw [heq]
  exact h i j hj

/-- The supporting credits of a maximum-weight open matching of an entry table whose entry
shortfall is at most `τ_k` are at most `k τ_k` (Section 1), they support the matching, and they
leave at least `3/4` unspent. -/
lemma entry_credit_facts (hk : 1 ≤ k) {G : Finset (Fin k × Fin k)} {T : Fin k → Fin k → ℝ}
    {M Mentry : Equiv.Perm (Fin k)} {p' : Fin k → ℝ} {slack : Fin k → Fin k → ℝ}
    (hfacts : Section1.MatchingCreditsFacts (openB G) T M p' slack)
    (hMentry : ∀ i, (i, Mentry i) ∈ G)
    (hentry : ∀ i j, (i, j) ∈ G → T i j - T i (Mentry i) ≤ tau k) :
    (∀ j, 0 ≤ p' j) ∧ (∀ j, p' j ≤ k * tau k) ∧
    (∀ i j, (i, j) ∈ G → T i j + p' j ≤ T i (M i) + p' (M i)) ∧ 3 / 4 ≤ 1 - ∑ j, p' j := by
  have hopen : ∀ i, openB G i (Mentry i) = true := fun i => openB_eq_true.mpr (hMentry i)
  have hshort := shortfall_le_of_forall (G := fun i j => openB G i j = true) (T := T)
    (M := Mentry) hopen (fun i j hij => hentry i j (openB_eq_true.mp hij))
  obtain ⟨-, hpk⟩ := hfacts.amplification Mentry (tau k) hopen hshort
  have hsupp : ∀ i j, (i, j) ∈ G → T i j + p' j ≤ T i (M i) + p' (M i) := fun i j hij =>
    hfacts.supported i j (openB_eq_true.mpr hij)
  obtain ⟨-, hs⟩ := entry_credits hk (fun i j => (i, j) ∈ G) M T p' hpk hsupp
  exact ⟨hfacts.credits_nonneg, hpk, hsupp, hs⟩

/-- **Splitting on a part of the entry bank `U`.** We discard all provisional placements, support
a maximum-weight open matching of the entry table held in `TR` with its least credits, and split
the bank `U = T ∪ R` at a largest gap of the values of `T` with these credits. -/
def buildEntryMeasuredSplitOnUM (buyer : Fin k → Fin n) (Tc Rc : Chart n)
    (G : Finset (Fin k × Fin k)) (TR : Fin k → Fin k → Reg) : ProgM n (DivPlanInput n k 2) := do
  let sol ← Section1.solveMaxMatchingCreditsM k (openB G) TR
  buildMeasuredSplitPlanM buyer Tc Rc sol.1 sol.2.1

/-- **The entry split.** Let the recorded charts `T` and `R` partition the entry bank `U`, on
which all `k ≥ 2` buyers are positive, let `TR` hold the entry table in units of `U`, whose entry
shortfall at the perfect open matching `Mentry` is at most `τ_k`, and let the values of `T` have
range at least `N^{-5001}`. Then the program uses no query and `O(k^4)` operations, and returns a
valid two-cell plan at the maximum-weight matching with `E = 0`, `s ≥ 3/4`, `S = 3s/4`, and
`β = s D / (1000 k^2) ≥ N^{-5100}`. -/
theorem buildEntryMeasuredSplitOnUM_spec (hk : 2 ≤ k) (buyer : Fin k → Fin n) {regs : List ℝ}
    {Tc Rc : Chart n} {U : Set ℝ} (hT : ChartValid regs V (grpSet buyer) Tc)
    (hR : ChartValid regs V (grpSet buyer) Rc)
    (hdisj : Disjoint (chartSet regs Tc) (chartSet regs Rc))
    (hunion : chartSet regs Tc ∪ chartSet regs Rc = U)
    (hpos : ∀ i, 0 < (V (buyer i)).val U) (G : Finset (Fin k × Fin k))
    {TR : Fin k → Fin k → Reg} (hTR : ∀ i j, TR i j < regs.length)
    (Mentry : Equiv.Perm (Fin k)) (hMentry : ∀ i, (i, Mentry i) ∈ G)
    (hentry : ∀ i j, (i, j) ∈ G →
      evalReg regs (TR i j) - evalReg regs (TR i (Mentry i)) ≤ tau k)
    (hab : ∃ a b, nInvPow k 5001 ≤ unitVal V buyer U (chartSet regs Tc) b -
      unitVal V buyer U (chartSet regs Tc) a) :
    ProgSpec (buildEntryMeasuredSplitOnUM buyer Tc Rc G TR) V regs 0
      (Section1.C_match * (k + 1) ^ 4 + splitPlanOps k Tc.length Rc.length) fun plan regs' =>
      plan.M = Section1.maxWeightMatching (fun i j => openB G i j = true)
        (fun i j => evalReg regs (TR i j)) ∧ plan.cells = ![Tc, Rc] ∧
      ∃ s D : ℝ, 3 / 4 ≤ s ∧ nInvPow k 5001 ≤ D ∧
        nInvPow k 5100 ≤ s * D / (1000 * (k : ℝ) ^ 2) ∧
        plan.Valid regs' V buyer U (fun i j => (i, j) ∈ G) (fun i j => evalReg regs (TR i j))
          (3 * s / 4) (s * D / (1000 * (k : ℝ) ^ 2)) := by
  unfold buildEntryMeasuredSplitOnUM
  refine progSpec_bind0 (Section1.solveMaxMatchingCreditsM_spec' (V := V) (openB G) TR hTR
    ⟨Mentry, fun i => openB_eq_true.mpr (hMentry i)⟩) (by omega)
    fun sol r₁ hp₁ ⟨hpR, _, hM, hfacts⟩ => ?_
  obtain ⟨hp0, -, hsupp, hs34⟩ := entry_credit_facts (by omega) hfacts hMentry hentry
  have hT₁ := hT.of_isPrefix hp₁
  have hR₁ := hR.of_isPrefix hp₁
  rw [← hT.chartSet_of_isPrefix hp₁, ← hR.chartSet_of_isPrefix hp₁] at hdisj hunion
  rw [← hT.chartSet_of_isPrefix hp₁] at hab
  have hd₀ : 0 < nInvPow k 5001 := nInvPow_pos (by omega) _
  refine (buildMeasuredSplitPlanM_spec hk buyer hT₁ hR₁ hdisj hunion hpos sol.1 hpR hp0
    (by linarith) (fun i j => (i, j) ∈ G) (fun i j => evalReg regs (TR i j)) (E := 0)
    (fun i j hij => by linarith [hsupp i j hij]) hd₀ hab ?_).mono le_rfl (by omega) ?_
  · have := tau_nonneg k
    have : 0 ≤ (1 - ∑ j, evalReg r₁ (sol.2.1 j)) * nInvPow k 5001 :=
      mul_nonneg (by linarith) hd₀.le
    positivity
  · rintro plan regs' - ⟨hcells, hMeq, -, D, hdD, -, hvalid⟩
    exact ⟨hMeq.trans hM, hcells, _, D, hs34, hdD,
      beta_ge (by omega) 5001 (by norm_num) hs34 hdD, hvalid⟩

/-- **The cells of the entry split.** The cells are `T` and `R` themselves, so they have
`|T| + |R|` segments, and the rest is `buildEntryMeasuredSplitOnUM_spec`. -/
theorem buildEntryMeasuredSplitOnUM_cells_len (hk : 2 ≤ k) (buyer : Fin k → Fin n)
    {regs : List ℝ} {Tc Rc : Chart n} {U : Set ℝ} (hT : ChartValid regs V (grpSet buyer) Tc)
    (hR : ChartValid regs V (grpSet buyer) Rc)
    (hdisj : Disjoint (chartSet regs Tc) (chartSet regs Rc))
    (hunion : chartSet regs Tc ∪ chartSet regs Rc = U)
    (hpos : ∀ i, 0 < (V (buyer i)).val U) (G : Finset (Fin k × Fin k))
    {TR : Fin k → Fin k → Reg} (hTR : ∀ i j, TR i j < regs.length)
    (Mentry : Equiv.Perm (Fin k)) (hMentry : ∀ i, (i, Mentry i) ∈ G)
    (hentry : ∀ i j, (i, j) ∈ G →
      evalReg regs (TR i j) - evalReg regs (TR i (Mentry i)) ≤ tau k)
    (hab : ∃ a b, nInvPow k 5001 ≤ unitVal V buyer U (chartSet regs Tc) b -
      unitVal V buyer U (chartSet regs Tc) a) :
    ProgSpec (buildEntryMeasuredSplitOnUM buyer Tc Rc G TR) V regs 0
      (Section1.C_match * (k + 1) ^ 4 + splitPlanOps k Tc.length Rc.length) fun plan regs' =>
      ∑ x : Fin 2, (plan.cells x).length = Tc.length + Rc.length ∧
      plan.M = Section1.maxWeightMatching (fun i j => openB G i j = true)
        (fun i j => evalReg regs (TR i j)) ∧ plan.cells = ![Tc, Rc] ∧
      ∃ s D : ℝ, 3 / 4 ≤ s ∧ nInvPow k 5001 ≤ D ∧
        nInvPow k 5100 ≤ s * D / (1000 * (k : ℝ) ^ 2) ∧
        plan.Valid regs' V buyer U (fun i j => (i, j) ∈ G) (fun i j => evalReg regs (TR i j))
          (3 * s / 4) (s * D / (1000 * (k : ℝ) ^ 2)) :=
  (buildEntryMeasuredSplitOnUM_spec hk buyer hT hR hdisj hunion hpos G hTR Mentry hMentry hentry
    hab).weaken fun _ _ _ h => ⟨cells_length_two h.2.1, h⟩

end EntrySplit

/-! ### Separating the null buyers -/

section NullSplit

variable {V : Fin n → CakeValuation}

/-- The one-cell plan with constant rates `pR` on the whole bank. -/
def constPlan (B₀c : Chart n) (pR : Fin k → Reg) (SR betaR : Reg) (posB : Finset (Fin k))
    (side : Fin k → Bool) (M : Equiv.Perm (Fin k)) : DivPlanInput n k 1 where
  cells := fun _ => B₀c
  rateReg := fun _ => pR
  SReg := SR
  betaReg := betaR
  pos := posB
  side := side
  M := M

@[simp]
lemma constPlan_cells (B₀c : Chart n) (pR : Fin k → Reg) (SR betaR : Reg) (posB : Finset (Fin k))
    (side : Fin k → Bool) (M : Equiv.Perm (Fin k)) :
    (constPlan B₀c pR SR betaR posB side M).cells = fun _ => B₀c := rfl

/-- A plan whose one cell is `C` has `|C|` segments in its cells. -/
lemma cells_length_one {plan : DivPlanInput n k 1} {C : Chart n} (h : plan.cells 0 = C) :
    ∑ x : Fin 1, (plan.cells x).length = C.length := by
  rw [Fin.sum_univ_one, h]

/-- **Separating the null buyers.** With the credits held in `pR` as constant rates on the whole
bank, the unspent rate `s = 1 - ∑ p` and `β = s/2`. -/
def buildNullSeparationPlanM (B₀c : Chart n) (posB : Finset (Fin k)) (M : Equiv.Perm (Fin k))
    (pR : Fin k → Reg) : ProgM n (DivPlanInput n k 1) := do
  let sR ← unspentM pR
  let halfR ← emitConst (1 / 2)
  let betaR ← emitMul sR halfR
  pure (constPlan B₀c pR sR betaR posB (fun _ => true) M)

/-- **The cell of the null-buyer separation.** The one cell of `buildNullSeparationPlanM` is the
bank chart `B₀` itself, so it has `|B₀|` segments, and the rest is
`buildNullSeparationPlanM_spec`. -/
theorem buildNullSeparationPlanM_cells_len (buyer : Fin k → Fin n) {regs : List ℝ}
    {B₀c : Chart n} (hB : ChartValid regs V (grpSet buyer) B₀c) {posB : Finset (Fin k)}
    (hposB : 0 < posB.card ∧ posB.card < k)
    (hpos : ∀ i ∈ posB, 0 < (V (buyer i)).val (chartSet regs B₀c))
    (M : Equiv.Perm (Fin k)) (G : Fin k → Fin k → Prop) (pre : Fin k → Fin k → ℝ)
    (hnull : ∀ i ∉ posB, ∀ j, G i j → pre i j ≤ pre i (M i))
    {pR : Fin k → Reg} (hpR : ∀ j, pR j < regs.length) (hp : ∀ j, 0 ≤ evalReg regs (pR j))
    (hs : 0 < 1 - ∑ j, evalReg regs (pR j)) {E : ℝ}
    (hE : ∀ i ∈ posB, ∀ j, G i j →
      (pre i j + evalReg regs (pR j)) - (pre i (M i) + evalReg regs (pR (M i))) ≤ E)
    (hEτ : E ≤ tau k * ((1 - ∑ j, evalReg regs (pR j)) / 2)) :
    ProgSpec (buildNullSeparationPlanM B₀c posB M pR) V regs 0 (k + 3) fun plan regs' =>
      plan.cells 0 = B₀c ∧ ∑ x : Fin 1, (plan.cells x).length = B₀c.length ∧
      plan.pos = posB ∧ plan.M = M ∧
      plan.Valid regs' V buyer (chartSet regs B₀c) G pre (1 - ∑ j, evalReg regs (pR j))
        ((1 - ∑ j, evalReg regs (pR j)) / 2) := by
  set p : Fin k → ℝ := fun j => evalReg regs (pR j) with hpdef
  have hsplit := measuredSplit_null G M posB hposB pre hnull p hp rfl hs hE hEτ
  unfold buildNullSeparationPlanM
  refine progSpec_bind0 (unspentM_spec hpR) (by omega) fun sR r₁ hp₁ hsR => ?_
  refine progSpec_bind0 (emitConst_spec (1 / 2)) (by omega) fun halfR r₂ hp₂ hhalf => ?_
  refine progSpec_bind0 (emitMul_spec (hsR.mono hp₂).1 hhalf.1) (by omega)
    fun betaR r₃ hp₃ hbeta => ProgSpec.pure_le ?_
  have hpF : regs.IsPrefix r₃ := hp₁.trans (hp₂.trans hp₃)
  have hBF := hB.chartSet_of_isPrefix hpF
  refine ⟨rfl, cells_length_one rfl, rfl, rfl, fun _ => hB.of_isPrefix hpF,
    fun a b hab => absurd (Subsingleton.elim a b) hab,
    fun y => ⟨fun hy => ⟨0, by rw [constPlan, hBF]; exact hy⟩,
      fun ⟨_, hy⟩ => by rw [constPlan, hBF] at hy; exact hy⟩,
    fun _ ℓ => lt_length_of_isPrefix hpF (hpR ℓ), (hsR.mono (hp₂.trans hp₃)), ⟨hbeta.1, ?_⟩, ?_⟩
  · show evalReg r₃ betaR = _
    rw [hbeta.2, hhalf.2, (hsR.mono hp₂).2]
    push_cast; ring
  · refine hsplit.congr (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun i hi _ => ?_)
      (fun _ ℓ => ?_)
    · show unitVal V buyer (chartSet regs B₀c) (chartSet r₃ B₀c) i = 1
      rw [hBF]; exact unitVal_self buyer (hpos i hi)
    · exact evalReg_of_isPrefix hpF (hpR ℓ)

/-- **Null-buyer separation is a valid plan.** Let the buyers in `posB` be positive on the bank
and the others null, with `0 < |posB| < k`, and let the null buyers hold actual open favorites. If
the credits `p ≥ 0` held in `pR` leave `s = 1 - ∑ p > 0` unspent and the supported shortfalls of
the positive buyers are at most `E ≤ τ_k s/2`, then the program uses no query and `k + 3`
operations, and returns a valid one-cell plan with `S = s` and `β = s/2`, whose single initial
group Section 2 splits into the positive and the null buyers. -/
theorem buildNullSeparationPlanM_spec (buyer : Fin k → Fin n) {regs : List ℝ} {B₀c : Chart n}
    (hB : ChartValid regs V (grpSet buyer) B₀c) {posB : Finset (Fin k)}
    (hposB : 0 < posB.card ∧ posB.card < k)
    (hpos : ∀ i ∈ posB, 0 < (V (buyer i)).val (chartSet regs B₀c))
    (M : Equiv.Perm (Fin k)) (G : Fin k → Fin k → Prop) (pre : Fin k → Fin k → ℝ)
    (hnull : ∀ i ∉ posB, ∀ j, G i j → pre i j ≤ pre i (M i))
    {pR : Fin k → Reg} (hpR : ∀ j, pR j < regs.length) (hp : ∀ j, 0 ≤ evalReg regs (pR j))
    (hs : 0 < 1 - ∑ j, evalReg regs (pR j)) {E : ℝ}
    (hE : ∀ i ∈ posB, ∀ j, G i j →
      (pre i j + evalReg regs (pR j)) - (pre i (M i) + evalReg regs (pR (M i))) ≤ E)
    (hEτ : E ≤ tau k * ((1 - ∑ j, evalReg regs (pR j)) / 2)) :
    ProgSpec (buildNullSeparationPlanM B₀c posB M pR) V regs 0 (k + 3) fun plan regs' =>
      plan.pos = posB ∧ plan.M = M ∧
      plan.Valid regs' V buyer (chartSet regs B₀c) G pre (1 - ∑ j, evalReg regs (pR j))
        ((1 - ∑ j, evalReg regs (pR j)) / 2) :=
  (buildNullSeparationPlanM_cells_len buyer hB hposB hpos M G pre hnull hpR hp hs hE
    hEτ).weaken fun _ _ _ h => h.2.2

end NullSplit

/-! ### A non-elementary open graph -/

section Reach

open Relation

/-- One round of reachability in the contracted digraph `Section3.dirAdj G M`: we add every buyer
`y` such that some reached buyer has an open edge to the label `M y`. -/
def reachStep (G : Finset (Fin k × Fin k)) (M : Equiv.Perm (Fin k)) (R : Finset (Fin k)) :
    Finset (Fin k) :=
  R ∪ Finset.univ.filter fun y => ∃ x ∈ R, (x, M y) ∈ G

/-- The buyers reachable from `i` in the contracted digraph: `k` rounds suffice. -/
def reachFrom (G : Finset (Fin k × Fin k)) (M : Equiv.Perm (Fin k)) (i : Fin k) :
    Finset (Fin k) :=
  (reachStep G M)^[k] {i}

variable (G : Finset (Fin k × Fin k)) (M : Equiv.Perm (Fin k))

lemma subset_reachStep (R : Finset (Fin k)) : R ⊆ reachStep G M R := Finset.subset_union_left

lemma mem_iterate_reach (i : Fin k) : ∀ t, i ∈ (reachStep G M)^[t] {i}
  | 0 => Finset.mem_singleton_self i
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact subset_reachStep G M _ (mem_iterate_reach i t)

/-- Every buyer found is reachable. -/
lemma reach_sound (i : Fin k) :
    ∀ t y, y ∈ (reachStep G M)^[t] {i} → ReflTransGen (Section3.dirAdj G M) i y
  | 0, y, hy => by
    obtain rfl := Finset.mem_singleton.mp hy
    exact ReflTransGen.refl
  | t + 1, y, hy => by
    rw [Function.iterate_succ_apply'] at hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact reach_sound i t y hy
    · obtain ⟨x, hx, hxy⟩ := (Finset.mem_filter.mp hy).2
      exact (reach_sound i t x hx).tail hxy

/-- After `k` rounds nothing new is found: until the rounds stop finding buyers, each round
finds at least one, and there are only `k` buyers. -/
lemma reach_fixed (i : Fin k) : reachStep G M (reachFrom G M i) = reachFrom G M i := by
  set f := reachStep G M with hf
  have key : ∀ t, (∃ s ≤ t, f (f^[s] {i}) = f^[s] {i}) ∨ t + 1 ≤ (f^[t] {i}).card := by
    intro t
    induction t with
    | zero => right; simp
    | succ t ih =>
      rcases ih with ⟨s, hs, hfix⟩ | hcard
      · exact Or.inl ⟨s, by omega, hfix⟩
      · by_cases hfix : f (f^[t] {i}) = f^[t] {i}
        · exact Or.inl ⟨t, by omega, hfix⟩
        · right
          rw [Function.iterate_succ_apply']
          have hss : f^[t] {i} ⊂ f (f^[t] {i}) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨subset_reachStep G M _, Ne.symm hfix⟩
          have := Finset.card_lt_card hss
          omega
  rcases key k with ⟨s, hs, hfix⟩ | hcard
  · have hR : reachFrom G M i = f^[s] {i} := by
      have h' : f^[k] {i} = f^[k - s] (f^[s] {i}) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hs]
      unfold reachFrom
      rw [← hf, h']
      exact Function.iterate_fixed hfix (k - s)
    rw [hR]
    exact hfix
  · have := Finset.card_le_univ (f^[k] {i})
    simp only [Fintype.card_fin] at this
    omega

lemma reach_closed (i : Fin k) {x y : Fin k} (hx : x ∈ reachFrom G M i)
    (hxy : Section3.dirAdj G M x y) : y ∈ reachFrom G M i := by
  rw [← reach_fixed G M i]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hxy⟩)

/-- Every reachable buyer is found. -/
lemma reach_complete (i : Fin k) {y : Fin k} (h : ReflTransGen (Section3.dirAdj G M) i y) :
    y ∈ reachFrom G M i := by
  induction h with
  | refl => exact mem_iterate_reach G M i k
  | tail _ hxy ih => exact reach_closed G M i ih hxy

/-- The first buyer from whom not every buyer is reachable, if any. -/
def sinkStart : Option (Fin k) :=
  (List.finRange k).find? fun i => decide (reachFrom G M i ≠ Finset.univ)

variable {G M}

/-- If every buyer reaches every buyer, the open graph is elementary. -/
theorem isElementary_of_sinkStart_none (hM : ∀ i, (i, M i) ∈ G) (h : sinkStart G M = none) :
    Section3.IsElementary k G := by
  rw [Section3.isElementary_iff_isElementaryAt G hM]
  intro i i'
  have hi := List.find?_eq_none.mp h i (List.mem_finRange i)
  simp only [ne_eq, decide_eq_true_eq, not_not] at hi
  exact reach_sound G M i k i' (by rw [← reachFrom, hi]; exact Finset.mem_univ i')

/-- Otherwise, the buyers reachable from the first such buyer form a sink: a proper nonempty set
of buyers that no open edge leaves, after contracting along `M`. Then the open graph is not
elementary. -/
theorem sink_of_sinkStart_some (hM : ∀ i, (i, M i) ∈ G) {i : Fin k}
    (h : sinkStart G M = some i) :
    0 < (reachFrom G M i).card ∧ (reachFrom G M i).card < k ∧
      (∀ x ∈ reachFrom G M i, ∀ ℓ, (x, ℓ) ∈ G → M.symm ℓ ∈ reachFrom G M i) ∧
      ¬ Section3.IsElementary k G := by
  have h' : (List.finRange k).find? (fun i => decide (reachFrom G M i ≠ Finset.univ)) =
      some i := h
  have hne : reachFrom G M i ≠ Finset.univ := by simpa using List.find?_some h'
  have hclosed : ∀ x ∈ reachFrom G M i, ∀ ℓ, (x, ℓ) ∈ G → M.symm ℓ ∈ reachFrom G M i :=
    fun x hx ℓ hxℓ => reach_closed G M i hx (Section3.dirAdj_symm_apply hxℓ)
  refine ⟨Finset.card_pos.mpr ⟨i, mem_iterate_reach G M i k⟩, ?_, hclosed, ?_⟩
  · calc (reachFrom G M i).card < (Finset.univ : Finset (Fin k)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)
      _ = k := by simp
  · intro hel
    have hat := (Section3.isElementary_iff_isElementaryAt G hM).mp hel
    exact hne (Finset.eq_univ_iff_forall.mpr fun y => reach_complete G M i (hat i y))

end Reach

section SinkSplit

variable {V : Fin n → CakeValuation}

/-- The rates of the sink split: the credits held in `pR`, plus `N^{-4}` on each label outside
`L`. -/
def sinkRatesM (pR : Fin k → Reg) (L : Finset (Fin k)) : ProgM n (Fin k → Reg) := do
  let c ← emitConst ((1 / (1000 * (k : ℚ))) ^ 4)
  tabulateM k fun ℓ => if ℓ ∈ L then pure (pR ℓ) else emitAdd (pR ℓ) c

theorem sinkRatesM_spec {regs : List ℝ} {pR : Fin k → Reg} (hpR : ∀ j, pR j < regs.length)
    (L : Finset (Fin k)) :
    ProgSpec (sinkRatesM (n := n) pR L) V regs 0 (k + 1) fun rates regs' =>
      ∀ ℓ, RegHolds regs' (rates ℓ) (sinkRate (fun j => evalReg regs (pR j)) L ℓ) := by
  unfold sinkRatesM
  refine progSpec_bind0 (emitConst_spec ((1 / (1000 * (k : ℚ))) ^ 4)) (by omega)
    fun c r₁ hp₁ hc => ?_
  have hc' : RegHolds r₁ c (((N_scale k : ℝ))⁻¹ ^ 4) := by
    refine ⟨hc.1, ?_⟩
    rw [hc.2, N_scale_cast]
    push_cast
    ring
  refine (tabulateM_spec (op := 1)
    (fun ℓ r regs' => RegHolds regs' r (sinkRate (fun j => evalReg regs (pR j)) L ℓ))
    (fun _ _ _ _ hp h => h.mono hp) fun ℓ regsC hpC => ?_).mono le_rfl (by omega)
      fun _ _ _ h => h
  have hpl : RegHolds regsC (pR ℓ) (evalReg regs (pR ℓ)) :=
    ⟨lt_length_of_isPrefix (hp₁.trans hpC) (hpR ℓ),
      evalReg_of_isPrefix (hp₁.trans hpC) (hpR ℓ)⟩
  refine ProgSpec.ite' (fun hℓ => ProgSpec.pure_le ⟨hpl.1, ?_⟩) (fun hℓ => ?_)
  · rw [hpl.2, sinkRate, ite_eq_left hℓ, add_zero]
  · refine (emitAdd_spec hpl.1 (hc'.mono hpC).1).weaken fun r regs' _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, hpl.2, (hc'.mono hpC).2, sinkRate, ite_eq_right hℓ]

/-- The result of the check: the open graph is elementary, or a one-cell plan that divides into
a sink and its complement. -/
inductive ElemCheck (n k : ℕ) where
  | isElementary
  | split (plan : DivPlanInput n k 1) (sink : Finset (Fin k))

/-- **Disposing of a non-elementary open graph.** We contract along the entry matching `Mentry`
and look for a buyer from whom not every buyer is reachable, which is pure discrete computation.
If there is none, the graph is elementary. Otherwise the buyers reachable from her form a sink
`S`. We support a maximum-weight open matching `M` of the entry table held in `TR` with its
least credits, give each label outside `M(S)` the additional constant rate `N^{-4}`, and divide
the bank into the sink and its complement with `β = N^{-5}`. -/
def checkAndSplitNonElementaryM (U : Chart n) (G : Finset (Fin k × Fin k))
    (Mentry : Equiv.Perm (Fin k)) (TR : Fin k → Fin k → Reg) : ProgM n (ElemCheck n k) :=
  match sinkStart G Mentry with
  | none => pure .isElementary
  | some i => do
    let sol ← Section1.solveMaxMatchingCreditsM k (openB G) TR
    let rates ← sinkRatesM sol.2.1 ((reachFrom G Mentry i).image sol.1)
    let sR ← unspentM rates
    let betaR ← emitConst ((1 / (1000 * (k : ℚ))) ^ 5)
    pure (.split (constPlan U rates sR betaR Finset.univ
      (fun x => decide (x ∈ reachFrom G Mentry i)) sol.1) (reachFrom G Mentry i))

/-- What `checkAndSplitNonElementaryM` establishes. -/
def ElemCheckPost (regs regs' : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (U : Chart n) (G : Finset (Fin k × Fin k)) (Mentry : Equiv.Perm (Fin k))
    (TR : Fin k → Fin k → Reg) : ElemCheck n k → Prop
  | .isElementary => Section3.IsElementary k G
  | .split plan S => ¬ Section3.IsElementary k G ∧ 0 < S.card ∧ S.card < k ∧
      (∀ i ∈ S, ∀ ℓ, (i, ℓ) ∈ G → Mentry.symm ℓ ∈ S) ∧
      plan.pos = Finset.univ ∧ plan.side = (fun i => decide (i ∈ S)) ∧
      plan.M = Section1.maxWeightMatching (fun i j => openB G i j = true)
        (fun i j => evalReg regs (TR i j)) ∧
      nInvPow k 5100 ≤ ((1000 * (k : ℝ)))⁻¹ ^ 5 ∧
      ∃ Sval : ℝ, 3 / 4 ≤ Sval ∧
        plan.Valid regs' V buyer (chartSet regs U) (fun i j => (i, j) ∈ G)
          (fun i j => evalReg regs (TR i j)) Sval (((1000 * (k : ℝ)))⁻¹ ^ 5)

/-- **The cell of the sink split.** When the open graph is not elementary, the one cell of the plan
is the entry bank chart `U` itself, so it has `|U|` segments, and the rest is
`checkAndSplitNonElementaryM_spec`. -/
theorem checkAndSplitNonElementaryM_cells_len (hk : 2 ≤ k) (buyer : Fin k → Fin n)
    {regs : List ℝ} {U : Chart n} (hU : ChartValid regs V (grpSet buyer) U)
    (hpos : ∀ i, 0 < (V (buyer i)).val (chartSet regs U)) (G : Finset (Fin k × Fin k))
    (Mentry : Equiv.Perm (Fin k)) (hMentry : ∀ i, (i, Mentry i) ∈ G)
    {TR : Fin k → Fin k → Reg} (hTR : ∀ i j, TR i j < regs.length)
    (hentry : ∀ i j, (i, j) ∈ G →
      evalReg regs (TR i j) - evalReg regs (TR i (Mentry i)) ≤ tau k) :
    ProgSpec (checkAndSplitNonElementaryM U G Mentry TR) V regs 0
      (Section1.C_match * (k + 1) ^ 4 + 2 * k + 3) fun res regs' =>
      ElemCheckPost regs regs' V buyer U G Mentry TR res ∧
      ∀ plan S, res = .split plan S →
        plan.cells 0 = U ∧ ∑ x : Fin 1, (plan.cells x).length = U.length := by
  unfold checkAndSplitNonElementaryM
  split
  · rename_i hs
    exact ProgSpec.pure_le ⟨isElementary_of_sinkStart_none hMentry hs, fun _ _ h => by cases h⟩
  rename_i i hs
  obtain ⟨hS0, hSk, hsink, hnot⟩ := sink_of_sinkStart_some hMentry hs
  set S := reachFrom G Mentry i with hSdef
  refine progSpec_bind0 (Section1.solveMaxMatchingCreditsM_spec' (V := V) (openB G) TR hTR
    ⟨Mentry, fun i => openB_eq_true.mpr (hMentry i)⟩) (by omega)
    fun sol r₁ hp₁ ⟨hpR, _, hM, hfacts⟩ => ?_
  obtain ⟨hp0, hpk, hsupp, -⟩ := entry_credit_facts (by omega) hfacts hMentry hentry
  set M := sol.1 with hMdef
  set p : Fin k → ℝ := fun j => evalReg r₁ (sol.2.1 j) with hpdef
  -- Every perfect open matching maps the sink onto the same labels.
  have hMopen : ∀ i, (i, M i) ∈ G := fun i => openB_eq_true.mp (hfacts.isOpen i)
  have himage : S.image M = S.image Mentry := by
    refine Finset.eq_of_subset_of_card_le (fun ℓ hℓ => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hℓ
      exact Section3.matching_maps_sink G Mentry M hMopen hsink hx
    · rw [Finset.card_image_of_injective _ Mentry.injective,
        Finset.card_image_of_injective _ M.injective]
  have hclosed : ∀ x ∈ S, ∀ ℓ ∉ S.image M, ¬ (x, ℓ) ∈ G := by
    intro x hx ℓ hℓ hxℓ
    rw [himage] at hℓ
    exact hℓ (Finset.mem_image.mpr ⟨_, hsink x hx ℓ hxℓ, Equiv.apply_symm_apply _ _⟩)
  obtain ⟨-, ⟨hunsp, h34, -⟩, -, -, -, hsplit⟩ := measuredSplit_sink (fun a b => (a, b) ∈ G) M
    (fun i j => evalReg regs (TR i j)) p hp0 hpk hsupp S ⟨hS0, hSk⟩ hclosed
  refine progSpec_bind0 (sinkRatesM_spec hpR (S.image M)) (by omega) fun rates r₂ hp₂ hrates => ?_
  refine progSpec_bind0 (unspentM_spec fun ℓ => (hrates ℓ).1) (by omega) fun sR r₃ hp₃ hsR => ?_
  refine progSpec_bind0 (emitConst_spec ((1 / (1000 * (k : ℚ))) ^ 5)) (by omega)
    fun betaR r₄ hp₄ hbeta => ProgSpec.pure_le
      ⟨?_, fun _ _ h => by cases h; exact ⟨rfl, cells_length_one rfl⟩⟩
  have hpF : regs.IsPrefix r₄ := hp₁.trans (hp₂.trans (hp₃.trans hp₄))
  have hUF := hU.chartSet_of_isPrefix hpF
  have hrateF : ∀ ℓ, RegHolds r₄ (rates ℓ) (sinkRate p (S.image M) ℓ) := fun ℓ =>
    (hrates ℓ).mono (hp₃.trans hp₄)
  have hSval : RegHolds r₄ sR (1 - ∑ ℓ, sinkRate p (S.image M) ℓ) := by
    refine ⟨(hsR.mono hp₄).1, ?_⟩
    rw [(hsR.mono hp₄).2, Finset.sum_congr rfl fun ℓ _ => (hrates ℓ).2]
  refine ⟨hnot, hS0, hSk, hsink, rfl, rfl, hM, sink_beta_ge (by omega), _, by linarith,
    fun _ => hU.of_isPrefix hpF, fun a b hab => absurd (Subsingleton.elim a b) hab,
    fun y => ⟨fun hy => ⟨0, by rw [constPlan, hUF]; exact hy⟩,
      fun ⟨_, hy⟩ => by rw [constPlan, hUF] at hy; exact hy⟩,
    fun _ ℓ => (hrateF ℓ).1, hSval, ⟨hbeta.1, ?_⟩, ?_⟩
  · show evalReg r₄ betaR = _
    rw [hbeta.2]
    push_cast
    ring
  · rw [← N_scale_cast]
    refine hsplit.congr (fun _ _ => Iff.rfl) (fun i _ _ => ?_) (fun _ ℓ => (hrateF ℓ).2)
    show unitVal V buyer (chartSet regs U) (chartSet r₄ U) i = 1
    rw [hUF]
    exact unitVal_self buyer (hpos i)

/-- **The non-elementary check.** Let all `k ≥ 2` buyers be positive on the entry bank `U`, let
`TR` hold the entry table in units of `U`, and let its entry shortfall at the perfect open
matching `Mentry` be at most `τ_k`. Then `checkAndSplitNonElementaryM` uses no query and
`C_match (k + 1)^4 + 2k + 3 = O(k^4)` operations. It reports an elementary graph correctly, and
otherwise it returns a proper nonempty sink `S` and a valid one-cell plan into `S` and its
complement with `S ≥ 3/4` and `β = N^{-5} ≥ N^{-5100}`. -/
theorem checkAndSplitNonElementaryM_spec (hk : 2 ≤ k) (buyer : Fin k → Fin n) {regs : List ℝ}
    {U : Chart n} (hU : ChartValid regs V (grpSet buyer) U)
    (hpos : ∀ i, 0 < (V (buyer i)).val (chartSet regs U)) (G : Finset (Fin k × Fin k))
    (Mentry : Equiv.Perm (Fin k)) (hMentry : ∀ i, (i, Mentry i) ∈ G)
    {TR : Fin k → Fin k → Reg} (hTR : ∀ i j, TR i j < regs.length)
    (hentry : ∀ i j, (i, j) ∈ G →
      evalReg regs (TR i j) - evalReg regs (TR i (Mentry i)) ≤ tau k) :
    ProgSpec (checkAndSplitNonElementaryM U G Mentry TR) V regs 0
      (Section1.C_match * (k + 1) ^ 4 + 2 * k + 3) fun res regs' =>
      ElemCheckPost regs regs' V buyer U G Mentry TR res :=
  (checkAndSplitNonElementaryM_cells_len hk buyer hU hpos G Mentry hMentry hTR hentry).weaken
    fun _ _ _ h => h.1

end SinkSplit

/-! ### Cutting the grants -/

section Grants

variable {V : Fin n → CakeValuation}

/-- Cut off, for buyer `b`, successive prefixes of the values held in `ts` from the chart `C`,
reading the new ends for the group `B`. It returns the grants and the remainder. -/
def cutGrantsM (B : Finset (Fin n)) (b : Fin n) :
    List Reg → Chart n → ProgM n (List (Chart n) × Chart n)
  | [], C => pure ([], C)
  | t :: ts, C => do
    let out ← Section1.cutAndSplitChartM C B b t
    let rest ← cutGrantsM B b ts out.2
    pure (out.1 :: rest.1, rest.2)

/-- The operations of `cutGrantsM` for `L` cuts from a chart of `m` segments read by `c`
buyers. -/
def cutOps (m L c : ℕ) : ℕ := L * (6 * (m + L) + 2 * c + 20)

lemma cutOps_mono {m m' : ℕ} (h : m ≤ m') (L c : ℕ) : cutOps m L c ≤ cutOps m' L c := by
  unfold cutOps
  exact Nat.mul_le_mul_left _ (by omega)

lemma cutOps_mono_c (m L : ℕ) {c c' : ℕ} (h : c ≤ c') : cutOps m L c ≤ cutOps m L c' := by
  unfold cutOps
  exact Nat.mul_le_mul_left _ (by omega)

lemma cutOps_step (m L c : ℕ) : 6 * m + 2 * c + 20 + cutOps (m + 1) L c ≤ cutOps m (L + 1) c := by
  unfold cutOps
  rw [show m + 1 + L = m + (L + 1) by omega, Nat.add_one_mul L]
  omega

/-- What `cutGrantsM B b ts C` establishes, started from `regs` and ending at `regs'`: the grants
and the remainder form one valid chart for `B` that covers the cake of `C`, buyer `b` values the
`ℓ`-th grant at the `ℓ`-th target, and each cut adds at most one segment. -/
structure CutsPost (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n)) (b : Fin n)
    (C : Chart n) (ts : List Reg) (grants : List (Chart n)) (rem : Chart n) (regs' : List ℝ) :
    Prop where
  length_eq : grants.length = ts.length
  valid : ChartValid regs' V B (grants.flatten ++ rem)
  union_eq : chartSet regs' (grants.flatten ++ rem) = chartSet regs C
  val_grant : ∀ ℓ < ts.length,
    (V b).val (chartSet regs' (grants.getD ℓ [])) = evalReg regs (ts.getD ℓ 0)
  val_rem : (V b).val (chartSet regs' rem) =
    (V b).val (chartSet regs C) - (ts.map (evalReg regs)).sum
  length_le : (grants.flatten ++ rem).length ≤ C.length + ts.length

/-- **Cutting the grants.** If the targets are nonnegative and add up to less than buyer `b`'s
value of `C`, the cuts use at most `1 + |B|` queries each. -/
theorem cutGrantsM_spec {B : Finset (Fin n)} {b : Fin n} (hb : b ∈ B) :
    ∀ (ts : List Reg) (C : Chart n) (regs : List ℝ), ChartValid regs V B C →
      (∀ t ∈ ts, t < regs.length ∧ 0 ≤ evalReg regs t) →
      (ts.map (evalReg regs)).sum < (V b).val (chartSet regs C) →
      ProgSpec (cutGrantsM B b ts C) V regs (ts.length * (1 + B.card))
        (cutOps C.length ts.length B.card) fun out regs' =>
        CutsPost regs V B b C ts out.1 out.2 regs'
  | [], C, regs, hC, _, _ => by
    rw [cutGrantsM]
    exact ProgSpec.pure_le ⟨rfl, by simpa using hC, by simp,
      fun ℓ hℓ => absurd hℓ (Nat.not_lt_zero _), by simp, by simp⟩
  | t :: ts, C, regs, hC, hts, hsum => by
    have ht := hts t List.mem_cons_self
    have hts' : ∀ t' ∈ ts, t' < regs.length ∧ 0 ≤ evalReg regs t' := fun t' h =>
      hts t' (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.sum_cons] at hsum
    have hsum0 : 0 ≤ (ts.map (evalReg regs)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hx
        exact (hts' t' ht').2
    have hne : C ≠ [] := by
      rintro rfl
      rw [Section1.chartSet_nil, CakeValuation.val_empty] at hsum
      linarith [ht.2]
    rw [cutGrantsM]
    refine ProgSpec.bind_le (Section1.cutAndSplitChartM_spec hC hne hb ht.1 ht.2 (by linarith))
      (fun out regs₁ hp₁ hcut => ?_) (q₂ := ts.length * (1 + B.card) + 0)
      (op₂ := cutOps (C.length + 1) ts.length B.card + 0)
      (by rw [List.length_cons, Nat.add_one_mul]; omega)
      (by have := cutOps_step C.length ts.length B.card; rw [List.length_cons]; omega)
    have hval₁ : ∀ t' ∈ ts, evalReg regs₁ t' = evalReg regs t' := fun t' h =>
      evalReg_of_isPrefix hp₁ (hts' t' h).1
    have hmap : ts.map (evalReg regs₁) = ts.map (evalReg regs) := List.map_congr_left hval₁
    have hts₁ : ∀ t' ∈ ts, t' < regs₁.length ∧ 0 ≤ evalReg regs₁ t' := fun t' h =>
      ⟨lt_length_of_isPrefix hp₁ (hts' t' h).1, by rw [hval₁ t' h]; exact (hts' t' h).2⟩
    have hsum₁ : (ts.map (evalReg regs₁)).sum < (V b).val (chartSet regs₁ out.2) := by
      rw [hmap, hcut.val_right]; linarith
    have hlen₂ : out.2.length ≤ C.length + 1 := by have := hcut.length_le; omega
    refine ProgSpec.bind_le ((cutGrantsM_spec hb ts out.2 regs₁ hcut.right_valid hts₁ hsum₁).mono
      le_rfl (cutOps_mono hlen₂ _ _) fun _ _ _ h => h)
      (fun rest regs₂ hp₂ hrest => ProgSpec.pure ?_) (q₂ := 0) (op₂ := 0) le_rfl le_rfl
    have hL₂ := hcut.left_valid.chartSet_of_isPrefix hp₂
    refine ⟨by simp [hrest.length_eq], ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, List.append_assoc]
      refine (hcut.left_valid.of_isPrefix hp₂).append hrest.valid ?_
      rw [hL₂, hrest.union_eq]
      exact hcut.disjoint
    · rw [List.flatten_cons, List.append_assoc, Section1.chartSet_append, hL₂, hrest.union_eq,
        hcut.union_eq]
    · intro ℓ hℓ
      rcases ℓ with _ | ℓ
      · rw [List.getD_cons_zero, List.getD_cons_zero, hL₂, hcut.val_left]
      · rw [List.getD_cons_succ, List.getD_cons_succ]
        have hℓ' : ℓ < ts.length := by simpa using hℓ
        rw [hrest.val_grant ℓ hℓ']
        exact hval₁ _ (by rw [List.getD_eq_getElem _ _ hℓ']; exact List.getElem_mem hℓ')
    · rw [hrest.val_rem, hmap, hcut.val_right, List.map_cons, List.sum_cons]
      ring
    · have h1 := hrest.length_le
      have h2 := hcut.length_le
      simp only [List.flatten_cons, List.append_assoc, List.length_append,
        List.length_cons] at h1 h2 ⊢
      omega

/-- The reference values: label `j` gets `p_j + (1 - h/20 - ∑ p)/k`, and the bank keeps `h/20`. -/
def payRefsM (pR : Fin k → Reg) (hR : Reg) : ProgM n ((Fin k → Reg) × Reg) := do
  let sR ← unspentM pR
  let c20 ← emitConst (1 / 20)
  let h20 ← emitMul hR c20
  let a ← emitSub sR h20
  let ck ← emitConst (1 / (k : ℚ))
  let u ← emitMul a ck
  let fR ← tabulateM k fun j => emitAdd (pR j) u
  pure (fR, h20)

theorem payRefsM_spec {regs : List ℝ} {pR : Fin k → Reg} (hpR : ∀ j, pR j < regs.length)
    {hR : Reg} (hhR : hR < regs.length) :
    ProgSpec (payRefsM (n := n) pR hR) V regs 0 (2 * k + 6) fun refs regs' =>
      (∀ j, RegHolds regs' (refs.1 j)
        (grantRef (fun j => evalReg regs (pR j)) (evalReg regs hR) j)) ∧
      RegHolds regs' refs.2 (remRef (evalReg regs hR)) := by
  unfold payRefsM
  refine progSpec_bind0 (unspentM_spec hpR) (by omega) fun sR r₁ hp₁ hsR => ?_
  refine progSpec_bind0 (emitConst_spec (1 / 20)) (by omega) fun c20 r₂ hp₂ hc20 => ?_
  refine progSpec_bind0 (emitMul_spec (lt_length_of_isPrefix (hp₁.trans hp₂) hhR) hc20.1)
    (by omega) fun h20 r₃ hp₃ hh20 => ?_
  have hh20' : RegHolds r₃ h20 (remRef (evalReg regs hR)) := by
    refine ⟨hh20.1, ?_⟩
    rw [hh20.2, hc20.2, evalReg_of_isPrefix (hp₁.trans hp₂) hhR, remRef]
    push_cast; ring
  refine progSpec_bind0 (emitSub_spec ((hsR.mono hp₂).mono hp₃).1 hh20'.1) (by omega)
    fun a r₄ hp₄ ha => ?_
  refine progSpec_bind0 (emitConst_spec (1 / (k : ℚ))) (by omega) fun ck r₅ hp₅ hck => ?_
  refine progSpec_bind0 (emitMul_spec (lt_length_of_isPrefix hp₅ ha.1) hck.1) (by omega)
    fun u r₆ hp₆ hu => ?_
  have hu' : RegHolds r₆ u ((1 - evalReg regs hR / 20 - ∑ j, evalReg regs (pR j)) / k) := by
    refine ⟨hu.1, ?_⟩
    rw [hu.2, hck.2, evalReg_of_isPrefix hp₅ ha.1, ha.2, ((hsR.mono hp₂).mono hp₃).2, hh20'.2,
      remRef]
    push_cast; ring
  have hp₆' : regs.IsPrefix r₆ :=
    hp₁.trans (hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans hp₆))))
  refine progSpec_bind0 (tabulateM_spec (op := 1) (fun j r regs' => RegHolds regs' r
      (grantRef (fun j => evalReg regs (pR j)) (evalReg regs hR) j))
    (fun _ _ _ _ hp h => h.mono hp) fun j regsC hpC => ?_) (by omega)
    fun fR r₇ hp₇ hfR => ProgSpec.pure_le ⟨hfR, hh20'.mono
      (hp₄.trans (hp₅.trans (hp₆.trans hp₇)))⟩
  refine (emitAdd_spec (lt_length_of_isPrefix (hp₆'.trans hpC) (hpR j)) (hu'.mono hpC).1).weaken
    fun r regs' _ hr => ⟨hr.1, ?_⟩
  rw [hr.2, evalReg_of_isPrefix (hp₆'.trans hpC) (hpR j), (hu'.mono hpC).2, grantRef]

/-- The tolerance `τ_k h / 200`. -/
def tolM (hR : Reg) : ProgM n Reg := do
  let c ← emitConst ((1 / (1000 * (k : ℚ))) ^ 12 / 200)
  emitMul hR c

theorem tolM_spec {regs : List ℝ} {hR : Reg} (hhR : hR < regs.length) :
    ProgSpec (tolM (n := n) (k := k) hR) V regs 0 2 fun tol regs' =>
      RegHolds regs' tol (tau k * evalReg regs hR / 200) := by
  unfold tolM
  refine progSpec_bind0 (emitConst_spec ((1 / (1000 * (k : ℚ))) ^ 12 / 200)) (by omega)
    fun c r₁ hp₁ hc => ?_
  refine (emitMul_spec (lt_length_of_isPrefix hp₁ hhR) hc.1).weaken fun tol regs' _ ht =>
    ⟨ht.1, ?_⟩
  rw [ht.2, hc.2, evalReg_of_isPrefix hp₁ hhR, tau]
  push_cast; ring

/-- For every piece `c` and every buyer `i`, whether buyer `i`'s value of the piece in units of
the bank differs from its reference value by more than the tolerance. -/
def testPiecesM (buyer : Fin k → Fin n) (pieces : List (Chart n)) (totR : Fin k → Reg)
    (refR : Fin (k + 1) → Reg) (tol : Reg) : ProgM n (Fin (k + 1) → Fin k → Bool) := do
  let z ← emitConst 0
  tabulateM (k + 1) fun c => tabulateM k fun i => do
    let a ← totalChartValM (pieces.getD c []) (buyer i)
    let x ← emitDiv a (totR i)
    let dlt ← emitSub x (refR c)
    let ab ← emitAbs dlt z
    emitLt tol ab

theorem testPiecesM_spec (buyer : Fin k → Fin n) {regs : List ℝ} {pieces : List (Chart n)}
    {L : ℕ} (hval : ∀ c : ℕ, ChartValid regs V (grpSet buyer) (pieces.getD c []))
    (hlen : ∀ c : ℕ, (pieces.getD c []).length ≤ L) {bank : Set ℝ} {totR : Fin k → Reg}
    (hpos : ∀ i, 0 < (V (buyer i)).val bank)
    (htot : ∀ i, RegHolds regs (totR i) ((V (buyer i)).val bank))
    {refR : Fin (k + 1) → Reg} {ref : Fin (k + 1) → ℝ} (href : ∀ c, RegHolds regs (refR c) (ref c))
    {tol : Reg} {τ : ℝ} (htol : RegHolds regs tol τ) :
    ProgSpec (testPiecesM buyer pieces totR refR tol) V regs 0 (1 + (k + 1) * (k * (L + 6)))
      fun tab _ => ∀ (c : Fin (k + 1)) (i : Fin k), tab c i = true ↔
        τ < |unitVal V buyer bank (chartSet regs (pieces.getD c [])) i - ref c| := by
  unfold testPiecesM
  refine progSpec_bind0 (emitConst_spec 0) (by omega) fun z r₁ hp₁ hz => ?_
  refine (tabulateM_spec (op := k * (L + 6)) (fun c (f : Fin k → Bool) _ => ∀ i, f i = true ↔
      τ < |unitVal V buyer bank (chartSet regs (pieces.getD c [])) i - ref c|)
    (fun _ _ _ _ _ h => h) fun c regsC hpC => ?_).mono le_rfl (by omega) fun _ _ _ h => h
  refine tabulateM_spec (op := L + 6) (fun i b _ => b = true ↔
      τ < |unitVal V buyer bank (chartSet regs (pieces.getD c [])) i - ref c|)
    (fun _ _ _ _ _ h => h) fun i regsI hpI => ?_
  have hpI' : regs.IsPrefix regsI := hp₁.trans (hpC.trans hpI)
  have hC := (hval c).of_isPrefix hpI'
  refine progSpec_bind0 ((totalChartValM_spec hC (mem_grpSet buyer i)).mono le_rfl
    (op₂ := L + 1) (by have := hlen c; omega) fun _ _ _ h => h) (by omega)
    fun a q₁ hq₁ ha => ?_
  rw [(hval c).chartSet_of_isPrefix hpI'] at ha
  have htot₁ := (htot i).mono (hpI'.trans hq₁)
  refine progSpec_bind0 (emitDiv_spec ha.1 htot₁.1 (by rw [htot₁.2]; exact (hpos i).ne'))
    (by omega) fun x q₂ hq₂ hx => ?_
  have href₂ := (href c).mono (hpI'.trans (hq₁.trans hq₂))
  refine progSpec_bind0 (emitSub_spec hx.1 href₂.1) (by omega) fun dlt q₃ hq₃ hdlt => ?_
  have hz₃ : RegHolds q₃ z 0 :=
    ⟨lt_length_of_isPrefix (hpC.trans (hpI.trans (hq₁.trans (hq₂.trans hq₃)))) hz.1, by
      rw [evalReg_of_isPrefix (hpC.trans (hpI.trans (hq₁.trans (hq₂.trans hq₃)))) hz.1, hz.2]
      simp⟩
  refine progSpec_bind0 (emitAbs_spec hdlt.1 hz₃.1 hz₃.2) (by omega) fun ab q₄ hq₄ hab => ?_
  have htol₄ := htol.mono (hpI'.trans (hq₁.trans (hq₂.trans (hq₃.trans hq₄))))
  refine (emitLt_spec htol₄.1 hab.1).mono le_rfl (by omega) fun bb _ _ hbb => ?_
  rw [hbb.2.1, htol₄.2, hab.2, hdlt.2, hx.2, ha.2, htot₁.2, href₂.2]
  rfl

end Grants

/-! ### Paying the slacks -/

section Pay

variable {V : Fin n → CakeValuation}

/-- The state of a group in an ordinary stage: the bank, the bundles of the labels, the open
graph, and the matching. -/
structure StageState (n k : ℕ) where
  bank : Chart n
  bundles : Fin k → List RegInterval
  G : Finset (Fin k × Fin k)
  M : Equiv.Perm (Fin k)

/-- The outcome of paying the slacks: a measured split of the bank, or the retired marks. -/
inductive PayResult (n k : ℕ) where
  | split (plan : DivPlanInput n k 2)
  | retired (st : StageState n k)

/-- The reference register of piece `c`: the grant to label `c` for `c < k`, and the remainder
for `c = k`. -/
def refReg (refs : (Fin k → Reg) × Reg) (c : Fin (k + 1)) : Reg :=
  if hc : c.val < k then refs.1 ⟨c.val, hc⟩ else refs.2

/-- The first piece that some buyer values far from its reference value, if any. -/
def firstBad (tab : Fin (k + 1) → Fin k → Bool) : Option (Fin (k + 1)) :=
  (List.finRange (k + 1)).find? fun c => (List.finRange k).any (tab c)

/-- The state after paying the slacks: each label's bundle gets its grant, the remainder is the
new bank, and the marked edges are deleted. -/
def retireState (st : StageState n k) (marks : Finset (Fin k × Fin k)) (grants : List (Chart n))
    (rem : Chart n) : StageState n k where
  bank := rem
  bundles := fun j => st.bundles j ++ chartSegs (grants.getD j [])
  G := st.G \ marks
  M := st.M

/-- **Paying the slacks.** The reference buyer `r` cuts from the bank, for each label `j` in
turn, an interval of value `p_j + (1 - h/20 - ∑ p)/k` in units of the bank, which leaves `h/20`
in the bank. Every buyer reads every grant and the remainder. If some buyer's value of some piece
differs from its reference value by more than `τ_k h / 200`, we undo the grants and split the
bank into this piece and the rest with the supporting credits. Otherwise each label gets its
grant, the remainder is the new bank, and the marks are deleted. -/
def payTheSlacksM (buyer : Fin k → Fin n) (r : Fin k) (st : StageState n k)
    (marks : Finset (Fin k × Fin k)) (pR : Fin k → Reg) (hR : Reg) :
    ProgM n (PayResult n k) := do
  let totR ← tabulateM k fun i => totalChartValM st.bank (buyer i)
  let refs ← payRefsM pR hR
  let tR ← tabulateM k fun j => emitMul (refs.1 j) (totR r)
  let cuts ← cutGrantsM (grpSet buyer) (buyer r) ((List.finRange k).map tR) st.bank
  let tol ← tolM (k := k) hR
  let tab ← testPiecesM buyer (cuts.1 ++ [cuts.2]) totR (refReg refs) tol
  match firstBad tab with
  | some c => do
    let plan ← buildMeasuredSplitPlanM buyer ((cuts.1 ++ [cuts.2]).getD c [])
      ((cuts.1 ++ [cuts.2]).eraseIdx c).flatten st.M pR
    pure (.split plan)
  | none => pure (.retired (retireState st marks cuts.1 cuts.2))

/-- The program of `payTheSlacksM` on the bank chart `bank` with the matching `M`, which leaves
the outcome to the caller: `onSplit` receives the plan of a split, and `onRetire` the grants and
the remainder of a retirement. -/
def payCoreM {γ : Type} (buyer : Fin k → Fin n) (r : Fin k) (bank : Chart n)
    (M : Equiv.Perm (Fin k)) (pR : Fin k → Reg) (hR : Reg) (onSplit : DivPlanInput n k 2 → γ)
    (onRetire : List (Chart n) → Chart n → γ) : ProgM n γ := do
  let totR ← tabulateM k fun i => totalChartValM bank (buyer i)
  let refs ← payRefsM pR hR
  let tR ← tabulateM k fun j => emitMul (refs.1 j) (totR r)
  let cuts ← cutGrantsM (grpSet buyer) (buyer r) ((List.finRange k).map tR) bank
  let tol ← tolM (k := k) hR
  let tab ← testPiecesM buyer (cuts.1 ++ [cuts.2]) totR (refReg refs) tol
  match firstBad tab with
  | some c => do
    let plan ← buildMeasuredSplitPlanM buyer ((cuts.1 ++ [cuts.2]).getD c [])
      ((cuts.1 ++ [cuts.2]).eraseIdx c).flatten M pR
    pure (onSplit plan)
  | none => pure (onRetire cuts.1 cuts.2)

theorem payTheSlacksM_eq_core (buyer : Fin k → Fin n) (r : Fin k) (st : StageState n k)
    (marks : Finset (Fin k × Fin k)) (pR : Fin k → Reg) (hR : Reg) :
    payTheSlacksM buyer r st marks pR hR = payCoreM buyer r st.bank st.M pR hR PayResult.split
      fun grants rem => .retired (retireState st marks grants rem) := rfl

/-- The values of the current label bundles in units of the bank. -/
noncomputable def bankTable (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (st : StageState n k) (i j : Fin k) : ℝ :=
  unitVal V buyer (chartSet regs st.bank) (evalBundle regs (st.bundles j)) i

/-- The operations of `payTheSlacksM` on a bank chart of `m` segments. -/
def payOps (k m : ℕ) : ℕ :=
  k * (m + 1) + (2 * k + 6) + k + cutOps m k k + 2 + (1 + (k + 1) * (k * (m + k + 6))) +
    splitPlanOps k (m + k) 0

/-- What `payTheSlacksM` establishes. After a split, the plan is a valid measured split of the
bank with the supporting credits, `s ≥ 3/4`, a range `D ≥ N^{-3176}`, and `β ≥ N^{-5100}`. After
a retirement, the marks are deleted with `Z` shrinking by the factor `63/64`, each marked buyer
values her own new bundle more than the marked label's new bundle and the whole new bank
together (witness domination), and every remaining open comparison has shortfall at most `τ_k`
times her value of the new bank (the entry invariant on the new bank). -/
def PayPost (regs regs' : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (st : StageState n k) (marks : Finset (Fin k × Fin k)) (pR : Fin k → Reg) (nZ : ℕ)
    (t : Fin k → ℕ) : PayResult n k → Prop
  | .split plan => plan.M = st.M ∧ plan.pos = Finset.univ ∧
      ∃ s D : ℝ, s = 1 - ∑ j, evalReg regs (pR j) ∧ 3 / 4 ≤ s ∧ nInvPow k 3176 ≤ D ∧
        nInvPow k 5100 ≤ s * D / (1000 * (k : ℝ) ^ 2) ∧
        plan.Valid regs' V buyer (chartSet regs st.bank) (fun i j => (i, j) ∈ st.G)
          (bankTable regs V buyer st) (3 * s / 4) (s * D / (1000 * (k : ℝ) ^ 2))
  | .retired st' => st'.M = st.M ∧ st'.G = st.G \ marks ∧
      Section3.Z_val nZ t st'.G ≤ (63 / 64 : ℝ) * Section3.Z_val nZ t st.G ∧
      st'.G.card < st.G.card ∧
      ChartValid regs' V (grpSet buyer) st'.bank ∧
      chartSet regs' st'.bank ⊆ chartSet regs st.bank ∧
      (∀ j, ∀ I ∈ st'.bundles j, ValidRegInterval regs' I) ∧
      (∀ j, evalBundle regs (st.bundles j) ⊆ evalBundle regs' (st'.bundles j)) ∧
      (∀ j, Disjoint (evalBundle regs' (st'.bundles j)) (chartSet regs' st'.bank)) ∧
      (∀ i, 0 < (V (buyer i)).val (chartSet regs' st'.bank)) ∧
      (∀ i, (i, st'.M i) ∈ st'.G) ∧
      (∀ e ∈ marks, (V (buyer e.1)).val (evalBundle regs' (st'.bundles e.2)) +
          (V (buyer e.1)).val (chartSet regs' st'.bank) <
        (V (buyer e.1)).val (evalBundle regs' (st'.bundles (st'.M e.1)))) ∧
      (∀ i j, (i, j) ∈ st'.G →
        (V (buyer i)).val (evalBundle regs' (st'.bundles j)) -
            (V (buyer i)).val (evalBundle regs' (st'.bundles (st'.M i))) ≤
          tau k * (V (buyer i)).val (chartSet regs' st'.bank))

lemma evalBundle_append (regs : List ℝ) (L₁ L₂ : List RegInterval) :
    evalBundle regs (L₁ ++ L₂) = evalBundle regs L₁ ∪ evalBundle regs L₂ :=
  Section1.biUnion_list_append _ _ _

lemma evalBundle_of_isPrefix {regs regs' : List ℝ} {L : List RegInterval}
    (hv : ∀ I ∈ L, ValidRegInterval regs I) (h : regs <+: regs') :
    evalBundle regs' L = evalBundle regs L :=
  Set.iUnion₂_congr fun I hI => RegInterval.toSet_of_isPrefix h (hv I hI)

/-- Every piece of a valid chart `P.flatten` is a valid chart, no longer than `P.flatten`. -/
lemma piece_valid {regs : List ℝ} {B : Finset (Fin n)} {P : List (Chart n)}
    (hP : ChartValid regs V B P.flatten) (c : ℕ) :
    ChartValid regs V B (P.getD c []) ∧ (P.getD c []).length ≤ P.flatten.length := by
  by_cases hc : c < P.length
  · rw [List.getD_eq_getElem _ _ hc]
    have hsub := List.sublist_flatten_of_mem (List.getElem_mem hc)
    exact ⟨hP.sublist hsub, hsub.length_le⟩
  · rw [List.getD_eq_default _ _ (by omega)]
    exact ⟨Section1.ChartValid.nil, by simp⟩

/-- **Undoing the grants.** Piece `c` and the concatenation of the other pieces form a two-cell
partition of the cake of `P.flatten`. -/
lemma pieces_split {regs : List ℝ} {B : Finset (Fin n)} {P : List (Chart n)}
    (hP : ChartValid regs V B P.flatten) {c : ℕ} (hc : c < P.length) :
    ChartValid regs V B (P.getD c []) ∧ ChartValid regs V B (P.eraseIdx c).flatten ∧
    Disjoint (chartSet regs (P.getD c [])) (chartSet regs (P.eraseIdx c).flatten) ∧
    chartSet regs (P.getD c []) ∪ chartSet regs (P.eraseIdx c).flatten =
      chartSet regs P.flatten ∧
    (P.getD c []).length + ((P.eraseIdx c).flatten).length = P.flatten.length := by
  have hperm : (P.getD c [] ++ (P.eraseIdx c).flatten).Perm P.flatten := by
    rw [List.getD_eq_getElem _ _ hc]
    have := (List.getElem_cons_eraseIdx_perm hc).flatten
    rwa [List.flatten_cons] at this
  have hv : ChartValid regs V B (P.getD c [] ++ (P.eraseIdx c).flatten) :=
    ⟨fun s hs => hP.seg_valid s (hperm.subset hs),
      (hperm.pairwise_iff (fun h => h.symm)).mpr hP.pairwise_disjoint⟩
  have hpw := hv.pairwise_disjoint
  rw [List.pairwise_append] at hpw
  refine ⟨hv.sublist (List.sublist_append_left _ _), hv.sublist (List.sublist_append_right _ _),
    Section1.disjoint_biUnion_list hpw.2.2, ?_, ?_⟩
  · rw [← Section1.chartSet_append]
    ext x
    simp only [chartSet, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨s, hs, hx⟩ => ⟨s, hperm.subset hs, hx⟩,
      fun ⟨s, hs, hx⟩ => ⟨s, hperm.symm.subset hs, hx⟩⟩
  · rw [← List.length_append]
    exact hperm.length_eq

lemma getD_pieces_lt {grants : List (Chart n)} {rem : Chart n} {c : ℕ}
    (hc : c < grants.length) : (grants ++ [rem]).getD c [] = grants.getD c [] := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hc,
    List.getElem_append_left hc]

lemma getD_pieces_rem {grants : List (Chart n)} {rem : Chart n} :
    (grants ++ [rem]).getD grants.length [] = rem := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

lemma unitVal_mul (buyer : Fin k → Fin n) {bank X : Set ℝ} {i : Fin k}
    (hpos : 0 < (V (buyer i)).val bank) :
    (V (buyer i)).val bank * unitVal V buyer bank X i = (V (buyer i)).val X := by
  unfold unitVal
  field_simp

lemma piece_subset {regs : List ℝ} (P : List (Chart n)) (c : ℕ) :
    chartSet regs (P.getD c []) ⊆ chartSet regs P.flatten := by
  by_cases hc : c < P.length
  · rw [List.getD_eq_getElem _ _ hc]
    exact Section1.chartSet_mono (List.sublist_flatten_of_mem (List.getElem_mem hc))
  · rw [List.getD_eq_default _ _ (by omega), Section1.chartSet_nil]
    exact Set.empty_subset _

lemma splitPlanOps_mono {a b c : ℕ} (h : a + b ≤ c) (k : ℕ) :
    splitPlanOps k a b ≤ splitPlanOps k c 0 := by
  unfold splitPlanOps
  have : k * (a + b + 4) ≤ k * (c + 0 + 4) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Paying the slacks uses at most `2 k^2 + 2 k` queries. -/
lemma pay_queries_le (k : ℕ) : k * (k + 1) ≤ 2 * k ^ 2 + 2 * k := by
  nlinarith

/-- `payOps k m = k^3 + k^2 m + 17 k^2 + 9 k m + 44 k + 29 ≤ 100 (k + 1)^2 (k + m + 1)`. This is
`O(k^4)` operations on a bank chart of `O(k^2)` segments. -/
lemma payOps_le (k m : ℕ) : payOps k m ≤ 100 * (k + 1) ^ 2 * (k + m + 1) := by
  unfold payOps cutOps splitPlanOps
  nlinarith [Nat.zero_le (k * m), Nat.zero_le (k * k * m), Nat.zero_le (k * k * k),
    Nat.zero_le (k * k)]

/-- The grants and the remainder of a retirement, as charts in `regs'`: `k` grants that form,
with the remainder, one valid chart for the group, which covers the bank and has at most `k`
more segments than the bank. -/
structure GrantsPost (regs regs' : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (bank : Chart n) (grants : List (Chart n)) (rem : Chart n) : Prop where
  length_eq : grants.length = k
  valid : ChartValid regs' V (grpSet buyer) (grants.flatten ++ rem)
  union_eq : chartSet regs' (grants.flatten ++ rem) = chartSet regs bank
  length_le : (grants.flatten ++ rem).length ≤ bank.length + k

/-- **Paying the slacks, for any outcome.** This is `payTheSlacksM_spec` for `payCoreM`. A split
also has at most `k` more segments in its two cells than the bank, and a retirement also returns
the grants and the remainder as charts (`GrantsPost`). -/
theorem payCoreM_spec (hk : 2 ≤ k) (buyer : Fin k → Fin n) (r : Fin k) {regs : List ℝ}
    (st : StageState n k) (hB : ChartValid regs V (grpSet buyer) st.bank)
    (hpos : ∀ i, 0 < (V (buyer i)).val (chartSet regs st.bank))
    (hbv : ∀ j, ∀ I ∈ st.bundles j, ValidRegInterval regs I)
    (hbdisj : ∀ j, Disjoint (evalBundle regs (st.bundles j)) (chartSet regs st.bank))
    (hMopen : ∀ i, (i, st.M i) ∈ st.G) {pR : Fin k → Reg} (hpR : ∀ j, pR j < regs.length)
    (hp : ∀ j, 0 ≤ evalReg regs (pR j)) (hpsum : ∑ j, evalReg regs (pR j) ≤ 1 / 4)
    (hsupp : ∀ i j, (i, j) ∈ st.G → bankTable regs V buyer st i j + evalReg regs (pR j) ≤
      bankTable regs V buyer st i (st.M i) + evalReg regs (pR (st.M i)))
    {hR : Reg} (hhR : hR < regs.length) (hh0 : nInvPow k 3163 ≤ evalReg regs hR)
    (hh1 : evalReg regs hR ≤ 1) (marks : Finset (Fin k × Fin k)) (hmsub : marks ⊆ st.G)
    (hmne : marks.Nonempty)
    (hmarks : ∀ e ∈ marks, evalReg regs hR ≤
      supportedSlack (bankTable regs V buyer st) st.M (fun j => evalReg regs (pR j)) e.1 e.2)
    (nZ : ℕ) (t : Fin k → ℕ)
    (hZ : Section3.Z_val nZ t (st.G \ marks) ≤ (63 / 64 : ℝ) * Section3.Z_val nZ t st.G)
    {γ : Type} (onSplit : DivPlanInput n k 2 → γ) (onRetire : List (Chart n) → Chart n → γ)
    {Post : γ → List ℝ → Prop}
    (hsplit : ∀ plan regs', regs.IsPrefix regs' →
      PayPost regs regs' V buyer st marks pR nZ t (.split plan) →
      ∑ x : Fin 2, (plan.cells x).length ≤ st.bank.length + k → Post (onSplit plan) regs')
    (hretire : ∀ grants rem regs', regs.IsPrefix regs' →
      PayPost regs regs' V buyer st marks pR nZ t (.retired (retireState st marks grants rem)) →
      GrantsPost regs regs' V buyer st.bank grants rem → Post (onRetire grants rem) regs') :
    ProgSpec (payCoreM buyer r st.bank st.M pR hR onSplit onRetire) V regs (k * (k + 1))
      (payOps k st.bank.length) Post := by
  set p : Fin k → ℝ := fun j => evalReg regs (pR j) with hpdef
  set η := evalReg regs hR with hηdef
  set bank := chartSet regs st.bank with hbankdef
  set m := st.bank.length with hm
  set T := bankTable regs V buyer st with hTdef
  have hk0 : 0 < k := by omega
  have hη : 0 < η := lt_of_lt_of_le (nInvPow_pos (by omega) _) hh0
  obtain ⟨hgref0, hrem0, hrefsum⟩ := payRefs_spec hk0 p hp hpsum hη hh1
  have hops : payOps k m = k * (m + 1) + (2 * k + 6) + k + cutOps m k k + 2 +
      (1 + (k + 1) * (k * (m + k + 6))) + splitPlanOps k (m + k) 0 := rfl
  unfold payCoreM
  -- Every buyer's value of the bank.
  refine ProgSpec.bind_sub (tabulateM_spec (op := m + 1)
      (fun i x regs' => RegHolds regs' x ((V (buyer i)).val bank))
      (fun _ _ _ _ hq hx => hx.mono hq) fun i regsC hpC => ?_) (Nat.zero_le _) (by omega)
    fun totR r₁ hp₁ htot => ?_
  · have h' := totalChartValM_spec (hB.of_isPrefix hpC) (mem_grpSet buyer i)
    rwa [hB.chartSet_of_isPrefix hpC] at h'
  -- The reference values.
  refine ProgSpec.bind_sub (payRefsM_spec (fun j => lt_length_of_isPrefix hp₁ (hpR j))
      (lt_length_of_isPrefix hp₁ hhR)) (Nat.zero_le _) (by omega) fun refs r₂ hp₂ hrefs => ?_
  obtain ⟨hfR, hh20⟩ := hrefs
  simp only [evalReg_of_isPrefix hp₁ (hpR _), evalReg_of_isPrefix hp₁ hhR] at hfR hh20
  -- The targets of the reference buyer.
  refine ProgSpec.bind_sub (tabulateM_spec (op := 1)
      (fun j x regs' => RegHolds regs' x (grantRef p η j * (V (buyer r)).val bank))
      (fun _ _ _ _ hq hx => hx.mono hq) fun j regsC hpC => ?_) (Nat.zero_le _) (by omega)
    fun tR r₃ hp₃ htR => ?_
  · have hf := (hfR j).mono hpC
    have hb := (htot r).mono (hp₂.trans hpC)
    refine (emitMul_spec hf.1 hb.1).weaken fun x regs' _ hx => ⟨hx.1, ?_⟩
    rw [hx.2, hf.2, hb.2]
  -- The grants.
  set ts := (List.finRange k).map tR with hts
  have htslen : ts.length = k := by simp [hts]
  have htsget : ∀ (j : ℕ) (hj : j < k), ts.getD j 0 = tR ⟨j, hj⟩ := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by rw [htslen]; exact hj)]
    simp [hts]
  have hts_valid : ∀ x ∈ ts, x < r₃.length ∧ 0 ≤ evalReg r₃ x := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    refine ⟨(htR j).1, ?_⟩
    rw [(htR j).2]
    exact mul_nonneg (hgref0 j) ((V _).val_nonneg _)
  have hgsum : ∑ j, grantRef p η j = 1 - remRef η := by linarith
  have hts_sum : (ts.map (evalReg r₃)).sum = (1 - remRef η) * (V (buyer r)).val bank := by
    rw [hts, List.map_map, ← hgsum, Finset.sum_mul, Fin.sum_univ_def]
    congr 1
    exact List.map_congr_left fun j _ => (htR j).2
  have hp₀₃ : regs.IsPrefix r₃ := hp₁.trans (hp₂.trans hp₃)
  have hB₃ := hB.of_isPrefix hp₀₃
  have hbank₃ : chartSet r₃ st.bank = bank := hB.chartSet_of_isPrefix hp₀₃
  have hsum_lt : (ts.map (evalReg r₃)).sum < (V (buyer r)).val (chartSet r₃ st.bank) := by
    rw [hts_sum, hbank₃]
    have := hpos r
    nlinarith
  refine ProgSpec.bind_sub ((cutGrantsM_spec (mem_grpSet buyer r) ts st.bank r₃ hB₃ hts_valid
      hsum_lt).mono (q₂ := k * (k + 1)) (op₂ := cutOps m k k)
      (by rw [htslen]; exact Nat.mul_le_mul_left _ (by have := card_grpSet_le buyer; omega))
      (by rw [htslen]; exact cutOps_mono_c _ _ (card_grpSet_le buyer)) fun _ _ _ h => h)
    (by omega) (by omega) fun cuts r₄ hp₄ hcuts => ?_
  obtain ⟨grants, rem⟩ := cuts
  set P := grants ++ [rem] with hP
  have hglen : grants.length = k := hcuts.length_eq.trans htslen
  have hPflat : P.flatten = grants.flatten ++ rem := by simp [hP]
  have hPvalid : ChartValid r₄ V (grpSet buyer) P.flatten := hPflat ▸ hcuts.valid
  have hPunion : chartSet r₄ P.flatten = bank := by rw [hPflat, hcuts.union_eq, hbank₃]
  have hPlen : P.flatten.length ≤ m + k := by
    rw [hPflat]; have := hcuts.length_le; rw [htslen] at this; exact this
  have hPlength : P.length = k + 1 := by simp [hP, hglen]
  have hvalg : ∀ (j : ℕ) (hj : j < k), (V (buyer r)).val (chartSet r₄ (grants.getD j [])) =
      grantRef p η ⟨j, hj⟩ * (V (buyer r)).val bank := by
    intro j hj
    rw [hcuts.val_grant j (by rw [htslen]; exact hj), htsget j hj, (htR _).2]
  have hvalrem : (V (buyer r)).val (chartSet r₄ rem) = remRef η * (V (buyer r)).val bank := by
    rw [hcuts.val_rem, hbank₃, hts_sum]
    ring
  -- The reference values of the pieces.
  set ref : Fin (k + 1) → ℝ := fun c =>
    if hc : c.val < k then grantRef p η ⟨c.val, hc⟩ else remRef η with hrefdef
  have hrefr : ∀ c : Fin (k + 1),
      unitVal V buyer bank (chartSet r₄ (P.getD c [])) r = ref c := by
    intro c
    simp only [hrefdef]
    split_ifs with hc
    · rw [getD_pieces_lt (by rw [hglen]; exact hc)]
      unfold unitVal
      rw [hvalg c hc]
      field_simp [(hpos r).ne']
    · have hck : c.val = grants.length := by rw [hglen]; omega
      rw [hck, getD_pieces_rem]
      unfold unitVal
      rw [hvalrem]
      field_simp [(hpos r).ne']
  -- The tolerance.
  have hp₀₄ : regs.IsPrefix r₄ := hp₀₃.trans hp₄
  refine ProgSpec.bind_sub (tolM_spec (k := k) (lt_length_of_isPrefix hp₀₄ hhR)) (Nat.zero_le _)
    (by omega) fun tol r₅ hp₅ htol => ?_
  rw [evalReg_of_isPrefix hp₀₄ hhR] at htol
  -- The test.
  have hPvalid₅ := hPvalid.of_isPrefix hp₅
  have href : ∀ c, RegHolds r₅ (refReg refs c) (ref c) := by
    intro c
    unfold refReg
    simp only [hrefdef]
    split_ifs with hc
    · exact (hfR _).mono (hp₃.trans (hp₄.trans hp₅))
    · exact hh20.mono (hp₃.trans (hp₄.trans hp₅))
  have htot₅ : ∀ i, RegHolds r₅ (totR i) ((V (buyer i)).val bank) := fun i =>
    (htot i).mono (hp₂.trans (hp₃.trans (hp₄.trans hp₅)))
  refine ProgSpec.bind_sub (testPiecesM_spec buyer (pieces := P) (L := m + k)
      (fun c => (piece_valid hPvalid₅ c).1) (fun c => (piece_valid hPvalid c).2.trans hPlen)
      hpos htot₅ href htol) (Nat.zero_le _) (by omega) fun tab r₆ hp₆ htab => ?_
  have hp₀₆ : regs.IsPrefix r₆ := hp₀₄.trans (hp₅.trans hp₆)
  have hP₄₆ : ∀ c, chartSet r₆ (P.getD c []) = chartSet r₄ (P.getD c []) := fun c =>
    (piece_valid hPvalid c).1.chartSet_of_isPrefix (hp₅.trans hp₆)
  have hP₄₅ : ∀ c, chartSet r₅ (P.getD c []) = chartSet r₄ (P.getD c []) := fun c =>
    (piece_valid hPvalid c).1.chartSet_of_isPrefix hp₅
  simp only [hP₄₅] at htab
  have hpeq : ∀ j, evalReg r₆ (pR j) = p j := fun j => evalReg_of_isPrefix hp₀₆ (hpR j)
  have htolη : 0 ≤ tau k * η / 200 := by have := tau_nonneg k; positivity
  split
  · -- Some piece is far from its reference value: we split the bank.
    rename_i c hc
    have hc' : (List.finRange (k + 1)).find? (fun c => (List.finRange k).any (tab c)) =
        some c := hc
    have hany := List.find?_some hc'
    obtain ⟨i, -, hi⟩ := List.any_eq_true.mp hany
    have hbad := (htab c i).mp hi
    have hcP : c.val < P.length := by rw [hPlength]; exact c.2
    obtain ⟨hTv, hRv, hTRdisj, hTRunion, hTRlen⟩ :=
      pieces_split (hPvalid.of_isPrefix (hp₅.trans hp₆)) hcP
    have hunion' : chartSet r₆ (P.getD c []) ∪ chartSet r₆ (P.eraseIdx c).flatten = bank := by
      rw [hTRunion, hPvalid.chartSet_of_isPrefix (hp₅.trans hp₆), hPunion]
    rw [← hrefr c] at hbad
    set d₀ := |unitVal V buyer bank (chartSet r₄ (P.getD c [])) i -
      unitVal V buyer bank (chartSet r₄ (P.getD c [])) r| with hd₀def
    have hd₀ : 0 < d₀ := lt_of_le_of_lt htolη hbad
    have hab : ∃ a b, d₀ ≤ unitVal V buyer bank (chartSet r₆ (P.getD c [])) b -
        unitVal V buyer bank (chartSet r₆ (P.getD c [])) a := by
      rw [hP₄₆]
      rcases le_total (unitVal V buyer bank (chartSet r₄ (P.getD c [])) r)
        (unitVal V buyer bank (chartSet r₄ (P.getD c [])) i) with hle | hle
      · exact ⟨r, i, by rw [hd₀def, abs_of_nonneg (by linarith)]⟩
      · exact ⟨i, r, by rw [hd₀def, abs_of_nonpos (by linarith)]; linarith⟩
    have hs34 : 3 / 4 ≤ 1 - ∑ j, p j := by linarith
    have hlenTR : (P.getD c []).length + ((P.eraseIdx c).flatten).length ≤ m + k := by
      rw [hTRlen]; exact hPlen
    refine ProgSpec.bind_sub (buildMeasuredSplitPlanM_spec hk buyer hTv hRv hTRdisj hunion' hpos
      st.M (fun j => lt_length_of_isPrefix hp₀₆ (hpR j)) (fun j => by rw [hpeq]; exact hp j)
      (by simp only [hpeq]; linarith) (fun i j => (i, j) ∈ st.G) T (E := 0)
      (fun i j hij => by simp only [hpeq]; linarith [hsupp i j hij]) hd₀ hab ?_)
      (Nat.zero_le _) (by have := splitPlanOps_mono hlenTR k; omega)
      fun plan r₇ hp₇ hplan => ProgSpec.pure_le ?_
    · have := tau_nonneg k
      have : 0 ≤ (1 - ∑ j, evalReg r₆ (pR j)) * d₀ := by
        simp only [hpeq]; exact mul_nonneg (by linarith) hd₀.le
      positivity
    simp only [hpeq] at hplan
    obtain ⟨hcells, hMeq, hposeq, D, hdD, -, hvalid⟩ := hplan
    have hD : nInvPow k 3176 ≤ D := (tol_ge (by omega) hh0).trans (hbad.le.trans hdD)
    refine hsplit plan r₇ (hp₀₆.trans hp₇) ⟨hMeq, hposeq, 1 - ∑ j, p j, D, rfl, hs34, hD,
      beta_ge (by omega) 3176 (by norm_num) hs34 hD, hvalid⟩ ?_
    rw [cells_length_two hcells]
    exact hlenTR
  · -- Every piece is close to its reference value: we pay the slacks.
    rename_i hc
    have hc' : (List.finRange (k + 1)).find? (fun c => (List.finRange k).any (tab c)) = none :=
      hc
    have hgood : ∀ (c : Fin (k + 1)) (i : Fin k),
        |unitVal V buyer bank (chartSet r₄ (P.getD c [])) i - ref c| ≤ tau k * η / 200 := by
      intro c i
      refine not_lt.mp fun hlt => ?_
      have h1 := List.find?_eq_none.mp hc' c (List.mem_finRange c)
      exact h1 (List.any_eq_true.mpr ⟨i, List.mem_finRange i, (htab c i).mpr hlt⟩)
    set vg : Fin k → Fin k → ℝ := fun i j =>
      unitVal V buyer bank (chartSet r₄ (grants.getD j [])) i with hvg
    set vr : Fin k → ℝ := fun i => unitVal V buyer bank (chartSet r₄ rem) i with hvr
    have hg : ∀ i j, |vg i j - grantRef p η j| ≤ tau k * η / 200 := by
      intro i j
      have h1 := hgood (Fin.castSucc j) i
      have h2 : ref (Fin.castSucc j) = grantRef p η j := by
        simp only [hrefdef]
        rw [dite_eq_left (show (Fin.castSucc j).val < k from j.2)]
        rfl
      rwa [h2, Fin.val_castSucc, getD_pieces_lt (by rw [hglen]; exact j.2)] at h1
    have hr : ∀ i, |vr i - remRef η| ≤ tau k * η / 200 := by
      intro i
      have h1 := hgood (Fin.last k) i
      have h2 : ref (Fin.last k) = remRef η := by
        simp only [hrefdef]
        rw [dite_eq_right (show ¬ (Fin.last k).val < k by simp)]
      have hk' : (Fin.last k).val = grants.length := by rw [Fin.val_last, hglen]
      rwa [h2, hk', getD_pieces_rem] at h1
    obtain ⟨hrem_b, hmark_b, hopen_b⟩ := payTheSlacks_retire (fun i j => (i, j) ∈ st.G) st.M T p
      hη hsupp marks hmarks vg vr hg hr
    -- The new bundles and the new bank.
    have hgrant_mem : ∀ j : Fin k, grants.getD j [] ∈ grants := fun j => by
      rw [List.getD_eq_getElem _ _ (by rw [hglen]; exact j.2)]
      exact List.getElem_mem _
    have hgP : ∀ j : Fin k, grants.getD j [] = P.getD j [] := fun j =>
      (getD_pieces_lt (by rw [hglen]; exact j.2)).symm
    have hremP : rem = P.getD grants.length [] := getD_pieces_rem.symm
    have hg₄ : ∀ j : Fin k, ChartValid r₄ V (grpSet buyer) (grants.getD j []) := fun j =>
      (hgP j) ▸ (piece_valid hPvalid j).1
    have hrem₄ : ChartValid r₄ V (grpSet buyer) rem := hremP ▸ (piece_valid hPvalid _).1
    have hg₆ : ∀ j : Fin k, chartSet r₆ (grants.getD j []) = chartSet r₄ (grants.getD j []) :=
      fun j => (hg₄ j).chartSet_of_isPrefix (hp₅.trans hp₆)
    have hrem₆ : chartSet r₆ rem = chartSet r₄ rem := hrem₄.chartSet_of_isPrefix (hp₅.trans hp₆)
    have hgsub : ∀ j : Fin k, chartSet r₄ (grants.getD j []) ⊆ bank := fun j => by
      rw [hgP j, ← hPunion]; exact piece_subset P j
    have hremsub : chartSet r₄ rem ⊆ bank := by
      rw [hremP, ← hPunion]; exact piece_subset P _
    have hgrem : ∀ j : Fin k, Disjoint (chartSet r₄ (grants.getD j [])) (chartSet r₄ rem) := by
      intro j
      have hpw := hPvalid.pairwise_disjoint_of_flatten
      rw [hP, List.pairwise_append] at hpw
      exact hpw.2.2 _ (hgrant_mem j) rem (List.mem_singleton_self rem)
    have hold₆ : ∀ j, evalBundle r₆ (st.bundles j) = evalBundle regs (st.bundles j) := fun j =>
      evalBundle_of_isPrefix (hbv j) hp₀₆
    have hnewset : ∀ j : Fin k, evalBundle r₆ ((retireState st marks grants rem).bundles j) =
        evalBundle regs (st.bundles j) ∪ chartSet r₄ (grants.getD j []) := by
      intro j
      show evalBundle r₆ (st.bundles j ++ chartSegs (grants.getD j [])) = _
      rw [evalBundle_append, hold₆, Section1.evalBundle_chartSegs, hg₆]
    have hbpos := hpos
    have hnewval : ∀ i j : Fin k,
        (V (buyer i)).val (evalBundle r₆ ((retireState st marks grants rem).bundles j)) =
          (V (buyer i)).val bank * (T i j + vg i j) := by
      intro i j
      rw [hnewset, (V _).val_union_disjoint ((hbdisj j).mono_right (hgsub j))
        (hg₄ j).measurableSet, mul_add, hTdef]
      unfold bankTable
      rw [unitVal_mul buyer (hpos i), hvg]
      dsimp only
      rw [unitVal_mul buyer (hpos i)]
    have hremval : ∀ i : Fin k, (V (buyer i)).val (chartSet r₆ rem) =
        (V (buyer i)).val bank * vr i := by
      intro i
      rw [hrem₆, hvr]
      exact (unitVal_mul buyer (hpos i)).symm
    have hgp : GrantsPost regs r₆ V buyer st.bank grants rem :=
      ⟨hglen, hcuts.valid.of_isPrefix (hp₅.trans hp₆),
        (hcuts.valid.chartSet_of_isPrefix (hp₅.trans hp₆)).trans (hcuts.union_eq.trans hbank₃),
        by have := hcuts.length_le; rw [htslen] at this; exact this⟩
    refine ProgSpec.pure_le (hretire grants rem r₆ hp₀₆ ⟨rfl, rfl, hZ,
      Finset.card_lt_card (Finset.sdiff_ssubset hmsub hmne), hrem₄.of_isPrefix (hp₅.trans hp₆),
      by show chartSet r₆ rem ⊆ _; rw [hrem₆]; exact hremsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hgp)
    · intro j I hI
      rcases List.mem_append.mp hI with hI | hI
      · exact (hbv j I hI).of_isPrefix hp₀₆
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hI
        exact (((hg₄ j).of_isPrefix (hp₅.trans hp₆)).seg_valid s hs).valid
    · intro j
      rw [hnewset]
      exact Set.subset_union_left
    · intro j
      show Disjoint (evalBundle r₆ ((retireState st marks grants rem).bundles j))
        (chartSet r₆ rem)
      rw [hnewset, hrem₆]
      exact Disjoint.union_left ((hbdisj j).mono_right hremsub) (hgrem j)
    · intro i
      show 0 < (V (buyer i)).val (chartSet r₆ rem)
      rw [hremval]
      exact mul_pos (hpos i) (lt_of_lt_of_le (hrem_b i).1 (hrem_b i).2.1)
    · intro i
      exact Finset.mem_sdiff.mpr ⟨hMopen i, matched_not_marked T st.M p hη marks hmarks i⟩
    · intro e he
      obtain ⟨h1, h2, h3⟩ := hmark_b e he
      show (V (buyer e.1)).val (evalBundle r₆ ((retireState st marks grants rem).bundles e.2)) +
          (V (buyer e.1)).val (chartSet r₆ rem) <
        (V (buyer e.1)).val (evalBundle r₆ ((retireState st marks grants rem).bundles (st.M e.1)))
      rw [hnewval, hnewval, hremval]
      have hb := hpos e.1
      have : vr e.1 < (T e.1 (st.M e.1) + vg e.1 (st.M e.1)) - (T e.1 e.2 + vg e.1 e.2) := by
        linarith
      nlinarith
    · intro i j hij
      obtain ⟨hG, hnm⟩ := Finset.mem_sdiff.mp hij
      obtain ⟨h1, h2, h3⟩ := hopen_b i j hG hnm
      show (V (buyer i)).val (evalBundle r₆ ((retireState st marks grants rem).bundles j)) -
          (V (buyer i)).val (evalBundle r₆ ((retireState st marks grants rem).bundles (st.M i))) ≤
        tau k * (V (buyer i)).val (chartSet r₆ rem)
      rw [hnewval, hnewval, hremval]
      have hb := hpos i
      have : (T i j + vg i j) - (T i (st.M i) + vg i (st.M i)) ≤ tau k * vr i := by linarith
      nlinarith

/-- **Paying the slacks.** Let all `k ≥ 2` buyers be positive on the bank, whose chart has `m`
segments, let the label bundles be disjoint from the bank, and let the credits `p ≥ 0` held in
`pR`, with `∑ p ≤ 1/4`, support the matching `M` on the table of the label bundles in units of
the bank (so `E = 0`). Let the marks be a nonempty set of open edges with supported slack at
least `h`, where `N^{-3163} ≤ h ≤ 1` is held in `hR`, and let deleting them shrink `Z` by the
factor `63/64`. Then `payTheSlacksM` uses at most `k (k + 1) ≤ 2k^2 + 2k` queries and
`payOps k m` operations, and it splits the bank or retires the marks, as `PayPost` describes. -/
theorem payTheSlacksM_spec (hk : 2 ≤ k) (buyer : Fin k → Fin n) (r : Fin k) {regs : List ℝ}
    (st : StageState n k) (hB : ChartValid regs V (grpSet buyer) st.bank)
    (hpos : ∀ i, 0 < (V (buyer i)).val (chartSet regs st.bank))
    (hbv : ∀ j, ∀ I ∈ st.bundles j, ValidRegInterval regs I)
    (hbdisj : ∀ j, Disjoint (evalBundle regs (st.bundles j)) (chartSet regs st.bank))
    (hMopen : ∀ i, (i, st.M i) ∈ st.G) {pR : Fin k → Reg} (hpR : ∀ j, pR j < regs.length)
    (hp : ∀ j, 0 ≤ evalReg regs (pR j)) (hpsum : ∑ j, evalReg regs (pR j) ≤ 1 / 4)
    (hsupp : ∀ i j, (i, j) ∈ st.G → bankTable regs V buyer st i j + evalReg regs (pR j) ≤
      bankTable regs V buyer st i (st.M i) + evalReg regs (pR (st.M i)))
    {hR : Reg} (hhR : hR < regs.length) (hh0 : nInvPow k 3163 ≤ evalReg regs hR)
    (hh1 : evalReg regs hR ≤ 1) (marks : Finset (Fin k × Fin k)) (hmsub : marks ⊆ st.G)
    (hmne : marks.Nonempty)
    (hmarks : ∀ e ∈ marks, evalReg regs hR ≤
      supportedSlack (bankTable regs V buyer st) st.M (fun j => evalReg regs (pR j)) e.1 e.2)
    (nZ : ℕ) (t : Fin k → ℕ)
    (hZ : Section3.Z_val nZ t (st.G \ marks) ≤ (63 / 64 : ℝ) * Section3.Z_val nZ t st.G) :
    ProgSpec (payTheSlacksM buyer r st marks pR hR) V regs (k * (k + 1))
      (payOps k st.bank.length) fun res regs' =>
      PayPost regs regs' V buyer st marks pR nZ t res := by
  rw [payTheSlacksM_eq_core]
  exact payCoreM_spec hk buyer r st hB hpos hbv hbdisj hMopen hpR hp hpsum hsupp hhR hh0 hh1 marks
    hmsub hmne hmarks nZ t hZ _ _ (fun _ _ _ h _ => h) fun _ _ _ _ h _ => h

end Pay

/-! ### Paying the slacks with label charts -/

section PayChart

variable {V : Fin n → CakeValuation}

/-- The state of a group in an ordinary stage, with the labels held as charts: the bank, the
label charts, the open graph, and the matching. -/
structure ChartStageState (n k : ℕ) where
  bank : Chart n
  labCh : Fin k → Chart n
  G : Finset (Fin k × Fin k)
  M : Equiv.Perm (Fin k)

/-- The state with each label chart reduced to its intervals. -/
def ChartStageState.toStageState (st : ChartStageState n k) : StageState n k :=
  ⟨st.bank, fun j => chartSegs (st.labCh j), st.G, st.M⟩

@[simp]
lemma ChartStageState.evalBundle_toStageState (st : ChartStageState n k) (regs : List ℝ)
    (j : Fin k) : evalBundle regs (st.toStageState.bundles j) = chartSet regs (st.labCh j) :=
  Section1.evalBundle_chartSegs regs (st.labCh j)

lemma bankTable_toStageState (regs : List ℝ) (buyer : Fin k → Fin n) (st : ChartStageState n k)
    (i j : Fin k) : bankTable regs V buyer st.toStageState i j =
      unitVal V buyer (chartSet regs st.bank) (chartSet regs (st.labCh j)) i := by
  unfold bankTable
  rw [ChartStageState.evalBundle_toStageState]
  rfl

/-- The outcome of paying the slacks with label charts: a measured split of the bank, or the
retired marks. -/
inductive PayChartResult (n k : ℕ) where
  | split (plan : DivPlanInput n k 2)
  | retired (st : ChartStageState n k)

/-- The state after paying the slacks: each label chart gets its grant appended, the remainder is
the new bank, and the marked edges are deleted. -/
def retireChartState (st : ChartStageState n k) (marks : Finset (Fin k × Fin k))
    (grants : List (Chart n)) (rem : Chart n) : ChartStageState n k where
  bank := rem
  labCh := fun j => st.labCh j ++ grants.getD j []
  G := st.G \ marks
  M := st.M

lemma retireChartState_toStageState (st : ChartStageState n k) (marks : Finset (Fin k × Fin k))
    (grants : List (Chart n)) (rem : Chart n) :
    (retireChartState st marks grants rem).toStageState =
      retireState st.toStageState marks grants rem := by
  simp only [ChartStageState.toStageState, retireChartState, retireState, chartSegs,
    List.map_append]

/-- **Paying the slacks with label charts.** This is `payTheSlacksM`, except that on retirement
each label chart gets its grant appended as a chart, which keeps the recorded values of the
grant's segments. -/
def payTheSlacksChartM (buyer : Fin k → Fin n) (r : Fin k) (st : ChartStageState n k)
    (marks : Finset (Fin k × Fin k)) (pR : Fin k → Reg) (hR : Reg) :
    ProgM n (PayChartResult n k) :=
  payCoreM buyer r st.bank st.M pR hR PayChartResult.split fun grants rem =>
    .retired (retireChartState st marks grants rem)

/-- What a retirement establishes about the label charts and the bank chart, in addition to
`PayPost`. The new label charts are valid charts for the group, pairwise disjoint and disjoint
from the new bank. Every label keeps its old cake and gains cake from the old bank only, and
together with the new bank the labels cover the old bank. Each new label chart extends the old
one, and the charts have at most `2k` more segments in total than before. -/
structure ChartRetired (regs regs' : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (st st' : ChartStageState n k) : Prop where
  lab_valid : ∀ j, ChartValid regs' V (grpSet buyer) (st'.labCh j)
  lab_disj : ∀ j j', j ≠ j' →
    Disjoint (chartSet regs' (st'.labCh j)) (chartSet regs' (st'.labCh j'))
  lab_bank : ∀ j, Disjoint (chartSet regs' (st'.labCh j)) (chartSet regs' st'.bank)
  lab_ge : ∀ j, chartSet regs (st.labCh j) ⊆ chartSet regs' (st'.labCh j)
  lab_le : ∀ j, chartSet regs' (st'.labCh j) ⊆ chartSet regs (st.labCh j) ∪ chartSet regs st.bank
  cover : chartSet regs st.bank ⊆ (⋃ j, chartSet regs' (st'.labCh j)) ∪ chartSet regs' st'.bank
  len_sum : st'.bank.length + ∑ j, (st'.labCh j).length ≤
    st.bank.length + ∑ j, (st.labCh j).length + 2 * k
  bank_len : st'.bank.length ≤ st.bank.length + 2 * k
  lab_len : ∀ j, (st'.labCh j).length ≤ (st.labCh j).length + st.bank.length + 2 * k
  lab_prefix : ∀ j, st.labCh j <+: st'.labCh j

/-- What `payTheSlacksChartM` establishes: `PayPost` for the states with the label charts reduced
to their intervals, and in addition, after a split, at most `2k` more segments in the two cells
than in the bank, and after a retirement, `ChartRetired`. -/
def PayChartPost (regs regs' : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k → Fin n)
    (st : ChartStageState n k) (marks : Finset (Fin k × Fin k)) (pR : Fin k → Reg) (nZ : ℕ)
    (t : Fin k → ℕ) : PayChartResult n k → Prop
  | .split plan => PayPost regs regs' V buyer st.toStageState marks pR nZ t (.split plan) ∧
      ∑ x : Fin 2, (plan.cells x).length ≤ st.bank.length + 2 * k
  | .retired st' =>
      PayPost regs regs' V buyer st.toStageState marks pR nZ t (.retired st'.toStageState) ∧
      ChartRetired regs regs' V buyer st st'

/-- The grants `L.getD j []` for `j < m` together have as many segments as `L.flatten`, if `L` has
`m` entries. -/
lemma sum_length_getD : ∀ (L : List (Chart n)) (m : ℕ), L.length = m →
    ∑ j : Fin m, (L.getD j []).length = L.flatten.length
  | [], m, h => by subst h; simp
  | A :: L, m, h => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨L.length, by simp at h; omega⟩
    rw [Fin.sum_univ_succ, List.flatten_cons, List.length_append,
      ← sum_length_getD L m (by simpa using h)]
    simp

/-- **The label charts after a retirement.** Let the old label charts be valid charts for the
group, pairwise disjoint and disjoint from the bank. If the grants and the remainder satisfy
`GrantsPost`, then appending to each label chart its grant gives `ChartRetired`. -/
lemma chartRetired_of_grants {regs regs' : List ℝ} {buyer : Fin k → Fin n}
    {st : ChartStageState n k} (hp : regs.IsPrefix regs')
    (hlab : ∀ j, ChartValid regs V (grpSet buyer) (st.labCh j))
    (hlabdisj : ∀ j j', j ≠ j' →
      Disjoint (chartSet regs (st.labCh j)) (chartSet regs (st.labCh j')))
    (hlabbank : ∀ j, Disjoint (chartSet regs (st.labCh j)) (chartSet regs st.bank))
    (marks : Finset (Fin k × Fin k)) {grants : List (Chart n)} {rem : Chart n}
    (hg : GrantsPost regs regs' V buyer st.bank grants rem) :
    ChartRetired regs regs' V buyer st (retireChartState st marks grants rem) := by
  have hglen := hg.length_eq
  have hlt : ∀ j : Fin k, j.val < grants.length := fun j => by rw [hglen]; exact j.2
  have hmem : ∀ j : Fin k, grants.getD j [] ∈ grants := fun j => by
    rw [List.getD_eq_getElem _ _ (hlt j)]
    exact List.getElem_mem _
  have hgsl : ∀ j : Fin k, List.Sublist (grants.getD j []) (grants.flatten ++ rem) := fun j =>
    (List.sublist_flatten_of_mem (hmem j)).trans (List.sublist_append_left _ _)
  have hgv : ∀ j : Fin k, ChartValid regs' V (grpSet buyer) (grants.getD j []) := fun j =>
    hg.valid.sublist (hgsl j)
  have hgsub : ∀ j : Fin k, chartSet regs' (grants.getD j []) ⊆ chartSet regs st.bank := fun j =>
    (Section1.chartSet_mono (hgsl j)).trans hg.union_eq.subset
  have hremsub : chartSet regs' rem ⊆ chartSet regs st.bank :=
    (Section1.chartSet_mono (List.sublist_append_right _ _)).trans hg.union_eq.subset
  -- The grants and the remainder are pairwise disjoint.
  have hpw := (show ChartValid regs' V (grpSet buyer) (grants ++ [rem]).flatten by
    simpa using hg.valid).pairwise_disjoint_of_flatten
  rw [List.pairwise_append] at hpw
  have hgrem : ∀ j : Fin k, Disjoint (chartSet regs' (grants.getD j [])) (chartSet regs' rem) :=
    fun j => hpw.2.2 _ (hmem j) rem (List.mem_singleton_self rem)
  have hgg : ∀ j j' : Fin k, j ≠ j' →
      Disjoint (chartSet regs' (grants.getD j [])) (chartSet regs' (grants.getD j' [])) := by
    have key : ∀ j j' : Fin k, j.val < j'.val →
        Disjoint (chartSet regs' (grants.getD j [])) (chartSet regs' (grants.getD j' [])) := by
      intro j j' hjj
      rw [List.getD_eq_getElem _ _ (hlt j), List.getD_eq_getElem _ _ (hlt j')]
      exact List.pairwise_iff_getElem.mp hpw.1 j j' (hlt j) (hlt j') hjj
    intro j j' hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact key j j' h
    · exact (key j' j h).symm
  -- The new label charts.
  have hold : ∀ j, chartSet regs' (st.labCh j) = chartSet regs (st.labCh j) := fun j =>
    (hlab j).chartSet_of_isPrefix hp
  have hnew : ∀ j, chartSet regs' ((retireChartState st marks grants rem).labCh j) =
      chartSet regs (st.labCh j) ∪ chartSet regs' (grants.getD j []) := fun j => by
    show chartSet regs' (st.labCh j ++ grants.getD j []) = _
    rw [Section1.chartSet_append, hold]
  -- The lengths.
  have hlen := hg.length_le
  rw [List.length_append] at hlen
  have hsum := sum_length_getD grants k hglen
  have hgl : ∀ j : Fin k, (grants.getD j []).length ≤ grants.flatten.length := fun j =>
    (List.sublist_flatten_of_mem (hmem j)).length_le
  refine ⟨fun j => ?_, fun j j' hne => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_, ?_,
    fun j => ?_, fun j => List.prefix_append _ _⟩
  · exact ((hlab j).of_isPrefix hp).append (hgv j)
      (by rw [hold]; exact (hlabbank j).mono_right (hgsub j))
  · rw [hnew, hnew]
    exact Disjoint.union_left
      (Disjoint.union_right (hlabdisj j j' hne) ((hlabbank j).mono_right (hgsub j')))
      (Disjoint.union_right ((hlabbank j').mono_right (hgsub j)).symm (hgg j j' hne))
  · rw [hnew]
    exact Disjoint.union_left ((hlabbank j).mono_right hremsub) (hgrem j)
  · rw [hnew]
    exact Set.subset_union_left
  · rw [hnew]
    exact Set.union_subset_union_right _ (hgsub j)
  · rw [← hg.union_eq, Section1.chartSet_append]
    refine Set.union_subset_union_left _ fun x hx => ?_
    simp only [chartSet, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨l, hl, hsl⟩ := List.mem_flatten.mp hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    refine Set.mem_iUnion.mpr ⟨⟨i, hglen ▸ hi⟩, ?_⟩
    rw [hnew]
    refine Set.mem_union_right _ (Section1.subset_chartSet ?_ hxs)
    show s ∈ grants.getD i []
    rw [List.getD_eq_getElem _ _ hi]
    exact hsl
  · show rem.length + ∑ j, (st.labCh j ++ grants.getD j []).length ≤ _
    simp only [List.length_append, Finset.sum_add_distrib]
    rw [hsum]
    omega
  · show rem.length ≤ _
    omega
  · show (st.labCh j ++ grants.getD j []).length ≤ _
    rw [List.length_append]
    have := hgl j
    omega

/-- **Paying the slacks with label charts.** Under the hypotheses of `payTheSlacksM_spec`, where
the label bundles are the label charts, let the label charts be valid charts for the group that
are pairwise disjoint and disjoint from the bank. Then `payTheSlacksChartM` uses at most
`k (k + 1)` queries and `payOps k m` operations, and it splits the bank or retires the marks, as
`PayChartPost` describes. -/
theorem payTheSlacksChartM_spec (hk : 2 ≤ k) (buyer : Fin k → Fin n) (r : Fin k)
    {regs : List ℝ} (st : ChartStageState n k) (hB : ChartValid regs V (grpSet buyer) st.bank)
    (hlab : ∀ j, ChartValid regs V (grpSet buyer) (st.labCh j))
    (hlabdisj : ∀ j j', j ≠ j' →
      Disjoint (chartSet regs (st.labCh j)) (chartSet regs (st.labCh j')))
    (hlabbank : ∀ j, Disjoint (chartSet regs (st.labCh j)) (chartSet regs st.bank))
    (hpos : ∀ i, 0 < (V (buyer i)).val (chartSet regs st.bank))
    (hMopen : ∀ i, (i, st.M i) ∈ st.G) {pR : Fin k → Reg} (hpR : ∀ j, pR j < regs.length)
    (hp : ∀ j, 0 ≤ evalReg regs (pR j)) (hpsum : ∑ j, evalReg regs (pR j) ≤ 1 / 4)
    (hsupp : ∀ i j, (i, j) ∈ st.G →
      bankTable regs V buyer st.toStageState i j + evalReg regs (pR j) ≤
        bankTable regs V buyer st.toStageState i (st.M i) + evalReg regs (pR (st.M i)))
    {hR : Reg} (hhR : hR < regs.length) (hh0 : nInvPow k 3163 ≤ evalReg regs hR)
    (hh1 : evalReg regs hR ≤ 1) (marks : Finset (Fin k × Fin k)) (hmsub : marks ⊆ st.G)
    (hmne : marks.Nonempty)
    (hmarks : ∀ e ∈ marks, evalReg regs hR ≤ supportedSlack
      (bankTable regs V buyer st.toStageState) st.M (fun j => evalReg regs (pR j)) e.1 e.2)
    (nZ : ℕ) (t : Fin k → ℕ)
    (hZ : Section3.Z_val nZ t (st.G \ marks) ≤ (63 / 64 : ℝ) * Section3.Z_val nZ t st.G) :
    ProgSpec (payTheSlacksChartM buyer r st marks pR hR) V regs (k * (k + 1))
      (payOps k st.bank.length) fun res regs' =>
      PayChartPost regs regs' V buyer st marks pR nZ t res := by
  unfold payTheSlacksChartM
  refine payCoreM_spec hk buyer r st.toStageState hB hpos ?_ ?_ hMopen hpR hp hpsum hsupp hhR hh0
    hh1 marks hmsub hmne hmarks nZ t hZ PayChartResult.split
    (fun grants rem => .retired (retireChartState st marks grants rem)) ?_ ?_
  · intro j I hI
    have hI' : I ∈ (st.labCh j).map Section1.RecordedSeg.seg := hI
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hI'
    exact ((hlab j).seg_valid s hs).valid
  · intro j
    rw [ChartStageState.evalBundle_toStageState]
    exact hlabbank j
  · intro plan regs' _ h hlen
    have hlen' : ∑ x : Fin 2, (plan.cells x).length ≤ st.bank.length + k := hlen
    exact ⟨h, by omega⟩
  · intro grants rem regs' hp' h hg
    refine ⟨?_, chartRetired_of_grants hp' hlab hlabdisj hlabbank marks hg⟩
    rw [retireChartState_toStageState]
    exact h

end PayChart

end LeanAlmostCubic.Section4
