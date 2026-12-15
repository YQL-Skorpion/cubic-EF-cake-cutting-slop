import LeanCubic.UpperBound.OracleDenseG3F5Bridge
import LeanCubic.UpperBound.OracleDenseH1Recut
import LeanCubic.UpperBound.OracleDenseNarrowPay

/-!
# Section F.1 at a dense level: transferring a stopped layout, and auditing a stopped pair

A dense level-`j` call has run its two layouts until they stopped (Section F.1). The child verified
its outcome in its own readers, and we want to know when this outcome survives in the call's
measures. We then want to assemble the audit of Section F.5 around it. This module does both. It
connects the stopped layout records to the lifting and the restorations of
`OracleDenseG3F5Bridge`, to the probe of `OracleDenseG3Restore`, and to Section F.5
(`OracleDenseAuditF5`).

1. **A discrepancy of a later child** (Part 1). `liftRecordDiscrepancy` lifts a discrepancy `D` that
   the last child found on its slot `W_c` whenever `D` or `W_c` has an entrance gap. There are `1000`
   exponents of room between `c_disc` and the entrance threshold, so this covers every slot that some
   row values at `2 N^{-500}` of the call's slot. What is left is a *tiny tail*
   (`liftRecordDiscrepancy_or_tinyTail`). A tiny tail is never the first child's slot `W_a`, so the
   layout then has at least two children, and the step before the last one continued with the tail
   `W_c` and with the last child's graph, matching and table (`Penultimate`).
2. **The child's model along a layout** (Part 2). Each continuation renews the next child's table by
   the values of its grants, so the tables telescope (`chain_table_eq`). With the witness chaining of
   Section F.1, the child's bounds hold at the entrance of any later child (`entrance_chain`).
3. **Lemma F.1 for one row** (Part 3). The child read row `i` in the call's measure `μ` of the row
   `rch i`, and row `i` reads the same pieces in its own measure `v`. In units of the call's slot,
   the two differ on a list exactly by the normalized discrepancy `disc` of the probe. So a comparison
   transfers with the compression error `b_i` and the discrepancies of its debit intervals, of the
   children's grants of its two titles, and of the held slot (`parent_gap_le`,
   `parent_gap_of_child`, `parent_lead_of_child`). The final matched title is always unclipped once
   these discrepancies are below `F / 7` (`unclipped_of_chain`), since the child's model keeps it
   within the tolerance of an entry title without debit. This is "matched deficits are unclipped" of
   Section F.5.
4. **Keeping a continuation** (Part 4). When the compression error and the discrepancies fit
   `ε_g / 2` of the call's value of the tail (`TailRegime`), the kept continuation meets the checks
   `KeepOK` of the restoration (`keepOK_cont`), so `settleLayout` returns an outcome
   (`settleLayout_isSome_cont`).
5. **A tiny tail** (Part 5). We keep a tiny tail as an unspent account: `W_c` cut around `D`, with the
   statistic `1` on `D` (`carveE`), and the graph and matching of the last child's entrance. This
   account needs no charge, and it always has a kind (`chooseKind_carve_isSome`). If a row values
   `W_c` at zero, it is a null division. Otherwise the child's discrepancy is a measured gap. Its
   restoration is verified (`settleTinyTail_spec`), and it returns an outcome in the same regime as a
   continuation (`keepOK_tail`, `settleTinyTail_isSome`).
6. **The incoming shortfall of a stopped layout** (Part 6). In every regime, every comparison of the
   entrance graph trails the final matched title by at most `u_{j+1} v_i(T) + b_i + 32 v_i(W) δ_i`
   (`intact_gap_le`, `shortfall_cont`, `shortfall_tail`). This is the bound `β s_i + P_list D̂_i` of
   Section F.5.
7. **The probe and `F5Base`** (Parts 7 and 8). Each row reads one selected list in its reader and in
   its child reader (`readProbe`), and records the transfer error `32 v_i(W) |disc L_i|`. On exact
   readings this probe meets `ProbeListOK` (`probeOf_listOK`). At `K_tax = N^{1245}` the demands
   `max {b_i, te_i}` fund the shortfall of Part 6 with room to spare (`Ktax_fit`, `fund_le`,
   `fund_src_le`), so `F5Base` follows from the structural facts of Section F.5
   (`f5Base_of_transfer`), and the probe meets `FloorProbeOK` (`floorProbeOK_of_transfer`) when its
   lists dominate the rows' discrepancies (`transferBound_cont`, `transferBound_tail`). The pooled
   recut of Appendix H.1 keeps every child reader's values (`recut_facts`), so all of this holds for
   the recut grants as well.
8. **The audit of a stopped pair** (Part 9). `runRecutF5G3Audit` lifts a discrepancy that ends either
   layout, runs the probe and Section F.5, and then restores the kept layout (with its last child's
   outcome, or as a tiny tail) or calls the calibrated exit. Every outcome is verified, within
   `(30/64) levelWorkBudget C_w K j` queries for `C_w ≥ C_w_f1_audit H P`
   (`runRecutF5G3Audit_spec`).
9. **The preliminary stage of Section C.2** (Part 10). Its entry matching carries no debit
   (`c2_free`), so the coverage theorems need only the regime and the bank bound there
   (`c2_settle_isSome_cont`, `c2_settleTinyTail_isSome`, `c2_lift_or_tinyTail`).

## What this module does not discharge

* *Keeping the step before a tiny tail as a continuation.* The shorter list has no reason to stop,
  so it carries no charge of `w_j`. Its continuation fails `ContCheck`, which needs a full list, a
  level stop or a budget loss when the graph is elementary. This is why Part 5 keeps the tail as an
  account. In the regime of Part 4 that account still needs the compression error `b_i` to fit
  `ε_g / 2` of the tail. Otherwise it must go through the anchor of Section F.5, as
  `runRecutF5G3Audit` does.
* *The selection of the probe's lists.* `transferBound_cont` and `transferBound_tail` need each row's
  list to dominate the discrepancies of the row's comparisons (`RowSmall`). Section F.5 selects the
  worst comparison of each incoming class from the recorded table, and Appendix H charges the cost
  of aligning the lists to the grant terms. Neither is formalized here. The lists are an input of
  the audit, and the hypothesis `hcheap` assumes that the lifts and the probe fit `2/64` of the
  level budget.
* *Held charts with refunds, and completions.* Part 6 covers held charts without refunds, namely a
  continuation's tail and a tiny tail. The refund integrals of a child's unspent account need the
  bisections of Lemma F.1.
* *The data of Section F.5.* `F5Struct` (the shell partition in title order with the anchor at the
  depot, the recorded values, the reserve values and `shell_ref`) is a hypothesis.
  `C2PrelimReady.Valid` exports neither `shell_ref` nor the title order of the shell. The preliminary
  stage records `K_tax = 1`, so the fit `N^{1245} b_i ≤ F σ_i(W) / (200 k)` is the hypothesis `hbfit`.
* *End-to-end coverage.* Coverage is proved stage by stage (Parts 1, 4, 5). The regime, the bank
  bound and the payment plans of Section F.5 decide which stage returns. The restorations read at
  most `P` child grants per title, as in `OracleDenseG3F5Bridge`, not the weighted count of the recut.
-/
namespace LeanCubic.UpperBound.OracleDenseF1Transfer

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: A discrepancy of a later child

The last child of a layout found a discrepancy `D` on its slot `W_c`, i.e., two of its rows give
`D` normalized values on `W_c` that differ by `N^{-c_disc}`. We want to lift it to an outcome of the
call. `liftRecordDiscrepancy` succeeds whenever `D` or `W_c` has an entrance gap in the call's
normalization, and we now show that this covers every slot `W_c` that some row values at
`2 N^{-500}` of the call's slot. There are `1000` exponents of room between `c_disc = 18000` and
the entrance threshold `2 N^{-19000}`, so a share of `N^{-500}` in one of the two discrepant rows
already lifts the gap of `D`, and otherwise a row with share `2 N^{-500}` separates `W_c` itself
from a discrepant row. What is left is a tail that every row values below `2 N^{-500}` of the
call's slot. -/

section Lift

variable {k : ℕ}

lemma egt_eq (k : ℕ) : entranceGapThreshold k = 2 * ypow k 19000 := by
  unfold entranceGapThreshold
  rw [gGap_eq]
  rfl

lemma Fslot_eq (k : ℕ) : F_slot k = ypow k 3 := by
  unfold F_slot; rw [ypow_def]

/-- The share `N^{-500}` lifts a gap of `N^{-c_disc}`. -/
lemma egt_le_share (hk : 1 ≤ k) : entranceGapThreshold k ≤ ypow k 500 / 2 * ypow k 18000 := by
  rw [egt_eq]
  have e1 : ypow k 19000 = ypow k 18500 * ypow k 500 := ypow_add' k (by norm_num)
  have e2 : ypow k 18500 = ypow k 500 * ypow k 18000 := ypow_add' k (by norm_num)
  have h500 : ypow k 500 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h0 := (ypow_pos hk 18500).le
  have e3 : ypow k 500 / 2 * ypow k 18000 = ypow k 18500 / 2 := by rw [e2]; ring
  rw [e1, e3]
  nlinarith

/-- A gap of `N^{-500}` in the shares of `W_c` is an entrance gap. -/
lemma egt_le_500 (hk : 1 ≤ k) : entranceGapThreshold k ≤ ypow k 500 := by
  rw [egt_eq]
  have e1 : ypow k 19000 = ypow k 500 * ypow k 18500 := ypow_add' k (by norm_num)
  have h1 : ypow k 18500 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h0 := (ypow_pos hk 500).le
  rw [e1]
  nlinarith

/-- The first child's slot is not a tiny tail: `2 N^{-500} < F / 2`. -/
lemma two_y500_lt_half_F (hk : 1 ≤ k) : 2 * ypow k 500 < F_slot k / 2 := by
  rw [Fslot_eq]
  have e1 : ypow k 500 = ypow k 3 * ypow k 497 := ypow_add' k (by norm_num)
  have h1 : ypow k 497 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h0 := ypow_pos hk 3
  rw [e1]
  nlinarith

/-- **The key inequality of the lift, for any share.** A normalized gap `g ≥ N^{-c_disc}` of `D`
on `W_c`, on a slot `W_c` worth at least `σ` of the call's slot in the first row, is an entrance gap
of `D` or of `W_c`, provided the entrance threshold is at most `σ N^{-c_disc} / 2`. -/
lemma lift_gap_key_share (hk : 1 ≤ k) {σ w₁ w₂ a₁ a₂ d₁ d₂ : ℝ} (hσ : 0 < σ)
    (hthr : entranceGapThreshold k ≤ σ / 2 * ypow k 18000)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hda₁ : d₁ ≤ a₁)
    (hda₂ : d₂ ≤ a₂) (hshare : σ * w₁ ≤ a₁) (hgap : ypow k 18000 ≤ |d₁ / a₁ - d₂ / a₂|) :
    entranceGapThreshold k ≤ |d₁ / w₁ - d₂ / w₂| ∨
      entranceGapThreshold k ≤ |a₁ / w₁ - a₂ / w₂| := by
  have hx₂ : 0 ≤ d₂ / a₂ ∧ d₂ / a₂ ≤ 1 := by
    rcases eq_or_lt_of_le (hd₂.trans hda₂) with h0 | hpos
    · have : d₂ / a₂ = 0 := by rw [← h0, div_zero]
      rw [this]; norm_num
    · exact ⟨div_nonneg hd₂ hpos.le, (div_le_one hpos).mpr hda₂⟩
  have hfac : ∀ (d a w : ℝ), 0 ≤ d → d ≤ a → 0 < w → d / w = a / w * (d / a) := by
    intro d a w hd hda hw
    rcases eq_or_lt_of_le (hd.trans hda) with h0 | hpos
    · rw [← h0] at hda ⊢; have : d = 0 := le_antisymm hda hd; simp [this]
    · field_simp
  set s₁ := a₁ / w₁
  set s₂ := a₂ / w₂
  set x₁ := d₁ / a₁
  set x₂ := d₂ / a₂
  have hs₁ : σ ≤ s₁ := by rw [le_div_iff₀ hw₁]; exact hshare
  set g := |x₁ - x₂|
  have hy := (ypow_pos hk 18000).le
  have hlow : entranceGapThreshold k ≤ s₁ * g / 2 := by
    have h1 : σ / 2 * ypow k 18000 ≤ s₁ / 2 * g :=
      mul_le_mul (by linarith) hgap hy (by linarith)
    linarith
  rw [hfac d₁ a₁ w₁ hd₁ hda₁ hw₁, hfac d₂ a₂ w₂ hd₂ hda₂ hw₂]
  by_cases hsd : s₁ * g / 2 ≤ |s₁ - s₂|
  · exact Or.inr (hlow.trans hsd)
  · left
    push Not at hsd
    have e : s₁ * x₁ - s₂ * x₂ = s₁ * (x₁ - x₂) + x₂ * (s₁ - s₂) := by ring
    have h1 : |x₂ * (s₁ - s₂)| ≤ |s₁ - s₂| := by
      rw [abs_mul, abs_of_nonneg hx₂.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hx₂.2
    have h2 : |s₁ * (x₁ - x₂)| = s₁ * g := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
    have h3 : s₁ * g - |s₁ - s₂| ≤ |s₁ * x₁ - s₂ * x₂| := by
      rw [e]
      have := abs_sub_abs_le_abs_sub (s₁ * (x₁ - x₂)) (-(x₂ * (s₁ - s₂)))
      rw [sub_neg_eq_add, abs_neg] at this
      linarith
    linarith

variable {n K : ℕ} {V : Fin n → CakeValuation}

/-- **Coverage of the lift from an entrance gap.** If `D` or `W_c` has an entrance gap between two
rows of the call, the lift returns an outcome. -/
theorem liftChildDiscrepancy_some_of_gap {inp : EnclosedLevelInput n K k} {D Wc : CakeSlot}
    (h : ∃ p : Fin k × Fin k,
      entranceGapThreshold k ≤ |normShare V inp p.1 D - normShare V inp p.2 D| ∨
      entranceGapThreshold k ≤ |normShare V inp p.1 Wc - normShare V inp p.2 Wc|) :
    RWTree.Spec V (fun o => o.isSome) (3 * k) (liftChildDiscrepancy inp D Wc) := by
  obtain ⟨⟨r₁, r₂⟩, hor⟩ := h
  refine ((readOne_spec V inp D).bind fun fD hfD => (readOne_spec V inp Wc).bind fun fC hfC =>
    (readOne_spec V inp inp.W_slot).map fun fW hfW => ?_).mono_budget (by omega)
  rcases hor with hD | hW
  · have hs : (gapPick inp D (shareOf inp fD fW)).isSome := by
      refine gapPick_isSome ⟨(r₁, r₂), ?_⟩
      rw [shareOf_eq hfD hfW, shareOf_eq hfD hfW]; exact hD
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
    simp [ho]
  · rcases h1 : gapPick inp D (shareOf inp fD fW) with _ | o1
    · have hs : (gapPick inp Wc (shareOf inp fC fW)).isSome := by
        refine gapPick_isSome ⟨(r₁, r₂), ?_⟩
        rw [shareOf_eq hfC hfW, shareOf_eq hfC hfW]; exact hW
      simpa using hs
    · simp

/-- A tail that every row of the call values below `2 N^{-500}` of the call's slot. -/
def TinyTail (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (Wc : CakeSlot) : Prop :=
  ∀ i, normShare V inp i Wc < 2 * ypow k 500

/-- **The trichotomy of a discrepancy on a sub-slot.** Two rows `r₁, r₂` of the call give `D`
normalized values on `W_c` that differ by `N^{-c_disc}`. Then `D` or `W_c` has an entrance gap, or
`W_c` is a tiny tail. -/
theorem gap_or_tinyTail {inp : EnclosedLevelInput n K k} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    {D Wc : CakeSlot} (hDW : D.toSet ⊆ Wc.toSet) (r₁ r₂ : Fin k)
    (hgap : ypow k 18000 ≤
      |inp.mval V r₁ D.toSet / inp.mval V r₁ Wc.toSet -
        inp.mval V r₂ D.toSet / inp.mval V r₂ Wc.toSet|) :
    (∃ p : Fin k × Fin k,
      entranceGapThreshold k ≤ |normShare V inp p.1 D - normShare V inp p.2 D| ∨
      entranceGapThreshold k ≤ |normShare V inp p.1 Wc - normShare V inp p.2 Wc|) ∨
      TinyTail V inp Wc := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hσ := ypow_pos hk 500
  have hthr := egt_le_share hk
  -- the lift through one of the two discrepant rows
  have hrow : ∀ s₁ s₂ : Fin k, ypow k 18000 ≤
      |inp.mval V s₁ D.toSet / inp.mval V s₁ Wc.toSet -
        inp.mval V s₂ D.toSet / inp.mval V s₂ Wc.toSet| →
      ypow k 500 ≤ normShare V inp s₁ Wc →
      ∃ p : Fin k × Fin k,
        entranceGapThreshold k ≤ |normShare V inp p.1 D - normShare V inp p.2 D| ∨
        entranceGapThreshold k ≤ |normShare V inp p.1 Wc - normShare V inp p.2 Wc| := by
    intro s₁ s₂ hg hs
    have hw₁ := hinp.mval_pos s₁
    have hshare : ypow k 500 * inp.mval V s₁ inp.W_slot.toSet ≤ inp.mval V s₁ Wc.toSet := by
      unfold normShare at hs; rwa [le_div_iff₀ hw₁] at hs
    rcases lift_gap_key_share hk hσ hthr hw₁ (hinp.mval_pos s₂) (mval_nonneg s₁ _)
        (mval_nonneg s₂ _) (mval_mono s₁ hDW) (mval_mono s₂ hDW) hshare hg with h | h
    · exact ⟨(s₁, s₂), Or.inl h⟩
    · exact ⟨(s₁, s₂), Or.inr h⟩
  by_cases h₁ : ypow k 500 ≤ normShare V inp r₁ Wc
  · exact Or.inl (hrow r₁ r₂ hgap h₁)
  by_cases h₂ : ypow k 500 ≤ normShare V inp r₂ Wc
  · refine Or.inl (hrow r₂ r₁ ?_ h₂)
    rwa [abs_sub_comm]
  by_cases h₃ : ∃ r, 2 * ypow k 500 ≤ normShare V inp r Wc
  · obtain ⟨r, hr⟩ := h₃
    push Not at h₁
    refine Or.inl ⟨(r, r₁), Or.inr ?_⟩
    have h0 : ypow k 500 ≤ normShare V inp r Wc - normShare V inp r₁ Wc := by linarith
    exact (egt_le_500 hk).trans (h0.trans (le_abs_self _))
  · push Not at h₃
    exact Or.inr h₃

end Lift


section RecordLift

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}

/-- A layout of at least two children ends with a step fed by the step before it. -/
lemma exists_penultimate : ∀ (steps : List (ChildStep n K k)), FeedsChain steps →
    ∀ t, steps.getLast? = some t → 2 ≤ steps.length →
      ∃ pre s, steps = pre ++ [s, t] ∧ s.Feeds t
  | [], _, _, h, _ => by simp at h
  | [_], _, _, _, hl => by simp at hl
  | [x, y], hch, t, ht, _ => by
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at ht
      subst ht
      exact ⟨[], x, rfl, hch.1⟩
  | x :: y :: z :: rest, hch, t, ht, _ => by
      rw [List.getLast?_cons_cons] at ht
      obtain ⟨pre, s, hpre, hs⟩ := exists_penultimate (y :: z :: rest) hch.2 t ht (by simp)
      exact ⟨x :: pre, s, by rw [hpre]; rfl, hs⟩

/-- The parent row whose reader is the child's reader of row `i`. -/
def rch (st : DensePrelimState n K k) (a : Fin 2) (i : Fin k) : Fin k :=
  (st.layout a).child.clsRep ((st.layout a).child.cls i)

lemma reader_rch {inp : EnclosedLevelInput n K k} {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    inp.reader (rch st a i) = (st.layout a).child.reader i :=
  reader_child_rep hst a i

/-- Every step of a layout reads row `i` in the call's measure of row `rch i`. -/
lemma step_mval {inp : EnclosedLevelInput n K k} {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : t ∈ steps) (i : Fin k) (X : Set ℝ) :
    t.input.mval V i X = inp.mval V (rch st a i) X := by
  obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
  subst hsteps
  have hch : FeedsChain (s :: rest) := feedsChain_of_indexed _ hrec.chained
  have hfr := chain_frame s rest hch t ht
  simp only [EnclosedLevelInput.mval]
  rw [hfr.2.2.2.2 i, hs0, ← reader_child_rep hst a i]
  rfl

/-- The penultimate step of a tiny-tail record: what feeds the last child. -/
structure Penultimate (steps : List (ChildStep n K k)) (t : ChildStep n K k) : Prop where
  two_le : 2 ≤ steps.length
  split : ∃ pre s g G' M' newA, steps = pre ++ [s, t] ∧
    s.out = .continued g t.input.W_slot G' M' newA ∧ t.input.G = G' ∧ t.input.M₀ = M' ∧
    t.input.A_mod = newA

/-- **The record lift or a tiny tail** (Section F.5, "Excessive difference on the entrance bank").
If the last child of a stopped layout returned a discrepancy on its slot `W_c`, then either the
lift returns an outcome in `3k` queries, or `W_c` is a tiny tail. A tiny tail is never the first
child's slot `W_a`, so the layout has at least two children, and the step before the last one
continued with the tail `W_c`, the graph, the matching and the table of the last child's entrance. -/
theorem liftRecordDiscrepancy_or_tinyTail {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    {st : DensePrelimState n K k} (hst : st.Valid j₀ V inp) {ext : DenseAuditExtData n K k}
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) :
    RWTree.Spec V (fun o => o.isSome) (3 * k) (liftRecordDiscrepancy inp steps) ∨
      (TinyTail V inp t.input.W_slot ∧ Penultimate steps t) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hF := lastFacts hrec ht
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨hDW, hgap⟩ := hs
  rw [step_mval hst a hrec hF.mem, step_mval hst a hrec hF.mem, step_mval hst a hrec hF.mem,
    step_mval hst a hrec hF.mem, disc_eq] at hgap
  rcases gap_or_tinyTail hinp hDW (rch st a i₁) (rch st a i₂) hgap with hg | htiny
  · left
    unfold liftRecordDiscrepancy
    rw [ht]
    dsimp only
    rw [hout]
    exact liftChildDiscrepancy_some_of_gap hg
  · right
    refine ⟨htiny, ?_⟩
    obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
    have hch : FeedsChain steps := by rw [hsteps]; exact feedsChain_of_indexed _ (hsteps ▸ hrec.chained)
    have h2 : 2 ≤ steps.length := by
      by_contra hlt
      push Not at hlt
      rw [hsteps] at hlt ht
      have hrest : rest = [] := by
        rcases rest with _ | ⟨x, rest⟩
        · rfl
        · simp at hlt
      subst hrest
      simp only [List.getLast?_singleton, Option.some.injEq] at ht
      subst ht
      have h0 := htiny ⟨0, by omega⟩
      have hsh := hext.slot_share a ⟨0, by omega⟩
      rw [hs0] at h0
      unfold normShare at h0
      have hw := hinp.mval_pos ⟨0, by omega⟩
      rw [div_lt_iff₀ hw] at h0
      have := two_y500_lt_half_F hk
      nlinarith
    refine ⟨h2, ?_⟩
    obtain ⟨pre, s', hsplit, hfeeds⟩ := exists_penultimate steps hch t ht h2
    obtain ⟨g, T, G', M', newA, hout', -, -, -, -, -, hW, hG, hM, hA⟩ := feeds_cont hfeeds
    exact ⟨pre, s', g, G', M', newA, hsplit, by rw [hout', hW], hG, hM, hA⟩

end RecordLift


/-! ## Part 2: The child's table along a layout

Each continuation renews the table of the next child by adding the values of its grants in the
child's readers. So along a layout, the table of a later child telescopes. On its graph it is the
first child's table plus the value of all earlier grants (`chain_table_eq`). Together with the
witness chaining of Section F.1 (`chain_continuation_scores`), this gives the child's bounds at the
entrance of any later child (`entrance_chain`), in the child's model. -/

section Telescope

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation}

/-- **Telescoping of the tables.** If a list of continuations ends in the continuation
`(g, T, G', M', newA)`, then on `G'` the table `newA` is the first step's table plus the readers'
values of all grants of the list. -/
theorem chain_table_eq (rd : Fin k → Fin n) :
    ∀ (s : ChildStep n K k) (rest : List (ChildStep n K k)),
    FeedsChain (s :: rest) → (∀ t ∈ s :: rest, t.out.Sem C_w V t.input) →
    (∀ t ∈ s :: rest, ∀ i, t.input.reader i = rd i) →
    ∀ g T G' M' newA,
      ((s :: rest).getLast (List.cons_ne_nil _ _)).out = .continued g T G' M' newA →
      ∀ i l, (i, l) ∈ G'.edges → newA i l = chainScore V rd s.input.A_mod (s :: rest) i l
  | s, [], _, hsem, hrd, g, T, G', M', newA, hlast => by
      simp only [List.getLast_singleton] at hlast
      have hs := hsem s (List.mem_singleton_self s)
      rw [hlast] at hs
      obtain ⟨hcov, -, -, -, -, hnewA, -⟩ := hs
      have hpw := (SetCover.ofSlotCover hcov).grants_pw
      intro i l hil
      rw [hnewA i l hil, score_eq_listVal hpw, hrd s (List.mem_singleton_self s)]
      simp [chainScore, hlast, outGrants]
  | s, s' :: rest, hch, hsem, hrd, g, T, G', M', newA, hlast => by
      obtain ⟨g₀, T₀, G₀, M₀, A₀, hout, -, -, -, -, -, -, hG, -, hA⟩ := feeds_cont hch.1
      rw [List.getLast_cons (List.cons_ne_nil _ _)] at hlast
      have hsem' : ∀ t ∈ s' :: rest, t.out.Sem C_w V t.input :=
        fun t ht => hsem t (List.mem_cons_of_mem s ht)
      have ih := chain_table_eq rd s' rest hch.2 hsem'
        (fun t ht => hrd t (List.mem_cons_of_mem s ht)) g T G' M' newA hlast
      have hs := hsem s List.mem_cons_self
      rw [hout] at hs
      obtain ⟨hcov₀, -, -, -, -, hnewA₀, -⟩ := hs
      have hpw₀ := (SetCover.ofSlotCover hcov₀).grants_pw
      have hrds := hrd s List.mem_cons_self
      have hG'G₀ : G'.edges ⊆ G₀.edges := by
        have h1 := (chain_graphs s' rest hch.2 hsem').2
        have h2 := retGraph_sub (hsem s' (by simp))
        have hret : ((s' :: rest).getLast (List.cons_ne_nil _ _)).retGraph = G' := by
          unfold ChildStep.retGraph; rw [hlast]
        rw [hret] at h1
        rw [← hG]
        exact h1.trans h2
      intro i l hil
      rw [ih i l hil]
      simp only [chainScore]
      rw [hA, hnewA₀ i l (hG'G₀ hil), score_eq_listVal hpw₀, hrds, listGrants_cons s (s' :: rest) l,
        hout, listVal_append]
      simp only [outGrants]
      ring

/-- The grants of a list that ends in a discrepancy are those of the steps before it. -/
lemma listGrants_append_disc (pre : List (ChildStep n K k)) (t : ChildStep n K k) {D : CakeSlot}
    {i₁ i₂ : Fin k} (hout : t.out = .discrepancy D i₁ i₂) (l : Fin k) :
    listGrants (pre ++ [t]) l = listGrants pre l := by
  simp [listGrants, hout, outGrants]

/-- What the child's model says at the entrance of the last child `t` of a layout started at
`start`: the bounds of the witness chaining in the readers `rd`, at margin `γ` and tolerance `u`.
On `t`'s graph, its table is the chained score; comparisons that the earlier children closed
trail the entrance matching by `(γ - u)` times the value of `t`'s slot. -/
structure EntranceChain (V : Fin n → CakeValuation) (rd : Fin k → Fin n)
    (start : EnclosedLevelInput n K k) (pre : List (ChildStep n K k)) (t : ChildStep n K k)
    (γ u : ℝ) : Prop where
  table : ∀ i l, (i, l) ∈ t.input.G.edges →
    t.input.A_mod i l = chainScore V rd start.A_mod pre i l
  closed : ∀ i b, (i, b) ∈ start.G.edges → (i, b) ∉ t.input.G.edges →
    (γ - u) * (V (rd i)).val t.input.W_slot.toSet ≤
      chainScore V rd start.A_mod pre i (t.input.M₀ i) - chainScore V rd start.A_mod pre i b
  open_le : ∀ i l, (i, l) ∈ t.input.G.edges →
    chainScore V rd start.A_mod pre i l - chainScore V rd start.A_mod pre i (t.input.M₀ i) ≤
      u * (V (rd i)).val t.input.W_slot.toSet
  graph_sub : t.input.G.edges ⊆ start.G.edges

/-- **The child's model at the entrance of a later child** (Section F.1). In a layout record
`pre ++ [s, t]` of at least two children, the bounds of `EntranceChain` hold in the child's
readers, at the child's margin `γ_{j+1}` and continuation tolerance `u_{j+1}`. -/
theorem entrance_chain {j₀ : ℕ} {inp start : EnclosedLevelInput n K k}
    {steps : List (ChildStep n K k)} (hrec : LayoutRecord.Valid C_w j₀ V inp start steps)
    {pre : List (ChildStep n K k)} {s t : ChildStep n K k} (hsplit : steps = pre ++ [s, t]) :
    EntranceChain V start.reader start (pre ++ [s]) t (gamma_margin K start.j)
      (u_cont_tol TK.T_trial K k start.j) := by
  obtain ⟨s₀, rest, hsteps, hs0⟩ := hrec.head
  have hch : FeedsChain (s₀ :: rest) := feedsChain_of_indexed _ (hsteps ▸ hrec.chained)
  have hsems : ∀ u ∈ s₀ :: rest, u.out.Sem C_w V u.input := fun u hu =>
    (hrec.valid u (hsteps ▸ hu)).2.2
  -- the prefix `pre ++ [s]` starts at `s₀`
  obtain ⟨rest', hp⟩ : ∃ rest', pre ++ [s] = s₀ :: rest' := by
    rcases pre with _ | ⟨x, pre'⟩
    · refine ⟨[], ?_⟩
      have : s₀ :: rest = [s, t] := by rw [← hsteps, hsplit]; rfl
      simp only [List.cons.injEq] at this
      rw [this.1]; rfl
    · have : s₀ :: rest = x :: (pre' ++ [s, t]) := by rw [← hsteps, hsplit]; rfl
      simp only [List.cons.injEq] at this
      exact ⟨pre' ++ [s], by rw [this.1]; rfl⟩
  have hfull : s₀ :: rest = (s₀ :: rest') ++ [t] := by
    rw [← hp, ← hsteps, hsplit]; simp
  have hrest : rest = rest' ++ [t] := by
    have := hfull; simp only [List.cons_append, List.cons.injEq] at this; exact this.2
  -- facts about the prefix
  have hchp : FeedsChain (s₀ :: rest') := by
    have key : ∀ (L : List (ChildStep n K k)) (x : ChildStep n K k), FeedsChain (L ++ [x]) →
        FeedsChain L := by
      intro L x
      induction L with
      | nil => intro; trivial
      | cons a L ih =>
          intro h
          rcases L with _ | ⟨b, L⟩
          · trivial
          · exact ⟨h.1, ih h.2⟩
    rw [hfull] at hch
    exact key _ t hch
  have hmemp : ∀ u ∈ s₀ :: rest', u ∈ s₀ :: rest := by
    intro u hu; rw [hfull]; exact List.mem_append_left _ hu
  have hsemp : ∀ u ∈ s₀ :: rest', u.out.Sem C_w V u.input := fun u hu => hsems u (hmemp u hu)
  have hframe := chain_frame s₀ rest hch
  have hrd : ∀ u ∈ s₀ :: rest', ∀ i, u.input.reader i = start.reader i := fun u hu i => by
    rw [(hframe u (hmemp u hu)).2.2.2.2 i, hs0]
  have hlev : ∀ u ∈ s₀ :: rest', gamma_margin K u.input.j = gamma_margin K start.j ∧
      u_cont_tol TK.T_trial K k u.input.j = u_cont_tol TK.T_trial K k start.j :=
    fun u hu => by rw [(hframe u (hmemp u hu)).1, hs0]; exact ⟨rfl, rfl⟩
  -- the last step of the prefix is `s`, which feeds `t`
  have hlastp : (s₀ :: rest').getLast (List.cons_ne_nil _ _) = s := by
    have : (pre ++ [s]).getLast (by simp) = s := by simp
    simp only [hp] at this
    exact this
  have hfeeds : s.Feeds t := by
    have h := hsplit ▸ (feedsChain_of_indexed steps hrec.chained)
    have key : ∀ (L : List (ChildStep n K k)), FeedsChain (L ++ [s, t]) → s.Feeds t := by
      intro L
      induction L with
      | nil => intro h; exact h.1
      | cons a L ih =>
          intro h
          rcases L with _ | ⟨b, L⟩
          · exact h.2.1
          · exact ih h.2
    exact key pre h
  obtain ⟨g, T, G', M', newA, hout, -, -, -, -, -, hW, hG, hM, hA⟩ := feeds_cont hfeeds
  have hlast' : ((s₀ :: rest').getLast (List.cons_ne_nil _ _)).out = .continued g T G' M' newA := by
    rw [hlastp]; exact hout
  have hγ1 : 1 ≤ gamma_margin K start.j := by
    unfold gamma_margin
    have : (0 : ℝ) ≤ (start.j : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) := by positivity
    linarith
  have hu0 : 0 ≤ u_cont_tol TK.T_trial K k start.j := by
    unfold u_cont_tol eps_g_tol tau_0_tol N_prec; positivity
  obtain ⟨hS, hL⟩ := chain_continuation_scores start.reader hγ1 hu0 s₀ rest' hchp hsemp hrd hlev
    g T G' M' newA hlast'
  have htab := chain_table_eq start.reader s₀ rest' hchp hsemp hrd g T G' M' newA hlast'
  rw [hs0] at hS hL htab
  rw [hp]
  have hGsub : t.input.G.edges ⊆ start.G.edges := by
    have h1 := (chain_graphs s₀ rest hch hsems).1
    rw [hrest, List.getLast_cons (by simp), List.getLast_append_singleton, hs0] at h1
    · exact h1
  refine ⟨fun i l hil => ?_, fun i b hb hb' => ?_, fun i l hil => ?_, hGsub⟩
  · rw [hA]; rw [hG] at hil; exact htab i l hil
  · rw [hM, hW]; rw [hG] at hb'; exact hL i b hb hb'
  · rw [hM, hW]; rw [hG] at hil; exact hS i l hil

end Telescope


/-! ## Part 3: Lemma F.1 for one row

The child checked its comparisons in its reader of row `i`, which is the call's measure `μ` of the
row `r = rch i`. Row `i` itself reads the same pieces in its own measure `v`. We want the
comparisons in `v`. In units of the call's slot, the two measures differ on a list `L` of pieces
exactly by the normalized discrepancy `disc r i L` of the probe of Appendix G.3, so a comparison
transfers with an error of `v(W)` times the discrepancies of the pieces that it involves
(Lemma F.1). The pieces are the debit intervals of the two titles (with multiplicity), the
children's grants of the two titles (one disjoint list each), and the held slot.

Two more errors enter, as in Section F.5. Restoring the individual old scores costs the
compression error `b_i`. And a comparison is only checked against a matched title whose debit is
unclipped. We show that the final matched title is always unclipped once the discrepancies are
below `F / 7`, since the child's model keeps it within the tolerance of an entry title without
debit (`unclipped_of_chain`). -/

section Transfer

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- Discrepancies of the slots of a list, counted with multiplicity. -/
noncomputable def dsum (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (r i : Fin k)
    (L : List CakeSlot) : ℝ :=
  (L.map fun S => |disc V inp r i [S]|).sum

lemma dsum_nonneg (r i : Fin k) (L : List CakeSlot) : 0 ≤ dsum V inp r i L :=
  List.sum_nonneg fun x hx => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _

lemma dsum_le_length {r i : Fin k} {L : List CakeSlot} {δ : ℝ}
    (h : ∀ S ∈ L, |disc V inp r i [S]| ≤ δ) : dsum V inp r i L ≤ L.length * δ := by
  unfold dsum
  have := List.sum_le_length_nsmul (L.map fun S => |disc V inp r i [S]|) δ
    (fun x hx => by obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hx; exact h S hS)
  simpa using this

/-- **Lemma F.1 on a list with multiplicity.** In units of the call's slot, row `i`'s value of a
list is the value in row `r`, up to the discrepancies of its slots. -/
lemma listVal_transfer (hinp : inp.Valid j₀ V) (r i : Fin k) (L : List CakeSlot) :
    listVal (V (inp.reader i)) L =
      inp.mval V i inp.W_slot.toSet / inp.mval V r inp.W_slot.toSet *
          listVal (V (inp.reader r)) L -
        inp.mval V i inp.W_slot.toSet * (L.map fun S => disc V inp r i [S]).sum := by
  have hwi := hinp.mval_pos i
  have hwr := hinp.mval_pos r
  induction L with
  | nil => simp [listVal]
  | cons S L ih =>
      simp only [listVal, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      unfold disc
      simp only [TK.slotListSet_singleton, EnclosedLevelInput.mval] at hwi hwr ⊢
      field_simp
      ring

lemma listVal_transfer_abs (hinp : inp.Valid j₀ V) (r i : Fin k) (L : List CakeSlot) :
    |listVal (V (inp.reader i)) L -
        inp.mval V i inp.W_slot.toSet / inp.mval V r inp.W_slot.toSet *
          listVal (V (inp.reader r)) L| ≤
      inp.mval V i inp.W_slot.toSet * dsum V inp r i L := by
  rw [listVal_transfer hinp r i L]
  have hwi := (hinp.mval_pos i).le
  rw [show ∀ a b c : ℝ, a * b - c - a * b = -c by intros; ring, abs_neg, abs_mul,
    abs_of_nonneg hwi]
  refine mul_le_mul_of_nonneg_left ?_ hwi
  unfold dsum
  clear hwi
  induction L with
  | nil => simp
  | cons S L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (by linarith)

/-- **Lemma F.1 on a disjoint list.** -/
lemma set_transfer (hinp : inp.Valid j₀ V) (r i : Fin k) (L : List CakeSlot) :
    inp.mval V i (TK.slotListSet L) =
      inp.mval V i inp.W_slot.toSet / inp.mval V r inp.W_slot.toSet *
          inp.mval V r (TK.slotListSet L) -
        inp.mval V i inp.W_slot.toSet * disc V inp r i L := by
  have hwi := hinp.mval_pos i
  have hwr := hinp.mval_pos r
  unfold disc
  field_simp
  ring

/-- The scale `v(W) / μ(W)` turns the child's units of a held slot into the call's units. -/
lemma scale_slot (hinp : inp.Valid j₀ V) (r i : Fin k) (T : CakeSlot) :
    inp.mval V i inp.W_slot.toSet / inp.mval V r inp.W_slot.toSet * inp.mval V r T.toSet =
      inp.mval V i T.toSet + inp.mval V i inp.W_slot.toSet * disc V inp r i [T] := by
  have h := set_transfer hinp r i [T]
  rw [TK.slotListSet_singleton] at h
  linarith

variable {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- The child's score of title `x` in the measure of row `r`: minus the debits plus the grants. -/
noncomputable def childSc (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (ext : DenseAuditExtData n K k) (a : Fin 2) (cg : Fin k → List CakeSlot) (r i x : Fin k) : ℝ :=
  -listVal (V (inp.reader r)) (ext.debits a i x) + inp.mval V r (TK.slotListSet (cg x))

/-- Error terms of a comparison of titles `l` and `m` in row `i`. -/
noncomputable def cmpErr (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (ext : DenseAuditExtData n K k) (a : Fin 2) (cg : Fin k → List CakeSlot) (r i l m : Fin k) :
    ℝ :=
  dsum V inp r i (ext.debits a i l) + dsum V inp r i (ext.debits a i m) +
    |disc V inp r i (cg l)| + |disc V inp r i (cg m)|

lemma cmpErr_nonneg (a : Fin 2) (cg : Fin k → List CakeSlot) (r i l m : Fin k) :
    0 ≤ cmpErr V inp ext a cg r i l m := by
  unfold cmpErr
  have := dsum_nonneg (V := V) (inp := inp) r i (ext.debits a i l)
  have := dsum_nonneg (V := V) (inp := inp) r i (ext.debits a i m)
  have := abs_nonneg (disc V inp r i (cg l))
  have := abs_nonneg (disc V inp r i (cg m))
  linarith

/-- The grants of an intact layout: its placed pieces and the children's grants `cg`. -/
def intactGrants (st : DensePrelimState n K k) (a : Fin 2) (cg : Fin k → List CakeSlot) :
    Fin k → List CakeSlot :=
  fun x => (st.layout a).placed x ++ cg x

/-- The call's score of title `x` on the intact layout, through the recorded readings. -/
lemma score_intact (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    {i x : Fin k} (hix : (i, x) ∈ inp.G.edges) :
    inp.score V (intactGrants st a cg) i x =
      inp.A_mod i x + ext.placedVal a i x + inp.mval V i (TK.slotListSet (cg x)) := by
  unfold EnclosedLevelInput.score EnclosedLevelInput.mval
  have h := hpw x
  unfold intactGrants at h ⊢
  rw [val_slotListSet_append _ h, hext.placedVal_eq a i x hix,
    ← val_slotListSet_of_pw _ (List.pairwise_append.mp h).2.1]
  unfold EnclosedLevelInput.mval
  ring

/-- **Transfer of a comparison (Lemma F.1 with the old scores).** If the matched title `m` has an
unclipped debit, the call's gap of `l` over `m` in row `i` is the child's gap in units of the
call's slot, up to the compression error `b_i` and the discrepancies of the pieces involved. -/
theorem parent_gap_le (hinp : inp.Valid j₀ V) (hext : DenseAuditExtValid j₀ V inp st ext)
    (a : Fin 2) {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (r i : Fin k) {l m : Fin k} (hil : (i, l) ∈ inp.G.edges) (him : (i, m) ∈ inp.G.edges)
    (hunc : listVal (V (inp.reader i)) (ext.debits a i m) <
      4 * inp.mval V i (st.layout a).child.W_slot.toSet) :
    inp.score V (intactGrants st a cg) i l - inp.score V (intactGrants st a cg) i m ≤
      inp.mval V i inp.W_slot.toSet / inp.mval V r inp.W_slot.toSet *
          (childSc V inp ext a cg r i l - childSc V inp ext a cg r i m) +
        st.bErr i + inp.mval V i inp.W_slot.toSet * cmpErr V inp ext a cg r i l m := by
  rw [score_intact hext a hpw hil, score_intact hext a hpw him]
  have hU := hext.parent_table_le a i l hil
  have hL := hext.parent_table_ge a i m him hunc
  have tl := abs_le.mp (listVal_transfer_abs hinp r i (ext.debits a i l))
  have tm := abs_le.mp (listVal_transfer_abs hinp r i (ext.debits a i m))
  have gl := set_transfer hinp r i (cg l)
  have gm := set_transfer hinp r i (cg m)
  have al := abs_le.mp (le_refl |disc V inp r i (cg l)|)
  have am := abs_le.mp (le_refl |disc V inp r i (cg m)|)
  have hw := (hinp.mval_pos i).le
  set w := inp.mval V i inp.W_slot.toSet
  set ρ := w / inp.mval V r inp.W_slot.toSet
  have hl1 := mul_le_mul_of_nonneg_left (le_abs_self (disc V inp r i (cg l))) hw
  have hl2 := mul_le_mul_of_nonneg_left (neg_abs_le (disc V inp r i (cg l))) hw
  have hm1 := mul_le_mul_of_nonneg_left (le_abs_self (disc V inp r i (cg m))) hw
  have hm2 := mul_le_mul_of_nonneg_left (neg_abs_le (disc V inp r i (cg m))) hw
  unfold childSc cmpErr
  nlinarith

/-- A child's gap bounded by `β` times the value of a held slot `T` is, in the call, bounded by
`β` times the call's value of `T`, up to the errors. -/
theorem parent_gap_of_child (hinp : inp.Valid j₀ V) (hext : DenseAuditExtValid j₀ V inp st ext)
    (a : Fin 2) {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (r i : Fin k) {l m : Fin k} (hil : (i, l) ∈ inp.G.edges) (him : (i, m) ∈ inp.G.edges)
    (hunc : listVal (V (inp.reader i)) (ext.debits a i m) <
      4 * inp.mval V i (st.layout a).child.W_slot.toSet)
    {β : ℝ} (hβ : 0 ≤ β) (T : CakeSlot)
    (hc : childSc V inp ext a cg r i l - childSc V inp ext a cg r i m ≤ β * inp.mval V r T.toSet) :
    inp.score V (intactGrants st a cg) i l - inp.score V (intactGrants st a cg) i m ≤
      β * inp.mval V i T.toSet + st.bErr i +
        inp.mval V i inp.W_slot.toSet * (cmpErr V inp ext a cg r i l m + β * |disc V inp r i [T]|) := by
  have h := parent_gap_le hinp hext a hpw r i hil him hunc
  have hs := scale_slot hinp r i T
  have hw := (hinp.mval_pos i).le
  have hρ : 0 ≤ inp.mval V i inp.W_slot.toSet / inp.mval V r inp.W_slot.toSet :=
    div_nonneg hw (hinp.mval_pos r).le
  have h1 := mul_le_mul_of_nonneg_left hc hρ
  have h2 : inp.mval V i inp.W_slot.toSet * disc V inp r i [T] ≤
      inp.mval V i inp.W_slot.toSet * |disc V inp r i [T]| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hw
  have h3 := mul_le_mul_of_nonneg_left h2 hβ
  nlinarith

/-- A child's lead of `c` times the value of a held slot `T` is, in the call, a lead of `c` times
the call's value of `T`, up to the errors. -/
theorem parent_lead_of_child (hinp : inp.Valid j₀ V) (hext : DenseAuditExtValid j₀ V inp st ext)
    (a : Fin 2) {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (r i : Fin k) {w b : Fin k} (hiw : (i, w) ∈ inp.G.edges) (hib : (i, b) ∈ inp.G.edges)
    (hunc : listVal (V (inp.reader i)) (ext.debits a i w) <
      4 * inp.mval V i (st.layout a).child.W_slot.toSet)
    {c : ℝ} (hc0 : 0 ≤ c) (T : CakeSlot)
    (hc : c * inp.mval V r T.toSet ≤ childSc V inp ext a cg r i w - childSc V inp ext a cg r i b) :
    c * inp.mval V i T.toSet - st.bErr i -
        inp.mval V i inp.W_slot.toSet * (cmpErr V inp ext a cg r i b w + c * |disc V inp r i [T]|) ≤
      inp.score V (intactGrants st a cg) i w - inp.score V (intactGrants st a cg) i b := by
  have h := parent_gap_le hinp hext a hpw r i hib hiw hunc
  have hs := scale_slot hinp r i T
  have hw := (hinp.mval_pos i).le
  have hρ : 0 ≤ inp.mval V i inp.W_slot.toSet / inp.mval V r inp.W_slot.toSet :=
    div_nonneg hw (hinp.mval_pos r).le
  have h1 := mul_le_mul_of_nonneg_left hc hρ
  have h2 : -(inp.mval V i inp.W_slot.toSet * |disc V inp r i [T]|) ≤
      inp.mval V i inp.W_slot.toSet * disc V inp r i [T] := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hw
  have h3 := mul_le_mul_of_nonneg_left h2 hc0
  nlinarith

/-- **Matched deficits are unclipped** (Section F.5). If the child's score of `m` is at least minus
its slot `W_a`, the grants of `m` lie in `W_a`, and the discrepancies of `W_a` and of the debits of
`m` are below `F`, then the call's debit of `m` is below the clipping level `4 v(W_a)`. -/
theorem unclipped_of_chain (hinp : inp.Valid j₀ V) (hext : DenseAuditExtValid j₀ V inp st ext)
    (a : Fin 2) {cg : Fin k → List CakeSlot} (r i m : Fin k)
    (hcg : TK.slotListSet (cg m) ⊆ (st.layout a).child.W_slot.toSet)
    (hsc : -inp.mval V r (st.layout a).child.W_slot.toSet ≤ childSc V inp ext a cg r i m)
    (hd : 2 * |disc V inp r i [(st.layout a).child.W_slot]| + dsum V inp r i (ext.debits a i m) <
      F_slot k) :
    listVal (V (inp.reader i)) (ext.debits a i m) <
      4 * inp.mval V i (st.layout a).child.W_slot.toSet := by
  set Wa := (st.layout a).child.W_slot
  have hw := hinp.mval_pos i
  have hρ : 0 ≤ inp.mval V i inp.W_slot.toSet / inp.mval V r inp.W_slot.toSet :=
    div_nonneg hw.le (hinp.mval_pos r).le
  have t := abs_le.mp (listVal_transfer_abs hinp r i (ext.debits a i m))
  have hs := scale_slot hinp r i Wa
  have hμ : listVal (V (inp.reader r)) (ext.debits a i m) ≤ 2 * inp.mval V r Wa.toSet := by
    have h1 : inp.mval V r (TK.slotListSet (cg m)) ≤ inp.mval V r Wa.toSet := mval_mono r hcg
    unfold childSc at hsc
    linarith
  have h2 := mul_le_mul_of_nonneg_left hμ hρ
  have hshare := hext.slot_share a i
  have habs : inp.mval V i inp.W_slot.toSet * disc V inp r i [Wa] ≤
      inp.mval V i inp.W_slot.toSet * |disc V inp r i [Wa]| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hw.le
  have h4 : inp.mval V i inp.W_slot.toSet *
      (2 * |disc V inp r i [Wa]| + dsum V inp r i (ext.debits a i m)) <
      inp.mval V i inp.W_slot.toSet * F_slot k := mul_lt_mul_of_pos_left hd hw
  nlinarith

end Transfer


/-! ## Part 4: Keeping a continuation in the call's measures

We now put the child's model and Lemma F.1 together for a layout that ended in a continuation.
The witness chaining bounds the child's final comparisons by `u_{j+1}` and `γ_{j+1} - u_{j+1}` times
the child's value of the tail. Lemma F.1 moves them to the call's measures, with an error of
`b_i + 32 v_i(W) δ_i` when every piece involved has discrepancy at most `δ_i`. In the regime where
this error fits `ε_g / 2` of the call's value of the tail (`TailRegime`), the kept continuation
meets all the checks of the restoration (`keepOK_cont`). So `settleLayout` returns an outcome
whenever the bank bound holds as well (`settleLayout_isSome_cont`). -/

section KeepCont

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- The tolerances of the child's level `j + 1`. -/
structure ChildLevel (K k j : ℕ) : Prop where
  hk : 1 ≤ k
  u_nonneg : 0 ≤ u_cont_tol TK.T_trial K k (j + 1)
  u_le_a : u_cont_tol TK.T_trial K k (j + 1) ≤ a_tol TK.A_trial k (j + 1) / k
  a_le_one : a_tol TK.A_trial k (j + 1) / k ≤ 1
  γ_ge : 12 < gamma_margin K (j + 1)
  γ_lt : gamma_margin K (j + 1) < 20
  eps_nonneg : 0 ≤ eps_g_tol TK.T_trial k

lemma childLevel (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    ChildLevel K k inp.j := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hP' := TK.precision_valid_large (K := K) (k := k) (j := inp.j + 1) hinp.K_cutoff
    (by have := hinp.K_lt; omega) hinp.k_le (by omega) (by
      have : GlobalComplexity.levelsH K = H_levels K := rfl
      omega)
  have hle := OracleDensePayPlan.a_tol_le hk (inp.j + 1)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha0 : 0 ≤ a_tol TK.A_trial k (inp.j + 1) := a_tol_nonneg hk _ _
  refine ⟨hk, ?_, (hP'.depth.u_cont_lt_tau_0.trans hP'.depth.tau_0_lt_a_div_k).le, ?_,
    hP'.depth.twelve_lt_gamma, hP'.depth.gamma_lt_twenty, ?_⟩
  · unfold u_cont_tol eps_g_tol tau_0_tol N_prec; positivity
  · rw [div_le_one (by linarith)]
    nlinarith
  · unfold eps_g_tol tau_0_tol N_prec; positivity

/-- The discrepancies of row `i` that the comparisons of the intact layout `a` involve are at
most `δ`: the debits of the row's titles, the children's grants of the row's titles, the held slot
`T` and the working slot `W_a`. -/
structure RowSmall (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) (a : Fin 2)
    (cg : Fin k → List CakeSlot) (T : CakeSlot) (i : Fin k) (δ : ℝ) : Prop where
  deb : ∀ x, (i, x) ∈ inp.G.edges → ∀ S ∈ ext.debits a i x, |disc V inp (rch st a i) i [S]| ≤ δ
  grants : ∀ x, (i, x) ∈ inp.G.edges → |disc V inp (rch st a i) i (cg x)| ≤ δ
  tail : |disc V inp (rch st a i) i [T]| ≤ δ
  slot : |disc V inp (rch st a i) i [(st.layout a).child.W_slot]| ≤ δ

lemma RowSmall.δ_nonneg {a : Fin 2} {cg : Fin k → List CakeSlot} {T : CakeSlot} {i : Fin k}
    {δ : ℝ} (h : RowSmall V inp st ext a cg T i δ) : 0 ≤ δ :=
  (abs_nonneg _).trans h.tail

lemma RowSmall.dsum_le (hext : DenseAuditExtValid j₀ V inp st ext) {a : Fin 2}
    {cg : Fin k → List CakeSlot} {T : CakeSlot} {i : Fin k} {δ : ℝ}
    (h : RowSmall V inp st ext a cg T i δ) {x : Fin k} (hx : (i, x) ∈ inp.G.edges) :
    dsum V inp (rch st a i) i (ext.debits a i x) ≤ 5 * δ := by
  have h1 := dsum_le_length (h.deb x hx)
  have h2 : ((ext.debits a i x).length : ℝ) ≤ 5 := by exact_mod_cast hext.debits_len a i x
  nlinarith [h.δ_nonneg]

lemma RowSmall.cmpErr_le (hext : DenseAuditExtValid j₀ V inp st ext) {a : Fin 2}
    {cg : Fin k → List CakeSlot} {T : CakeSlot} {i : Fin k} {δ : ℝ}
    (h : RowSmall V inp st ext a cg T i δ) {l m : Fin k} (hl : (i, l) ∈ inp.G.edges)
    (hm : (i, m) ∈ inp.G.edges) : cmpErr V inp ext a cg (rch st a i) i l m ≤ 12 * δ := by
  unfold cmpErr
  have := h.dsum_le hext hl
  have := h.dsum_le hext hm
  have := h.grants l hl
  have := h.grants m hm
  linarith

/-- **The regime of a significant tail** (Section F.5): in every row the compression error and
`32 v_i(W) δ_i` fit `ε_g / 2` of the call's value of the held slot `T`, and the discrepancies are
below `F / 7`. -/
structure TailRegime (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) (a : Fin 2)
    (cg : Fin k → List CakeSlot) (T : CakeSlot) (δ : Fin k → ℝ) : Prop where
  small : ∀ i, RowSmall V inp st ext a cg T i (δ i)
  below_F : ∀ i, 7 * δ i < F_slot k
  fits : ∀ i, st.bErr i + 32 * inp.mval V i inp.W_slot.toSet * δ i ≤
    eps_g_tol TK.T_trial k / 2 * inp.mval V i T.toSet

/-- The child's score of the intact layout is its chained score, when the grants `cg` carry the
values of the children's grants in the child's readers (as the grants of the record and their
recut do). -/
lemma childSc_eq_chain (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext)
    (a : Fin 2) (steps : List (ChildStep n K k)) {cg : Fin k → List CakeSlot}
    (hval : ∀ i x, (i, x) ∈ inp.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (cg x)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants steps x))
    {i x : Fin k} (hix : (i, x) ∈ inp.G.edges) :
    childSc V inp ext a cg (rch st a i) i x =
      chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i x := by
  have hr : inp.reader (rch st a i) = (st.layout a).child.reader i := reader_child_rep hst a i
  unfold childSc chainScore EnclosedLevelInput.mval
  rw [hr, hext.child_table a i x hix, hval i x hix]

/-- The final matched title of a list of continuations is worth at least minus the tail in the
child's model, when the row has an entry title without debit. -/
lemma final_matched_ge {rd : Fin k → Fin n} {A : Fin k → Fin k → ℝ}
    {steps : List (ChildStep n K k)} {G G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k}
    {γ u : ℝ} (hγu : 0 ≤ γ - u) (hu1 : u ≤ 1) (μT : ℝ) (hμT : 0 ≤ μT) {i : Fin k}
    (hS : ∀ l, (i, l) ∈ G'.edges →
      chainScore V rd A steps i l - chainScore V rd A steps i (M' i) ≤ u * μT)
    (hL : ∀ b, (i, b) ∈ G.edges → (i, b) ∉ G'.edges →
      (γ - u) * μT ≤ chainScore V rd A steps i (M' i) - chainScore V rd A steps i b)
    {x₀ : Fin k} (hx₀ : (i, x₀) ∈ G.edges) (h0 : 0 ≤ chainScore V rd A steps i x₀) :
    -μT ≤ chainScore V rd A steps i (M' i) := by
  by_cases h : (i, x₀) ∈ G'.edges
  · have := hS x₀ h
    nlinarith
  · have := hL x₀ hx₀ h
    nlinarith

/-- **Keeping a continuation** (Sections F.1, F.5 and G.3). A layout that ended in a continuation
with tail `T`, read on the intact grants `placed ++ cg`, meets the checks `KeepOK` of the
restoration in the regime of a significant tail. -/
theorem keepOK_cont (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {g : Fin k → List CakeSlot} {T : CakeSlot}
    {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hout : t.out = .continued g T G' M' newA) {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hcgW : ∀ x, TK.slotListSet (cg x) ⊆ (st.layout a).child.W_slot.toSet)
    (hval : ∀ i x, (i, x) ∈ inp.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (cg x)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants steps x))
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {δ : Fin k → ℝ} (hreg : TailRegime V inp st ext a cg T δ) :
    KeepOK V inp steps.length (intactGrants st a cg) (.cont T G' M') := by
  have hlev := childLevel hinp hdense
  have hlevF := levelFacts hinp hdense
  set c := (st.layout a).child
  have hF := lastFacts hrec ht
  have hcfr := hst.child_frame a
  have hcj := hst.child_j a
  have hGc : c.G = inp.G := hcfr.2.2.2
  obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
  have hstopped := hrec.stopped
  subst hsteps
  have hch : FeedsChain (s :: rest) := feedsChain_of_indexed _ hrec.chained
  have hsems : ∀ u ∈ s :: rest, u.out.Sem C_w V u.input := fun u hu => (hrec.valid u hu).2.2
  have hgl : (s :: rest).getLast? = some ((s :: rest).getLast (List.cons_ne_nil _ _)) :=
    List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
  have htl : t = (s :: rest).getLast (List.cons_ne_nil _ _) := by
    rw [hgl] at ht; exact (Option.some_inj.mp ht).symm
  have hframe := chain_frame s rest hch
  have hrd : ∀ u ∈ s :: rest, ∀ i, u.input.reader i = c.reader i := fun u hu i => by
    rw [(hframe u hu).2.2.2.2 i, hs0]
  have hlevs : ∀ u ∈ s :: rest, gamma_margin K u.input.j = gamma_margin K (inp.j + 1) ∧
      u_cont_tol TK.T_trial K k u.input.j = u_cont_tol TK.T_trial K k (inp.j + 1) :=
    fun u hu => by rw [(hframe u hu).1, hs0, hcj]; exact ⟨rfl, rfl⟩
  have hγ1 : 1 ≤ gamma_margin K (inp.j + 1) := by linarith [hlev.γ_ge]
  have hlast' : ((s :: rest).getLast (List.cons_ne_nil _ _)).out = .continued g T G' M' newA := by
    rw [← htl]; exact hout
  obtain ⟨hS, hL⟩ := chain_continuation_scores c.reader hγ1 hlev.u_nonneg s rest hch hsems hrd hlevs
    g T G' M' newA hlast'
  rw [hs0] at hS hL
  rw [hGc] at hL
  -- the facts of the last continuation
  have hsemL := hF.sem
  rw [hout] at hsemL
  obtain ⟨hcovT, hposT, hsubT, hltT, hMT, -, -, -, -⟩ := hsemL
  have hG'sub : G'.edges ⊆ inp.G.edges := by
    have := hF.graph; rw [hGc] at this; exact hsubT.trans this
  have hTW : T.toSet ⊆ c.W_slot.toSet := by
    have hc := hF.cover
    rw [hout] at hc
    have := hc.rest_subset
    simpa [outRest] using this
  -- abbreviations
  set u := u_cont_tol TK.T_trial K k (inp.j + 1)
  set γ := gamma_margin K (inp.j + 1)
  set ε := eps_g_tol TK.T_trial k
  have hu1 : u ≤ 1 := hlev.u_le_a.trans hlev.a_le_one
  have hγu : 0 ≤ γ - u := by linarith [hlev.γ_ge]
  have hγu20 : γ - u ≤ 20 := by linarith [hlev.γ_lt, hlev.u_nonneg]
  have hsc : ∀ i x, (i, x) ∈ inp.G.edges →
      childSc V inp ext a cg (rch st a i) i x = chainScore V c.reader c.A_mod (s :: rest) i x :=
    fun i x hix => childSc_eq_chain hst hext a (s :: rest) hval hix
  have hμT : ∀ i, (V (c.reader i)).val T.toSet = inp.mval V (rch st a i) T.toSet := by
    intro i; unfold EnclosedLevelInput.mval; rw [reader_rch hst a i]
  -- the final matched title is unclipped
  have hunc : ∀ i, listVal (V (inp.reader i)) (ext.debits a i (M' i)) <
      4 * inp.mval V i c.W_slot.toSet := by
    intro i
    obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
    have h0 : 0 ≤ chainScore V c.reader c.A_mod (s :: rest) i x₀ := by
      unfold chainScore
      rw [hext.child_table a i x₀ hx₀, hdeb]
      simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add]
      exact listVal_nonneg _ _
    have hge := final_matched_ge hγu hu1 _ ((V (c.reader i)).val_nonneg _)
      (fun l hl => hS i l hl) (fun b hb hb' => hL i b hb hb') hx₀ h0
    have hM'i : (i, M' i) ∈ inp.G.edges := hG'sub (hMT i)
    refine unclipped_of_chain hinp hext a (rch st a i) i (M' i) (hcgW _) ?_ ?_
    · rw [hsc i _ hM'i]
      have hTle : inp.mval V (rch st a i) T.toSet ≤ inp.mval V (rch st a i) c.W_slot.toSet :=
        mval_mono _ hTW
      rw [hμT] at hge
      linarith
    · have h1 := (hreg.small i).dsum_le hext hM'i
      have h2 := (hreg.small i).slot
      have h3 := hreg.below_F i
      linarith
  refine ⟨?_, fun i l hil => ?_, fun i b hb hb' => ?_, ?_⟩
  · -- fewer edges
    have h1 := continued_numEdges_lt hout hF.sem
    have h2 : t.input.G.numEdges ≤ inp.G.numEdges := by
      have := hF.graph; rw [hGc] at this
      exact Finset.card_le_card this
    omega
  · -- the open comparisons
    have hM'i : (i, M' i) ∈ inp.G.edges := hG'sub (hMT i)
    have hc := hS i l hil
    rw [← hsc i l (hG'sub hil), ← hsc i (M' i) hM'i, hμT] at hc
    have h := parent_gap_of_child hinp hext a hpw (rch st a i) i (hG'sub hil) hM'i (hunc i)
      hlev.u_nonneg T hc
    have he := (hreg.small i).cmpErr_le hext (hG'sub hil) hM'i
    have htd := (hreg.small i).tail
    have hfit := hreg.fits i
    have hw := (hinp.mval_pos i).le
    have hδ := (hreg.small i).δ_nonneg
    have hTv := mval_nonneg (V := V) (inp := inp) i T.toSet
    have hud : u * |disc V inp (rch st a i) i [T]| ≤ 1 * δ i :=
      mul_le_mul hu1 htd (abs_nonneg _) zero_le_one
    have h1 : cmpErr V inp ext a cg (rch st a i) i l (M' i) + u * |disc V inp (rch st a i) i [T]| ≤
        32 * δ i := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hw
    show inp.score V (intactGrants st a cg) i l - inp.score V (intactGrants st a cg) i (M' i) ≤
      (u + ε / 2) * inp.mval V i T.toSet
    nlinarith
  · -- the leads of the closed comparisons
    have hM'i : (i, M' i) ∈ inp.G.edges := hG'sub (hMT i)
    have hc := hL i b hb hb'
    rw [← hsc i (M' i) hM'i, ← hsc i b hb, hμT] at hc
    have h := parent_lead_of_child hinp hext a hpw (rch st a i) i hM'i hb (hunc i) hγu T hc
    have he := (hreg.small i).cmpErr_le hext hb hM'i
    have htd := (hreg.small i).tail
    have hfit := hreg.fits i
    have hw := (hinp.mval_pos i).le
    have hδ := (hreg.small i).δ_nonneg
    have hTv := mval_nonneg (V := V) (inp := inp) i T.toSet
    have hud : (γ - u) * |disc V inp (rch st a i) i [T]| ≤ 20 * δ i :=
      mul_le_mul hγu20 htd (abs_nonneg _) (by norm_num)
    have h1 : cmpErr V inp ext a cg (rch st a i) i b (M' i) +
        (γ - u) * |disc V inp (rch st a i) i [T]| ≤ 32 * δ i := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hw
    have hlc : leadCoef K k inp.j ≤ γ - u - ε / 2 := by
      unfold leadCoef; linarith [hlev.u_le_a]
    have h3 := mul_le_mul_of_nonneg_right hlc hTv
    show leadCoef K k inp.j * inp.mval V i T.toSet ≤
      inp.score V (intactGrants st a cg) i (M' i) - inp.score V (intactGrants st a cg) i b
    nlinarith
  · -- the charge of the stop
    have hret : t.retGraph = G' := by unfold ChildStep.retGraph; rw [hout]
    rcases hstopped with hlen | ⟨t', ht', hrea⟩
    · exact Or.inr (Or.inl hlen)
    · have htt : t' = t := by rw [ht] at ht'; exact (Option.some_inj.mp ht').symm
      subst htt
      rw [hret] at hrea
      rcases hrea with hnc | hne | hls | hcl
      · exact absurd (isContinued_iff.mpr ⟨g, T, G', M', newA, hout⟩) hnc
      · exact Or.inl hne
      · exact Or.inr (Or.inr (Or.inl hls))
      · exact Or.inr (Or.inr (Or.inr hcl))

/-- The record's own grants carry the children's values exactly. -/
lemma listGrants_val {steps : List (ChildStep n K k)}
    (hpw : ∀ x, (listGrants steps x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (v : CakeValuation) (x : Fin k) :
    v.val (TK.slotListSet (listGrants steps x)) = listVal v (listGrants steps x) :=
  val_slotListSet_of_pw v (hpw x)

/-- **Coverage of the restoration of a continuation** (Appendix G.3). In the regime of a
significant tail, with the bank bound on the tail and the layout's reserve, `settleLayout` returns
an outcome. -/
theorem settleLayout_isSome_cont (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {P : ℕ}
    (hP : ∀ l, (listGrants steps l).length ≤ P) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {g : Fin k → List CakeSlot} {T : CakeSlot}
    {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hout : t.out = .continued g T G' M' newA)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {δ : Fin k → ℝ} (hreg : TailRegime V inp st ext a (listGrants steps) T δ)
    (hbank : ∀ i, ypow k 2000 * (inp.mval V i T.toSet + inp.mval V i (optSet (layReserve st a))) ≤
      inp.mval V i T.toSet) :
    RWTree.Spec V (fun res => res.isSome)
      (restoreReadCost inp (heldLen steps) P + (4 * k + 2 * inp.activeEdges.card + 1))
      (settleLayout inp st ext a steps) := by
  have hp : proposalOf t.out = some (.cont T G' M') := by rw [hout]; rfl
  have hR := layout_restoreHyp hCw hinp hst hext a hres hrec ht hp
  have hpw : ∀ x, (intactGrants st a (listGrants steps) x).Pairwise
      fun S T => Disjoint S.toSet T.toSet := hR.cover.grants_pw
  have hlg : ∀ x, (listGrants steps x).Pairwise fun S T => Disjoint S.toSet T.toSet := fun x =>
    (List.pairwise_append.mp (hpw x)).2.1
  have hcgW : ∀ x, TK.slotListSet (listGrants steps x) ⊆ (st.layout a).child.W_slot.toSet := by
    intro x
    have hF := lastFacts hrec ht
    exact hF.cover.grant_subset x
  have hok := keepOK_cont hinp hdense hst hext a hrec ht hout hpw hcgW
    (fun i x _ => listGrants_val hlg _ x) hfree hreg
  refine settleLayout_isSome hCw hinp hdense hst hext a hres hrec hP ht hp (fun i => ?_) hok
  show ypow k 2000 * (inp.mval V i (TK.wslotSet [plainSlot (k := k) T]) +
      inp.mval V i (optSet (layReserve st a))) ≤ TK.wslotEffVal (V (inp.reader i)) [plainSlot T]
  rw [wslotSet_plain, OracleDenseG3Restore.effVal_plain]
  exact hbank i

end KeepCont


/-! ## Part 5: A discrepancy on a tiny tail

When the last child found its discrepancy on a tiny tail `W_c`, we cannot keep the step before it
as a continuation of the call. That shorter list has no reason to stop, so it carries no charge
of `w_j` (`ChargeAvail` fails unless the list is full or a level stop fired). Instead, we keep the
tail as an unspent account. We cut `W_c` into the part before `D`, `D` with the statistic `1`, and
the part after `D`, all without refunds (`carveE`). The graph and the matching are those of the
last child's entrance, which the step before it handed over.

This account needs no charge, and it always has a kind (`chooseKind_carve_isSome`). If some row
values `W_c` at zero, the account is a null division. Otherwise the child's discrepancy is a range
of the statistic's effective means between the two discrepant rows, which is a measured gap. The
restoration `settleTinyTail` reads the layout and checks the account like any kept outcome, so
whatever it returns is verified (`settleTinyTail_spec`). It keeps the account whenever the transfer
leaves the bounds of a significant tail (`keepOK_tail`). -/

section TinyTail

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- The held chart of a tiny tail: `W_c` cut around `D`, with the statistic `1` on `D`. -/
def carveE (Wc D : CakeSlot) : List (TK.WeightedSlot (Fin k)) :=
  [⟨Wc.prefixAt D.leftEnd, fun _ => 0, 0⟩, ⟨D, fun _ => 0, 1⟩, ⟨Wc.suffixAt D.rightEnd, fun _ => 0, 0⟩]

/-- The proposal of a tiny tail. Its kind is chosen again by the restoration. -/
def tailProp (t : ChildStep n K k) (D : CakeSlot) : Proposal k :=
  .div (carveE t.input.W_slot D) t.input.G t.input.M₀ .null

lemma carveE_slots (Wc D : CakeSlot) :
    (carveE (k := k) Wc D).map TK.WeightedSlot.slot =
      [Wc.prefixAt D.leftEnd, D, Wc.suffixAt D.rightEnd] := rfl

lemma carve_pw {Wc D : CakeSlot} (h : Carved Wc D) :
    PwDisj [Wc.prefixAt D.leftEnd, D, Wc.suffixAt D.rightEnd] := by
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
  · intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl
    · exact h.disj_pre
    · exact h.disj_pre_post
  · intro S hS
    simp only [List.mem_singleton] at hS
    subst hS
    exact h.disj_post

lemma carve_set {Wc D : CakeSlot} (h : Carved Wc D) :
    TK.slotListSet [Wc.prefixAt D.leftEnd, D, Wc.suffixAt D.rightEnd] = Wc.toSet := by
  rw [TK.slotListSet_cons, TK.slotListSet_cons, TK.slotListSet_singleton, ← Set.union_assoc,
    h.union_eq]

lemma wslotSet_carve {Wc D : CakeSlot} (h : Carved Wc D) :
    TK.wslotSet (carveE (k := k) Wc D) = Wc.toSet := by
  unfold TK.wslotSet; rw [carveE_slots]; exact carve_set h

lemma effVal_carve {Wc D : CakeSlot} (h : Carved Wc D) (v : CakeValuation) :
    TK.wslotEffVal v (carveE (k := k) Wc D) = v.val Wc.toSet := by
  have hv := val_slotListSet_of_pw v (carve_pw h)
  rw [carve_set h] at hv
  rw [hv]
  simp [TK.wslotEffVal, TK.wslotResidual, carveE]

lemma refundVal_carve (Wc D : CakeSlot) (v : CakeValuation) (l : Fin k) :
    TK.wslotRefundVal v (carveE (k := k) Wc D) l = 0 := by
  simp [TK.wslotRefundVal, carveE]

lemma statInt_carve (Wc D : CakeSlot) (v : CakeValuation) :
    TK.wslotStatInt v (carveE (k := k) Wc D) = v.val D.toSet := by
  simp [TK.wslotStatInt, TK.wslotResidual, carveE]

lemma heldOK_carve {K j : ℕ} (hk : 1 ≤ k) (Wc D : CakeSlot) : HeldOK K j (carveE (k := k) Wc D) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he l
    simp only [carveE, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp
  · intro e he
    have h1 : TK.wslotResidual e = 1 := by
      simp only [carveE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [TK.wslotResidual]
    rw [h1]; exact floor_le_one hk
  · intro e he
    simp only [carveE, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> norm_num
  · have : titlesOf (carveE (k := k) Wc D) = ∅ := by
      ext l; simp [titlesOf, carveE]
    rw [this]; simp

/-- A slot with a normalized gap is nonempty. -/
lemma nonempty_of_gap {D Wc : CakeSlot} {v₁ v₂ : CakeValuation} {g : ℝ} (hg : 0 < g)
    (h : g ≤ |v₁.val D.toSet / v₁.val Wc.toSet - v₂.val D.toSet / v₂.val Wc.toSet|) :
    D.toSet.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  rw [hne, CakeValuation.val_empty, CakeValuation.val_empty] at h
  simp at h
  linarith

/-- The discrepant slot of the last child is a nonempty sub-slot of its slot. -/
lemma tail_carved {start : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    {steps : List (ChildStep n K k)} (hrec : LayoutRecord.Valid C_w j₀ V inp start steps)
    {t : ChildStep n K k} (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) : Carved t.input.W_slot D := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hF := lastFacts hrec ht
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨hDW, hgap⟩ := hs
  rw [disc_eq] at hgap
  unfold EnclosedLevelInput.mval at hgap
  exact Carved.of_subset hDW (nonempty_of_gap (ypow_pos hk 18000) hgap)

/-- **Restoring a tiny tail** (Sections F.1 and G.3). If the last child found a discrepancy `D` on
its slot, we keep the tail as the unspent account `carveE`, on the intact layout, and settle the
layout's reserve. -/
noncomputable def settleTinyTail (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (a : Fin 2) (steps : List (ChildStep n K k)) :
    RWTree n (Option (EnclosedLevelOutcome k)) :=
  match steps.getLast? with
  | some t =>
      match t.out with
      | .discrepancy D _ _ => restoreAndSettle inp steps.length (layGrants st a steps)
          (ext.placedVal a) (listGrants steps) (layReserve st a) (tailProp t D)
      | _ => .pure none
  | none => .pure none

/-- The structural hypotheses of the restoration of a tiny tail hold. -/
theorem tail_restoreHyp (hinp : inp.Valid j₀ V) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) :
    RestoreHyp C_w V inp steps.length (layGrants st a steps) (fun l => (st.layout a).placed l)
      (ext.placedVal a) (listGrants steps) (layReserve st a) (tailProp t D) ∧
    Carved t.input.W_slot D := by
  have hF := lastFacts hrec ht
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hGc : (st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨hDW, hgap⟩ := hs
  rw [disc_eq] at hgap
  unfold EnclosedLevelInput.mval at hgap
  have hne : D.toSet.Nonempty := nonempty_of_gap (ypow_pos hk 18000) hgap
  have hcarve : Carved t.input.W_slot D := Carved.of_subset hDW hne
  refine ⟨⟨?_, heldOK_carve hk _ _, ?_, hF.valid.matching, fun l => rfl,
    fun i l hil => hext.placedVal_eq a i l hil, fun T G' M' hp _ => by cases hp⟩, hcarve⟩
  · show SlotCover inp.W_slot (layGrants st a steps)
      ((carveE t.input.W_slot D).map TK.WeightedSlot.slot ++ (layReserve st a).toList)
    rw [carveE_slots]
    have h₁ : SetCover inp.W_slot.toSet (st.layout a).placed
        ([(st.layout a).child.W_slot] ++ (st.layout a).reserve) := SetCover.ofSlotCover (hst.cover a)
    have h₂ : SetCover (TK.slotListSet [(st.layout a).child.W_slot]) (listGrants steps)
        [t.input.W_slot] := by
      rw [TK.slotListSet_singleton]
      have := hF.cover
      rw [hout] at this
      simpa [outRest] using this
    have h₃ := h₁.refine h₂
    have h₄ : SetCover (TK.slotListSet [t.input.W_slot]) (fun _ : Fin k => [])
        [t.input.W_slot.prefixAt D.leftEnd, D, t.input.W_slot.suffixAt D.rightEnd] := by
      have := SetCover.held (k := k) _ (carve_pw hcarve)
      rw [carve_set hcarve] at this
      rw [TK.slotListSet_singleton]
      exact this
    have h₅ := h₃.refine h₄
    unfold layReserve
    rw [head?_toList hres]
    have e : (fun b => ((st.layout a).placed b ++ listGrants steps b) ++ ([] : List CakeSlot)) =
        layGrants st a steps := by
      funext b; simp [layGrants]
    rw [e] at h₅
    exact h₅.toSlotCover
  · show t.input.G.edges ⊆ inp.G.edges
    have := hF.graph; rw [hGc] at this; exact this

/-- **Soundness of the tiny-tail restoration.** Every outcome is verified, within the readings of
three held pieces and at most `P` child grants per title, and the settlement. -/
theorem settleTinyTail_spec (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {P : ℕ}
    (hP : ∀ l, (listGrants steps l).length ≤ P) :
    RWTree.Spec V (fun res => ∀ out, res = some out → out.Sem C_w V inp)
      (restoreReadCost inp 3 P + (4 * k + 2 * inp.activeEdges.card + 1))
      (settleTinyTail inp st ext a steps) := by
  unfold settleTinyTail
  split
  · rename_i t ht
    split
    · rename_i D i₁ i₂ hout
      exact restoreAndSettle_spec hinp hdense (tail_restoreHyp hinp hst hext a hres hrec ht hout).1 hP
    · exact .pure fun _ hx => by cases hx
  · exact .pure fun _ hx => by cases hx

/-- **The kind of a tiny tail always exists.** On exact readings, a row null on `W_c` makes the
account a null division (the discrepant rows are positive), and otherwise the child's discrepancy
is a measured gap of the statistic. -/
theorem chooseKind_carve_isSome (hst : st.Valid j₀ V inp) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) (hcarve : Carved t.input.W_slot D)
    (G : BipOpenGraph (Fin k) (Fin k)) :
    (chooseKind G (fun i => TK.wslotEffVal (V (inp.reader i)) (carveE (k := k) t.input.W_slot D))
      (fun i => TK.wslotStatInt (V (inp.reader i)) (carveE (k := k) t.input.W_slot D))).isSome := by
  classical
  have hF := lastFacts hrec ht
  have hk : 1 ≤ k := le_trans (by norm_num) hF.valid.two_le_k
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨-, hgap⟩ := hs
  rw [step_mval hst a hrec hF.mem, step_mval hst a hrec hF.mem, step_mval hst a hrec hF.mem,
    step_mval hst a hrec hF.mem] at hgap
  have hpos₁ : 0 < inp.mval V (rch st a i₁) t.input.W_slot.toSet := by
    have := hF.valid.mval_pos i₁
    rwa [step_mval hst a hrec hF.mem] at this
  simp only [effVal_carve hcarve, statInt_carve]
  have hgap' : ∃ p : Fin k × Fin k, (N_prec k)⁻¹ ^ TK.c_gap_trial ≤
      |(V (inp.reader p.1)).val D.toSet / (V (inp.reader p.1)).val t.input.W_slot.toSet -
        (V (inp.reader p.2)).val D.toSet / (V (inp.reader p.2)).val t.input.W_slot.toSet| := by
    refine ⟨(rch st a i₁, rch st a i₂), ?_⟩
    simp only [EnclosedLevelInput.mval] at hgap
    refine le_trans ?_ hgap
    rw [disc_eq, gGap_eq]
    exact ypow_anti hk (by norm_num)
  have hmix : ¬ (∀ i, 0 < (V (inp.reader i)).val t.input.W_slot.toSet) →
      (∃ i, (V (inp.reader i)).val t.input.W_slot.toSet = 0) ∧
        ∃ i, 0 < (V (inp.reader i)).val t.input.W_slot.toSet := by
    intro h1
    push Not at h1
    obtain ⟨i, hi⟩ := h1
    exact ⟨⟨i, le_antisymm hi ((V _).val_nonneg _)⟩, ⟨rch st a i₁, hpos₁⟩⟩
  unfold chooseKind
  split_ifs with h1 h2 h3 <;> first | rfl | exact absurd (hmix h1) h3

end TinyTail


section TinyTailKeep

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

lemma a_tol_succ_eq (hinp : inp.Valid j₀ V) :
    a_tol TK.A_trial k (inp.j + 1) = a_tol TK.A_trial k inp.j / 8 := by
  have hP := TK.precision_valid_large (K := K) (k := k) (j := inp.j) hinp.K_cutoff
    (by have := hinp.K_lt; omega) hinp.k_le (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le
  exact hP.depth.a_tol_succ

/-- The child's continuation tolerance and half the settlement slack fit three quarters of the
call's division tolerance. -/
lemma u_child_add_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    u_cont_tol TK.T_trial K k (inp.j + 1) + eps_g_tol TK.T_trial k / 2 ≤
      3 / 4 * (a_tol TK.A_trial k inp.j / k) := by
  have hlev := childLevel hinp hdense
  have hF := levelFacts hinp hdense
  have ha := a_tol_succ_eq hinp
  have hk0 : (0 : ℝ) < k := by have := hlev.hk; exact_mod_cast (show 0 < k by omega)
  have h1 := hlev.u_le_a
  rw [ha] at h1
  have h2 : a_tol TK.A_trial k inp.j / 8 / k = a_tol TK.A_trial k inp.j / k / 8 := by ring
  rw [h2] at h1
  have h3 := hF.u_step
  have h4 := hF.u_le_a
  have h5 := hlev.u_nonneg
  linarith

/-- The record's grants of a list that ends in a discrepancy carry the values of the steps before
it, in the child's readers. -/
lemma tail_val {steps pre : List (ChildStep n K k)} {s t : ChildStep n K k}
    (hsplit : steps = pre ++ [s, t]) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂)
    (hpw : ∀ x, (listGrants steps x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (v : CakeValuation) (x : Fin k) :
    v.val (TK.slotListSet (listGrants steps x)) = listVal v (listGrants (pre ++ [s]) x) := by
  rw [val_slotListSet_of_pw v (hpw x)]
  have e : steps = (pre ++ [s]) ++ [t] := by rw [hsplit]; simp
  rw [e, listGrants_append_disc _ t hout]
  rfl

/-- **Keeping a tiny tail.** The account `carveE` of a tiny tail meets the checks `KeepOK` of the
restoration, read on the intact grants of the layout, when the transfer errors fit `ε_g / 2` of the
call's value of the tail. -/
theorem keepOK_tail (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) (hpen : Penultimate steps t)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {δ : Fin k → ℝ} (hreg : TailRegime V inp st ext a (listGrants steps) t.input.W_slot δ) :
    KeepOK V inp steps.length (layGrants st a steps) (tailProp t D) := by
  have hlev := childLevel hinp hdense
  set c := (st.layout a).child
  have hF := lastFacts hrec ht
  have hcj := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  obtain ⟨hR, hcarve⟩ := tail_restoreHyp hinp hst hext a hres hrec ht hout
  obtain ⟨-, pre, s, g, G', M', newA, hsplit, -, -, -, -⟩ := hpen
  have hch := entrance_chain hrec hsplit
  rw [hcj] at hch
  have hgsub : t.input.G.edges ⊆ inp.G.edges := by rw [← hGc]; exact hch.graph_sub
  have hclosed : ∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ t.input.G.edges →
      (gamma_margin K (inp.j + 1) - u_cont_tol TK.T_trial K k (inp.j + 1)) *
          (V (c.reader i)).val t.input.W_slot.toSet ≤
        chainScore V c.reader c.A_mod (pre ++ [s]) i (t.input.M₀ i) -
          chainScore V c.reader c.A_mod (pre ++ [s]) i b :=
    fun i b hb hb' => hch.closed i b (by rw [hGc]; exact hb) hb'
  have hpw : ∀ x, (intactGrants st a (listGrants steps) x).Pairwise
      fun S T => Disjoint S.toSet T.toSet := hR.cover.grants_pw
  have hlg : ∀ x, (listGrants steps x).Pairwise fun S T => Disjoint S.toSet T.toSet := fun x =>
    (List.pairwise_append.mp (hpw x)).2.1
  have hcgW : ∀ x, TK.slotListSet (listGrants steps x) ⊆ c.W_slot.toSet := fun x =>
    hF.cover.grant_subset x
  have hsc : ∀ i x, (i, x) ∈ inp.G.edges →
      childSc V inp ext a (listGrants steps) (rch st a i) i x =
        chainScore V c.reader c.A_mod (pre ++ [s]) i x :=
    fun i x hix => childSc_eq_chain hst hext a (pre ++ [s])
      (fun i x _ => tail_val hsplit hout hlg _ x) hix
  have hμT : ∀ i, (V (c.reader i)).val t.input.W_slot.toSet =
      inp.mval V (rch st a i) t.input.W_slot.toSet := by
    intro i; unfold EnclosedLevelInput.mval; rw [reader_rch hst a i]
  have hWW : t.input.W_slot.toSet ⊆ c.W_slot.toSet := by
    have h := hF.cover
    rw [hout] at h
    have := h.rest_subset
    simpa [outRest] using this
  set u := u_cont_tol TK.T_trial K k (inp.j + 1)
  set γ := gamma_margin K (inp.j + 1)
  set ε := eps_g_tol TK.T_trial k
  have hu1 : u ≤ 1 := hlev.u_le_a.trans hlev.a_le_one
  have hγu : 0 ≤ γ - u := by linarith [hlev.γ_ge]
  have hγu20 : γ - u ≤ 20 := by linarith [hlev.γ_lt, hlev.u_nonneg]
  have hM : ∀ i, (i, t.input.M₀ i) ∈ inp.G.edges := fun i => hgsub (hF.valid.matching i)
  have hunc : ∀ i, listVal (V (inp.reader i)) (ext.debits a i (t.input.M₀ i)) <
      4 * inp.mval V i c.W_slot.toSet := by
    intro i
    obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
    have h0 : 0 ≤ chainScore V c.reader c.A_mod (pre ++ [s]) i x₀ := by
      unfold chainScore
      rw [hext.child_table a i x₀ hx₀, hdeb]
      simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add]
      exact listVal_nonneg _ _
    have hge := final_matched_ge (G := inp.G) (G' := t.input.G) (M' := t.input.M₀) hγu hu1 _
      ((V (c.reader i)).val_nonneg t.input.W_slot.toSet) (fun l hl => hch.open_le i l hl)
      (fun b hb hb' => hclosed i b hb hb') hx₀ h0
    refine unclipped_of_chain hinp hext a (rch st a i) i (t.input.M₀ i) (hcgW _) ?_ ?_
    · rw [hsc i _ (hM i)]
      have hTle : inp.mval V (rch st a i) t.input.W_slot.toSet ≤
          inp.mval V (rch st a i) c.W_slot.toSet := mval_mono _ hWW
      rw [hμT] at hge
      linarith
    · have h1 := (hreg.small i).dsum_le hext (hM i)
      have h2 := (hreg.small i).slot
      have h3 := hreg.below_F i
      linarith
  have hev : ∀ i, TK.wslotEffVal (V (inp.reader i)) (carveE (k := k) t.input.W_slot D) =
      inp.mval V i t.input.W_slot.toSet := fun i => effVal_carve hcarve _
  refine ⟨⟨fun i l hil => ?_, fun i b hb hb' => ⟨t.input.M₀ i, hF.valid.matching i, ?_⟩⟩, ?_⟩
  · -- the shortfall of the account
    show (inp.score V (layGrants st a steps) i l +
        TK.wslotRefundVal (V (inp.reader i)) (carveE t.input.W_slot D) l) -
      (inp.score V (layGrants st a steps) i (t.input.M₀ i) +
        TK.wslotRefundVal (V (inp.reader i)) (carveE t.input.W_slot D) (t.input.M₀ i)) ≤
      3 / 4 * (a_tol TK.A_trial k inp.j / k) *
        TK.wslotEffVal (V (inp.reader i)) (carveE t.input.W_slot D)
    rw [refundVal_carve, refundVal_carve, hev]
    have hil' : (i, l) ∈ inp.G.edges := hgsub hil
    have hc := hch.open_le i l hil
    rw [← hsc i l hil', ← hsc i _ (hM i), hμT] at hc
    have h := parent_gap_of_child hinp hext a hpw (rch st a i) i hil' (hM i) (hunc i)
      hlev.u_nonneg t.input.W_slot hc
    have he := (hreg.small i).cmpErr_le hext hil' (hM i)
    have htd := (hreg.small i).tail
    have hfit := hreg.fits i
    have hw := (hinp.mval_pos i).le
    have hTv := mval_nonneg (V := V) (inp := inp) i t.input.W_slot.toSet
    have hud : u * |disc V inp (rch st a i) i [t.input.W_slot]| ≤ 1 * δ i :=
      mul_le_mul hu1 htd (abs_nonneg _) zero_le_one
    have h1 : cmpErr V inp ext a (listGrants steps) (rch st a i) i l (t.input.M₀ i) +
        u * |disc V inp (rch st a i) i [t.input.W_slot]| ≤ 32 * δ i := by
      have := (hreg.small i).δ_nonneg; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hw
    have h3 := mul_le_mul_of_nonneg_right (u_child_add_le hinp hdense) hTv
    have e : layGrants st a steps = intactGrants st a (listGrants steps) := rfl
    rw [e]
    nlinarith
  · -- the guards of the closed comparisons
    show leadCoef K k inp.j * inp.mval V i (TK.wslotSet (carveE t.input.W_slot D)) ≤
      inp.score V (layGrants st a steps) i (t.input.M₀ i) - inp.score V (layGrants st a steps) i b
    rw [wslotSet_carve hcarve]
    have hc := hclosed i b hb hb'
    rw [← hsc i _ (hM i), ← hsc i b hb, hμT] at hc
    have h := parent_lead_of_child hinp hext a hpw (rch st a i) i (hM i) hb (hunc i) hγu
      t.input.W_slot hc
    have he := (hreg.small i).cmpErr_le hext hb (hM i)
    have htd := (hreg.small i).tail
    have hfit := hreg.fits i
    have hw := (hinp.mval_pos i).le
    have hTv := mval_nonneg (V := V) (inp := inp) i t.input.W_slot.toSet
    have hud : (γ - u) * |disc V inp (rch st a i) i [t.input.W_slot]| ≤ 20 * δ i :=
      mul_le_mul hγu20 htd (abs_nonneg _) (by norm_num)
    have h1 : cmpErr V inp ext a (listGrants steps) (rch st a i) i b (t.input.M₀ i) +
        (γ - u) * |disc V inp (rch st a i) i [t.input.W_slot]| ≤ 32 * δ i := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hw
    have hlc : leadCoef K k inp.j ≤ γ - u - ε / 2 := by
      unfold leadCoef; linarith [hlev.u_le_a]
    have h3 := mul_le_mul_of_nonneg_right hlc hTv
    have e : layGrants st a steps = intactGrants st a (listGrants steps) := rfl
    rw [e]
    nlinarith
  · exact chooseKind_carve_isSome hst a hrec ht hout hcarve _

/-- **Coverage of the tiny-tail restoration.** When the transfer errors fit the tail and the bank
bound holds on the tail and the layout's reserve, `settleTinyTail` returns an outcome. -/
theorem settleTinyTail_isSome (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {P : ℕ}
    (hP : ∀ l, (listGrants steps l).length ≤ P) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) (hpen : Penultimate steps t)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {δ : Fin k → ℝ} (hreg : TailRegime V inp st ext a (listGrants steps) t.input.W_slot δ)
    (hbank : ∀ i, ypow k 2000 * (inp.mval V i t.input.W_slot.toSet +
      inp.mval V i (optSet (layReserve st a))) ≤ inp.mval V i t.input.W_slot.toSet) :
    RWTree.Spec V (fun res => res.isSome)
      (restoreReadCost inp 3 P + (4 * k + 2 * inp.activeEdges.card + 1))
      (settleTinyTail inp st ext a steps) := by
  obtain ⟨hR, hcarve⟩ := tail_restoreHyp hinp hst hext a hres hrec ht hout
  have hok := keepOK_tail hinp hdense hst hext a hres hrec ht hout hpen hfree hreg
  unfold settleTinyTail
  rw [ht]
  dsimp only
  rw [hout]
  dsimp only
  refine restoreAndSettle_isSome hinp hdense hR hP (fun i => ?_) hok
  show ypow k 2000 * (inp.mval V i (TK.wslotSet (carveE t.input.W_slot D)) +
      inp.mval V i (optSet (layReserve st a))) ≤
    TK.wslotEffVal (V (inp.reader i)) (carveE t.input.W_slot D)
  rw [wslotSet_carve hcarve, effVal_carve hcarve]
  exact hbank i

end TinyTailKeep


/-! ## Part 6: The incoming shortfall of a stopped layout (Lemma F.1 for the whole layout)

Section F.5 needs the shortfall of an intact layout in the call's measures, on the whole entrance
graph and in every regime, not just when the tail is significant. Lemma F.1 gives it directly. An
open comparison of the child's final graph transfers with its tolerance `u_{j+1}`. A comparison
that a child closed has a lead in the child's model, which the transfer can only lower by its
errors. So in every row, every comparison of the entrance graph trails the final matched title by
at most `u_{j+1} v_i(T) + b_i + 32 v_i(W) δ_i` (`intact_gap_le`), which is the bound
`β s_i + P_list D̂_i` of Section F.5. -/

section IntactShortfall

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- **Lemma F.1 for a stopped layout.** Suppose the child's model, with the chained scores of the
steps `steps'`, bounds the final open comparisons by `u_{j+1}` times the child's value of the held
slot `T` and gives the closed ones a lead of `γ_{j+1} - u_{j+1}` times that value. Then on the
intact grants `placed ++ cg`, in every row with discrepancies at most `δ_i < F / 7`, every comparison
of the entrance graph trails the final matched title by at most `u_{j+1} v_i(T) + b_i + 32 v_i(W) δ_i`
in the call's measures. -/
theorem intact_gap_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hcgW : ∀ x, TK.slotListSet (cg x) ⊆ (st.layout a).child.W_slot.toSet)
    {steps' : List (ChildStep n K k)}
    (hval : ∀ i x, (i, x) ∈ inp.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (cg x)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants steps' x))
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {G' : BipOpenGraph (Fin k) (Fin k)} (hG' : G'.edges ⊆ inp.G.edges) {m : Fin k ≃ Fin k}
    (hm : G'.IsPerfectMatching m) {T : CakeSlot}
    (hTW : T.toSet ⊆ (st.layout a).child.W_slot.toSet)
    (hS : ∀ i l, (i, l) ∈ G'.edges →
      chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps' i l -
          chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps' i (m i) ≤
        u_cont_tol TK.T_trial K k (inp.j + 1) * (V ((st.layout a).child.reader i)).val T.toSet)
    (hL : ∀ i b, (i, b) ∈ inp.G.edges → (i, b) ∉ G'.edges →
      (gamma_margin K (inp.j + 1) - u_cont_tol TK.T_trial K k (inp.j + 1)) *
          (V ((st.layout a).child.reader i)).val T.toSet ≤
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps' i (m i) -
          chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps' i b)
    {δ : Fin k → ℝ} (hsmall : ∀ i, RowSmall V inp st ext a cg T i (δ i))
    (hF : ∀ i, 7 * δ i < F_slot k) :
    ∀ i l, (i, l) ∈ inp.G.edges →
      inp.score V (intactGrants st a cg) i l - inp.score V (intactGrants st a cg) i (m i) ≤
        u_cont_tol TK.T_trial K k (inp.j + 1) * inp.mval V i T.toSet + st.bErr i +
          32 * inp.mval V i inp.W_slot.toSet * δ i := by
  have hlev := childLevel hinp hdense
  set c := (st.layout a).child
  set u := u_cont_tol TK.T_trial K k (inp.j + 1)
  set γ := gamma_margin K (inp.j + 1)
  have hu1 : u ≤ 1 := hlev.u_le_a.trans hlev.a_le_one
  have hγu : 0 ≤ γ - u := by linarith [hlev.γ_ge]
  have hγu20 : γ - u ≤ 20 := by linarith [hlev.γ_lt, hlev.u_nonneg]
  have hsc : ∀ i x, (i, x) ∈ inp.G.edges →
      childSc V inp ext a cg (rch st a i) i x = chainScore V c.reader c.A_mod steps' i x :=
    fun i x hix => childSc_eq_chain hst hext a steps' hval hix
  have hμT : ∀ i, (V (c.reader i)).val T.toSet = inp.mval V (rch st a i) T.toSet := by
    intro i; unfold EnclosedLevelInput.mval; rw [reader_rch hst a i]
  have hM : ∀ i, (i, m i) ∈ inp.G.edges := fun i => hG' (hm i)
  have hunc : ∀ i, listVal (V (inp.reader i)) (ext.debits a i (m i)) <
      4 * inp.mval V i c.W_slot.toSet := by
    intro i
    obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
    have h0 : 0 ≤ chainScore V c.reader c.A_mod steps' i x₀ := by
      unfold chainScore
      rw [hext.child_table a i x₀ hx₀, hdeb]
      simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add]
      exact listVal_nonneg _ _
    have hge := final_matched_ge (G := inp.G) hγu hu1 _ ((V (c.reader i)).val_nonneg T.toSet)
      (fun l hl => hS i l hl) (fun b hb hb' => hL i b hb hb') hx₀ h0
    refine unclipped_of_chain hinp hext a (rch st a i) i (m i) (hcgW _) ?_ ?_
    · rw [hsc i _ (hM i)]
      have hTle : inp.mval V (rch st a i) T.toSet ≤ inp.mval V (rch st a i) c.W_slot.toSet :=
        mval_mono _ hTW
      rw [hμT] at hge
      linarith
    · have h1 := (hsmall i).dsum_le hext (hM i)
      have h2 := (hsmall i).slot
      have h3 := hF i
      linarith
  intro i l hil
  have he := (hsmall i).cmpErr_le hext hil (hM i)
  have htd := (hsmall i).tail
  have hw := (hinp.mval_pos i).le
  have hδ := (hsmall i).δ_nonneg
  have hTv := mval_nonneg (V := V) (inp := inp) i T.toSet
  have hb0 := hst.bErr_nonneg i
  by_cases hl' : (i, l) ∈ G'.edges
  · have hc := hS i l hl'
    rw [← hsc i l hil, ← hsc i (m i) (hM i), hμT] at hc
    have h := parent_gap_of_child hinp hext a hpw (rch st a i) i hil (hM i) (hunc i)
      hlev.u_nonneg T hc
    have hud : u * |disc V inp (rch st a i) i [T]| ≤ 1 * δ i :=
      mul_le_mul hu1 htd (abs_nonneg _) zero_le_one
    have h1 : cmpErr V inp ext a cg (rch st a i) i l (m i) + u * |disc V inp (rch st a i) i [T]| ≤
        32 * δ i := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hw
    nlinarith
  · have hc := hL i l hil hl'
    rw [← hsc i (m i) (hM i), ← hsc i l hil, hμT] at hc
    have h := parent_lead_of_child hinp hext a hpw (rch st a i) i (hM i) hil (hunc i) hγu T hc
    have hud : (γ - u) * |disc V inp (rch st a i) i [T]| ≤ 20 * δ i :=
      mul_le_mul hγu20 htd (abs_nonneg _) (by norm_num)
    have h1 : cmpErr V inp ext a cg (rch st a i) i l (m i) +
        (γ - u) * |disc V inp (rch st a i) i [T]| ≤ 32 * δ i := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hw
    have h3 := mul_nonneg hγu hTv
    have h4 := mul_nonneg hlev.u_nonneg hTv
    nlinarith

/-- The row shortfall of the intact layout with a held chart without refunds is at most the bound
of `intact_gap_le`. -/
lemma rowShortfall_intact_le {cg : Fin k → List CakeSlot} {E : List (TK.WeightedSlot (Fin k))}
    (hE : ∀ (v : CakeValuation) l, TK.wslotRefundVal v E l = 0) {m : Fin k ≃ Fin k} {i : Fin k}
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ l, (i, l) ∈ inp.G.edges →
      inp.score V (intactGrants st a cg) i l - inp.score V (intactGrants st a cg) i (m i) ≤ B) :
    inp.G.rowShortfall (effScoreOf V inp (intactGrants st a cg) E) m i ≤ B := by
  refine rowShortfall_le_of_forall hB fun l hl => ?_
  unfold effScoreOf
  rw [hE, hE]
  have := h l hl
  linarith

/-- **The incoming shortfall of a layout that ended in a continuation.** -/
theorem shortfall_cont (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {g : Fin k → List CakeSlot} {T : CakeSlot}
    {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hout : t.out = .continued g T G' M' newA) {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hcgW : ∀ x, TK.slotListSet (cg x) ⊆ (st.layout a).child.W_slot.toSet)
    (hval : ∀ i x, (i, x) ∈ inp.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (cg x)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants steps x))
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {δ : Fin k → ℝ} (hsmall : ∀ i, RowSmall V inp st ext a cg T i (δ i))
    (hF : ∀ i, 7 * δ i < F_slot k) (i : Fin k) :
    inp.G.rowShortfall (effScoreOf V inp (intactGrants st a cg) [plainSlot T]) M' i ≤
      u_cont_tol TK.T_trial K k (inp.j + 1) * inp.mval V i T.toSet + st.bErr i +
        32 * inp.mval V i inp.W_slot.toSet * δ i := by
  have hlev := childLevel hinp hdense
  set c := (st.layout a).child
  have hF' := lastFacts hrec ht
  have hcj := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
  subst hsteps
  have hch : FeedsChain (s :: rest) := feedsChain_of_indexed _ hrec.chained
  have hsems : ∀ u ∈ s :: rest, u.out.Sem C_w V u.input := fun u hu => (hrec.valid u hu).2.2
  have hgl : (s :: rest).getLast? = some ((s :: rest).getLast (List.cons_ne_nil _ _)) :=
    List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
  have htl : t = (s :: rest).getLast (List.cons_ne_nil _ _) := by
    rw [hgl] at ht; exact (Option.some_inj.mp ht).symm
  have hframe := chain_frame s rest hch
  have hrd : ∀ u ∈ s :: rest, ∀ i, u.input.reader i = c.reader i := fun u hu i => by
    rw [(hframe u hu).2.2.2.2 i, hs0]
  have hlevs : ∀ u ∈ s :: rest, gamma_margin K u.input.j = gamma_margin K (inp.j + 1) ∧
      u_cont_tol TK.T_trial K k u.input.j = u_cont_tol TK.T_trial K k (inp.j + 1) :=
    fun u hu => by rw [(hframe u hu).1, hs0, hcj]; exact ⟨rfl, rfl⟩
  have hγ1 : 1 ≤ gamma_margin K (inp.j + 1) := by linarith [hlev.γ_ge]
  have hlast' : ((s :: rest).getLast (List.cons_ne_nil _ _)).out = .continued g T G' M' newA := by
    rw [← htl]; exact hout
  obtain ⟨hS, hL⟩ := chain_continuation_scores c.reader hγ1 hlev.u_nonneg s rest hch hsems hrd
    hlevs g T G' M' newA hlast'
  rw [hs0] at hS hL
  rw [hGc] at hL
  have hsemL := hF'.sem
  rw [hout] at hsemL
  obtain ⟨-, -, hsubT, -, hMT, -⟩ := hsemL
  have hG'sub : G'.edges ⊆ inp.G.edges := by
    have := hF'.graph; rw [hGc] at this; exact hsubT.trans this
  have hTW : T.toSet ⊆ c.W_slot.toSet := by
    have hc := hF'.cover
    rw [hout] at hc
    have := hc.rest_subset
    simpa [outRest] using this
  have hgap := intact_gap_le hinp hdense hst hext a hpw hcgW hval hfree hG'sub hMT hTW hS hL hsmall hF
  have hB : 0 ≤ u_cont_tol TK.T_trial K k (inp.j + 1) * inp.mval V i T.toSet + st.bErr i +
      32 * inp.mval V i inp.W_slot.toSet * δ i := by
    have := mul_nonneg hlev.u_nonneg (mval_nonneg (V := V) (inp := inp) i T.toSet)
    have := hst.bErr_nonneg i
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (hinp.mval_pos i).le)
      (hsmall i).δ_nonneg
    linarith
  exact rowShortfall_intact_le (fun v l => OracleDenseG3Restore.refundVal_plain v T l) hB
    (hgap i)

/-- **The incoming shortfall of a layout whose last child found a discrepancy on a tiny tail**,
on the account `carveE` with the matching of the last child's entrance. -/
theorem shortfall_tail (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) (hpen : Penultimate steps t)
    {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hcgW : ∀ x, TK.slotListSet (cg x) ⊆ (st.layout a).child.W_slot.toSet)
    (hval : ∀ i x, (i, x) ∈ inp.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (cg x)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants steps x))
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {δ : Fin k → ℝ} (hsmall : ∀ i, RowSmall V inp st ext a cg t.input.W_slot i (δ i))
    (hF : ∀ i, 7 * δ i < F_slot k) (i : Fin k) :
    inp.G.rowShortfall (effScoreOf V inp (intactGrants st a cg) (carveE t.input.W_slot D))
        t.input.M₀ i ≤
      u_cont_tol TK.T_trial K k (inp.j + 1) * inp.mval V i t.input.W_slot.toSet + st.bErr i +
        32 * inp.mval V i inp.W_slot.toSet * δ i := by
  have hlev := childLevel hinp hdense
  set c := (st.layout a).child
  have hF' := lastFacts hrec ht
  have hcj := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  obtain ⟨-, pre, s, g, G', M', newA, hsplit, -, -, -, -⟩ := hpen
  have hch := entrance_chain hrec hsplit
  rw [hcj] at hch
  have hgsub : t.input.G.edges ⊆ inp.G.edges := by rw [← hGc]; exact hch.graph_sub
  have hWW : t.input.W_slot.toSet ⊆ c.W_slot.toSet := by
    have h := hF'.cover
    rw [hout] at h
    have := h.rest_subset
    simpa [outRest] using this
  have hval' : ∀ i x, (i, x) ∈ inp.G.edges →
      (V (c.reader i)).val (TK.slotListSet (cg x)) = listVal (V (c.reader i)) (listGrants (pre ++ [s]) x) := by
    intro i x hix
    rw [hval i x hix]
    have e : steps = (pre ++ [s]) ++ [t] := by rw [hsplit]; simp
    rw [e, listGrants_append_disc _ t hout]
  have hgap := intact_gap_le (steps' := pre ++ [s]) hinp hdense hst hext a hpw hcgW hval' hfree
    hgsub hF'.valid.matching hWW (fun i l hl => hch.open_le i l hl)
    (fun i b hb hb' => hch.closed i b (by rw [hGc]; exact hb) hb') hsmall hF
  have hB : 0 ≤ u_cont_tol TK.T_trial K k (inp.j + 1) * inp.mval V i t.input.W_slot.toSet +
      st.bErr i + 32 * inp.mval V i inp.W_slot.toSet * δ i := by
    have := mul_nonneg hlev.u_nonneg (mval_nonneg (V := V) (inp := inp) i t.input.W_slot.toSet)
    have := hst.bErr_nonneg i
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (hinp.mval_pos i).le)
      (hsmall i).δ_nonneg
    linarith
  exact rowShortfall_intact_le (fun v l => refundVal_carve _ _ v l) hB (hgap i)

end IntactShortfall


/-! ## Part 7: The transfer probe and the demands of Section F.5

Section F.5 funds `D̂_i = max {b_i, te_i}` with the anchor, at the multiplier `K_tax = N^{1245}`
(`K_tax^{-1} = x^{15}` with `x = N^{-83}`, Appendix G.4). We record row `i`'s transfer error as
`te_i = 32 v_i(W) |disc (rch i) i L_i|` on one list `L_i` that the row selects among the pieces of
its comparisons, and read `L_i` in the row's reader and in its child reader (`readProbe`). When
`L_i` dominates the discrepancies of the row (the selection of Section F.5, "the worst ordinary
deficit, the least guard"), `RowSmall` holds with `δ_i = |disc L_i|`, and the incoming shortfall of
Part 6 is at most `u_{j+1} v_i(T) + b_i + te_i`. This is funded with room to spare
(`fund_le`, `fund_src_le`, `Ktax_fit`). So the probe meets `ProbeListOK` (`probeOf_listOK`), and
`F5Base` follows from the structural facts of the stage (`F5Struct`) and the transfer bounds of
both layouts (`f5Base_of_transfer`). -/

section Probe

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The anchor's multiplier `K_tax = N^{1245}`. -/
noncomputable def KtaxF (k : ℕ) : ℝ := (ypow k 1245)⁻¹

lemma KtaxF_pos (hk : 1 ≤ k) : 0 < KtaxF k := inv_pos.mpr (ypow_pos hk 1245)

/-- `K_tax` funds sixteen times a demand inside the reserve allowance `(a_j / k) θ`. -/
lemma Ktax_fit (hinp : inp.Valid j₀ V) :
    16 ≤ a_tol TK.A_trial k inp.j / k * θf k * KtaxF k := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
  rw [ypow_def] at ha
  have hθ := (θf_pos hk).le
  have hK := (KtaxF_pos hk).le
  have h1 : ypow k 22 * θf k * KtaxF k ≤ a_tol TK.A_trial k inp.j / k * θf k * KtaxF k := by
    have := mul_le_mul_of_nonneg_right ha hθ
    exact mul_le_mul_of_nonneg_right this hK
  have e1 : ypow k 1245 = ypow k 105 * ypow k 1140 := ypow_add' k (by norm_num)
  have e2 : ypow k 105 = ypow k 22 * ypow k 83 := ypow_add' k (by norm_num)
  have h1140 : ypow k 1140 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hp105 := ypow_pos hk 105
  have hp1140 := ypow_pos hk 1140
  have h2 : ypow k 22 * θf k * KtaxF k = 1 / ypow k 1140 := by
    unfold θf KtaxF
    rw [e1, ← e2]
    field_simp
  rw [h2] at h1
  have h3 : 1000 ≤ 1 / ypow k 1140 := by
    rw [le_div_iff₀ hp1140]; linarith
  linarith

/-- Funding the retained layout: an incoming shortfall of `u E + b + te` with `u ≤ A` fits
`A (E + c + K_tax D)` once `D ≥ b, te`, `D ≥ 0` and `A K_tax ≥ 2`. -/
lemma fund_le {S u Ev b te c D A Kt : ℝ} (hA : 0 ≤ A) (hu : u ≤ A) (hEv : 0 ≤ Ev) (hc : 0 ≤ c)
    (hD : 0 ≤ D) (hbD : b ≤ D) (htD : te ≤ D) (hK : 2 ≤ A * Kt) (hS : S ≤ u * Ev + b + te) :
    S ≤ A * (Ev + c + Kt * D) := by
  have h1 : u * Ev ≤ A * Ev := mul_le_mul_of_nonneg_right hu hEv
  have h2 : 0 ≤ A * c := mul_nonneg hA hc
  have h3 : 2 * D ≤ A * Kt * D := mul_le_mul_of_nonneg_right hK hD
  nlinarith

/-- Funding the source layout: an incoming shortfall of `u E + b + te` with `u ≤ A` fits
`A (E + (θ / 2) (c + K_tax D))` once `D ≥ b, te`, `D ≥ 0` and `A θ K_tax ≥ 4`. -/
lemma fund_src_le {S u Ev b te c D A Kt θ : ℝ} (hA : 0 ≤ A) (hu : u ≤ A) (hEv : 0 ≤ Ev)
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hD : 0 ≤ D) (hbD : b ≤ D) (htD : te ≤ D) (hK : 4 ≤ A * θ * Kt)
    (hS : S ≤ u * Ev + b + te) :
    S ≤ A * (Ev + θ / 2 * (c + Kt * D)) := by
  have h1 : u * Ev ≤ A * Ev := mul_le_mul_of_nonneg_right hu hEv
  have h2 : 0 ≤ A * (θ / 2 * c) := mul_nonneg hA (mul_nonneg (by linarith) hc)
  have h3 : 4 * D ≤ A * θ * Kt * D := mul_le_mul_of_nonneg_right hK hD
  nlinarith

/-- The child's continuation tolerance is at most half the call's division tolerance. -/
lemma u_child_le_half (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    u_cont_tol TK.T_trial K k (inp.j + 1) ≤ a_tol TK.A_trial k inp.j / k / 2 := by
  have hlev := childLevel hinp hdense
  have ha := a_tol_succ_eq hinp
  have h1 := hlev.u_le_a
  rw [ha] at h1
  have hk0 : (0 : ℝ) < k := by have := hlev.hk; exact_mod_cast (show 0 < k by omega)
  have h0 : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have := a_tol_nonneg hlev.hk TK.A_trial inp.j; positivity
  have e : a_tol TK.A_trial k inp.j / 8 / k = a_tol TK.A_trial k inp.j / k / 8 := by ring
  rw [e] at h1
  linarith

/-! ### The probe's readings -/

/-- Readings of the probe: each row's list in its reader and in its child reader, and the working
slot in every reader. -/
structure ProbeObs (n k : ℕ) where
  fp : Fin k → Fin n → ℝ
  fw : Fin n → ℝ

/-- Read each row's selected list in the row's reader and in its child reader, and the working
slot. -/
noncomputable def readProbe (inp : EnclosedLevelInput n K k) (rc : Fin k → Fin k)
    (L : Fin k → List CakeSlot) : RWTree n (ProbeObs n k) :=
  (runFin k fun i => TK.evalSlotListOnFinset (L i) {inp.reader i, inp.reader (rc i)}).bind
    fun fp => (TK.evalSlotListOnFinset [inp.W_slot] (readerSet inp)).map fun fw => ⟨fp, fw⟩

/-- The readings are exact. -/
def ProbeObs.OK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (rc : Fin k → Fin k)
    (L : Fin k → List CakeSlot) (o : ProbeObs n k) : Prop :=
  (∀ i, o.fp i (inp.reader i) = inp.mval V i (TK.slotListSet (L i))) ∧
  (∀ i, o.fp i (inp.reader (rc i)) = inp.mval V (rc i) (TK.slotListSet (L i))) ∧
  (∀ i, o.fw (inp.reader i) = inp.mval V i inp.W_slot.toSet)

theorem readProbe_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (rc : Fin k → Fin k) (L : Fin k → List CakeSlot)
    (hpw : ∀ i, (L i).Pairwise fun S T => Disjoint S.toSet T.toSet) {Lp : ℕ}
    (hlen : ∀ i, (L i).length ≤ Lp) :
    RWTree.Spec V (ProbeObs.OK V inp rc L) (2 * k * Lp + k) (readProbe inp rc L) := by
  have hrun := spec_runFin (V := V) k
    (fun i f => ∀ r ∈ ({inp.reader i, inp.reader (rc i)} : Finset (Fin n)),
      f r = ((L i).map fun S => (V r).val S.toSet).sum)
    (fun i => (L i).length * ({inp.reader i, inp.reader (rc i)} : Finset (Fin n)).card)
    (fun i => TK.evalSlotListOnFinset (L i) {inp.reader i, inp.reader (rc i)})
    (fun i => TK.evalSlotListOnFinset_spec V (L i) _)
  have hb : ∑ i : Fin k, (L i).length * ({inp.reader i, inp.reader (rc i)} : Finset (Fin n)).card ≤
      2 * k * Lp := by
    calc ∑ i : Fin k, (L i).length * ({inp.reader i, inp.reader (rc i)} : Finset (Fin n)).card
        ≤ ∑ _i : Fin k, Lp * 2 :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul (hlen i) Finset.card_le_two
      _ = 2 * k * Lp := by simp; ring
  refine ((hrun.mono_budget hb).bind fun fp hfp =>
    ((readOne_spec V inp inp.W_slot).mono_budget le_rfl).map fun fw hfw => ?_).mono_budget
    (by omega)
  refine ⟨fun i => ?_, fun i => ?_, fun i => hfw i⟩
  · show fp i (inp.reader i) = _
    rw [hfp i _ (by simp), ← val_slotListSet_of_pw _ (hpw i)]; rfl
  · show fp i (inp.reader (rc i)) = _
    rw [hfp i _ (by simp), ← val_slotListSet_of_pw _ (hpw i)]; rfl

/-- The probe built from the readings, with transfer errors `te_i = Plist v_i(W) |disc L_i|` and
the price floor `b`. -/
noncomputable def probeOf (inp : EnclosedLevelInput n K k) (rc : Fin k → Fin k)
    (L : Fin k → List CakeSlot) (Plist : ℝ) (b : Fin k → ℝ) (o : ProbeObs n k) : FloorProbe k :=
  ⟨{ te := fun i => Plist * o.fw (inp.reader i) *
        |o.fp i (inp.reader (rc i)) / o.fw (inp.reader (rc i)) -
          o.fp i (inp.reader i) / o.fw (inp.reader i)|
     plus := L
     minus := fun _ => []
     rch := rc
     wv := fun i => o.fw (inp.reader i) }, b⟩

lemma probeOf_te {rc : Fin k → Fin k} {L : Fin k → List CakeSlot} {Plist : ℝ} {b : Fin k → ℝ}
    {o : ProbeObs n k} (ho : ProbeObs.OK V inp rc L o) (i : Fin k) :
    (probeOf inp rc L Plist b o).P.te i =
      Plist * inp.mval V i inp.W_slot.toSet * |disc V inp (rc i) i (L i)| := by
  obtain ⟨h1, h2, h3⟩ := ho
  show Plist * o.fw (inp.reader i) * |o.fp i (inp.reader (rc i)) / o.fw (inp.reader (rc i)) -
    o.fp i (inp.reader i) / o.fw (inp.reader i)| = _
  rw [h1, h2, h3, h3]
  rfl

/-- **Lemma F.1 for the probe's lists.** On exact readings, the probe meets `ProbeListOK`. -/
theorem probeOf_listOK {rc : Fin k → Fin k} {L : Fin k → List CakeSlot} {Plist Ktax : ℝ}
    {b : Fin k → ℝ} {o : ProbeObs n k} (ho : ProbeObs.OK V inp rc L o)
    (hpw : ∀ i, (L i).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hsub : ∀ i, ∀ S ∈ L i, S.toSet ⊆ inp.W_slot.toSet) {Lp : ℕ} (hlen : ∀ i, (L i).length ≤ Lp)
    (hPl : 0 < Plist) (hKt : 0 < Ktax)
    (hconst : 400 * (k : ℝ) * Ktax * Plist * Lp * ypow k 18000 ≤ Fm k) :
    ProbeListOK V inp Ktax (probeOf inp rc L Plist b o).P Plist Lp := by
  refine ⟨fun i => ho.2.2 i, hpw, fun _ => List.Pairwise.nil, hsub,
    fun _ S hS => (List.not_mem_nil hS).elim, hlen, fun _ => Nat.zero_le _, fun i => ?_, hPl, hKt,
    hconst⟩
  rw [probeOf_te ho i]
  show Plist * inp.mval V i inp.W_slot.toSet * |disc V inp (rc i) i (L i)| ≤
    Plist * inp.mval V i inp.W_slot.toSet * (|disc V inp (rc i) i (L i)| + |disc V inp (rc i) i []|)
  have : disc V inp (rc i) i [] = 0 := by
    simp [disc, TK.slotListSet_nil, EnclosedLevelInput.mval]
  rw [this, abs_zero, add_zero]

/-- The demand of the probe with the floor dominates the floor and the transfer error. -/
lemma probeOf_demand_ge {rc : Fin k → Fin k} {L : Fin k → List CakeSlot} {Plist : ℝ}
    {b : Fin k → ℝ} {o : ProbeObs n k} (i : Fin k) :
    b i ≤ (probeOf inp rc L Plist b o).demand i ∧
      (probeOf inp rc L Plist b o).P.te i ≤ (probeOf inp rc L Plist b o).demand i ∧
      0 ≤ (probeOf inp rc L Plist b o).P.demand i := by
  refine ⟨le_max_left _ _, ?_, le_max_left _ _⟩
  exact (le_max_right _ _).trans (le_max_right _ _)

end Probe

/-! ### `F5Base` from the transfer -/

section F5BaseOf

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The fields of `F5Base` that do not involve the transfer: covers, charts, matchings, recorded
values, reserve values, the anchor and the shells. -/
structure F5Struct (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (d : F5Data k) :
    Prop where
  cover : SlotCover inp.W_slot (d.retGrants d.shellGrants [d.anchorHost]) d.retRest
  anchor_shell : Disjoint d.anchorHost.toSet d.shell.toSet
  held : HeldOK K inp.j d.E
  sRec : ∀ a, d.sRec a = TK.wslotEffVal (V (inp.reader a)) d.E
  match_ret : inp.G.IsPerfectMatching d.M
  c0_le : ∀ a, d.c0 a ≤ 2 * inp.mval V a (optSet d.C)
  src_held : HeldOK K inp.j d.srcE
  src_sRec : ∀ a, d.srcSRec a = TK.wslotEffVal (V (inp.reader a)) d.srcE
  match_src : inp.G.IsPerfectMatching d.srcM
  src_c0 : ∀ a, inp.mval V a (optSet d.srcC) ≤ d.c0 a
  Ktax_pos : 0 < d.Ktax
  shell_ref : ∀ t, inp.mval V inp.r_ref (d.shellGrants t).toSet = Fm k / k * inp.vW
  c0_nonneg : ∀ a, 0 ≤ d.c0 a
  anchor_value : ∀ a, Fm k / 2 * inp.mval V a inp.W_slot.toSet ≤ inp.mval V a d.anchorHost.toSet

/-- **`F5Base` from the transfer** (Sections F.1 and F.5). The structural facts, the source cover,
and the two transfer bounds of Part 6 (each row's incoming shortfall at most `u_{j+1} E_i + b_i +
te_i` on the retained layout and, with both hosts at the depot, on the source layout), funded by
demands `D ≥ max {b, te}` at `K_tax = N^{1245}`, give `F5Base` for every placement of the hosts. -/
theorem f5Base_of_transfer (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {d₀ : F5Data k} (hs : F5Struct V inp d₀) (hK : d₀.Ktax = KtaxF k) {D b te teS : Fin k → ℝ}
    (hD0 : ∀ i, 0 ≤ D i) (hbD : ∀ i, b i ≤ D i) (htD : ∀ i, te i ≤ D i) (htS : ∀ i, teS i ≤ D i)
    (hret : ∀ i, inp.G.rowShortfall
        (effScoreOf V inp (d₀.retGrants d₀.shellGrants [d₀.anchorHost]) d₀.E) d₀.M i ≤
      u_cont_tol TK.T_trial K k (inp.j + 1) * TK.wslotEffVal (V (inp.reader i)) d₀.E + b i + te i)
    (hsrc : ∀ lR lQ, SlotCover inp.W_slot (d₀.srcGrants lR lQ) d₀.srcRestList)
    (hsrcS : ∀ lR lQ i, inp.G.rowShortfall (effScoreOf V inp (d₀.srcGrants lR lQ) d₀.srcE) d₀.srcM i ≤
      u_cont_tol TK.T_trial K k (inp.j + 1) * TK.wslotEffVal (V (inp.reader i)) d₀.srcE + b i +
        teS i) :
    F5Base V inp (withDemand d₀ D) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hfit := Ktax_fit hinp
  have hθ := (θf_pos hk).le
  have hθ1 := θf_le_one hk
  have ha0 : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  have hu := u_child_le_half hinp hdense
  refine ⟨hs.cover, hs.anchor_shell, hs.held, hs.sRec, hs.match_ret, fun i => ?_, hs.c0_le, hsrc,
    hs.src_held, hs.src_sRec, hs.match_src, fun lR lQ i => ?_, hs.src_c0, hs.Ktax_pos,
    hs.shell_ref, hs.c0_nonneg, hs.anchor_value⟩
  · show _ ≤ a_tol TK.A_trial k inp.j / k / 2 * (TK.wslotEffVal (V (inp.reader i)) d₀.E +
      inp.mval V i (optSet d₀.C) + d₀.Ktax * D i)
    rw [hK]
    refine fund_le (by positivity) hu (held_effVal_nonneg hs.held hk _) (mval_nonneg _ _) (hD0 i)
      (hbD i) (htD i) ?_ (hret i)
    have : a_tol TK.A_trial k inp.j / k * θf k * KtaxF k ≤ a_tol TK.A_trial k inp.j / k * KtaxF k :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha0 hθ1) (KtaxF_pos hk).le
    nlinarith
  · show _ ≤ a_tol TK.A_trial k inp.j / k * (TK.wslotEffVal (V (inp.reader i)) d₀.srcE +
      θf k / 2 * (inp.mval V i (optSet d₀.srcC) + d₀.Ktax * D i))
    rw [hK]
    exact fund_src_le ha0 (hu.trans (by linarith)) (held_effVal_nonneg hs.src_held hk _)
      (mval_nonneg _ _) hθ (hD0 i) (hbD i) (htS i) (by linarith) (hsrcS lR lQ i)

end F5BaseOf


/-! ## Part 8: The pooled recut, and the probe's hypotheses from the transfer

The pooled recut of Appendix H.1 keeps every child reader's value of every title's grants
(`RecutPost.val_eq`). So the recut grants carry the children's values exactly as the record's
grants do, and every theorem above applies to them (`recut_facts`). Regrouping a title's pieces
does not change its scores (`score_perm`), so the transfer bounds of Part 6 are the bounds that
`F5Data` states on its own regrouping of the layout. Together with Part 7 they give the hypotheses
`FloorProbeOK` of the probe (`floorProbeOK_of_transfer`). -/

section RecutBridge

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {st : DensePrelimState n K k}

/-- **The recut grants in the theorems of Parts 4–6.** After `recutStoppedLayoutPriv`, the intact
layout with the recut grants is pairwise disjoint per title, the recut grants lie in `W_a`, and
every child reader sees the old value of every title's grants. -/
theorem recut_facts (hst : st.Valid j₀ V inp) (a : Fin 2) {s : ChildStep n K k}
    {rest : List (ChildStep n K k)} {recut : Fin k → List CakeSlot}
    (hcov : SetCover (st.layout a).child.W_slot.toSet recut
      (outRest ((s :: rest).getLast (List.cons_ne_nil _ _)).input.W_slot
        ((s :: rest).getLast (List.cons_ne_nil _ _)).out))
    (hval : ∀ i l, (i, l) ∈ (st.layout a).child.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (recut l)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants (s :: rest) l)) :
    (∀ x, (intactGrants st a recut x).Pairwise fun S T => Disjoint S.toSet T.toSet) ∧
    (∀ x, TK.slotListSet (recut x) ⊆ (st.layout a).child.W_slot.toSet) ∧
    (∀ i x, (i, x) ∈ inp.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (recut x)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants (s :: rest) x)) := by
  have hGc : (st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
  have h₁ : SetCover inp.W_slot.toSet (st.layout a).placed
      ([(st.layout a).child.W_slot] ++ (st.layout a).reserve) := SetCover.ofSlotCover (hst.cover a)
  have h₂ : SetCover (TK.slotListSet [(st.layout a).child.W_slot]) recut
      (outRest ((s :: rest).getLast (List.cons_ne_nil _ _)).input.W_slot
        ((s :: rest).getLast (List.cons_ne_nil _ _)).out) := by
    rw [TK.slotListSet_singleton]; exact hcov
  have h₃ := h₁.refine h₂
  refine ⟨fun x => h₃.grants_pw x, fun x => hcov.grant_subset x, fun i x hix => ?_⟩
  exact hval i x (by rw [hGc]; exact hix)

/-- Regrouping the pieces of each title does not change the scores. -/
lemma score_perm {g g' : Fin k → List CakeSlot} (h : ∀ l, (g l).Perm (g' l)) (i l : Fin k) :
    inp.score V g i l = inp.score V g' i l := by
  unfold EnclosedLevelInput.score
  rw [slotListSet_perm (h l)]

lemma rowShortfall_perm {g g' : Fin k → List CakeSlot} (h : ∀ l, (g l).Perm (g' l))
    (E : List (TK.WeightedSlot (Fin k))) (M : Fin k ≃ Fin k) (i : Fin k) :
    inp.G.rowShortfall (effScoreOf V inp g E) M i = inp.G.rowShortfall (effScoreOf V inp g' E) M i := by
  have : effScoreOf V inp g E = effScoreOf V inp g' E := by
    funext a l; unfold effScoreOf; rw [score_perm h]
  rw [this]

end RecutBridge

section ProbeOK

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The hypotheses of the probe from the transfer** (Lemma F.1 and Section F.5). Let each row's
selected list `L_i` dominate the discrepancies of its comparisons, so that the incoming shortfall
of the retained layout, and of the source layout with both hosts at the depot, is at most
`u_{j+1} E_i + b_i + Plist v_i(W) |disc L_i|` (Part 6 with `Plist = 32`). With the structural facts
of Section F.5 and a price floor `b` that fits the anchor at `K_tax = N^{1245}`, the probe built from
exact readings meets `FloorProbeOK`. -/
theorem floorProbeOK_of_transfer (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {d₀ : F5Data k} (hs : F5Struct V inp d₀)
    (hK : d₀.Ktax = KtaxF k) {rc : Fin k → Fin k} {L : Fin k → List CakeSlot} {Plist : ℝ}
    {b : Fin k → ℝ} {o : ProbeObs n k} (ho : ProbeObs.OK V inp rc L o)
    (hpw : ∀ i, (L i).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hsub : ∀ i, ∀ S ∈ L i, S.toSet ⊆ inp.W_slot.toSet) {Lp : ℕ} (hlen : ∀ i, (L i).length ≤ Lp)
    (hPl : 0 < Plist)
    (hconst : 400 * (k : ℝ) * KtaxF k * Plist * Lp * ypow k 18000 ≤ Fm k)
    (hb0 : ∀ i, 0 ≤ b i)
    (hbfit : ∀ i, KtaxF k * b i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    (hret : ∀ i, inp.G.rowShortfall
        (effScoreOf V inp (d₀.retGrants d₀.shellGrants [d₀.anchorHost]) d₀.E) d₀.M i ≤
      u_cont_tol TK.T_trial K k (inp.j + 1) * TK.wslotEffVal (V (inp.reader i)) d₀.E + b i +
        Plist * inp.mval V i inp.W_slot.toSet * |disc V inp (rc i) i (L i)|)
    (hsrc : ∀ lR lQ, SlotCover inp.W_slot (d₀.srcGrants lR lQ) d₀.srcRestList)
    (hsrcS : ∀ lR lQ i, inp.G.rowShortfall (effScoreOf V inp (d₀.srcGrants lR lQ) d₀.srcE) d₀.srcM i ≤
      u_cont_tol TK.T_trial K k (inp.j + 1) * TK.wslotEffVal (V (inp.reader i)) d₀.srcE + b i +
        Plist * inp.mval V i inp.W_slot.toSet * |disc V inp (rc i) i (L i)|) :
    FloorProbeOK V inp d₀ (probeOf inp rc L Plist b o) Plist Lp := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  set Q := probeOf inp rc L Plist b o
  have hte : ∀ i, Q.P.te i = Plist * inp.mval V i inp.W_slot.toSet * |disc V inp (rc i) i (L i)| :=
    probeOf_te ho
  refine ⟨?_, ?_, hb0, fun i => ?_⟩
  · rw [hK]
    exact probeOf_listOK ho hpw hsub hlen hPl (KtaxF_pos hk) hconst
  · refine f5Base_of_transfer hinp hdense hs hK (D := Q.demand) (b := b) (te := Q.P.te)
      (teS := Q.P.te) (fun i => (probeOf_demand_ge i).2.2.trans (le_max_right _ _))
      (fun i => (probeOf_demand_ge i).1) (fun i => (probeOf_demand_ge i).2.1)
      (fun i => (probeOf_demand_ge i).2.1) (fun i => ?_) hsrc (fun lR lQ i => ?_)
    · rw [hte]; exact hret i
    · rw [hte]; exact hsrcS lR lQ i
  · rw [hK]; exact hbfit i

/-- The transfer bound of a layout that ended in a continuation, in the form of
`floorProbeOK_of_transfer`, for any regrouping of the intact layout: the selected list dominates
the row's discrepancies (`RowSmall` at `|disc L_i|`). -/
theorem transferBound_cont {C_w : ℝ} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {g : Fin k → List CakeSlot} {T : CakeSlot}
    {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hout : t.out = .continued g T G' M' newA) {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hcgW : ∀ x, TK.slotListSet (cg x) ⊆ (st.layout a).child.W_slot.toSet)
    (hval : ∀ i x, (i, x) ∈ inp.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (cg x)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants steps x))
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {L : Fin k → List CakeSlot}
    (hdom : ∀ i, RowSmall V inp st ext a cg T i |disc V inp (rch st a i) i (L i)|)
    (hF : ∀ i, 7 * |disc V inp (rch st a i) i (L i)| < F_slot k)
    {g' : Fin k → List CakeSlot} (hperm : ∀ l, (g' l).Perm (intactGrants st a cg l)) (i : Fin k) :
    inp.G.rowShortfall (effScoreOf V inp g' [plainSlot T]) M' i ≤
      u_cont_tol TK.T_trial K k (inp.j + 1) *
          TK.wslotEffVal (V (inp.reader i)) [plainSlot (k := k) T] + st.bErr i +
        32 * inp.mval V i inp.W_slot.toSet * |disc V inp (rch st a i) i (L i)| := by
  rw [rowShortfall_perm hperm, OracleDenseG3Restore.effVal_plain]
  exact shortfall_cont hinp hdense hst hext a hrec ht hout hpw hcgW hval hfree hdom hF i

/-- The transfer bound of a layout whose last child found a discrepancy on a tiny tail, in the form
of `floorProbeOK_of_transfer`. -/
theorem transferBound_tail {C_w : ℝ} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) (hpen : Penultimate steps t)
    {cg : Fin k → List CakeSlot}
    (hpw : ∀ x, (intactGrants st a cg x).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hcgW : ∀ x, TK.slotListSet (cg x) ⊆ (st.layout a).child.W_slot.toSet)
    (hval : ∀ i x, (i, x) ∈ inp.G.edges →
      (V ((st.layout a).child.reader i)).val (TK.slotListSet (cg x)) =
        listVal (V ((st.layout a).child.reader i)) (listGrants steps x))
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    {L : Fin k → List CakeSlot}
    (hdom : ∀ i, RowSmall V inp st ext a cg t.input.W_slot i |disc V inp (rch st a i) i (L i)|)
    (hF : ∀ i, 7 * |disc V inp (rch st a i) i (L i)| < F_slot k)
    {g' : Fin k → List CakeSlot} (hperm : ∀ l, (g' l).Perm (intactGrants st a cg l)) (i : Fin k) :
    inp.G.rowShortfall (effScoreOf V inp g' (carveE t.input.W_slot D)) t.input.M₀ i ≤
      u_cont_tol TK.T_trial K k (inp.j + 1) *
          TK.wslotEffVal (V (inp.reader i)) (carveE (k := k) t.input.W_slot D) + st.bErr i +
        32 * inp.mval V i inp.W_slot.toSet * |disc V inp (rch st a i) i (L i)| := by
  have hcarve := tail_carved hinp hrec ht hout
  rw [rowShortfall_perm hperm, effVal_carve hcarve]
  exact shortfall_tail hinp hdense hst hext a hrec ht hout hpen hpw hcgW hval hfree hdom hF i

end ProbeOK


/-! ## Part 9: The audit of a stopped pair

We put the stages together in the decision order of Section F.5 (`runRecutF5G3Audit`).

1. Lift a discrepancy that ends either layout (`liftRecordDiscrepancy`), `3k` queries each. By
   Part 1 this covers every discrepancy except one on a tiny tail.
2. Read each row's selected transfer list (`readProbe`), and run the probe with the price floor
   (`probeDemandFloor`). It returns a discrepancy or the data of Section F.5.
3. Run Section F.5 (`runF5SettleOrDivide`).
4. After small crops, restore the source layout. After passed shifts with close shares, restore
   the retained layout, or else hand the account to the calibrated exit (`calExit`), which the
   caller supplies with its own specification. A layout is restored with its last child's outcome
   (`settleLayout`) or, if the last child found a discrepancy on a tiny tail, as the account of
   Part 5 (`settleTinyTail`).

Every returned outcome is verified (`runRecutF5G3Audit_spec`), within `(30/64) levelWorkBudget` for
`C_w ≥ C_w_f1_audit H P`. The hypotheses are those of the stages that cannot be checked at runtime:
the probe's `FloorProbeOK` on exact readings (which `floorProbeOK_of_transfer` derives from the
transfer of Part 6), the soundness of the payment plans, the calibrated exit's specification, and
the cost of the cheap stages. -/

section Audit

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- Restore a layout whose outcome Section F.5 keeps: with its last child's outcome, or, if the
last child found a discrepancy, as the account of a tiny tail. -/
noncomputable def settleKept (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (a : Fin 2) (steps : List (ChildStep n K k)) :
    RWTree n (Option (EnclosedLevelOutcome k)) :=
  match steps.getLast? with
  | some t =>
      match t.out with
      | .discrepancy _ _ _ => settleTinyTail inp st ext a steps
      | _ => settleLayout inp st ext a steps
  | none => .pure none

theorem settleKept_spec (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) {ext : DenseAuditExtData n K k}
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    (hres : (st.layout a).reserve.length ≤ 1) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {H P : ℕ} (h3 : 3 ≤ H)
    (hH : heldLen steps ≤ H) (hP : ∀ l, (listGrants steps l).length ≤ P) :
    RWTree.Spec V (fun res => ∀ out, res = some out → out.Sem C_w V inp)
      (restoreReadCost inp H P + (4 * k + 2 * inp.activeEdges.card + 1))
      (settleKept inp st ext a steps) := by
  unfold settleKept
  split
  · split
    · exact (settleTinyTail_spec hinp hdense hst hext a hres hrec hP).mono_budget
        (Nat.add_le_add_right (restoreReadCost_mono inp h3 P) _)
    · exact (settleLayout_spec hCw hinp hdense hst hext a hres hrec hP).mono_budget
        (Nat.add_le_add_right (restoreReadCost_mono inp hH P) _)
  · exact .pure fun _ hx => by cases hx

/-- Stages 1 and 2: the two lifts and the probe. A left value is a verified outcome, a right
value is the data of Section F.5. -/
noncomputable def stageA (inp : EnclosedLevelInput n K k) (steps : Fin 2 → List (ChildStep n K k))
    (d₀ : F5Data k) (rc : Fin k → Fin k) (L : Fin k → List CakeSlot) (Plist : ℝ)
    (b : Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k ⊕ F5Data k) :=
  (liftRecordDiscrepancy inp (steps 0)).bind fun o₀ =>
    match o₀ with
    | some out => .pure (.inl out)
    | none => (liftRecordDiscrepancy inp (steps 1)).bind fun o₁ =>
        match o₁ with
        | some out => .pure (.inl out)
        | none => (readProbe inp rc L).bind fun o =>
            (probeDemandFloor inp d₀ (probeOf inp rc L Plist b o)).map fun pr =>
              match pr with
              | .done out => .inl out
              | .data d => .inr d

/-- Guarantee of the first two stages. -/
def stageASem (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    EnclosedLevelOutcome k ⊕ F5Data k → Prop
  | .inl out => out.Sem C_w V inp
  | .inr d => F5Hyp V inp d

/-- Queries of the first two stages. -/
def stageACost (k Lp : ℕ) : ℕ := 3 * k + (3 * k + ((2 * k * Lp + k) + 6 * Lp))

theorem stageA_spec (hinp : inp.Valid j₀ V) {st : DensePrelimState n K k}
    (hst : st.Valid j₀ V inp) {steps : Fin 2 → List (ChildStep n K k)}
    (hrec : ∀ a, LayoutRecord.Valid C_w j₀ V inp (st.layout a).child (steps a)) {d₀ : F5Data k}
    {rc : Fin k → Fin k} {L : Fin k → List CakeSlot} {Plist : ℝ} {b : Fin k → ℝ} {Lp : ℕ}
    (hpw : ∀ i, (L i).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hlen : ∀ i, (L i).length ≤ Lp)
    (hQ : ∀ o, ProbeObs.OK V inp rc L o → FloorProbeOK V inp d₀ (probeOf inp rc L Plist b o) Plist Lp) :
    RWTree.Spec V (stageASem C_w V inp) (stageACost k Lp) (stageA inp steps d₀ rc L Plist b) := by
  unfold stageA stageACost
  refine (liftRecordDiscrepancy_spec hinp hst 0 (hrec 0)).bind fun o₀ ho₀ => ?_
  rcases o₀ with _ | out
  · refine (liftRecordDiscrepancy_spec hinp hst 1 (hrec 1)).bind fun o₁ ho₁ => ?_
    rcases o₁ with _ | out
    · refine (readProbe_spec V inp rc L hpw hlen).bind fun o ho => ?_
      refine (probeDemandFloor_spec (C_w := C_w) hinp (hQ o ho)).map fun pr hpr => ?_
      rcases pr with d | out
      · exact hpr
      · exact hpr
    · exact .pure (ho₁ out rfl)
  · exact .pure (ho₀ out rfl)

/-- Stages 3 and 4: Section F.5 on the data, and the restorations or the calibrated exit. -/
noncomputable def stageB (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (steps : Fin 2 → List (ChildStep n K k))
    (plan : Rebalanced k → Option (PayPlan k)) (src dst : Fin 2)
    (calExit : F5Outcome k → RWTree n (Option (EnclosedLevelOutcome k))) (d : F5Data k) :
    RWTree n (Option (EnclosedLevelOutcome k)) :=
  (runF5SettleOrDivide inp d plan).bind fun fo =>
    match fo with
    | .done out => .pure (some out)
    | .smallCrops _ _ _ => settleKept inp st ext src (steps src)
    | .sharesClose _ _ _ _ => (settleKept inp st ext dst (steps dst)).bind fun r =>
        match r with
        | some out => .pure (some out)
        | none => calExit fo

/-- **The audit of a stopped pair** (Sections F.1, F.5 and G.3). -/
noncomputable def runRecutF5G3Audit (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (steps : Fin 2 → List (ChildStep n K k)) (d₀ : F5Data k)
    (rc : Fin k → Fin k) (L : Fin k → List CakeSlot) (Plist : ℝ) (b : Fin k → ℝ)
    (plan : Rebalanced k → Option (PayPlan k)) (src dst : Fin 2)
    (calExit : F5Outcome k → RWTree n (Option (EnclosedLevelOutcome k))) :
    RWTree n (Option (EnclosedLevelOutcome k)) :=
  (stageA inp steps d₀ rc L Plist b).bind fun r =>
    match r with
    | .inl out => .pure (some out)
    | .inr d => stageB inp st ext steps plan src dst calExit d

/-- Query constant of the audit with at most `H ≥ 3` held pieces and `P` child grants per title. -/
noncomputable def C_w_f1_audit (H P : ℕ) : ℝ := 2 * C_w_restore H P

lemma lwb_scale (c C : ℝ) (K j : ℕ) :
    levelWorkBudget (c * C) K j = c * levelWorkBudget C K j := by
  unfold levelWorkBudget; ring

/-- A budget at `C` is half the budget at `C_w` once `2 C ≤ C_w`. -/
lemma lwb_half {C : ℝ} (hC : 2 * C ≤ C_w) (K j : ℕ) :
    2 * levelWorkBudget C K j ≤ levelWorkBudget C_w K j := by
  rw [← lwb_scale]
  unfold levelWorkBudget
  have : (0 : ℝ) ≤ (K : ℝ) ^ 2 / (128 : ℝ) ^ (4 * (j - 1)) := by positivity
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hC this

lemma C_w_f5_le_restore (H P : ℕ) : C_w_f5 ≤ C_w_restore H P := by
  unfold C_w_restore
  have h1 : (1 : ℝ) ≤ ((H + P + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ H + P + 1 by omega)
  have h0 := C_w_f5_pos
  nlinarith

/-- **Soundness and budget of the audit of a stopped pair.** For `C_w ≥ C_w_f1_audit H P`, every
outcome of `runRecutF5G3Audit` is verified, and it asks at most `(30/64) levelWorkBudget C_w K j`
queries, when
* the records of both layouts are valid, with at most `H ≥ 3` held pieces and `P` child grants per
  title,
* the probe meets `FloorProbeOK` on exact readings (`floorProbeOK_of_transfer`),
* the payment plans are sound for every data of Section F.5 that the probe can return,
* the calibrated exit verifies its outcomes within `(10/64) levelWorkBudget C_w K j` queries,
* the lifts and the probe fit `(2/64) levelWorkBudget C_w K j`. -/
theorem runRecutF5G3Audit_spec {H P : ℕ} (hCw : C_w_f1_audit H P ≤ C_w) (h3 : 3 ≤ H)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {ready : OracleDenseC2Prelim.C2PrelimReady n K k} (hready : ready.Valid j₀ V inp)
    {steps : Fin 2 → List (ChildStep n K k)}
    (hrec : ∀ a, LayoutRecord.Valid C_w j₀ V inp (ready.st.layout a).child (steps a))
    (hH : ∀ a, heldLen (steps a) ≤ H) (hP : ∀ a l, (listGrants (steps a) l).length ≤ P)
    {d₀ : F5Data k} {rc : Fin k → Fin k} {L : Fin k → List CakeSlot} {Plist : ℝ}
    {b : Fin k → ℝ} {Lp : ℕ} (hpw : ∀ i, (L i).Pairwise fun S T => Disjoint S.toSet T.toSet)
    (hlen : ∀ i, (L i).length ≤ Lp)
    (hQ : ∀ o, ProbeObs.OK V inp rc L o → FloorProbeOK V inp d₀ (probeOf inp rc L Plist b o) Plist Lp)
    {plan : Rebalanced k → Option (PayPlan k)} (hplan : ∀ d, F5Hyp V inp d → PlanSound V inp d plan)
    (src dst : Fin 2) {calExit : F5Outcome k → RWTree n (Option (EnclosedLevelOutcome k))}
    (hcal : ∀ fo, fo.Sem C_w V inp → SpecDep V (fun r q => (∀ out, r = some out → out.Sem C_w V inp) ∧
      (q : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j) (calExit fo))
    (hcheap : (stageACost k Lp : ℝ) ≤ (2 / 64 : ℝ) * levelWorkBudget C_w K inp.j) :
    SpecDep V (fun r q => (∀ out, r = some out → out.Sem C_w V inp) ∧
        (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j)
      (runRecutF5G3Audit inp ready.st ready.ext steps d₀ rc L Plist b plan src dst calExit) := by
  have hR0 : 0 ≤ C_w_restore H P := (C_w_f5_pos.le).trans (C_w_f5_le_restore H P)
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f1_audit; linarith) hCw
  set B := levelWorkBudget C_w K inp.j with hB
  have hB0 : 0 ≤ B := levelWorkBudget_nonneg hCw0 K inp.j
  -- the budget of Section F.5
  have hF5 : ∀ q : ℕ, q ≤ 17 * k + 4 * inp.activeEdges.card + 4 → (q : ℝ) ≤ 15 / 128 * B := by
    intro q hq
    have h1 := f5_queries_le (C_w := C_w_f5) le_rfl hinp hdense (q := q) (by omega)
    have h2 := lwb_half (C_w := C_w) (C := C_w_f5) (by
      unfold C_w_f1_audit at hCw; linarith [C_w_f5_le_restore H P]) K inp.j
    linarith
  -- the budget of a restoration
  have hRes : ∀ q : ℕ, q ≤ restoreReadCost inp H P + (4 * k + 2 * inp.activeEdges.card + 1) →
      (q : ℝ) ≤ 15 / 128 * B := by
    intro q hq
    have h1 := queries_le_scaled (C_w := C_w_restore H P) (m := H + P + 1) (by omega) le_rfl hinp
      hdense (q := q) (hq.trans (restore_cost_le H P))
    have h2 := lwb_half (C_w := C_w) (C := C_w_restore H P) (by unfold C_w_f1_audit at hCw; linarith)
      K inp.j
    linarith
  have hres : ∀ a, (ready.st.layout a).reserve.length ≤ 1 := fun a => reserve_len_le hready a
  have hsettle : ∀ a, SpecDep V (fun r q => (∀ out, r = some out → out.Sem C_w V inp) ∧
      (q : ℝ) ≤ 15 / 128 * B) (settleKept inp ready.st ready.ext a (steps a)) := by
    intro a
    refine (SpecDep.of_spec (settleKept_spec hCw0 hinp hdense hready.st_valid hready.ext_valid a
      (hres a) (hrec a) h3 (hH a) (hP a))).mono fun r q ⟨hr, hq⟩ => ⟨hr, hRes q hq⟩
  unfold runRecutF5G3Audit
  refine (SpecDep.of_spec (stageA_spec hinp hready.st_valid hrec hpw hlen hQ)).bind
    fun r m₁ ⟨hr, hm₁⟩ => ?_
  have hm₁R : (m₁ : ℝ) ≤ 2 / 64 * B := le_trans (by exact_mod_cast hm₁) hcheap
  rcases r with out | d
  · refine .pure ⟨fun o ho => by cases ho; exact hr, ?_⟩
    simp only [Nat.add_zero]
    linarith
  · have hd : F5Hyp V inp d := hr
    unfold stageB
    refine (SpecDep.of_spec (runF5SettleOrDivide_spec' C_w hCw0 hd hinp hdense (hplan d hd))).bind
      fun fo m₂ ⟨hfo, hm₂⟩ => ?_
    have hm₂R := hF5 m₂ hm₂
    cases fo with
    | done out =>
        refine .pure ⟨fun o ho => by cases ho; exact hfo, ?_⟩
        push_cast
        linarith
    | smallCrops acct held crops =>
        refine (hsettle src).mono fun r m₃ ⟨hr3, hm₃⟩ => ⟨hr3, ?_⟩
        push_cast
        linarith
    | sharesClose acct held C R =>
        refine (hsettle dst).bind fun r m₃ ⟨hr3, hm₃⟩ => ?_
        rcases r with _ | out
        · refine (hcal _ hfo).mono fun r' m₄ ⟨hr4, hm₄⟩ => ⟨hr4, ?_⟩
          push_cast
          linarith
        · refine .pure ⟨hr3, ?_⟩
          push_cast
          linarith

end Audit


/-! ## Part 10: The preliminary stage of Section C.2

For the layouts of `OracleDenseC2Prelim`, the entry matching carries no debit
(`C2PrelimReady.Valid.matched_free`), so every row has an entry title without debit (`c2_free`),
and every reserve has at most one slot. The coverage theorems of Parts 4 and 5 then need only the
transfer regime and the bank bound. -/

section C2

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

open OracleDenseC2Prelim

/-- In the preliminary stage of Section C.2, every row has an entry title without debit. -/
theorem c2_free {ready : C2PrelimReady n K k} (hready : ready.Valid j₀ V inp) (a : Fin 2)
    (i : Fin k) : ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ready.ext.debits a i x₀ = [] := by
  refine ⟨ready.full.M i, ?_, hready.matched_free a i⟩
  have hm := (hready.ext_valid.entry_account a).matching i
  have e : (entryAccount inp ready.st ready.ext a).M_acct = ready.full.M := by
    show ready.ext.entryMatching a = ready.full.M
    exact hready.entry_matching a
  rw [e] at hm
  exact hm

/-- **Coverage of the restoration of a continuation after the preliminary stage of Section C.2.**
In the regime of a significant tail, with the bank bound on the tail and the reserve, the
restoration of `settleSignificantTail_spec` and `settleSmallCrops_spec` returns an outcome. -/
theorem c2_settle_isSome_cont (hCw : 0 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {ready : C2PrelimReady n K k}
    (hready : ready.Valid j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (ready.st.layout a).child steps) {P : ℕ}
    (hP : ∀ l, (listGrants steps l).length ≤ P) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {g : Fin k → List CakeSlot} {T : CakeSlot}
    {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hout : t.out = .continued g T G' M' newA) {δ : Fin k → ℝ}
    (hreg : TailRegime V inp ready.st ready.ext a (listGrants steps) T δ)
    (hbank : ∀ i, ypow k 2000 * (inp.mval V i T.toSet +
      inp.mval V i (optSet (layReserve ready.st a))) ≤ inp.mval V i T.toSet) :
    RWTree.Spec V (fun res => res.isSome)
      (restoreReadCost inp (heldLen steps) P + (4 * k + 2 * inp.activeEdges.card + 1))
      (settleLayout inp ready.st ready.ext a steps) :=
  settleLayout_isSome_cont hCw hinp hdense hready.st_valid hready.ext_valid a
    (reserve_len_le hready a) hrec hP ht hout (c2_free hready a) hreg hbank

/-- **Coverage of the tiny-tail restoration after the preliminary stage of Section C.2.** -/
theorem c2_settleTinyTail_isSome (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {ready : C2PrelimReady n K k}
    (hready : ready.Valid j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (ready.st.layout a).child steps) {P : ℕ}
    (hP : ∀ l, (listGrants steps l).length ≤ P) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) (hpen : Penultimate steps t) {δ : Fin k → ℝ}
    (hreg : TailRegime V inp ready.st ready.ext a (listGrants steps) t.input.W_slot δ)
    (hbank : ∀ i, ypow k 2000 * (inp.mval V i t.input.W_slot.toSet +
      inp.mval V i (optSet (layReserve ready.st a))) ≤ inp.mval V i t.input.W_slot.toSet) :
    RWTree.Spec V (fun res => res.isSome)
      (restoreReadCost inp 3 P + (4 * k + 2 * inp.activeEdges.card + 1))
      (settleTinyTail inp ready.st ready.ext a steps) :=
  settleTinyTail_isSome hinp hdense hready.st_valid hready.ext_valid a (reserve_len_le hready a)
    hrec hP ht hout hpen (c2_free hready a) hreg hbank

/-- **A discrepancy that ends a layout of the preliminary stage of Section C.2** is lifted in `3k`
queries, or it lies on a tiny tail. -/
theorem c2_lift_or_tinyTail (hinp : inp.Valid j₀ V) {ready : C2PrelimReady n K k}
    (hready : ready.Valid j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (ready.st.layout a).child steps)
    {t : ChildStep n K k} (ht : steps.getLast? = some t) {D : CakeSlot} {i₁ i₂ : Fin k}
    (hout : t.out = .discrepancy D i₁ i₂) :
    RWTree.Spec V (fun o => o.isSome) (3 * k) (liftRecordDiscrepancy inp steps) ∨
      (TinyTail V inp t.input.W_slot ∧ Penultimate steps t) :=
  liftRecordDiscrepancy_or_tinyTail hinp hready.st_valid hready.ext_valid a hrec ht hout

end C2


end LeanCubic.UpperBound.OracleDenseF1Transfer
