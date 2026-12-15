import LeanCubic.UpperBound.OracleDenseF5Recut
import LeanCubic.UpperBound.OracleDenseNarrowPay

/-!
# Section F.5 after close shares on a small held chart: what a payment exit can rely on

`OracleDenseF5Recut` hands the payments after close shares on a small held chart to exits
(`SmallECallbacks`). This module prepares these exits. We relax the significance threshold to the
precision regime of the call, choose the retained layout for the row that attains the anchor,
and prove what a payment exit learns from this choice. We also give the walk pigeonhole that turns a
signed transfer witness into a signed range inside one retained heavy component, and the
matched-debit refinement of the preliminary stage.

## What the module proves

1. *Every precision regime* (Part 1). We want the significance threshold `e_*` to go down to the
   threshold of the regime, so `ProbeInput.ValidGen` bounds the packet errors by
   `k N^{-pktExp}` times the reserve. With no packet errors, `e_* ≥ N^{-996}` suffices. With the
   neutral packets of Section F.4 (`pktExp = 747`), `e_* ≥ N^{-640}` suffices, and `N^{-390}`
   suffices always (`sig_coef_gen`). `bank_significant` needs `N^{-996} ≤ e_* / 4`, so for the
   lowest threshold we prove the bank bound directly from the share of the chart
   (`bank_of_share`). This gives `sharesClose_sig_false_gen` and `runDenseF5Recut_spec_gen(_full)`,
   with the conclusion of `runDenseF5Recut_spec`.
2. *The walk pigeonhole* (Part 2). Let `z` be constant on the incoming classes, and let `u` reach
   `v` in `OracleDensePrelim.linkGraph`. A shortest walk has fewer than `k` steps, so one step
   changes `z` by at least `|z u - z v| / k`. Its ends lie in different classes, so they are
   linked inside a retained heavy component, at the heavy cutoff `d_j` and the integer retention
   cutoff of `exchange_pays_any` (`exists_retained_heavy_pair`). `WitReachable` also admits
   witnesses inside one retained component (the low and high windows of Appendix E), and
   `exists_range_of_witReachable` gives a signed range in both cases.
3. *The two-step anchor marking* (Part 3). We split `runF5SettleOrDivide` at the marks
   (`runF5FromMarks`, with `runF5SettleOrDivide_eq` by `rfl`). Along the rest of the stage, close
   shares come with the anchor that ends at the attainer's mark (`runF5FromMarks_spec`).
   `runDenseF5RecutTwoStep` reads both layouts, marks the anchor host once, chooses the retained
   layout for the attaining row (`chooseDst`: opposite to its witness when its demand is the
   signed transfer demand), and runs the rest of the stage on the same marks. No cut query is
   asked twice. `runDenseF5RecutTwoStep_spec(_full)` proves `AuditPost` within `(10/64)` of the
   level budget. The payment exit also receives the attaining row (`TopAttainer`).
4. *What a payment exit learns* (Part 4). If some compression error or signed transfer demand is
   funded, the attaining row `u` has a positive demand, reads exactly `K_tax · demand u` on the
   anchor, and the anchor is a share `(1 - e_*) t / (1 + t) - N^{-19000}` of `u`'s account
   (`funded_top`). Its demand is its signed transfer demand with a witness opposite to the
   retained layout, its compression error, or its auxiliary demand (`funded_top_cases`). For the
   first case, `exZ_range_of_wit` gives the signed range of the exchange in pool units,
   `exchange_thresholds` gives the floors of `η` and `λ`, and `exchange_done_of_wit` composes
   them with `OracleDenseNarrowPay.runProp334ExchangeNarrow_done_any`. At a root call every
   class is one row, so every fit is exact (`fitC_b_eq_zero_of_root`).
5. *The matched-debit refinement* (Part 5). Row `i` cuts the prefix of `W_a` worth its
   matched-entry error, the title attaining the cap loses its debit, and the matched title gets
   the prefix. `zeroMErrStage_spec` (within `6k` queries) returns a verified discrepancy when a
   child reader values its prefix at more than `τ₀ / 2` of `W_a`. Otherwise it returns a valid
   state and extension whose compression error is the fit error alone (`0` at a root call),
   with a debit-free title in every row and every physical field of `r.st`.

## What the module does not discharge

* *The payment exits themselves.* `SmallECallbacks.ValidTwoStep.pay_spec` stays a field. The
  exchange exit still has to build its placement on the retained grants and supply the inputs
  of `exchange_done_of_wit` that no interface records:
  - the validity of the placement, with both hosts whole at the depot of `dst = w.lay.rev` and
    one backup per title;
  - the host interchangeability `hint₁`, `hint₂` in pool units. The hosts are interchangeable
    with the home backups within `5 e₀` times the value of `C₀`, which equal stock does not hold
    in the pool;
  - the affordability `haff`, which needs `|v_a(Y) - v_a(X)| ≤ B_a / (16 k²)` in every row. The
    probe bounds the witness pieces only from below (`ProbeInput.Valid.wit_spec`);
  - the route `hroute` of `exchange_pays_any` at enclosed levels.

  The private-price exit of Lemma D.1 (the certified plan with a `privatePrice` event on the
  restored table, its narrowed payment and its fragmentation) is not built. In the auxiliary
  case, `funded_top` gives the share `(1 - e_*) t / (1 + t) - N^{-19000}`, not `t`, so the
  auxiliary exit must accept that threshold.
* *Feeding the refined state back into Section F.5.* The refined debits put `[Pe]` at the matched
  title, so the refined state violates `PrelimV2Ready.Valid.matched_free`. Every theorem of
  `OracleDenseF5Recut` needs `r.Valid` through `RecutCtx`. The children must also run on the
  refined tables, so the refinement belongs to the preliminary stage, and
  `PrelimV2Ready.Valid` would need `c2_free` instead of `matched_free`.
* *Two facts of the preliminary stage.* `PrelimV2Ready.Valid` does not record that the
  children's entrance matchings are `r.full.M`, nor that every debit at another title meets its
  lower parent bound with the fit error alone (`LayRec.parent_table` with `b = fit`). Both enter
  as `ZeroMErrHyp`.

## Choices of the formalization

* The discrepancy of the refinement compares row `i` with the child's class representative
  `zRep r a i`, which reads with the child's reader of `i` (`zRep_reader`).
* `WitReachable` uses `IsRetainedHeavyComponent` at `cutoffD K j` and `retCutNat K j`, the
  cutoffs of `exchange_pays_any`. They agree with `levelCutoff` at dense levels.
* `ProbeInput.ValidGen` needs `pktExp ≥ 498` to give `ProbeInput.Valid`, which
  `mkF5Data_hyp` takes.
-/

namespace LeanCubic.UpperBound.OracleDenseSmallEPay

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseAuditF5
open LeanCubic.UpperBound.OracleDenseAuditG3
open LeanCubic.UpperBound.OracleDenseG3Restore
open LeanCubic.UpperBound.OracleDenseG3F5Bridge
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDenseF1Transfer
open LeanCubic.UpperBound.OracleDenseF1Complete
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseF5Recut
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Close shares on a significant chart, for the packet and packet-free regimes -/

section General

variable {n K k : ℕ}

/-- **What the probe guarantees, with packet errors at `N^{-pktExp}`.** The fields are those of
`ProbeInput.Valid`, except that the packet error is bounded by `k N^{-pktExp}` times the reserve. -/
structure _root_.LeanCubic.UpperBound.OracleDenseF5Recut.ProbeInput.ValidGen (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (R_B : Finset (Fin k)) (pkt : Fin k → ℝ)
    (pktExp : ℕ) (pr : ProbeInput k) : Prop where
  D_nonneg : ∀ i, 0 ≤ pr.D_tr i
  D_fit : ∀ i, KtaxF k * pr.D_tr i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  wit_spec : ∀ i, 0 < pr.D_tr i → ∃ w, pr.wit i = some w ∧ w.r_other ∈ R_B ∧ i ∈ R_B ∧
    w.r_other ≠ i ∧ w.X.toSet ⊆ (r.st.layout w.lay).child.W_slot.toSet ∧
    w.Y.toSet ⊆ (spareHost r w.lay).toSet ∧ Disjoint w.X.toSet w.Y.toSet ∧
    inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
    pr.D_tr i ≤ 6400 * ((k : ℝ) + 4) * |inp.mval V i w.X.toSet - inp.mval V i w.Y.toSet|
  pkt_nonneg : ∀ i, 0 ≤ pkt i
  pkt_le : ∀ i, pkt i ≤ (k : ℝ) * ypow k pktExp * inp.mval V i (optSet (layReserve r.st 0))
  short_bound : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (effScoreOf V inp (intactGrants r.st a (recut a))
        (OracleDenseHandOff.lastHeld t)) (OracleDenseHandOff.lastMatch t) i ≤
      OracleDenseHandOff.lastTol K k inp.j t *
          TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t) +
        r.st.bErr i + pkt i + pr.D_tr i
  no_sig_keepFails : ∀ a t, (steps a).getLast? = some t →
    OracleDenseHandOff.BankOK V inp r.st a t →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t)) →
    (∀ i, r.st.bErr i + pkt i + pr.D_tr i ≤
      ypow k 100 * TK.wslotEffVal (V (inp.reader i)) (OracleDenseHandOff.lastHeld t)) → False

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot} {R_B : Finset (Fin k)} {pkt : Fin k → ℝ}
  {pr : ProbeInput k}

/-- A packet bound at `N^{-pktExp}` with `pktExp ≥ 498` is the probe's packet bound. -/
theorem _root_.LeanCubic.UpperBound.OracleDenseF5Recut.ProbeInput.ValidGen.toValid {pktExp : ℕ} (hk : 1 ≤ k) (h498 : 498 ≤ pktExp)
    (h : pr.ValidGen V inp r steps recut R_B pkt pktExp) :
    pr.Valid V inp r steps recut R_B pkt :=
  { D_nonneg := h.D_nonneg
    D_fit := h.D_fit
    wit_spec := h.wit_spec
    pkt_nonneg := h.pkt_nonneg
    pkt_le := fun i => by
      refine (h.pkt_le i).trans ?_
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hc := mval_nonneg (V := V) (inp := inp) i (optSet (layReserve r.st 0))
      have := ypow_anti hk h498
      have : (k : ℝ) * ypow k pktExp ≤ (k : ℝ) * ypow k 498 := mul_le_mul_of_nonneg_left this hk0
      exact mul_le_mul_of_nonneg_right this hc
    short_bound := h.short_bound
    no_sig_keepFails := h.no_sig_keepFails }

/-- The probe's guarantees are those of `ValidGen` at `pktExp = 498`. -/
theorem _root_.LeanCubic.UpperBound.OracleDenseF5Recut.ProbeInput.Valid.toGen (h : pr.Valid V inp r steps recut R_B pkt) :
    pr.ValidGen V inp r steps recut R_B pkt 498 :=
  ⟨h.D_nonneg, h.D_fit, h.wit_spec, h.pkt_nonneg, h.pkt_le, h.short_bound, h.no_sig_keepFails⟩

end General

section Coef

variable {k : ℕ}

/-- `4 / (e K_tax) + 2 k N^{-747} / e ≤ N^{-100}` once `e ≥ N^{-640}` (the neutral packets of
Section F.4). -/
lemma sig_coef_747 (hk : 1 ≤ k) {e : ℝ} (he : ypow k 640 ≤ e) :
    4 / (e * KtaxF k) + 2 * ((k : ℝ) * ypow k 747) / e ≤ ypow k 100 := by
  have hp640 := ypow_pos hk 640
  have he0 : 0 < e := lt_of_lt_of_le hp640 he
  have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
  have hk1 : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk
  have key : 4 / (e * KtaxF k) + 2 * ((k : ℝ) * ypow k 747) / e =
      (4 * ypow k 1245 + 2 * ((k : ℝ) * ypow k 747)) / e := by
    rw [hK]; field_simp
  rw [key, div_le_iff₀ he0]
  have e1 : ypow k 1245 = ypow k 100 * ypow k 640 * ypow k 505 := by
    rw [← ypow_add' k rfl, ← ypow_add' k rfl]
  have e2 : (k : ℝ) * ypow k 747 = ypow k 100 * ypow k 640 * (k * ypow k 1 * ypow k 6) := by
    rw [show ypow k 747 = ypow k 100 * ypow k 647 from ypow_add' k (by norm_num),
      show ypow k 647 = ypow k 640 * ypow k 7 from ypow_add' k (by norm_num),
      show ypow k 7 = ypow k 1 * ypow k 6 from ypow_add' k (by norm_num)]
    ring
  rw [e1, e2, hk1]
  have h505 : ypow k 505 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h6 : ypow k 6 ≤ 1 := ypow_le_one hk 6
  have hp100 := ypow_pos hk 100
  have hxy := mul_pos hp100 hp640
  have h1 : 4 * (ypow k 100 * ypow k 640 * ypow k 505) +
      2 * (ypow k 100 * ypow k 640 * (1 / 1000 * ypow k 6)) ≤ ypow k 100 * ypow k 640 := by
    nlinarith [mul_le_mul_of_nonneg_left h505 hxy.le, mul_le_mul_of_nonneg_left h6 hxy.le]
  have h2 : ypow k 100 * ypow k 640 ≤ ypow k 100 * e := mul_le_mul_of_nonneg_left he hp100.le
  linarith

/-- `4 / (e K_tax) + 2 · 0 / e ≤ N^{-100}` once `e ≥ N^{-996}` (no packet error). -/
lemma sig_coef_zero (hk : 1 ≤ k) {e : ℝ} (he : ypow k 996 ≤ e) :
    4 / (e * KtaxF k) + 2 * (0 : ℝ) / e ≤ ypow k 100 := by
  have hp996 := ypow_pos hk 996
  have he0 : 0 < e := lt_of_lt_of_le hp996 he
  have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
  have key : 4 / (e * KtaxF k) + 2 * (0 : ℝ) / e = 4 * ypow k 1245 / e := by
    rw [mul_zero, zero_div, add_zero, hK]; field_simp
  rw [key, div_le_iff₀ he0]
  have e1 : ypow k 1245 = ypow k 100 * ypow k 996 * ypow k 149 := by
    rw [← ypow_add' k rfl, ← ypow_add' k rfl]
  rw [e1]
  have h149 : ypow k 149 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hp100 := ypow_pos hk 100
  have hxy := mul_pos hp100 hp996
  have h1 : 4 * (ypow k 100 * ypow k 996 * ypow k 149) ≤ ypow k 100 * ypow k 996 := by
    nlinarith [mul_le_mul_of_nonneg_left h149 hxy.le]
  have h2 : ypow k 100 * ypow k 996 ≤ ypow k 100 * e := mul_le_mul_of_nonneg_left he hp100.le
  linarith

/-- **The coefficient of a significant chart in the three regimes.** With the packet bound at
`N^{-pktExp}` (`pktExp ≥ 498`): no packet error and `e ≥ N^{-996}`, packets at `N^{-747}` and
`e ≥ N^{-640}`, or any packets and `e ≥ N^{-390}`. In each case there is `q ≥ 0` that bounds the
packet errors and makes the coefficient at most `N^{-100}`. -/
lemma sig_coef_gen (hk : 1 ≤ k) {pktExp : ℕ} (h498 : 498 ≤ pktExp) {pkt : Fin k → ℝ} {e : ℝ}
    (he : (pkt = (fun _ => 0) ∧ ypow k 996 ≤ e) ∨ (pktExp = 747 ∧ ypow k 640 ≤ e) ∨
      ypow k 390 ≤ e) :
    ∃ q : ℝ, 0 ≤ q ∧ (pkt = (fun _ => 0) ∨ (k : ℝ) * ypow k pktExp ≤ q) ∧
      4 / (e * KtaxF k) + 2 * q / e ≤ ypow k 100 := by
  rcases he with ⟨hp, he⟩ | ⟨hx, he⟩ | he
  · exact ⟨0, le_rfl, Or.inl hp, sig_coef_zero hk he⟩
  · subst hx
    exact ⟨(k : ℝ) * ypow k 747, by have := (ypow_pos hk 747).le; positivity, Or.inr le_rfl,
      sig_coef_747 hk he⟩
  · refine ⟨(k : ℝ) * ypow k 498, by have := (ypow_pos hk 498).le; positivity, Or.inr ?_,
      sig_coef hk he⟩
    exact mul_le_mul_of_nonneg_left (ypow_anti hk h498) (Nat.cast_nonneg k)

/-- The significance threshold of every regime is at least `N^{-996}`. -/
lemma eStar_ge_996 (hk : 1 ≤ k) {pktExp : ℕ} {pkt : Fin k → ℝ} {e : ℝ}
    (he : (pkt = (fun _ => 0) ∧ ypow k 996 ≤ e) ∨ (pktExp = 747 ∧ ypow k 640 ≤ e) ∨
      ypow k 390 ≤ e) : ypow k 996 ≤ e := by
  rcases he with ⟨-, he⟩ | ⟨-, he⟩ | he
  · exact he
  · exact (ypow_anti hk (by norm_num)).trans he
  · exact (ypow_anti hk (by norm_num)).trans he

/-- `N^{-2000} (N^{84} + 2 N^{996}) ≤ 1`. -/
lemma bank_coef (hk : 1 ≤ k) : ypow k 2000 * ((ypow k 84)⁻¹ + 2 * (ypow k 996)⁻¹) ≤ 1 := by
  have h84 := ypow_pos hk 84
  have h996 := ypow_pos hk 996
  have e1 : ypow k 2000 = ypow k 84 * ypow k 1916 := ypow_add' k (by norm_num)
  have e2 : ypow k 2000 = ypow k 996 * ypow k 1004 := ypow_add' k (by norm_num)
  have h1 : ypow k 2000 * (ypow k 84)⁻¹ = ypow k 1916 := by
    rw [e1]; field_simp
  have h2 : ypow k 2000 * (ypow k 996)⁻¹ = ypow k 1004 := by
    rw [e2]; field_simp
  have h3 : ypow k 1916 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have h4 : ypow k 1004 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  rw [mul_add, h1, show ypow k 2000 * (2 * (ypow k 996)⁻¹) = 2 * (ypow k 2000 * (ypow k 996)⁻¹)
    by ring, h2]
  linarith

/-- **The bank bound of a significant chart, down to `e ≥ N^{-996}`.** If the effective value
`ev` of an inherited chart is at least `N^{-84}` of its physical value `P`, and the chart keeps a
share `e / 2` of `ev + c + R`, then `N^{-2000} (P + c) ≤ ev`. -/
lemma bank_of_share (hk : 1 ≤ k) {e ev P c R : ℝ} (he : ypow k 996 ≤ e) (hev : 0 ≤ ev)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hP : ypow k 84 * P ≤ ev) (hsh : e * (ev + c + R) ≤ 2 * ev) :
    ypow k 2000 * (P + c) ≤ ev := by
  have h84 := ypow_pos hk 84
  have h996 := ypow_pos hk 996
  have he0 : 0 < e := lt_of_lt_of_le h996 he
  have hP' : P ≤ (ypow k 84)⁻¹ * ev := by
    rw [inv_mul_eq_div, le_div_iff₀ h84]; linarith
  have hc' : c ≤ 2 * (ypow k 996)⁻¹ * ev := by
    have h1 : e * c ≤ 2 * ev := by nlinarith [mul_nonneg he0.le hev, mul_nonneg he0.le hR]
    have h2 : ypow k 996 * c ≤ 2 * ev := le_trans (mul_le_mul_of_nonneg_right he hc) h1
    have : c ≤ 2 * ev / ypow k 996 := by rw [le_div_iff₀ h996]; linarith
    rw [show 2 * (ypow k 996)⁻¹ * ev = 2 * ev / ypow k 996 by ring]; exact this
  have hcoef := bank_coef hk
  have h2000 := (ypow_pos hk 2000).le
  calc ypow k 2000 * (P + c) ≤ ypow k 2000 * ((ypow k 84)⁻¹ * ev + 2 * (ypow k 996)⁻¹ * ev) :=
        mul_le_mul_of_nonneg_left (by linarith) h2000
    _ = ypow k 2000 * ((ypow k 84)⁻¹ + 2 * (ypow k 996)⁻¹) * ev := by ring
    _ ≤ 1 * ev := mul_le_mul_of_nonneg_right hcoef hev
    _ = ev := one_mul ev

end Coef

section SigGen

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- **Close shares on a significant held chart cannot follow failed restorations, in every
precision regime.** As `sharesClose_sig_false`, with the packet bound at `N^{-pktExp}` and the
significance threshold `e_*` of the regime: `e_* ≥ N^{-996}` without packets, `e_* ≥ N^{-640}`
with the neutral packets at `N^{-747}`, or `e_* ≥ N^{-390}`. -/
theorem sharesClose_sig_false_gen (hc : RecutCtx C_w j₀ V inp r steps recut)
    {R_B : Finset (Fin k)} {pkt : Fin k → ℝ} {pr : ProbeInput k} {pktExp : ℕ}
    (h498 : 498 ≤ pktExp) (hpr : pr.ValidGen V inp r steps recut R_B pkt pktExp)
    {aux : Fin k → ℝ} (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ} {acct : EnclosedAccount k} {held : List (TK.WeightedSlot (Fin k))}
    {C : Option CakeSlot} {R : CakeSlot} {eS : ℝ}
    (heS : (pkt = (fun _ => 0) ∧ ypow k 996 ≤ eS) ∨ (pktExp = 747 ∧ ypow k 640 ≤ eS) ∨
      ypow k 390 ≤ eS)
    (hsem : F5Outcome.Sem C_w V inp (.sharesClose acct held C R))
    (hx : F5Extra V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r pr aux))
      (.sharesClose acct held C R))
    (hsig : ∃ i, eS * acct.effVal V inp i <
      TK.wslotEffVal (V (inp.reader i)) (mkF5Data inp r hk dst steps recut hP sR sS c0
        (demandOf r pr aux)).E) : False := by
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r pr aux)
  obtain ⟨G', xR, -, hacct, hheld, hC, hRR, hRdem⟩ := hx
  obtain ⟨-, -, hpos, hshare⟩ := hsem
  obtain ⟨t, ht⟩ := hc.last dst
  obtain ⟨hcovR, hheldR, -⟩ := hc.lastFacts dst ht
  have hE : d.E = OracleDenseHandOff.lastHeld t := recHeld_of ht
  have hpw : ((OracleDenseHandOff.lastHeld t).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet :=
    (List.pairwise_append.mp hcovR.rest_pw).1
  have he996 := eStar_ge_996 hk heS
  have hp996 := ypow_pos hk 996
  have heS0 : 0 < eS := lt_of_lt_of_le hp996 he996
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  set ev : Fin k → ℝ := fun a => TK.wslotEffVal (V (inp.reader a)) d.E with hev_def
  set U : Fin k → ℝ := fun a => acct.effVal V inp a with hU_def
  have hUeq : ∀ a, U a = ev a + inp.mval V a (optSet d.C) + inp.mval V a (d.anchor xR).toSet := by
    intro a; show acct.effVal V inp a = _; rw [hacct]; exact d.effVal_retAcct G' xR 0 0 0 a
  have hev0 : ∀ a, 0 ≤ ev a := fun a => by
    show 0 ≤ TK.wslotEffVal _ d.E; rw [hE]; exact held_effVal_nonneg hheldR hk _
  have hheldv : ∀ a, TK.wslotEffVal (V (inp.reader a)) held = ev a := by
    intro a; rw [hheld, effVal_zeroStat]
  obtain ⟨i, hi⟩ := hsig
  have hUi := hpos i
  have hgap : gGap k ≤ eS / 2 := by
    have : gGap k ≤ ypow k 996 / 2 := by
      unfold gGap
      have e : ypow k 19000 = ypow k 996 * ypow k 18004 := ypow_add' k (by norm_num)
      have h1 : ypow k 18004 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      rw [e]; nlinarith
    linarith
  have hshr : ∀ a, eS * U a ≤ 2 * ev a := by
    intro a
    have hUa := hpos a
    have h1 := (hshare a i).1
    rw [hheldv, hheldv] at h1
    have hi' : eS < ev i / U i := by rw [lt_div_iff₀ hUi]; exact hi
    have h2 : ev i / U i - ev a / U a < gGap k := by
      have := (abs_lt.mp h1).1; linarith
    have h3 : eS / 2 ≤ ev a / U a := by linarith
    rw [le_div_iff₀ hUa] at h3
    linarith
  have hevpos : ∀ a, 0 < ev a := by
    intro a
    have := hshr a
    have := mul_pos heS0 (hpos a)
    linarith
  obtain ⟨q, hq0, hqp, hcoef⟩ := sig_coef_gen hk h498 heS
  refine hpr.no_sig_keepFails dst t ht (fun a => ?_) (fun a => ?_) (fun a => ?_)
  · -- the bank bound
    have hc0' := mval_nonneg (V := V) (inp := inp) a (optSet d.C)
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hevE : ev a = TK.wslotEffVal (V (inp.reader a)) (OracleDenseHandOff.lastHeld t) := by
      show TK.wslotEffVal _ d.E = _; rw [hE]
    have hphys := held_effVal_ge hheldR (V (inp.reader a)) hpw
    rw [← hevE] at hphys
    have hsg := hshr a
    rw [hUeq] at hsg
    have := bank_of_share hk he996 (hev0 a) hc0' hR0 hphys hsg
    rw [← hevE]
    exact this
  · have := hevpos a
    show 0 < TK.wslotEffVal _ _
    rw [← hE]; exact this
  · have hc0' := mval_nonneg (V := V) (inp := inp) a (optSet d.C)
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hCC : layReserve r.st 0 = d.C := v2_layReserve hc.ready dst |>.symm
    have hp : pkt a ≤ q * inp.mval V a (optSet d.C) := by
      rcases hqp with h0 | hq
      · rw [h0]; exact mul_nonneg hq0 hc0'
      · have := hpr.pkt_le a
        rw [hCC] at this
        exact this.trans (mul_le_mul_of_nonneg_right hq hc0')
    have hKR : KtaxF k * demandOf r pr aux a ≤ inp.mval V a (d.anchor xR).toSet := by
      have := hRdem a; rw [hRR] at this; exact this
    have := sig_arith heS0 hKpos (le_demandOf_b r pr aux a) (le_demandOf_D r pr aux a) hKR hp
      hq0 hc0' hR0 (hUeq a) (hev0 a) (hshr a) hcoef
    show _ ≤ ypow k 100 * TK.wslotEffVal _ _
    rw [← hE]; exact this

end SigGen

section SpecGen

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- **The validity of the exits, in every precision regime.** The fields are those of
`SmallECallbacks.Valid`, except that the significance threshold `e_*` only has to reach the
threshold of the regime (`sig_coef_gen`): `N^{-996}` without packet errors, `N^{-640}` with the
neutral packets at `N^{-747}`, and `N^{-390}` otherwise. -/
structure _root_.LeanCubic.UpperBound.OracleDenseF5Recut.SmallECallbacks.ValidGen (C_w : ℝ)
    (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) {β : Type*}
    [DecidableEq β] (blk : Fin k → β) (r : PrelimV2Ready n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (R_B : Finset (Fin k)) (pkt : Fin k → ℝ) (pktExp : ℕ) (pr : ProbeInput k)
    (cb : SmallECallbacks n K k) : Prop where
  mode_t_pos : 0 < cb.mode_t
  eStar_ge : (pkt = (fun _ => 0) ∧ ypow k 996 ≤ cb.mode_eStar) ∨
    (pktExp = 747 ∧ ypow k 640 ≤ cb.mode_eStar) ∨ ypow k 390 ≤ cb.mode_eStar
  eStar_le : cb.mode_eStar ≤ 1
  aux_nonneg : ∀ i, 0 ≤ cb.aux_p i
  aux_le : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  aux_spec : ∀ D u, SmallECtx C_w j₀ V inp r steps recut R_B pkt pr cb D → AuxFundedSE cb D.cV u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runSmallEAux D u)
  pay_spec : ∀ D u, SmallECtx C_w j₀ V inp r steps recut R_B pkt pr cb D →
    (∀ u', ¬ AuxFundedSE cb D.cV u') → PayFundedSE r pr cb D.cV u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runSmallEPay D u)
  cal_spec : ∀ D, SmallECtx C_w j₀ V inp r steps recut R_B pkt pr cb D →
    (∀ u, ¬ AuxFundedSE cb D.cV u) → (∀ u, ¬ PayFundedSE r pr cb D.cV u) →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runSmallECalibrated D)

/-- The old validity is the general one at the threshold `N^{-390}`. -/
theorem _root_.LeanCubic.UpperBound.OracleDenseF5Recut.SmallECallbacks.Valid.toGen
    {β : Type*} [DecidableEq β] {blk : Fin k → β} {R_B : Finset (Fin k)} {pkt : Fin k → ℝ}
    {pr : ProbeInput k} {cb : SmallECallbacks n K k}
    (h : cb.Valid C_w j₀ V inp blk r steps recut R_B pkt pr) (pktExp : ℕ) :
    cb.ValidGen C_w j₀ V inp blk r steps recut R_B pkt pktExp pr :=
  ⟨h.mode_t_pos, Or.inr (Or.inr h.eStar_ge), h.eStar_le, h.aux_nonneg, h.aux_le, h.aux_spec,
    h.pay_spec, h.cal_spec⟩

/-- **The hand-off of Section F.5 on the recut grants, in every precision regime.** As
`runDenseF5Recut_spec`, with the packet bound at `N^{-pktExp}` (`pktExp ≥ 498`) and the exits
valid at the significance threshold of the regime. -/
theorem runDenseF5Recut_spec_gen {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hCw : C_w_f5_recut ≤ C_w) (hc : RecutCtx C_w j₀ V inp r steps recut)
    (hElen : ∀ a, ∀ t ∈ steps a, ∀ acct kind, t.out = .earlyDivision acct kind →
      acct.E.length ≤ divSlotCap K (inp.j + 1))
    {R_B : Finset (Fin k)} {pkt : Fin k → ℝ} {pr : ProbeInput k} {pktExp : ℕ}
    (h498 : 498 ≤ pktExp) (hpr : pr.ValidGen V inp r steps recut R_B pkt pktExp)
    {cb : SmallECallbacks n K k}
    (hcb : cb.ValidGen C_w j₀ V inp blk r steps recut R_B pkt pktExp pr)
    (hfrag : F5FragOK C_w V inp blk r steps recut cb.dst) :
    SpecDep V (fun out q => (q : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runDenseF5Recut inp r steps pr cb recut) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hdense := hc.dense
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hpr' : pr.Valid V inp r steps recut R_B pkt := hpr.toValid hk h498
  have hCw0 : 0 ≤ C_w := le_trans C_w_f5_recut_pos.le hCw
  have hP := shellByPos_part hr hk cb.dst
  unfold runDenseF5Recut
  rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hP)]
  set dst := cb.dst with hdst
  have hH₁ := recHeld_length_le hc hElen dst
  have hH₂ := recHeld_length_le hc hElen dst.rev
  refine (SpecDep.of_spec (readRestore_spec V inp ((recHeld (steps dst)).map TK.WeightedSlot.slot)
    (layReserve r.st dst) (fun _ => []) (P := 0) (fun _ => le_refl _))).bind
    fun oR m₁ ⟨hoR, hm₁⟩ => ?_
  refine (SpecDep.of_spec (readRestore_spec V inp
    ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot) (layReserve r.st dst.rev) (fun _ => [])
    (P := 0) (fun _ => le_refl _))).bind fun oS m₂ ⟨hoS, hm₂⟩ => ?_
  set sR := obsEV inp (recHeld (steps dst)) oR with hsR_def
  set sS := obsEV inp (recHeld (steps dst.rev)) oS with hsS_def
  set c0 : Fin k → ℝ := fun a => oR.fC (inp.reader a) with hc0_def
  have hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)) :=
    fun a => obsEV_eq hoR a
  have hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)) :=
    fun a => obsEV_eq hoS a
  have hc0 : ∀ a, c0 a = inp.mval V a (optSet (layReserve r.st dst)) := fun a => hoR.2.1 a
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r pr cb.aux_p) with hd_def
  have hF : F5Hyp V inp d := mkF5Data_hyp hc hpr' hcb.aux_le hk dst hP hsR hsS hc0
  have hplan : PlanSound V inp d (fun _ => none) := by
    intro _ _ _ _ _ pl hpl; cases hpl
  have hboth := OracleDenseNarrowPay.spec_and
    (runF5SettleOrDivide_spec' C_w hCw0 hF hinp hdense hplan) (runF5_extra_spec hF hinp)
  refine (SpecDep.of_spec hboth).bind fun o m₃ ⟨⟨hosem, hoext⟩, hm₃⟩ => ?_
  have hlenE : d.E.length ≤ divSlotCap K (inp.j + 1) + 3 := hH₁
  have hlenEs : d.srcE.length ≤ divSlotCap K (inp.j + 1) + 3 := hH₂
  have hlenC : ∀ a, (layReserve r.st a).toList.length ≤ 1 := by
    intro a; cases layReserve r.st a <;> simp
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((m₁ + (m₂ + (m₃ + (m₄ + m₅))) : ℕ) : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j :=
    fun m₄ m₅ h4 h5 => f5Recut_cost_le hCw hinp hdense (by simpa using hH₁) (by simpa using hH₂)
      hm₁ hm₂ hm₃ h4 h5
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  cases o with
  | done out =>
      dsimp only
      refine .pure ⟨?_, hosem, hfrag hk hP sR sS c0 _ out hoext hosem, fun acct kind hout => ?_⟩
      · have := hcost 0 0 (Nat.zero_le _) (by simp; positivity)
        simpa using this
      · have h := doneShape_Elen hoext hlenE hlenEs (hlenC dst) (hlenC dst.rev) acct kind hout
        exact h.trans (divSlotCap_add_six hdense)
  | smallCrops acct held crops =>
      exact (smallCrops_false hc hpr' hk dst hP hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      unfold smallEStage
      refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₄ ⟨hfR, hm₄⟩ => ?_
      obtain ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ := hoext
      have hU : ∀ i, acct.effVal V inp i = d.sRec i + c0 i + fR (inp.reader i) := by
        intro i
        rw [hacct, d.effVal_retAcct G' xR 0 0 0 i, hF.sRec i, hfR i, hRR, hc0 i]
        rfl
      have hctx : ∀ (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
          cb.mode_eStar * acct.effVal V inp i),
          SmallECtx C_w j₀ V inp r steps recut R_B pkt pr cb
            ⟨d, acct, held, C, R, c0, fun a => fR (inp.reader a)⟩ := fun hsmall =>
        { ctx := hc
          probe := hpr'
          hyp := hF
          data := ⟨hk, hP, sR, sS, rfl⟩
          sem := hosem
          extra := ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩
          cV_eq := fun a => by
            show c0 a = inp.mval V a (optSet C)
            rw [hc0 a, hC]; rfl
          RV_eq := hfR
          smallE := hsmall }
      split_ifs with hsig hAux hPay
      · exfalso
        obtain ⟨i, hi⟩ := hsig
        refine sharesClose_sig_false_gen hc h498 hpr hk dst hP hcb.eStar_ge hosem
          ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ ⟨i, ?_⟩
        rw [hU i, ← hF.sRec i]
        exact hi
      · push Not at hsig
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        exact (hcb.aux_spec _ _ (hctx hsmall) hAux.choose_spec).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · push Not at hsig
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        push Not at hAux
        exact (hcb.pay_spec _ _ (hctx hsmall) hAux hPay.choose_spec).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · push Not at hsig
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        push Not at hAux hPay
        exact (hcb.cal_spec _ (hctx hsmall) hAux hPay).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩

/-- **The hand-off in every precision regime, with the fragmentation discharged.** -/
theorem runDenseF5Recut_spec_gen_full {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hCw : C_w_f5_recut ≤ C_w) (hc : RecutCtx C_w j₀ V inp r steps recut)
    (hch : ChildrenOK C_w j₀ V inp blk r.st steps)
    (hrok : ∀ a, RecutOK V r.st blk a (steps a) (recut a))
    (hco : ∀ a x y, inp.reader x = inp.reader y →
      (r.st.layout a).child.reader x = (r.st.layout a).child.reader y)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    {R_B : Finset (Fin k)} {pkt : Fin k → ℝ} {pr : ProbeInput k} {pktExp : ℕ}
    (h498 : 498 ≤ pktExp) (hpr : pr.ValidGen V inp r steps recut R_B pkt pktExp)
    {cb : SmallECallbacks n K k}
    (hcb : cb.ValidGen C_w j₀ V inp blk r steps recut R_B pkt pktExp pr) :
    SpecDep V (fun out q => (q : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runDenseF5Recut inp r steps pr cb recut) :=
  runDenseF5Recut_spec_gen hCw hc hch.Elen h498 hpr hcb
    (f5FragOK_of hc hch hrok hco hB hcontig cb.dst)

end SpecGen

/-! ## Part 2: The walk pigeonhole on the link graph -/

section Pigeonhole

variable {n K k : ℕ}

/-- **Along a walk, the difference of `z` between the ends is at most the length times one
step.** -/
lemma walk_step_bound {G : SimpleGraph (Fin k)} (z : Fin k → ℝ) {u v : Fin k}
    (w : G.Walk u v) :
    ∃ x y, (x = y ∨ G.Adj x y) ∧ |z u - z v| ≤ w.length * |z x - z y| := by
  induction w with
  | @nil a => exact ⟨a, a, Or.inl rfl, by simp⟩
  | @cons a b c hab w ih =>
      obtain ⟨x, y, hxy, hle⟩ := ih
      have htri := abs_sub_le (z a) (z b) (z c)
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      have hL : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
      by_cases hm : |z a - z b| ≤ |z x - z y|
      · refine ⟨x, y, hxy, ?_⟩
        nlinarith [abs_nonneg (z x - z y)]
      · push Not at hm
        refine ⟨a, b, Or.inr hab, ?_⟩
        have : (w.length : ℝ) * |z x - z y| ≤ w.length * |z a - z b| :=
          mul_le_mul_of_nonneg_left hm.le hL
        nlinarith

variable {inp : EnclosedLevelInput n K k}

/-- In the heavy graph, a buyer that reaches a different buyer has a heavy title in its
component. -/
lemma exists_heavy_title_of_reach {d : ℕ} {x y : Fin k} (hxy : x ≠ y)
    (h : (GlobalComplexity.heavyGraph inp.G d).Reachable (Sum.inl x) (Sum.inl y)) :
    ∃ l, (x, l) ∈ inp.G.edges ∧ d ≤ inp.G.titleDeg l := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => exact absurd rfl hxy
  | @cons _ v _ hadj _ =>
      rcases v with i | l
      · exact absurd hadj GlobalComplexity.heavyGraph_not_adj_inl_inl
      · exact ⟨l, GlobalComplexity.heavyGraph_adj_inl_inr.mp hadj⟩

/-- **A retained heavy component through a buyer of a retained component.** If `x` lies in a
retained heavy component at level `j` and reaches another buyer `y` in the heavy graph, then the
component of `x` is a retained heavy component at the integer retention cutoff, and it contains
`x` and `y`. -/
theorem retained_component_of_link {x y : Fin k} (hxy : x ≠ y)
    (hret : OracleDensePrelim.InRetained inp x)
    (hreach : (GlobalComplexity.heavyGraph inp.G (OracleDensePrelim.dLev inp)).Reachable
      (Sum.inl x) (Sum.inl y)) :
    ∃ R_B R_T, inp.G.IsRetainedHeavyComponent (GlobalComplexity.cutoffD K inp.j)
      (OracleDensePropBridge.retCutNat K inp.j) R_B R_T ∧ x ∈ R_B ∧ y ∈ R_B := by
  classical
  set d := GlobalComplexity.cutoffD K inp.j with hd
  have hdL : OracleDensePrelim.dLev inp = d := rfl
  rw [hdL] at hreach
  set HG := GlobalComplexity.heavyGraph inp.G d
  set R_B : Finset (Fin k) := Finset.univ.filter fun i => HG.Reachable (Sum.inl i) (Sum.inl x)
  set R_T : Finset (Fin k) := Finset.univ.filter fun l =>
    l ∈ inp.G.heavyTitles d ∧ HG.Reachable (Sum.inr l) (Sum.inl x)
  obtain ⟨l, hl, hlh⟩ := exists_heavy_title_of_reach hxy hreach
  have hadj : HG.Adj (Sum.inl x) (Sum.inr l) := GlobalComplexity.heavyGraph_adj_inl_inr.mpr ⟨hl, hlh⟩
  have hcomp : inp.G.IsHeavyComponent d R_B R_T := by
    rw [OracleDensePropBridge.isHeavyComponent_iff_reach]
    refine ⟨⟨l, ?_⟩, ?_, Sum.inl x, fun i => ?_, fun l' => ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (BipOpenGraph.mem_heavyTitles).mpr hlh, hadj.reachable.symm⟩
    · intro l' hl'
      exact (Finset.mem_filter.mp hl').2.1
    · simp [R_B, HG]
    · simp [R_T, HG]
  obtain ⟨i, hi, hθ⟩ := hret
  refine ⟨R_B, R_T, ⟨hcomp, i, ?_, ?_⟩, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩
  · rw [OracleDensePropBridge.card_heavyFilter_eq]
    unfold OracleDensePropBridge.retCutNat
    exact_mod_cast hθ
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach.symm⟩

/-- **The walk pigeonhole on the link graph.** Let `z` be constant on the incoming classes. If
`u` reaches `v` in the link graph and `z u ≠ z v`, then some retained heavy component (at the
heavy cutoff `d_j` and the integer retention cutoff) contains two rows `x, y` with
`|z u - z v| ≤ k |z x - z y|`. Indeed, a shortest walk from `u` to `v` has fewer than `k` steps,
so one step changes `z` by at least `|z u - z v| / k`. Its ends lie in different classes, so
they are linked through a retained heavy component. -/
theorem exists_retained_heavy_pair (z : Fin k → ℝ)
    (hz : ∀ x y, inp.cls x = inp.cls y → z x = z y) {u v : Fin k}
    (hreach : (OracleDensePrelim.linkGraph inp).Reachable u v) (hne : z u ≠ z v) :
    ∃ R_B R_T, inp.G.IsRetainedHeavyComponent (GlobalComplexity.cutoffD K inp.j)
      (OracleDensePropBridge.retCutNat K inp.j) R_B R_T ∧
      ∃ x ∈ R_B, ∃ y ∈ R_B, |z u - z v| ≤ (k : ℝ) * |z x - z y| := by
  classical
  obtain ⟨w⟩ := hreach
  set p := w.toPath
  have hlen : p.1.length < k := by
    have := p.2.length_lt
    simpa using this
  obtain ⟨x, y, hxy, hle⟩ := walk_step_bound z p.1
  have hpos : 0 < |z u - z v| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hle' : |z u - z v| ≤ (k : ℝ) * |z x - z y| := by
    have hl : (p.1.length : ℝ) ≤ k := by exact_mod_cast hlen.le
    exact hle.trans (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
  have hxy0 : 0 < |z x - z y| := by
    by_contra h0
    push Not at h0
    have : (k : ℝ) * |z x - z y| ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h0
    linarith
  have hzne : z x ≠ z y := fun h => by rw [h, sub_self, abs_zero] at hxy0; exact lt_irrefl 0 hxy0
  have hadj : (OracleDensePrelim.linkGraph inp).Adj x y := by
    rcases hxy with h | h
    · exact absurd (by rw [h]) hzne
    · exact h
  have hcls : inp.cls x ≠ inp.cls y := fun h => hzne (hz x y h)
  obtain ⟨hne', hlink⟩ := (SimpleGraph.fromRel_adj _ x y).mp hadj
  rcases hlink with h | h
  · rcases h with h | ⟨hr, hre⟩
    · exact absurd h hcls
    · obtain ⟨R_B, R_T, hR, hx, hy⟩ := retained_component_of_link hne' hr hre
      exact ⟨R_B, R_T, hR, x, hx, y, hy, hle'⟩
  · rcases h with h | ⟨hr, hre⟩
    · exact absurd h.symm hcls
    · obtain ⟨R_B, R_T, hR, hy, hx⟩ := retained_component_of_link (Ne.symm hne') hr hre
      exact ⟨R_B, R_T, hR, x, hx, y, hy, hle'⟩

/-- **How a witness reaches its row**: through the link graph (the probe on the root reader), or
inside one retained heavy component (the low and high windows of Appendix E). -/
def WitReachable (inp : EnclosedLevelInput n K k) (u : Fin k) (w : SignedRecutWit k) : Prop :=
  (OracleDensePrelim.linkGraph inp).Reachable u w.r_other ∨
    ∃ R_B R_T, inp.G.IsRetainedHeavyComponent (GlobalComplexity.cutoffD K inp.j)
      (OracleDensePropBridge.retCutNat K inp.j) R_B R_T ∧ u ∈ R_B ∧ w.r_other ∈ R_B

/-- **A signed range in a retained heavy component.** If `z` is constant on the incoming
classes, a witness reaches its row, and `z` differs at the row and at the witness's other row,
then some retained heavy component holds two rows whose values of `z` rise by at least
`|z u - z r_other| / k`. -/
theorem exists_range_of_witReachable (z : Fin k → ℝ)
    (hz : ∀ x y, inp.cls x = inp.cls y → z x = z y) {u : Fin k} {w : SignedRecutWit k}
    (hw : WitReachable inp u w) (hne : z u ≠ z w.r_other) :
    ∃ R_B R_T, inp.G.IsRetainedHeavyComponent (GlobalComplexity.cutoffD K inp.j)
      (OracleDensePropBridge.retCutNat K inp.j) R_B R_T ∧
      ∃ i₁ ∈ R_B, ∃ i₂ ∈ R_B, |z u - z w.r_other| / k ≤ z i₂ - z i₁ := by
  have hk : (0 : ℝ) < k := by
    have : 0 < k := Fin.pos u
    exact_mod_cast this
  have key : ∀ R_B R_T, inp.G.IsRetainedHeavyComponent (GlobalComplexity.cutoffD K inp.j)
      (OracleDensePropBridge.retCutNat K inp.j) R_B R_T → ∀ x ∈ R_B, ∀ y ∈ R_B,
      |z u - z w.r_other| ≤ (k : ℝ) * |z x - z y| →
      ∃ R_B R_T, inp.G.IsRetainedHeavyComponent (GlobalComplexity.cutoffD K inp.j)
        (OracleDensePropBridge.retCutNat K inp.j) R_B R_T ∧
        ∃ i₁ ∈ R_B, ∃ i₂ ∈ R_B, |z u - z w.r_other| / k ≤ z i₂ - z i₁ := by
    intro R_B R_T hR x hx y hy hle
    have hdiv : |z u - z w.r_other| / k ≤ |z x - z y| := by
      rw [div_le_iff₀ hk]; linarith
    rcases le_total (z y) (z x) with h | h
    · refine ⟨R_B, R_T, hR, y, hy, x, hx, ?_⟩
      rwa [abs_of_nonneg (show (0 : ℝ) ≤ z x - z y by linarith)] at hdiv
    · refine ⟨R_B, R_T, hR, x, hx, y, hy, ?_⟩
      rwa [abs_of_nonpos (show z x - z y ≤ 0 by linarith), neg_sub] at hdiv
  rcases hw with hreach | ⟨R_B, R_T, hR, hu, ho⟩
  · obtain ⟨R_B, R_T, hR, x, hx, y, hy, hle⟩ := exists_retained_heavy_pair z hz hreach hne
    exact key R_B R_T hR x hx y hy hle
  · refine key R_B R_T hR u hu w.r_other ho ?_
    have h1 : (1 : ℝ) ≤ k := by
      have : 1 ≤ k := Fin.pos u
      exact_mod_cast this
    nlinarith [abs_nonneg (z u - z w.r_other)]

end Pigeonhole

/-! ## Part 3: The two-step anchor marking

`runF5SettleOrDivide` marks the anchor host and then runs the rest of Section F.5 on the marks.
We split it at the marks (`runF5FromMarks`), so that a caller can mark the anchor host first,
read the attaining row `u`, and only then choose the retained layout. The marks are passed on, so
no cut query is asked twice. Along the rest of the stage, close shares come with the anchor that
ends at the attainer's mark (`AnchorEnd`), whose value in the attaining row is exactly the funded
demand (`anchor_facts`). -/

section FromMarks

open Classical

variable {n K k : ℕ}

/-- **The Section F.5 stage once the anchor marks are known**: the body of
`runF5SettleOrDivide` after `markAnchor`. -/
noncomputable def runF5FromMarks (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (plan : Rebalanced k → Option (PayPlan k)) (marks : Fin k → ℝ) : RWTree n (F5Outcome k) :=
  (TK.evalSlotListOnFinset [d.anchor (marks (anchorTop d marks))] (readerSet inp)).bind fun fR =>
    if ∃ a, 0 < d.demand a then
      (readSlotIn (inp.reader (anchorTop d marks)) inp.W_slot).bind fun Wu =>
        (runFin k fun t => readSlotIn (inp.reader (anchorTop d marks)) (d.shellGrants t)).bind
          fun sh =>
            if hbad : ∃ t : Fin k, 0 < t.val ∧ sh t < Fm k * Wu / (4 * k) then
              .pure (.done (.discrepancy (d.shellGrants hbad.choose) (anchorTop d marks) inp.r_ref))
            else
              (TK.withdrawAnchorMemo d.hk (rawBank inp) inp.G d.titleOrder d.shell d.shellGrants
                  d.hPart (anchorTop d marks) (fun a => fR (inp.reader a)) d.c0 (θf k)).bind fun o =>
                match o with
                | .failed _ Q w i =>
                    cropStage inp d (marks (anchorTop d marks)) (fun a => fR (inp.reader a))
                      (anchorTop d marks) i Q w
                | .passed G' =>
                    shareStage inp d plan G' (marks (anchorTop d marks)) (fun a => fR (inp.reader a))
    else shareStage inp d plan d.shellGrants (marks (anchorTop d marks)) (fun a => fR (inp.reader a))

/-- `runF5SettleOrDivide` is the marking followed by the rest of the stage. -/
lemma runF5SettleOrDivide_eq (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (plan : Rebalanced k → Option (PayPlan k)) :
    runF5SettleOrDivide inp d plan = (markAnchor inp d).bind (runF5FromMarks inp d plan) := rfl

/-- Close shares come with the anchor `R₀`. -/
def AnchorEnd (R₀ : CakeSlot) : F5Outcome k → Prop
  | .sharesClose _ _ _ R => R = R₀
  | _ => True

/-- The crop stage never returns close shares. -/
lemma leaves_cropStage (inp : EnclosedLevelInput n K k) (d : F5Data k) (R₀ : CakeSlot) (xR : ℝ)
    (RV : Fin k → ℝ) (u i : Fin k) (Q : CakeSlot) (w : ℝ) :
    OracleDenseNarrowPay.Leaves (AnchorEnd R₀) (cropStage inp d xR RV u i Q w) := by
  unfold cropStage
  refine (OracleDenseNarrowPay.Leaves.triv _).bind fun fQ _ =>
    (OracleDenseNarrowPay.Leaves.triv _).map fun fC _ => ?_
  split_ifs with hA
  · unfold cropDecide
    dsimp only
    split_ifs <;> trivial
  · trivial

/-- Without a payment plan, the share stage returns close shares only with the anchor
`d.anchor xR`. -/
lemma leaves_shareStage (inp : EnclosedLevelInput n K k) (d : F5Data k) (G' : Fin k → CakeSlot)
    (xR : ℝ) (RV : Fin k → ℝ) :
    OracleDenseNarrowPay.Leaves (AnchorEnd (d.anchor xR))
      (shareStage inp d (fun _ => none) G' xR RV) := by
  unfold shareStage
  refine (OracleDenseNarrowPay.Leaves.triv _).bind fun fC _ => ?_
  dsimp only
  split_ifs
  · exact .pure trivial
  · exact .pure trivial
  · exact .pure trivial
  · exact .pure trivial
  · exact .pure trivial
  · exact (OracleDenseNarrowPay.Leaves.triv _).bind fun _ _ => .pure rfl
  · exact .pure rfl

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k} {j₀ : ℕ}

/-- **The rest of the Section F.5 stage, from given marks.** For marks that `markAnchor` may
return, without a payment plan, it asks at most `16 k + 4 |activeEdges| + 4` queries, and every
outcome meets `F5Outcome.Sem`, `F5Extra`, and comes with the anchor ending at the attainer's mark. -/
theorem runF5FromMarks_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (h : F5Hyp V inp d)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {marks : Fin k → ℝ} (hm : ∀ a, MarkOK V inp d a (marks a)) :
    RWTree.Spec V (fun o => F5Outcome.Sem C_w V inp o ∧ F5Extra V inp d o ∧
        AnchorEnd (d.anchor (marks (anchorTop d marks))) o)
      (16 * k + 4 * inp.activeEdges.card + 4) (runF5FromMarks inp d (fun _ => none) marks) := by
  classical
  have hk := d.hk
  have hplan : PlanSound V inp d (fun _ => none) := by
    intro _ _ _ _ _ pl hpl; cases hpl
  set act := inp.activeEdges.card
  set Bshare := k + ((k + act) + (8 * k + act + 3)) with hBshare
  set Bc4 := 2 * (k + act) + 2 * k with hBc4
  have hfinal : k + (1 + (k + (Bc4 + Bshare))) ≤ 16 * k + 4 * act + 4 := by omega
  refine RWTree.Spec.mono_budget ?_ hfinal
  unfold runF5FromMarks
  obtain ⟨hdem, hupos, hnone⟩ := anchor_facts h hm
  set u := anchorTop d marks with hu_def
  set xR := marks u with hxR_def
  refine (readSlot_spec V inp (d.anchor xR)).bind fun fR hfR => ?_
  have hRV : ∀ a, (fun a => fR (inp.reader a)) a = inp.mval V a (d.anchor xR).toSet := hfR
  have hshare : ∀ {G' : Fin k → CakeSlot}, RebalOK V inp d G' xR →
      IsConsecutiveShellPartition d.hk d.shell G' →
      RWTree.Spec V (fun o => F5Outcome.Sem C_w V inp o ∧ F5Extra V inp d o ∧
        AnchorEnd (d.anchor xR) o) Bshare
        (shareStage inp d (fun _ => none) G' xR (fun a => fR (inp.reader a))) := by
    intro G' hreb hpart
    have h1 := OracleDenseNarrowPay.spec_and (shareStage_spec C_w hCw h hinp hdense hplan hreb hdem hRV)
      (shareStage_extra (RV := fun a => fR (inp.reader a)) hpart hdem)
    exact (OracleDenseNarrowPay.spec_and_leaves h1 (leaves_shareStage inp d G' xR _)).mono_post
      fun o ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
  split_ifs with hex
  · obtain ⟨hdu, hRu⟩ := hupos hex
    refine (readSlotIn_spec V (inp.reader u) inp.W_slot).bind fun Wu hWu => ?_
    have hrun := spec_runFin (V := V) k
      (fun t x => x = (V (inp.reader u)).val (d.shellGrants t).toSet) (fun _ => 1)
      (fun t => readSlotIn (inp.reader u) (d.shellGrants t))
      (fun t => readSlotIn_spec V (inp.reader u) (d.shellGrants t))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hrun
    refine hrun.bind fun sh hsh => ?_
    have hWpos : 0 < Wu := by rw [hWu]; exact hinp.mval_pos u
    split_ifs with hbad
    · -- an insufficient shell grant separates `u` from the reference buyer
      refine RWTree.Spec.pure ⟨?_, Or.inl ⟨_, _, _, rfl⟩, trivial⟩
      set t := hbad.choose
      obtain ⟨htpos, htlt⟩ := hbad.choose_spec
      have hsub : (d.shellGrants t).toSet ⊆ inp.W_slot.toSet := by
        have h1 := h.cover.grant_subset (d.titleOrder t)
        refine Set.Subset.trans ?_ h1
        simp only [F5Data.retGrants, TK.slotListSet_append, F5Data.shellPart,
          Equiv.symm_apply_apply, TK.slotListSet_cons]
        exact Set.subset_union_of_subset_left Set.subset_union_left _
      refine ⟨hsub, ?_⟩
      have hvW := hinp.vW_pos
      have href : inp.mval V inp.r_ref (d.shellGrants t).toSet /
          inp.mval V inp.r_ref inp.W_slot.toSet = Fm k / k := by
        rw [h.shell_ref t, ← hinp.vW_eq_mval]; field_simp
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hush : inp.mval V u (d.shellGrants t).toSet / inp.mval V u inp.W_slot.toSet <
          Fm k / (4 * k) := by
        have e1 : inp.mval V u (d.shellGrants t).toSet = sh t := (hsh t).symm
        have e2 : inp.mval V u inp.W_slot.toSet = Wu := hWu.symm
        rw [e1, e2, div_lt_iff₀ hWpos]
        calc sh t < Fm k * Wu / (4 * k) := htlt
          _ = Fm k / (4 * k) * Wu := by ring
      have hush0 : 0 ≤ inp.mval V u (d.shellGrants t).toSet / inp.mval V u inp.W_slot.toSet :=
        div_nonneg (mval_nonneg _ _) (hinp.mval_pos u).le
      have hFk : 0 < Fm k / k := div_pos (Fm_pos hk) hk0
      have hd := disc_le_shell hk
      rw [href, abs_sub_comm, abs_of_pos (by
        have : Fm k / (4 * k) ≤ Fm k / k := by
          apply div_le_div_of_nonneg_left (Fm_pos hk).le hk0 (by linarith)
        linarith)]
      have : Fm k / (4 * k) = 1 / 4 * (Fm k / k) := by field_simp
      linarith
    · -- Lemma C.4 on the frozen entrance graph
      push Not at hbad
      have hF : 0 < Fm k * Wu := mul_pos (Fm_pos hk) hWpos
      have hvalR : ∀ i, (fun a => fR (inp.reader a)) i =
          (rawBank inp).normVal V i (d.anchor xR).toSet := by
        intro i; rw [rawBank_normVal]; exact hRV i
      have hRu_pos : 0 < (rawBank inp).normVal V u (d.anchor xR).toSet := by
        rw [rawBank_normVal, hRu]; exact mul_pos h.Ktax_pos hdu
      have hRu_le : (rawBank inp).normVal V u (d.anchor xR).toSet ≤ Fm k * Wu / (100 * k) := by
        rw [rawBank_normVal, hRu, hWu]; exact h.demand_fit u
      have hShell : ∀ t : Fin k, 0 < t.val →
          Fm k * Wu / (4 * k) ≤ (rawBank inp).normVal V u (d.shellGrants t).toSet := by
        intro t ht
        rw [rawBank_normVal]
        have := hbad t ht
        rw [hsh t] at this
        exact this
      have hDisj : Disjoint (d.anchor xR).toSet d.shell.toSet :=
        h.anchor_shell.mono_left (d.anchorHost.prefixAt_subset _)
      have hc4 := TK.withdrawAnchorMemo_spec d.hk (rawBank inp) V inp.G d.titleOrder d.shell
        d.shellGrants d.hPart hDisj hF hvalR hRu_pos hRu_le hShell h.c0_nonneg (θf_pos hk)
        (θf_le_third hk)
      have hbudget : 2 * (∑ l, ((inp.G.readers l).image (rawBank inp).buyerIdx).card) + 2 * k ≤
          Bc4 := by
        have := sum_image_readers_le inp (G := inp.G) subset_rfl
        change 2 * (∑ l, ((inp.G.readers l).image inp.reader).card) + 2 * k ≤ _
        omega
      refine (hc4.mono_budget hbudget).bind fun o ho => ?_
      cases o with
      | failed t Q w i =>
          obtain ⟨-, hQt, -, -, hw0, hw1, -, hQu, hQpos, -, hCact⟩ := ho
          have hQsub : Q.toSet ⊆ d.shell.toSet := hQt.trans (d.hPart.subset_shell t)
          have hci : (rawBank inp).normVal V i (optSet d.srcC) ≤ d.c0 i := by
            rw [rawBank_normVal]; exact h.src_c0 i
          obtain ⟨-, -, -, -, -, -, -, hi⟩ := hCact _ hci
          simp only [rawBank_normVal] at hQu hQpos hi
          have h1 := OracleDenseNarrowPay.spec_and
            (cropStage_spec C_w h hinp hRV hdem hQsub ⟨hw0, hw1⟩ hQu hQpos hi)
            (cropStage_extra h hRV hdem hQsub hQpos)
          exact ((OracleDenseNarrowPay.spec_and_leaves h1
            (leaves_cropStage inp d (d.anchor xR) xR _ u i Q w)).mono_post
              fun o ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩).mono_budget (by omega)
      | passed G' =>
          obtain ⟨hpart, -, hpair⟩ := ho
          have hreb : RebalOK V inp d G' xR := by
            refine ⟨hpart, fun a l₁ l₂ h1 h2 => ?_⟩
            have := hpair (fun _ _ => 0) a l₁ l₂ h1 h2
            simp only [rawBank_normVal] at this
            rw [abs_le] at this ⊢
            constructor <;> linarith [this.1, this.2]
          exact hshare hreb hpart
  · -- no demand: the anchor is empty and the shells stay
    have hx : xR = d.anchorHost.leftEnd := hnone hex
    have hreb : RebalOK V inp d d.shellGrants xR := by rw [hx]; exact rebal_empty h
    exact (hshare hreb d.hPart).mono_budget (by omega)

end FromMarks

section TwoStep

open Classical

variable {n K k : ℕ}

/-- **The retained layout for an attaining row `u`**: the layout opposite to `u`'s witness when
`u`'s funded demand is its signed transfer demand, and `dflt` otherwise. -/
noncomputable def chooseDst (r : PrelimV2Ready n K k) (pr : ProbeInput k) (aux : Fin k → ℝ)
    (dflt : Fin 2) (u : Fin k) : Fin 2 :=
  match pr.wit u with
  | some w => if pr.D_tr u = demandOf r pr aux u then w.lay.rev else dflt
  | none => dflt

lemma chooseDst_wit {r : PrelimV2Ready n K k} {pr : ProbeInput k} {aux : Fin k → ℝ}
    {dflt : Fin 2} {u : Fin k} {w : SignedRecutWit k} (hw : pr.wit u = some w)
    (hD : pr.D_tr u = demandOf r pr aux u) : chooseDst r pr aux dflt u = w.lay.rev := by
  unfold chooseDst; rw [hw]; simp [hD]

/-- The audit data with retained layout `dst`, from the readings `o` of both layouts. -/
noncomputable def twoData (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (hk : 1 ≤ k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (pr : ProbeInput k) (aux : Fin k → ℝ) (o : Fin 2 → RestoreObs n k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)) :
    F5Data k :=
  mkF5Data inp r hk dst steps recut hP (obsEV inp (recHeld (steps dst)) (o dst))
    (obsEV inp (recHeld (steps dst.rev)) (o dst.rev)) (fun a => (o dst).fC (inp.reader a))
    (demandOf r pr aux)

/-- The exits of `cb` with the retained layout `dst`. -/
def withDst (cb : SmallECallbacks n K k) (dst : Fin 2) : SmallECallbacks n K k :=
  { cb with dst := dst }

/-- The retained layout that the two-step marking chooses: the one for the attaining row of the
marks. -/
noncomputable def twoDst (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (hk : 1 ≤ k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (pr : ProbeInput k) (cb : SmallECallbacks n K k) (o : Fin 2 → RestoreObs n k)
    (hP₀ : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI cb.dst)))
      (shellByPos inp r.st cb.dst)) (marks : Fin k → ℝ) : Fin 2 :=
  chooseDst r pr cb.aux_p cb.dst (anchorTop (twoData inp r hk steps recut pr cb.aux_p o cb.dst hP₀) marks)

/-- **Section F.5 on the recut grants with the two-step anchor marking.** Read both layouts, mark
the anchor host for the demands, choose the retained layout for the attaining row
(`chooseDst`), and run the rest of Section F.5 on the same marks. After close shares on a small
held chart, the exits are those of `cb`, with the chosen retained layout. -/
noncomputable def runDenseF5RecutTwoStep (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (steps : Fin 2 → List (ChildStep n K k)) (pr : ProbeInput k)
    (cb : SmallECallbacks n K k) (recut : Fin 2 → Fin k → List CakeSlot) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 1 ≤ k then
    if hP₀ : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI cb.dst)))
        (shellByPos inp r.st cb.dst) then
      (readRestore inp ((recHeld (steps 0)).map TK.WeightedSlot.slot) (layReserve r.st 0)
          (fun _ => [])).bind fun o₀ =>
      (readRestore inp ((recHeld (steps 1)).map TK.WeightedSlot.slot) (layReserve r.st 1)
          (fun _ => [])).bind fun o₁ =>
      (markAnchor inp (twoData inp r hk steps recut pr cb.aux_p ![o₀, o₁] cb.dst hP₀)).bind
        fun marks =>
        if hP : IsConsecutiveShellPartition hk
            (atom r.lay.S (.sp (tI (twoDst inp r hk steps recut pr cb ![o₀, o₁] hP₀ marks))))
            (shellByPos inp r.st (twoDst inp r hk steps recut pr cb ![o₀, o₁] hP₀ marks)) then
          (runF5FromMarks inp (twoData inp r hk steps recut pr cb.aux_p ![o₀, o₁] _ hP)
              (fun _ => none) marks).bind fun o =>
            match o with
            | .done out => .pure out
            | .smallCrops _ _ _ => .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
            | .sharesClose acct held C R =>
                smallEStage inp r pr
                  (withDst cb (twoDst inp r hk steps recut pr cb ![o₀, o₁] hP₀ marks))
                  (twoData inp r hk steps recut pr cb.aux_p ![o₀, o₁] _ hP)
                  (fun a => (![o₀, o₁] (twoDst inp r hk steps recut pr cb ![o₀, o₁] hP₀
                    marks)).fC (inp.reader a)) acct held C R
        else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
    else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
  else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

/-- **What the two-step marking tells an exit.** The attaining row `u_top` of the marks: when
some demand is positive, its demand is positive and its reading of the anchor is exactly the
funded demand `K_tax · demand`. The retained layout is the one chosen for `u_top`. -/
def TopAttainer (r : PrelimV2Ready n K k) (pr : ProbeInput k) (aux : Fin k → ℝ) (dflt dst : Fin 2)
    (D : SmallEData k) : Prop :=
  ∃ u_top : Fin k, ((∃ a, 0 < demandOf r pr aux a) →
      0 < demandOf r pr aux u_top ∧ D.RV u_top = KtaxF k * demandOf r pr aux u_top) ∧
    dst = chooseDst r pr aux dflt u_top

/-- **The validity of the exits under the two-step marking.** As `SmallECallbacks.ValidGen`, for
every retained layout `dst`, and the payment exit also receives the attaining row
(`TopAttainer`). -/
structure _root_.LeanCubic.UpperBound.OracleDenseF5Recut.SmallECallbacks.ValidTwoStep (C_w : ℝ)
    (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) {β : Type*}
    [DecidableEq β] (blk : Fin k → β) (r : PrelimV2Ready n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (R_B : Finset (Fin k)) (pkt : Fin k → ℝ) (pktExp : ℕ) (pr : ProbeInput k)
    (cb : SmallECallbacks n K k) : Prop where
  mode_t_pos : 0 < cb.mode_t
  eStar_ge : (pkt = (fun _ => 0) ∧ ypow k 996 ≤ cb.mode_eStar) ∨
    (pktExp = 747 ∧ ypow k 640 ≤ cb.mode_eStar) ∨ ypow k 390 ≤ cb.mode_eStar
  eStar_le : cb.mode_eStar ≤ 1
  aux_nonneg : ∀ i, 0 ≤ cb.aux_p i
  aux_le : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  aux_spec : ∀ dst D u, SmallECtx C_w j₀ V inp r steps recut R_B pkt pr (withDst cb dst) D →
    AuxFundedSE cb D.cV u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runSmallEAux D u)
  pay_spec : ∀ dst D u, SmallECtx C_w j₀ V inp r steps recut R_B pkt pr (withDst cb dst) D →
    TopAttainer r pr cb.aux_p cb.dst dst D →
    (∀ u', ¬ AuxFundedSE cb D.cV u') → PayFundedSE r pr cb D.cV u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runSmallEPay D u)
  cal_spec : ∀ dst D, SmallECtx C_w j₀ V inp r steps recut R_B pkt pr (withDst cb dst) D →
    (∀ u, ¬ AuxFundedSE cb D.cV u) → (∀ u, ¬ PayFundedSE r pr cb D.cV u) →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runSmallECalibrated D)

lemma restoreObs_pick {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {held : Fin 2 → List CakeSlot} {C : Fin 2 → Option CakeSlot} {o₀ o₁ : RestoreObs n k}
    (h₀ : RestoreObs.OK V inp (held 0) (C 0) (fun _ => []) o₀)
    (h₁ : RestoreObs.OK V inp (held 1) (C 1) (fun _ => []) o₁) (a : Fin 2) :
    RestoreObs.OK V inp (held a) (C a) (fun _ => []) (![o₀, o₁] a) := by
  fin_cases a
  · exact h₀
  · exact h₁

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- **The two-step hand-off of Section F.5 on the recut grants.** For `C_w ≥ C_w_f5_recut`, with
the records of both layouts, valid probe data in the precision regime, exits valid under the
two-step marking, and the fragmentation of the stage's outcomes for both retained layouts,
`runDenseF5RecutTwoStep` returns an outcome with `AuditPost` within
`(10/64) levelWorkBudget C_w K j` queries. -/
theorem runDenseF5RecutTwoStep_spec {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hCw : C_w_f5_recut ≤ C_w) (hc : RecutCtx C_w j₀ V inp r steps recut)
    (hElen : ∀ a, ∀ t ∈ steps a, ∀ acct kind, t.out = .earlyDivision acct kind →
      acct.E.length ≤ divSlotCap K (inp.j + 1))
    {R_B : Finset (Fin k)} {pkt : Fin k → ℝ} {pr : ProbeInput k} {pktExp : ℕ}
    (h498 : 498 ≤ pktExp) (hpr : pr.ValidGen V inp r steps recut R_B pkt pktExp)
    {cb : SmallECallbacks n K k}
    (hcb : cb.ValidTwoStep C_w j₀ V inp blk r steps recut R_B pkt pktExp pr)
    (hfrag : ∀ dst, F5FragOK C_w V inp blk r steps recut dst) :
    SpecDep V (fun out q => (q : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runDenseF5RecutTwoStep inp r steps pr cb recut) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hdense := hc.dense
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hpr' : pr.Valid V inp r steps recut R_B pkt := hpr.toValid hk h498
  have hCw0 : 0 ≤ C_w := le_trans C_w_f5_recut_pos.le hCw
  have hP₀ := shellByPos_part hr hk cb.dst
  unfold runDenseF5RecutTwoStep
  rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hP₀)]
  have hH : ∀ a, (recHeld (steps a)).length ≤ divSlotCap K (inp.j + 1) + 3 :=
    recHeld_length_le hc hElen
  refine (SpecDep.of_spec (readRestore_spec V inp ((recHeld (steps 0)).map TK.WeightedSlot.slot)
    (layReserve r.st 0) (fun _ => []) (P := 0) (fun _ => le_refl _))).bind
    fun o₀ m₁ ⟨ho₀, hm₁⟩ => ?_
  refine (SpecDep.of_spec (readRestore_spec V inp ((recHeld (steps 1)).map TK.WeightedSlot.slot)
    (layReserve r.st 1) (fun _ => []) (P := 0) (fun _ => le_refl _))).bind
    fun o₁ m₂ ⟨ho₁, hm₂⟩ => ?_
  have ho : ∀ a, RestoreObs.OK V inp ((recHeld (steps a)).map TK.WeightedSlot.slot)
      (layReserve r.st a) (fun _ => []) (![o₀, o₁] a) :=
    restoreObs_pick (held := fun a => (recHeld (steps a)).map TK.WeightedSlot.slot)
      (C := fun a => layReserve r.st a) ho₀ ho₁
  have hFd : ∀ dst hP, F5Hyp V inp (twoData inp r hk steps recut pr cb.aux_p ![o₀, o₁] dst hP) :=
    fun dst hP => mkF5Data_hyp hc hpr' hcb.aux_le hk dst hP (fun a => obsEV_eq (ho dst) a)
      (fun a => obsEV_eq (ho dst.rev) a) (fun a => (ho dst).2.1 a)
  refine (SpecDep.of_spec (markAnchor_spec (hFd cb.dst hP₀))).bind fun marks m₃ ⟨hm, hm₃⟩ => ?_
  set u := anchorTop (twoData inp r hk steps recut pr cb.aux_p ![o₀, o₁] cb.dst hP₀) marks
    with hu_def
  set dst := twoDst inp r hk steps recut pr cb ![o₀, o₁] hP₀ marks with hdst_def
  have hP := shellByPos_part hr hk dst
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  set d := twoData inp r hk steps recut pr cb.aux_p ![o₀, o₁] dst hP with hd_def
  have hF : F5Hyp V inp d := hFd dst hP
  have hm' : ∀ a, MarkOK V inp d a (marks a) := hm
  have hu : anchorTop d marks = u := rfl
  have hm₃' : m₃ ≤ k := by simpa using hm₃
  refine (SpecDep.of_spec (runF5FromMarks_spec C_w hCw0 hF hinp hdense hm')).bind
    fun o m₄ ⟨⟨hosem, hoext, hoatt⟩, hm₄⟩ => ?_
  set sR := obsEV inp (recHeld (steps dst)) (![o₀, o₁] dst) with hsR_def
  set sS := obsEV inp (recHeld (steps dst.rev)) (![o₀, o₁] dst.rev) with hsS_def
  set c0 : Fin k → ℝ := fun a => (![o₀, o₁] dst).fC (inp.reader a) with hc0_def
  have hc0 : ∀ a, c0 a = inp.mval V a (optSet (layReserve r.st dst)) := fun a => (ho dst).2.1 a
  have hdd : d = mkF5Data inp r hk dst steps recut hP sR sS c0 (demandOf r pr cb.aux_p) := rfl
  have hlenE : d.E.length ≤ divSlotCap K (inp.j + 1) + 3 := hH dst
  have hlenEs : d.srcE.length ≤ divSlotCap K (inp.j + 1) + 3 := hH dst.rev
  have hlenC : ∀ a, (layReserve r.st a).toList.length ≤ 1 := by
    intro a; cases layReserve r.st a <;> simp
  have hcost : ∀ m₅ m₆ : ℕ, m₅ ≤ k → (m₆ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((m₁ + (m₂ + (m₃ + (m₄ + (m₅ + m₆)))) : ℕ) : ℝ) ≤
        (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro m₅ m₆ h5 h6
    have h := f5Recut_cost_le hCw hinp hdense (by simpa using hH 0) (by simpa using hH 1)
      hm₁ hm₂ (m₃ := m₃ + m₄) (by omega) h5 h6
    have e : m₁ + (m₂ + (m₃ + (m₄ + (m₅ + m₆)))) = m₁ + (m₂ + ((m₃ + m₄) + (m₅ + m₆))) := by
      omega
    rw [e]; exact h
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  cases o with
  | done out =>
      dsimp only
      refine .pure ⟨?_, hosem, hfrag dst hk hP sR sS c0 _ out hoext hosem,
        fun acct kind hout => ?_⟩
      · have := hcost 0 0 (Nat.zero_le _) (by simp; positivity)
        simpa using this
      · have h := doneShape_Elen hoext hlenE hlenEs (hlenC dst) (hlenC dst.rev) acct kind hout
        exact h.trans (divSlotCap_add_six hdense)
  | smallCrops acct held crops =>
      exact (smallCrops_false hc hpr' hk dst hP hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      unfold smallEStage
      refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₅ ⟨hfR, hm₅⟩ => ?_
      have hoext' := hoext
      obtain ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ := hoext
      have hU : ∀ i, acct.effVal V inp i = d.sRec i + c0 i + fR (inp.reader i) := by
        intro i
        rw [hacct, d.effVal_retAcct G' xR 0 0 0 i, hF.sRec i, hfR i, hRR, hc0 i]
        rfl
      have hctx : ∀ (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
          cb.mode_eStar * acct.effVal V inp i),
          SmallECtx C_w j₀ V inp r steps recut R_B pkt pr (withDst cb dst)
            ⟨d, acct, held, C, R, c0, fun a => fR (inp.reader a)⟩ := fun hsmall =>
        { ctx := hc
          probe := hpr'
          hyp := hF
          data := ⟨hk, hP, sR, sS, rfl⟩
          sem := hosem
          extra := hoext'
          cV_eq := fun a => by
            show c0 a = inp.mval V a (optSet C)
            rw [hc0 a, hC]; rfl
          RV_eq := hfR
          smallE := hsmall }
      have htop : TopAttainer r pr cb.aux_p cb.dst dst
          ⟨d, acct, held, C, R, c0, fun a => fR (inp.reader a)⟩ := by
        refine ⟨u, fun hex => ?_, rfl⟩
        obtain ⟨-, hupos, -⟩ := anchor_facts hF hm'
        obtain ⟨h1, h2⟩ := hupos hex
        have hR : R = d.anchor (marks (anchorTop d marks)) := hoatt
        refine ⟨h1, ?_⟩
        show fR (inp.reader u) = _
        rw [hfR u, hR]
        exact h2
      split_ifs with hsig hAux hPay
      · exfalso
        obtain ⟨i, hi⟩ := hsig
        refine sharesClose_sig_false_gen hc h498 hpr hk dst hP hcb.eStar_ge hosem hoext' ⟨i, ?_⟩
        show cb.mode_eStar * acct.effVal V inp i < TK.wslotEffVal (V (inp.reader i)) d.E
        rw [hU i, ← hF.sRec i]
        exact hi
      · push Not at hsig
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        exact (hcb.aux_spec dst _ _ (hctx hsmall) hAux.choose_spec).mono
          fun out m₆ ⟨h6, hpost⟩ => ⟨hcost m₅ m₆ hm₅ h6, hpost⟩
      · push Not at hsig
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        push Not at hAux
        exact (hcb.pay_spec dst _ _ (hctx hsmall) htop hAux hPay.choose_spec).mono
          fun out m₆ ⟨h6, hpost⟩ => ⟨hcost m₅ m₆ hm₅ h6, hpost⟩
      · push Not at hsig
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        push Not at hAux hPay
        exact (hcb.cal_spec dst _ (hctx hsmall) hAux hPay).mono
          fun out m₆ ⟨h6, hpost⟩ => ⟨hcost m₅ m₆ hm₅ h6, hpost⟩

/-- **The two-step hand-off, with the fragmentation discharged.** -/
theorem runDenseF5RecutTwoStep_spec_full {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hCw : C_w_f5_recut ≤ C_w) (hc : RecutCtx C_w j₀ V inp r steps recut)
    (hch : ChildrenOK C_w j₀ V inp blk r.st steps)
    (hrok : ∀ a, RecutOK V r.st blk a (steps a) (recut a))
    (hco : ∀ a x y, inp.reader x = inp.reader y →
      (r.st.layout a).child.reader x = (r.st.layout a).child.reader y)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    {R_B : Finset (Fin k)} {pkt : Fin k → ℝ} {pr : ProbeInput k} {pktExp : ℕ}
    (h498 : 498 ≤ pktExp) (hpr : pr.ValidGen V inp r steps recut R_B pkt pktExp)
    {cb : SmallECallbacks n K k}
    (hcb : cb.ValidTwoStep C_w j₀ V inp blk r steps recut R_B pkt pktExp pr) :
    SpecDep V (fun out q => (q : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runDenseF5RecutTwoStep inp r steps pr cb recut) :=
  runDenseF5RecutTwoStep_spec hCw hc hch.Elen h498 hpr hcb
    (fun dst => f5FragOK_of hc hch hrok hco hB hcontig dst)

end TwoStep

/-! ## Part 4: What a payment exit learns from the two-step marking

The two-step marking hands the payment exit the attaining row `u_top` of the marks (`TopAttainer`).
When some row's compression error or signed transfer demand is funded (`PayFundedSE`), the row
`u_top` has a positive demand whose anchor reading is exactly `K_tax · demand`, and the shares of
the anchor agree, so this reading is a fixed share of `u_top`'s account (`funded_top`). The
demand of `u_top` is its signed transfer demand, its compression error or its auxiliary demand
(`funded_top_cases`). In the first case the retained layout is the one opposite to its witness. -/

section Funded

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot} {R_B : Finset (Fin k)} {pkt : Fin k → ℝ}
  {pr : ProbeInput k}

/-- The arithmetic of a funded row: a reading `R ≥ t c` of the anchor with `ev ≤ e U`, in an
account `U = ev + c + R`, is a share `(1 - e) t / (1 + t)` of `U`. -/
lemma funded_share {t e ev c R U : ℝ} (ht : 0 < t) (hU : U = ev + c + R)
    (hsmall : ev ≤ e * U) (hfund : t * c ≤ R) (hUpos : 0 < U) :
    (1 - e) * t / (1 + t) ≤ R / U := by
  rw [div_le_div_iff₀ (by linarith) hUpos]
  have h1 : (1 - e) * U ≤ c + R := by linarith
  have h2 : t * (c + R) ≤ (1 + t) * R := by nlinarith
  nlinarith

/-- **The funded attainer.** If some row's compression error or signed transfer demand is funded,
the attaining row `u` of the marks has a positive demand, reads exactly `K_tax · demand u` on the
anchor, is the row for which the retained layout was chosen, and the anchor is a share
`(1 - e_*) t / (1 + t) - N^{-19000}` of `u`'s account. -/
theorem funded_top {cb : SmallECallbacks n K k} {D : SmallEData k} {dflt dst : Fin 2}
    (hctx : SmallECtx C_w j₀ V inp r steps recut R_B pkt pr cb D)
    (htop : TopAttainer r pr cb.aux_p dflt dst D) {u0 : Fin k}
    (hpay : PayFundedSE r pr cb D.cV u0) (ht : 0 < cb.mode_t) :
    ∃ u, 0 < demandOf r pr cb.aux_p u ∧ D.RV u = KtaxF k * demandOf r pr cb.aux_p u ∧
      dst = chooseDst r pr cb.aux_p dflt u ∧
      ((1 - cb.mode_eStar) * cb.mode_t / (1 + cb.mode_t) - gGap k) * D.acct.effVal V inp u ≤
        D.RV u := by
  obtain ⟨hk, hP, sR, sS, hd⟩ := hctx.data
  obtain ⟨G', xR, -, hacct, -, hC, hRR, hRdem⟩ := hctx.extra
  obtain ⟨-, -, hpos, hshare⟩ := hctx.sem
  have hdemd : D.d.demand = demandOf r pr cb.aux_p := by rw [hd]; rfl
  have hKd : D.d.Ktax = KtaxF k := by rw [hd]; rfl
  have hU : ∀ a, D.acct.effVal V inp a =
      TK.wslotEffVal (V (inp.reader a)) D.d.E + D.cV a + D.RV a := by
    intro a
    rw [hacct, D.d.effVal_retAcct G' xR 0 0 0 a, hctx.cV_eq a, hctx.RV_eq a, hC, hRR]
  have hRdem' : ∀ a, KtaxF k * demandOf r pr cb.aux_p a ≤ D.RV a := by
    intro a; rw [hctx.RV_eq a, ← hKd, ← hdemd]; exact hRdem a
  have hmax : ∀ a, max (pr.D_tr a) (r.st.bErr a) ≤ demandOf r pr cb.aux_p a :=
    fun a => le_max_left _ _
  have hex : ∃ a, 0 < demandOf r pr cb.aux_p a := ⟨u0, lt_of_lt_of_le hpay.1 (hmax u0)⟩
  obtain ⟨u, hu, hdst⟩ := htop
  obtain ⟨hupos, huR⟩ := hu hex
  refine ⟨u, hupos, huR, hdst, ?_⟩
  -- the anchor's share in row `u0`
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hfund : cb.mode_t * D.cV u0 ≤ D.RV u0 :=
    hpay.2.trans ((mul_le_mul_of_nonneg_left (hmax u0) hKpos.le).trans (hRdem' u0))
  have h0 := funded_share ht (hU u0) (hctx.smallE u0) hfund (hpos u0)
  -- the shares of the anchor agree
  have hagree := (hshare u u0).2.2
  rw [← hctx.RV_eq u, ← hctx.RV_eq u0] at hagree
  have h1 : D.RV u0 / D.acct.effVal V inp u0 - gGap k < D.RV u / D.acct.effVal V inp u := by
    have := (abs_lt.mp hagree).1; linarith
  have h2 : (1 - cb.mode_eStar) * cb.mode_t / (1 + cb.mode_t) - gGap k ≤
      D.RV u / D.acct.effVal V inp u := by linarith
  rw [le_div_iff₀ (hpos u)] at h2
  exact h2

/-- **Which demand the funded attainer carries.** As `funded_top`, and the demand of the attaining
row `u` is its signed transfer demand, with a witness whose layout is opposite to the retained
one, or its compression error, or its auxiliary demand. -/
theorem funded_top_cases {cb : SmallECallbacks n K k} {D : SmallEData k} {dflt dst : Fin 2}
    (hctx : SmallECtx C_w j₀ V inp r steps recut R_B pkt pr cb D)
    (htop : TopAttainer r pr cb.aux_p dflt dst D) {u0 : Fin k}
    (hpay : PayFundedSE r pr cb D.cV u0) (ht : 0 < cb.mode_t) :
    ∃ u, 0 < demandOf r pr cb.aux_p u ∧ D.RV u = KtaxF k * demandOf r pr cb.aux_p u ∧
      ((1 - cb.mode_eStar) * cb.mode_t / (1 + cb.mode_t) - gGap k) * D.acct.effVal V inp u ≤
        D.RV u ∧
      ((demandOf r pr cb.aux_p u = pr.D_tr u ∧ ∃ w, pr.wit u = some w ∧ dst = w.lay.rev ∧
          w.r_other ∈ R_B ∧ u ∈ R_B ∧ w.r_other ≠ u ∧
          w.X.toSet ⊆ (r.st.layout w.lay).child.W_slot.toSet ∧
          w.Y.toSet ⊆ (spareHost r w.lay).toSet ∧ Disjoint w.X.toSet w.Y.toSet ∧
          inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
          pr.D_tr u ≤ 6400 * ((k : ℝ) + 4) * |inp.mval V u w.X.toSet - inp.mval V u w.Y.toSet|) ∨
        demandOf r pr cb.aux_p u = r.st.bErr u ∨
        demandOf r pr cb.aux_p u = cb.aux_p u) := by
  obtain ⟨u, hupos, huR, hdst, hsh⟩ := funded_top hctx htop hpay ht
  refine ⟨u, hupos, huR, hsh, ?_⟩
  unfold demandOf at hupos ⊢
  rcases le_total (max (pr.D_tr u) (r.st.bErr u)) (cb.aux_p u) with ha | ha
  · exact Or.inr (Or.inr (max_eq_right ha))
  · rw [max_eq_left ha] at hupos ⊢
    rcases le_total (r.st.bErr u) (pr.D_tr u) with hb | hb
    · rw [max_eq_left hb] at hupos ⊢
      refine Or.inl ⟨rfl, ?_⟩
      obtain ⟨w, hw, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hctx.probe.wit_spec u hupos
      refine ⟨w, hw, ?_, h1, h2, h3, h4, h5, h6, h7, h8⟩
      rw [hdst]
      refine chooseDst_wit hw ?_
      unfold demandOf
      rw [max_eq_left ha, max_eq_left hb]
    · exact Or.inr (Or.inl (max_eq_right hb))

end Funded

/-! ### The signed range and the thresholds of the exchange of Proposition 3.3.4 -/

section ExchangeGlue

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

/-- **The signed range of an exchange from a witness.** If the arms of the exchange hosts are the
witness's pieces, the witness reaches its row, the other row values both arms equally, and the
demand `D > 0` is at most `6400 (k + 4)` times the row's difference of the arms, then a retained
heavy component holds two rows whose signed differences `z` (in pool units) rise by at least
`D / (6400 (k + 4) k B_u)`, where `B_u` is the row's value of the pool. -/
theorem exZ_range_of_wit {pool : List CakeSlot} {Hs : OracleLastStep2.ExchangeHosts k}
    {u : Fin k} {w : SignedRecutWit k} (hX : Hs.X = w.X) (hY : Hs.Y = w.Y)
    (hpool : 0 < inp.mval V u (TK.slotListSet pool)) (hreach : WitReachable inp u w)
    (heq : inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet) {D : ℝ} (hD : 0 < D)
    (hDle : D ≤ 6400 * ((k : ℝ) + 4) * |inp.mval V u w.X.toSet - inp.mval V u w.Y.toSet|) :
    ∃ R_B R_T, inp.G.IsRetainedHeavyComponent (GlobalComplexity.cutoffD K inp.j)
      (OracleDensePropBridge.retCutNat K inp.j) R_B R_T ∧
      ∃ i₁ ∈ R_B, ∃ i₂ ∈ R_B,
        D / (6400 * ((k : ℝ) + 4) * k * inp.mval V u (TK.slotListSet pool)) ≤
          OracleDenseProp334.exZ V inp pool Hs i₂ - OracleDenseProp334.exZ V inp pool Hs i₁ := by
  set z := OracleDenseProp334.exZ V inp pool Hs with hz_def
  have hzc : ∀ x y, inp.cls x = inp.cls y → z x = z y :=
    OracleDensePropBridge.exZ_cls V inp pool Hs
  have hzo : z w.r_other = 0 := by
    show (inp.mval V w.r_other Hs.Y.toSet - inp.mval V w.r_other Hs.X.toSet) /
      inp.mval V w.r_other (TK.slotListSet pool) = 0
    rw [hX, hY, heq, sub_self, zero_div]
  have hc : (0 : ℝ) < 6400 * ((k : ℝ) + 4) := by positivity
  have hzu : D / (6400 * ((k : ℝ) + 4) * inp.mval V u (TK.slotListSet pool)) ≤ |z u| := by
    show _ ≤ |(inp.mval V u Hs.Y.toSet - inp.mval V u Hs.X.toSet) /
      inp.mval V u (TK.slotListSet pool)|
    rw [hX, hY, abs_div, abs_of_pos hpool, abs_sub_comm, div_le_div_iff₀ (by positivity) hpool]
    have := mul_le_mul_of_nonneg_right hDle hpool.le
    nlinarith
  have hzpos : 0 < |z u| := lt_of_lt_of_le (by positivity) hzu
  have hne : z u ≠ z w.r_other := by
    rw [hzo]; intro h; rw [h, abs_zero] at hzpos; exact lt_irrefl 0 hzpos
  obtain ⟨R_B, R_T, hR, i₁, hi₁, i₂, hi₂, hle⟩ := exists_range_of_witReachable z hzc hreach hne
  refine ⟨R_B, R_T, hR, i₁, hi₁, i₂, hi₂, ?_⟩
  rw [hzo, sub_zero] at hle
  have hk : (0 : ℝ) < k := by
    have : 0 < k := Fin.pos u
    exact_mod_cast this
  calc D / (6400 * ((k : ℝ) + 4) * k * inp.mval V u (TK.slotListSet pool))
      = D / (6400 * ((k : ℝ) + 4) * inp.mval V u (TK.slotListSet pool)) / k := by
        field_simp
    _ ≤ |z u| / k := div_le_div_of_nonneg_right hzu hk.le
    _ ≤ _ := hle

/-- `N^{-4} ≤ 1 / (1600 (k + 1) · 10^7 (K + 1)^3)` once `K < 2k` and `k ≥ 2`. -/
lemma ypow4_le_lamCoef {K : ℕ} (hk : 2 ≤ k) (hK : K < 2 * k) :
    ypow k 4 * ((1600 * ((k : ℝ) + 1)) * (10 ^ 7 * ((K : ℝ) + 1) ^ 3)) ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hKr : (K : ℝ) + 1 ≤ 2 * k := by
    have : K + 1 ≤ 2 * k := hK
    exact_mod_cast this
  have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  have e4 : ypow k 4 = 1 / (10 ^ 12 * (k : ℝ) ^ 4) := by
    rw [← ypow_def]; unfold N_prec; field_simp; ring
  rw [e4, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  have h3 : ((K : ℝ) + 1) ^ 3 ≤ (2 * k) ^ 3 := pow_le_pow_left₀ hK0 hKr 3
  have hk1' : (k : ℝ) + 1 ≤ 3 / 2 * k := by linarith
  have : (1600 * ((k : ℝ) + 1)) * (10 ^ 7 * ((K : ℝ) + 1) ^ 3) ≤
      (1600 * (3 / 2 * k)) * (10 ^ 7 * (2 * k) ^ 3) := by
    have hA : (0 : ℝ) ≤ 1600 * ((k : ℝ) + 1) := by positivity
    calc (1600 * ((k : ℝ) + 1)) * (10 ^ 7 * ((K : ℝ) + 1) ^ 3)
        ≤ (1600 * ((k : ℝ) + 1)) * (10 ^ 7 * (2 * k) ^ 3) :=
          mul_le_mul_of_nonneg_left (by linarith) hA
      _ ≤ (1600 * (3 / 2 * k)) * (10 ^ 7 * (2 * k) ^ 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith [pow_pos (by linarith : (0 : ℝ) < k) 4]

/-- **The thresholds of the exchange.** With `λ = g / (1600 (k + 1)) / (10^7 (K + 1)^3)` and
`η = λ / (100 (K + 1))`, the floors `k N^{-2000} ≤ η` and `k N^{-2000} ≤ λ - 2 k e_h` of
`exchange_pays_any` hold once `k N^{-2000} + 2 k e_h ≤ g N^{-5}`. -/
theorem exchange_thresholds {K : ℕ} (hk : 2 ≤ k) (hK : K < 2 * k) {g e_h : ℝ} (hg : 0 ≤ g)
    (he : 0 ≤ e_h) (hfl : (k : ℝ) * ypow k 2000 + 2 * k * e_h ≤ g * ypow k 5) :
    (k : ℝ) * ypow k 2000 ≤ g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3) /
        (100 * ((K : ℝ) + 1)) ∧
      (k : ℝ) * ypow k 2000 ≤ g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3) -
        2 * k * e_h := by
  have hk1 : (1 : ℕ) ≤ k := by omega
  have hc := ypow4_le_lamCoef hk hK
  have hA : (0 : ℝ) < (1600 * ((k : ℝ) + 1)) * (10 ^ 7 * ((K : ℝ) + 1) ^ 3) := by positivity
  set lam := g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3) with hlam
  have hlam' : g * ypow k 4 ≤ lam := by
    rw [hlam, div_div, le_div_iff₀ hA]
    have := mul_le_mul_of_nonneg_left hc hg
    nlinarith
  have e5 : ypow k 5 = ypow k 4 * ypow k 1 := ypow_add' k (by norm_num)
  have hy1 := ypow_one_le hk1
  have hy4 := (ypow_pos hk1 4).le
  have hy1' := (ypow_pos hk1 1).le
  have h54 : g * ypow k 5 ≤ g * ypow k 4 / 1000 := by
    rw [e5]; nlinarith [mul_nonneg hg hy4]
  have hK1 : (0 : ℝ) < 100 * ((K : ℝ) + 1) := by positivity
  have hKr : 100 * ((K : ℝ) + 1) ≤ 200 * k := by
    have : K + 1 ≤ 2 * k := hK
    have : ((K : ℝ) + 1) ≤ 2 * k := by exact_mod_cast this
    linarith
  have hkk : (0 : ℝ) ≤ k * ypow k 2000 := by have := (ypow_pos hk1 2000).le; positivity
  have hke : (0 : ℝ) ≤ 2 * k * e_h := by positivity
  refine ⟨?_, by linarith⟩
  rw [le_div_iff₀ hK1]
  have h1 : (k : ℝ) * ypow k 2000 * (200 * k) ≤ g * ypow k 4 := by
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have : (k : ℝ) * ypow k 1 = 1 / 1000 := by rw [ypow_one]; exact k_mul_y hk1
    have h5 : (k : ℝ) * ypow k 2000 ≤ g * ypow k 4 * ypow k 1 := by
      have := hfl; rw [e5] at this; nlinarith
    have : (k : ℝ) * ypow k 2000 * (200 * k) ≤ g * ypow k 4 * ((k : ℝ) * ypow k 1) * 200 := by
      nlinarith [mul_nonneg (mul_nonneg hg hy4) hy1']
    rw [show (k : ℝ) * ypow k 1 = 1 / 1000 by rw [ypow_one]; exact k_mul_y hk1] at this
    nlinarith [mul_nonneg hg hy4]
  calc (k : ℝ) * ypow k 2000 * (100 * ((K : ℝ) + 1)) ≤ (k : ℝ) * ypow k 2000 * (200 * k) :=
        mul_le_mul_of_nonneg_left hKr hkk
    _ ≤ g * ypow k 4 := h1
    _ ≤ lam := hlam'

end ExchangeGlue

/-! ### The fit error at a root call -/

section RootFit

variable {n K k : ℕ}

/-- **A fit of one row is exact.** If every buyer of the class `H` is `i₀`, the optimal private
fit has error `b = 0`: take `u = 0` and `p_l = A i₀ l`. -/
lemma fit_b_eq_zero_of_single {Buyer Title : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {G : BipOpenGraph Buyer Title} {H : Finset Buyer}
    {d : ℕ} {A : Buyer → Title → ℝ} (fit : OptimalPrivateFit G H d A) {i₀ : Buyer}
    (hH : ∀ i ∈ H, i = i₀) : fit.b = 0 := by
  have hmin := fit.is_min ∅ (Finset.empty_subset _) (by simp) (fun _ => 0) (fun l => A i₀ l)
  have hz : fitMaxError (G.heavyPrivateEdges H d \ ∅) A (fun _ => 0) (fun l => A i₀ l) ≤ 0 := by
    rw [fitMaxError_le_iff le_rfl]
    intro e he
    have he1 : e.1 ∈ H := (BipOpenGraph.mem_heavyPrivateEdges.mp (Finset.mem_sdiff.mp he).1).2.1
    rw [hH _ he1]
    simp
  have hg : fit.g ≤ 0 := hmin.trans hz
  have hg0 := fit.g_nonneg
  unfold OptimalPrivateFit.b
  have : fit.g = 0 := le_antisymm hg hg0
  rw [this, mul_zero]

/-- **At a root call every fit is exact** (`fitC_b_eq_zero_of_root`): every row reads its own
measure, so every incoming class is a single row, and its fit error is `0`. -/
theorem fitC_b_eq_zero_of_root {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) (hroot : inp.j = j₀) (sv : Fin k → ℝ)
    (c : Fin inp.numCls) :
    (OracleDenseStockPrelim.fitC inp sv c).b = 0 := by
  refine fit_b_eq_zero_of_single _ (i₀ := inp.clsRep c) fun i hi => ?_
  have hc : inp.cls i = c := (Finset.mem_filter.mp hi).2
  rw [← hinp.root_identity hroot i, hc]

end RootFit

/-! ## Part 5: The matched-debit refinement of the preliminary stage

In `OracleDensePrelimV2` the matched title `M i` of every row carries no debit
(`PrelimV2Ready.Valid.matched_free`), so the compression error `b_i` must also absorb the
matched-entry error `cap_i - sc_i(M i)` of both layouts. Here we move this error into the child:
row `i` cuts the prefix `Pe` of `W_a` worth exactly the matched-entry error, the title `l_max` that
attains the cap gets no debit, and `M i` gets the debit `[Pe]`. The child's matched entry is then
`-v(Pe)` in the child's reader, which its entrance tolerance absorbs unless that reader values
`Pe` at more than `τ₀ / 2` of `W_a`; then `Pe` separates row `i` from its child reader, a
discrepancy. Otherwise, the compression error is the fit error alone (`zeroMErrStage_spec`).

The refined debits are not `matched_free`, so the refined state is not a `PrelimV2Ready.Valid`
state: it carries `c2_free` (some title of every row has no debit) instead. Two facts of the
preliminary stage are not recorded in `PrelimV2Ready.Valid`, and enter as `ZeroMErrHyp`: the
children's entrance matchings are `r.full.M`, and every debit at a title other than `M i` meets
its lower parent bound with the fit error alone (`LayRec.parent_table` with `b = fit`). -/

section ZeroMErr

open Classical

variable {n K k : ℕ}

/-- The working slot of layout `a`. -/
def wSlot (r : PrelimV2Ready n K k) (a : Fin 2) : CakeSlot := (r.st.layout a).child.W_slot

/-- The recorded score `A + PV` of row `i` at title `l` in layout `a`. -/
noncomputable def zsc (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (a : Fin 2)
    (i l : Fin k) : ℝ :=
  inp.A_mod i l + r.ext.placedVal a i l

/-- The matched-entry error of row `i` in layout `a`: the cap minus the matched score. -/
noncomputable def mTarget (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (a : Fin 2)
    (i : Fin k) : ℝ :=
  r.ext.commonCap a i - zsc inp r a i (r.full.M i)

/-- A title of row `i` that attains the cap in layout `a`. -/
noncomputable def lMax (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (a : Fin 2)
    (i : Fin k) : Fin k :=
  if h : ∃ l, (i, l) ∈ inp.G.edges ∧ zsc inp r a i l = r.ext.commonCap a i then h.choose
  else r.full.M i

/-- The readings of row `i` in layout `a`: the mark `x` of the prefix of `W_a` worth the
matched-entry error in row `i`, and the child reader's values of this prefix and of `W_a`. -/
noncomputable def zRead (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (a : Fin 2)
    (i : Fin k) : RWTree n (ℝ × ℝ × ℝ) :=
  (RWTree.askCut (inp.reader i) (wSlot r a).leftEnd (mTarget inp r a i)).bind fun x =>
    (readSlotIn ((r.st.layout a).child.reader i) ((wSlot r a).prefixAt x)).bind fun cPe =>
      (readSlotIn ((r.st.layout a).child.reader i) (wSlot r a)).map fun cW => (x, cPe, cW)

/-- The refined debits. -/
noncomputable def zDebits (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (rd : Fin 2 → Fin k → ℝ × ℝ × ℝ) (a : Fin 2) (i l : Fin k) : List CakeSlot :=
  if l = lMax inp r a i then []
  else if l = r.full.M i then [(wSlot r a).prefixAt (rd a i).1] else r.ext.debits a i l

/-- The refined child table. -/
noncomputable def zChildA (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (rd : Fin 2 → Fin k → ℝ × ℝ × ℝ) (a : Fin 2) (i l : Fin k) : ℝ :=
  if l = lMax inp r a i then 0
  else if l = r.full.M i then -(rd a i).2.1 else (r.st.layout a).child.A_mod i l

/-- **The refined state**: the children with the refined tables, and the fit error alone as the
compression error. Every physical field is that of `r.st`. -/
noncomputable def zState (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (rd : Fin 2 → Fin k → ℝ × ℝ × ℝ) : DensePrelimState n K k where
  layout := fun a =>
    { r.st.layout a with child := { (r.st.layout a).child with A_mod := zChildA inp r rd a } }
  anchorHost := r.st.anchorHost
  bErr := fun i => (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i
  c0 := r.st.c0

/-- **The refined audit extension**: the refined debits. -/
noncomputable def zExt (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (rd : Fin 2 → Fin k → ℝ × ℝ × ℝ) : DenseAuditExtData n K k :=
  { r.ext with debits := zDebits inp r rd }

/-- The child's class representative of row `i`, a row of the call with the child's reader. -/
def zRep (r : PrelimV2Ready n K k) (a : Fin 2) (i : Fin k) : Fin k :=
  (r.st.layout a).child.clsRep ((r.st.layout a).child.cls i)

/-- **The matched-debit refinement.** Read every row of both layouts. If some child reader values
its prefix at more than `τ₀ / 2` of `W_a`, the prefix is a discrepancy. Otherwise return the
refined state and extension. -/
noncomputable def zeroMErrStage (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) :
    RWTree n (EnclosedLevelOutcome k ⊕ (DensePrelimState n K k × DenseAuditExtData n K k)) :=
  (runFin 2 fun a => runFin k fun i => zRead inp r a i).map fun rd =>
    if h : ∃ a i, tau_0_tol TK.T_trial k / 2 * (rd a i).2.2 < (rd a i).2.1 then
      .inl (.discrepancy ((wSlot r h.choose).prefixAt (rd h.choose h.choose_spec.choose).1)
        h.choose_spec.choose (zRep r h.choose h.choose_spec.choose))
    else .inr (zState inp r rd, zExt inp r rd)

/-- What `PrelimV2Ready.Valid` does not record and the refinement needs: the children's entrance
matchings, and the lower parent bound of every debit at a title other than the matched one with
the fit error alone. -/
structure ZeroMErrHyp (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) : Prop where
  child_M : ∀ a, (r.st.layout a).child.M₀ = r.full.M
  fit_ge : ∀ a i l, (i, l) ∈ inp.G.edges → l ≠ r.full.M i →
    listVal (V (inp.reader i)) (r.ext.debits a i l) <
        4 * inp.mval V i (r.st.layout a).child.W_slot.toSet →
      r.ext.commonCap a i - listVal (V (inp.reader i)) (r.ext.debits a i l) -
          (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i ≤
        inp.A_mod i l + r.ext.placedVal a i l

/-- What one reading records. -/
def ZReadOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (a : Fin 2) (i : Fin k) (o : ℝ × ℝ × ℝ) : Prop :=
  (wSlot r a).leftEnd ≤ o.1 ∧ o.1 ≤ 1 ∧
    (V (inp.reader i)).val (Set.Icc (wSlot r a).leftEnd o.1) = mTarget inp r a i ∧
    o.2.1 = (V ((r.st.layout a).child.reader i)).val ((wSlot r a).prefixAt o.1).toSet ∧
    o.2.2 = (V ((r.st.layout a).child.reader i)).val (wSlot r a).toSet

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k}

/-- Row `i` is matched in `r.full.M`. -/
lemma full_M_edge (hr : r.Valid j₀ V inp) (i : Fin k) : (i, r.full.M i) ∈ inp.G.edges := by
  have hm := (hr.ext_valid.entry_account 0).matching i
  have e : (OracleDenseAuditG3.entryAccount inp r.st r.ext 0).M_acct = r.full.M := by
    show r.ext.entryMatching 0 = r.full.M
    exact hr.entry_matching 0
  rw [e] at hm
  exact hm

/-- The recorded score is the score of the placed pieces. -/
lemma zsc_eq (hr : r.Valid j₀ V inp) (a : Fin 2) {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    zsc inp r a i l = inp.score V (r.st.layout a).placed i l := by
  unfold zsc
  rw [hr.ext_valid.placedVal_eq a i l hil]
  rfl

/-- The cap is attained, and every recorded score is at most the cap. -/
lemma zsc_le_cap (hr : r.Valid j₀ V inp) (a : Fin 2) {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) : zsc inp r a i l ≤ r.ext.commonCap a i := by
  rw [zsc_eq hr a hil, hr.cap_eq a i]
  exact BipOpenGraph.le_openRowMax _ hil

lemma lMax_spec (hr : r.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    (i, lMax inp r a i) ∈ inp.G.edges ∧ zsc inp r a i (lMax inp r a i) = r.ext.commonCap a i := by
  have hex : ∃ l, (i, l) ∈ inp.G.edges ∧ zsc inp r a i l = r.ext.commonCap a i := by
    have hne : (inp.G.neighbors i).Nonempty :=
      ⟨r.full.M i, inp.G.mem_neighbors.mpr (full_M_edge hr i)⟩
    obtain ⟨l, hl, hmax⟩ := Finset.exists_mem_eq_sup' hne
      (fun l => inp.score V (r.st.layout a).placed i l)
    have hil : (i, l) ∈ inp.G.edges := inp.G.mem_neighbors.mp hl
    refine ⟨l, hil, ?_⟩
    rw [zsc_eq hr a hil, hr.cap_eq a i]
    simp only [BipOpenGraph.openRowMax, hne, ↓reduceDIte]
    exact hmax.symm
  unfold lMax
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- **The matched-entry error is small**: it is nonnegative and at most the old compression error,
which the anchor's fit bounds by `F σ_i(W) / (200 k K_tax)`. -/
lemma mTarget_bounds (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    0 ≤ mTarget inp r a i ∧ mTarget inp r a i ≤ r.st.bErr i ∧
      KtaxF k * mTarget inp r a i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hM := full_M_edge hr i
  have h0 : 0 ≤ mTarget inp r a i := by
    unfold mTarget; linarith [zsc_le_cap hr a hM]
  have hW : 0 < inp.mval V i (r.st.layout a).child.W_slot.toSet := by
    have h1 := hr.ext_valid.slot_share a i
    have h2 := hinp.mval_pos i
    have hFs : F_slot k = Fm k := by
      rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
    have h3 : (0 : ℝ) < F_slot k := by rw [hFs]; exact Fm_pos hk
    nlinarith
  have hge := hr.ext_valid.parent_table_ge a i (r.full.M i) hM
  rw [hr.matched_free a i] at hge
  have hlv : listVal (V (inp.reader i)) ([] : List CakeSlot) = 0 := by simp [listVal]
  rw [hlv] at hge
  have hle : mTarget inp r a i ≤ r.st.bErr i := by
    have := hge (by linarith)
    unfold mTarget zsc; linarith
  refine ⟨h0, hle, ?_⟩
  have hK := (KtaxF_ge_one hk)
  have := hr.bErr_strict i
  calc KtaxF k * mTarget inp r a i ≤ KtaxF k * r.st.bErr i :=
        mul_le_mul_of_nonneg_left hle (by linarith)
    _ ≤ _ := this

/-- The matched-entry error is at most row `i`'s value of `W_a`. -/
lemma mTarget_le_W (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    mTarget inp r a i ≤ (V (inp.reader i)).val (wSlot r a).toSet := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨h0, -, hK⟩ := mTarget_bounds hinp hr a i
  have hss := hr.ext_valid.slot_share a i
  have hKpos : 1 ≤ KtaxF k := KtaxF_ge_one hk
  have hwpos := (hinp.mval_pos i).le
  have hF0 : 0 ≤ Fm k := (Fm_pos hk).le
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hFs : F_slot k = Fm k := by
    rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
  rw [hFs] at hss
  have h1 : Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) ≤
      Fm k / 2 * inp.mval V i inp.W_slot.toSet := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hF0 hwpos]
  have h2 : mTarget inp r a i ≤ KtaxF k * mTarget inp r a i := by nlinarith
  show _ ≤ inp.mval V i (r.st.layout a).child.W_slot.toSet
  linarith

/-- **The readings.** Every cut and every reading is exact, within `6 k` queries. -/
theorem zReads_spec (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) :
    RWTree.Spec V (fun rd => ∀ a i, ZReadOK V inp r a i (rd a i)) (6 * k)
      (runFin 2 fun a => runFin k fun i => zRead inp r a i) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hinner : ∀ a i, RWTree.Spec V (ZReadOK V inp r a i) 3 (zRead inp r a i) := by
    intro a i
    obtain ⟨h0, -, -⟩ := mTarget_bounds hinp hr a i
    set W := wSlot r a
    have hWleft : 0 ≤ W.leftEnd := W.hLeft
    have hWl1 : W.leftEnd ≤ 1 := W.hLe.trans W.hRight
    have htle := mTarget_le_W hinp hr a i
    have htle1 : mTarget inp r a i ≤ (V (inp.reader i)).val (Set.Icc W.leftEnd 1) := by
      refine htle.trans ((V (inp.reader i)).val_mono fun x hx => ⟨hx.1.le, hx.2.trans W.hRight⟩)
    have h3 : RWTree.Spec V (ZReadOK V inp r a i) (1 + (1 + 1)) (zRead inp r a i) := by
      unfold zRead
      refine (RWTree.Spec.askCut (inp.reader i) hWleft hWl1 h0 htle1).bind fun x hx => ?_
      refine (readSlotIn_spec V _ _).bind fun cPe hcPe => ?_
      refine (readSlotIn_spec V _ _).map fun cW hcW => ?_
      exact ⟨hx.1, hx.2.1, hx.2.2, hcPe, hcW⟩
    exact h3.mono_budget (by norm_num)
  have hrow : ∀ a, RWTree.Spec V (fun v => ∀ i, ZReadOK V inp r a i (v i)) (3 * k)
      (runFin k fun i => zRead inp r a i) := by
    intro a
    have := spec_runFin (V := V) k (fun i o => ZReadOK V inp r a i o) (fun _ => 3) _ (hinner a)
    simpa [mul_comm] using this
  have h2 := spec_runFin (V := V) 2
    (fun a (v : Fin k → ℝ × ℝ × ℝ) => ∀ i, ZReadOK V inp r a i (v i)) (fun _ => 3 * k)
    _ hrow
  refine h2.mono_budget ?_
  simp
  omega

end ZeroMErr

section ZeroMErrSpec

open Classical

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k}

/-- The child's representative reads with the child's reader. -/
lemma zRep_reader (hr : r.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    inp.reader (zRep r a i) = (r.st.layout a).child.reader i := by
  have hfr := (hr.st_valid.child_frame a).1
  have hrep := hr.st_valid.child_reps a ((r.st.layout a).child.cls i)
  unfold zRep EnclosedLevelInput.reader
  rw [hrep, hfr]

/-- The prefix of a reading is worth the matched-entry error in row `i`. -/
lemma pe_val (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {a : Fin 2} {i : Fin k}
    {o : ℝ × ℝ × ℝ} (ho : ZReadOK V inp r a i o) :
    inp.mval V i ((wSlot r a).prefixAt o.1).toSet = mTarget inp r a i :=
  prefix_val (V (inp.reader i)) (wSlot r a) ho.1 ho.2.2.1 (mTarget_le_W hinp hr a i)

lemma listVal_nonneg' (v : CakeValuation) (L : List CakeSlot) : 0 ≤ listVal v L := by
  unfold listVal
  exact List.sum_nonneg fun x hx => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hx
    exact v.val_nonneg _

lemma listVal_single (v : CakeValuation) (S : CakeSlot) : listVal v [S] = v.val S.toSet := by
  simp [listVal]

lemma listVal_nil' (v : CakeValuation) : listVal v ([] : List CakeSlot) = 0 := by
  simp [listVal]

/-- The old child table is at most `0` on the edges, and `0` at the matched title. -/
lemma oldA_facts (hr : r.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    (∀ l, (i, l) ∈ inp.G.edges → (r.st.layout a).child.A_mod i l ≤ 0) ∧
      (r.st.layout a).child.A_mod i (r.full.M i) = 0 := by
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [hr.ext_valid.child_table a i l hl]
    have := listVal_nonneg' (V ((r.st.layout a).child.reader i)) (r.ext.debits a i l)
    linarith
  · rw [hr.ext_valid.child_table a i _ (full_M_edge hr i), hr.matched_free a i, listVal_nil',
      neg_zero]

/-- What the refinement returns: a verified discrepancy, or the refined state and extension with
their guarantees. -/
def ZeroMErrPost (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β) :
    EnclosedLevelOutcome k ⊕ (DensePrelimState n K k × DenseAuditExtData n K k) → Prop
  | .inl out => AuditPost C_w V inp blk out ∧ ∃ D i₁ i₂, out = .discrepancy D i₁ i₂
  | .inr (st, ext) =>
      st.Valid j₀ V inp ∧ DenseAuditExtValid j₀ V inp st ext ∧
      (∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []) ∧
      (∀ i, st.bErr i =
        (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i) ∧
      (j₀ = inp.j → ∀ i, st.bErr i = 0) ∧
      (∀ a, (st.layout a).placed = (r.st.layout a).placed ∧
        (st.layout a).shellGrants = (r.st.layout a).shellGrants ∧
        (st.layout a).reserve = (r.st.layout a).reserve ∧
        (st.layout a).child = { (r.st.layout a).child with A_mod := (st.layout a).child.A_mod }) ∧
      st.anchorHost = r.st.anchorHost ∧ st.c0 = r.st.c0 ∧
      ext = { r.ext with debits := ext.debits }

/-- `τ₀ F / 4 - F / (200 k K_tax) ≥ N^{-18000}`. -/
lemma disc_gap (hk : 1 ≤ k) :
    ypow k 18000 ≤ ypow k 35 * (Fm k / 2) / 2 - Fm k / (200 * k * KtaxF k) := by
  have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : Fm k / (200 * k * KtaxF k) = ypow k 3 * ypow k 1245 / (200 * k) := by
    rw [hK]; unfold Fm; field_simp
  have e2 : ypow k 35 * (Fm k / 2) / 2 = ypow k 38 / 4 := by
    unfold Fm; rw [ypow_add' k (show 35 + 3 = 38 by norm_num)]; ring
  rw [e1, e2]
  have e3 : ypow k 3 * ypow k 1245 = ypow k 1248 := (ypow_add' k (by norm_num)).symm
  rw [e3]
  have h1 : ypow k 1248 / (200 * k) ≤ ypow k 1248 := by
    rw [div_le_iff₀ (by positivity)]
    have := (ypow_pos hk 1248).le
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have h2 : ypow k 1248 ≤ ypow k 38 / 1000 :=
    (ypow_anti hk (by norm_num : 39 ≤ 1248)).trans (ypow_succ_le hk 38)
  have h3 : ypow k 18000 ≤ ypow k 38 / 1000 :=
    (ypow_anti hk (by norm_num : 39 ≤ 18000)).trans (ypow_succ_le hk 38)
  have h4 := (ypow_pos hk 38).le
  linarith

/-- **The refined state and extension are valid.** -/
theorem zState_valid (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hz : ZeroMErrHyp V inp r)
    {rd : Fin 2 → Fin k → ℝ × ℝ × ℝ} (hrd : ∀ a i, ZReadOK V inp r a i (rd a i))
    (hsmall : ∀ a i, (rd a i).2.1 ≤ tau_0_tol TK.T_trial k / 2 * (rd a i).2.2) :
    (zState inp r rd).Valid j₀ V inp ∧
      DenseAuditExtValid j₀ V inp (zState inp r rd) (zExt inp r rd) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hst := hr.st_valid
  have hext := hr.ext_valid
  have hτ : 0 ≤ tau_0_tol TK.T_trial k := by
    unfold tau_0_tol N_prec
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    positivity
  have hcPe0 : ∀ a i, 0 ≤ (rd a i).2.1 := fun a i => by
    rw [(hrd a i).2.2.2.1]; exact (V _).val_nonneg _
  have hzA_le : ∀ a i l, (i, l) ∈ inp.G.edges → zChildA inp r rd a i l ≤ 0 := by
    intro a i l hl
    unfold zChildA
    split_ifs
    · exact le_rfl
    · linarith [hcPe0 a i]
    · exact (oldA_facts hr a i).1 l hl
  have hzA_M : ∀ a i, zChildA inp r rd a i (r.full.M i) ≤ 0 :=
    fun a i => hzA_le a i _ (full_M_edge hr i)
  have hfit0 : ∀ i, 0 ≤ (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i :=
    fun i => mul_nonneg (OptimalPrivateFit.b_nonneg _) (by rw [hr.sv_eq i]; exact (hinp.mval_pos i).le)
  constructor
  · refine { hst with child_valid := fun a => ?_, bErr_nonneg := hfit0 }
    have hcv := hst.child_valid a
    have hG : (r.st.layout a).child.G = inp.G := (hst.child_frame a).2.2.2
    have hM : (r.st.layout a).child.M₀ = r.full.M := hz.child_M a
    refine { hcv with c0_deficit := fun i b hb => ?_, entrance_shortfall := fun i => ?_ }
    · show zChildA inp r rd a i ((r.st.layout a).child.M₀ i) - zChildA inp r rd a i b ≤
        (r.st.layout a).child.c0_bound i
      rw [hM]
      change (i, b) ∈ (r.st.layout a).child.G.edges at hb
      rw [hG] at hb
      have hMle := hzA_M a i
      have hold := hcv.c0_deficit i b (by rw [hG]; exact hb)
      rw [hM, (oldA_facts hr a i).2] at hold
      have hc0 := hcv.c0_nonneg i
      by_cases hbM : b = r.full.M i
      · rw [hbM, sub_self]; exact hc0
      · have hb' : -zChildA inp r rd a i b ≤ (r.st.layout a).child.c0_bound i := by
          unfold zChildA
          split_ifs with h1
          · rw [neg_zero]; exact hc0
          · linarith
        linarith
    · show ((r.st.layout a).child.G).rowShortfall (zChildA inp r rd a)
        ((r.st.layout a).child.M₀) i ≤
          tau_0_tol TK.T_trial k * (V ((r.st.layout a).child.reader i)).val
            (r.st.layout a).child.W_slot.toSet
      rw [hG, hM, BipOpenGraph.rowShortfall_eq_openRowMax_sub _ _ (full_M_edge hr i)]
      have hne : (inp.G.neighbors i).Nonempty :=
        ⟨r.full.M i, inp.G.mem_neighbors.mpr (full_M_edge hr i)⟩
      have hmax : inp.G.openRowMax (zChildA inp r rd a) i ≤ 0 :=
        BipOpenGraph.openRowMax_le_of_forall hne fun l hl => hzA_le a i l hl
      have hM' : -zChildA inp r rd a i (r.full.M i) ≤ (rd a i).2.1 := by
        unfold zChildA
        split_ifs with h1 h2
        · rw [neg_zero]; exact hcPe0 a i
        · linarith
        · exact absurd rfl h2
      have hcW : (rd a i).2.2 = (V ((r.st.layout a).child.reader i)).val
          (r.st.layout a).child.W_slot.toSet := (hrd a i).2.2.2.2
      have hcW0 : 0 ≤ (rd a i).2.2 := by rw [hcW]; exact (V _).val_nonneg _
      have := hsmall a i
      rw [← hcW]
      nlinarith
  · have hlen : ∀ a i l, (zDebits inp r rd a i l).length ≤ 5 := by
      intro a i l
      unfold zDebits
      split_ifs
      · simp
      · simp
      · exact hext.debits_len a i l
    have hsub : ∀ a i l, ∀ S ∈ zDebits inp r rd a i l,
        S.toSet ⊆ (r.st.layout a).child.W_slot.toSet := by
      intro a i l S hS
      unfold zDebits at hS
      split_ifs at hS
      · cases hS
      · rw [List.mem_singleton.mp hS]; exact CakeSlot.prefixAt_subset _ _
      · exact hext.debits_sub a i l S hS
    have hct : ∀ a i l, (i, l) ∈ inp.G.edges → zChildA inp r rd a i l =
        -listVal (V ((r.st.layout a).child.reader i)) (zDebits inp r rd a i l) := by
      intro a i l hl
      unfold zChildA zDebits
      split_ifs
      · rw [listVal_nil', neg_zero]
      · rw [listVal_single, (hrd a i).2.2.2.1]
      · exact hext.child_table a i l hl
    have hple : ∀ a i l, (i, l) ∈ inp.G.edges → inp.A_mod i l + r.ext.placedVal a i l ≤
        r.ext.commonCap a i - listVal (V (inp.reader i)) (zDebits inp r rd a i l) := by
      intro a i l hl
      have hle := zsc_le_cap hr a hl
      unfold zsc at hle
      unfold zDebits
      split_ifs with h1 h2
      · rw [listVal_nil']; linarith
      · subst h2
        rw [listVal_single]
        have := pe_val hinp hr (hrd a i)
        unfold EnclosedLevelInput.mval at this
        rw [this]
        unfold mTarget zsc; linarith
      · exact hext.parent_table_le a i l hl
    have hpge : ∀ a i l, (i, l) ∈ inp.G.edges →
        listVal (V (inp.reader i)) (zDebits inp r rd a i l) <
          4 * inp.mval V i (r.st.layout a).child.W_slot.toSet →
        r.ext.commonCap a i - listVal (V (inp.reader i)) (zDebits inp r rd a i l) -
            (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i ≤
          inp.A_mod i l + r.ext.placedVal a i l := by
      intro a i l hl hlt
      have hb := hfit0 i
      unfold zDebits at hlt ⊢
      split_ifs with h1 h2 <;> split_ifs at hlt
      · subst h1
        rw [listVal_nil']
        have := (lMax_spec hr a i).2
        unfold zsc at this; linarith
      · subst h2
        rw [listVal_single]
        have := pe_val hinp hr (hrd a i)
        unfold EnclosedLevelInput.mval at this
        rw [this]
        unfold mTarget zsc; linarith
      · exact hz.fit_ge a i l hl h2 hlt
    have hble : ∀ i, r.ext.K_tax *
        ((OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i) ≤
        F_slot k / (200 * (k : ℝ)) * inp.mval V i inp.W_slot.toSet := by
      intro i
      have hKt : r.ext.K_tax = KtaxF k := hr.ext_stock.2.2.2.2
      have hfit := hr.fit (inp.cls i)
      have hδ : OracleDensePrelimV2.δcapV k = Fm k * ypow k 1245 / (400 * k) := by
        unfold OracleDensePrelimV2.δcapV
        rw [← OracleDensePrelimV2.AF5_Fm_eq, ← OracleDensePrelimV2.ypow_eq_yp]
      rw [hδ] at hfit
      have hsv : r.full.sv i = inp.mval V i inp.W_slot.toSet := hr.sv_eq i
      have hFs : F_slot k = Fm k := by
        rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
      rw [hKt, hsv, hFs]
      have hw := (hinp.mval_pos i).le
      have hK : KtaxF k * ypow k 1245 = 1 := by
        unfold KtaxF; exact inv_mul_cancel₀ (ypow_pos hk 1245).ne'
      have hKpos : 0 ≤ KtaxF k := le_trans zero_le_one (KtaxF_ge_one hk)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hF0 := (Fm_pos hk).le
      calc KtaxF k * ((OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b *
            inp.mval V i inp.W_slot.toSet)
          ≤ KtaxF k * (Fm k * ypow k 1245 / (400 * k) * inp.mval V i inp.W_slot.toSet) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfit hw) hKpos
        _ = (KtaxF k * ypow k 1245) * (Fm k / (400 * k)) * inp.mval V i inp.W_slot.toSet := by
            ring
        _ = Fm k / (400 * k) * inp.mval V i inp.W_slot.toSet := by rw [hK, one_mul]
        _ ≤ Fm k / (200 * k) * inp.mval V i inp.W_slot.toSet := by
            refine mul_le_mul_of_nonneg_right ?_ hw
            exact div_le_div_of_nonneg_left hF0 (by positivity) (by linarith)
    exact { hext with
      debits_len := hlen
      debits_sub := hsub
      child_table := hct
      parent_table_le := hple
      parent_table_ge := hpge
      bErr_le := hble }


lemma tau_eq (k : ℕ) : tau_0_tol TK.T_trial k = ypow k 35 := by
  unfold tau_0_tol; rw [ypow_def]; rfl

/-- **The matched-debit refinement** (`zeroMErrStage_spec`). Within `6 k` queries it returns a
verified discrepancy, or the refined state and extension: valid, with a title of every row that
carries no debit, with the fit error alone as the compression error (`0` at a root call), and
with every physical field of `r.st`. -/
theorem zeroMErrStage_spec {C_w : ℝ} {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hz : ZeroMErrHyp V inp r) :
    RWTree.Spec V (ZeroMErrPost C_w j₀ V inp r blk) (6 * k) (zeroMErrStage inp r) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  unfold zeroMErrStage
  refine (zReads_spec hinp hr).map fun rd hrd => ?_
  split_ifs with h
  · -- a child reader values its prefix at more than `τ₀ / 2` of `W_a`
    set a := h.choose with ha_def
    set i := h.choose_spec.choose with hi_def
    have hlt : tau_0_tol TK.T_trial k / 2 * (rd a i).2.2 < (rd a i).2.1 :=
      h.choose_spec.choose_spec
    set D := (wSlot r a).prefixAt (rd a i).1 with hD_def
    set i₂ := zRep r a i with hi₂_def
    have hsem : (EnclosedLevelOutcome.discrepancy D i i₂ : EnclosedLevelOutcome k).Sem C_w V inp := by
      have hho := hrd a i
      refine ⟨?_, ?_⟩
      · have h1 : D.toSet ⊆ (wSlot r a).toSet := CakeSlot.prefixAt_subset _ _
        have h2 := (hr.st_valid.cover a).rest_subset
        rw [TK.slotListSet_cons] at h2
        exact h1.trans (Set.subset_union_left.trans h2)
      · rw [disc_eq]
        have hDi : inp.mval V i D.toSet = mTarget inp r a i := pe_val hinp hr hho
        have hDi₂ : inp.mval V i₂ D.toSet = (rd a i).2.1 := by
          unfold EnclosedLevelInput.mval; rw [zRep_reader hr a i]; exact hho.2.2.2.1.symm
        have hWi₂ : (rd a i).2.2 = inp.mval V i₂ (r.st.layout a).child.W_slot.toSet := by
          unfold EnclosedLevelInput.mval; rw [zRep_reader hr a i]; exact hho.2.2.2.2
        have hss := hr.ext_valid.slot_share a i₂
        have hFs : F_slot k = Fm k := by
          rw [OracleDensePrelimV2.F_slot_eq, ← OracleDensePrelimV2.AF5_Fm_eq]
        rw [hFs] at hss
        obtain ⟨h0, -, hK⟩ := mTarget_bounds hinp hr a i
        have hwi := hinp.mval_pos i
        have hwi₂ := hinp.mval_pos i₂
        have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        have hF0 := (Fm_pos hk).le
        rw [tau_eq] at hlt
        have hτ0 := (ypow_pos hk 35).le
        -- row `i`'s share of `D` is tiny
        have hsi : inp.mval V i D.toSet / inp.mval V i inp.W_slot.toSet ≤
            Fm k / (200 * k * KtaxF k) := by
          rw [hDi, div_le_div_iff₀ hwi (by positivity)]
          have : mTarget inp r a i * (200 * k * KtaxF k) =
              (KtaxF k * mTarget inp r a i) * (200 * k) := by ring
          rw [this]
          have h2 := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ 200 * k)
          have e : Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) * (200 * k) =
              Fm k * inp.mval V i inp.W_slot.toSet := by field_simp
          rw [e] at h2
          linarith
        -- row `i₂`'s share of `D` is at least `τ₀ F / 4`
        have hsi₂ : ypow k 35 * (Fm k / 2) / 2 ≤
            inp.mval V i₂ D.toSet / inp.mval V i₂ inp.W_slot.toSet := by
          rw [le_div_iff₀ hwi₂, hDi₂]
          have h3 : ypow k 35 / 2 * (Fm k / 2 * inp.mval V i₂ inp.W_slot.toSet) ≤
              ypow k 35 / 2 * (rd a i).2.2 := by
            rw [hWi₂]; exact mul_le_mul_of_nonneg_left hss (by positivity)
          nlinarith
        have hgap := disc_gap hk
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        linarith
    refine ⟨⟨hsem, denseOutFrag2_discrepancy _ _ _ _ _ _ _ _, fun acct kind hout => by cases hout⟩,
      D, i, i₂, rfl⟩
  · push Not at h
    obtain ⟨hst, hext⟩ := zState_valid hinp hr hz hrd h
    refine ⟨hst, hext, fun a i => ⟨lMax inp r a i, (lMax_spec hr a i).1, ?_⟩, fun i => rfl,
      fun hj i => ?_, fun a => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · show zDebits inp r rd a i (lMax inp r a i) = []
      unfold zDebits; simp
    · show (OracleDenseStockPrelim.fitC inp r.full.sv (inp.cls i)).b * r.full.sv i = 0
      rw [fitC_b_eq_zero_of_root hinp hj.symm, zero_mul]

end ZeroMErrSpec

/-! ### The signed exchange from a witness

`exchange_done_of_wit` composes the signed range of a witness (`exZ_range_of_wit`), the thresholds
of the exchange (`exchange_thresholds`) and `OracleDenseNarrowPay.runProp334ExchangeNarrow_done_any`.
What remains for an exit is the placement itself: its validity (the hosts `W_lay` and the spare
host whole at the depot of the retained layout `dst = w.lay.rev`, with one backup per title), the
host interchangeability `hint₁`, `hint₂` in pool units, the affordability `haff` of the base
shortfall and of the arms, and the route of the call. -/

section ExchangeOfWit

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The signed range of a demand `D` in pool units `B`. -/
noncomputable def exG (k : ℕ) (D B : ℝ) : ℝ := D / (6400 * ((k : ℝ) + 4) * k * B)

/-- The exchange threshold `λ` of a range `g`. -/
noncomputable def exLam (k K : ℕ) (g : ℝ) : ℝ :=
  g / (1600 * ((k : ℝ) + 1)) / (10 ^ 7 * ((K : ℝ) + 1) ^ 3)

/-- The base threshold `η` of a range `g`. -/
noncomputable def exEta (k K : ℕ) (g : ℝ) : ℝ := exLam k K g / (100 * ((K : ℝ) + 1))

/-- **The signed exchange of Proposition 3.3.4 from a witness returns a verified outcome.** The
arms of the hosts are the witness's pieces, the witness reaches its row `u`, and the demand
`D > 0` is at most `6400 (k + 4)` times `u`'s difference of the arms. With the thresholds of the
range `g = D / (6400 (k + 4) k B_u)` and the floor `k N^{-2000} + 2 k e_h ≤ g N^{-5}`, the
narrowed exchange run is `.done`, within `4/64` of the level budget. -/
theorem exchange_done_of_wit {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroute : inp.j = 1 ∨
      (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) ∨
      OracleEncBotFull.ActivePublicNotRetained K inp)
    (hk : 0 < k) {acct : EnclosedAccount k} {run : CakeSlot} {others : List CakeSlot}
    {Hs : OracleLastStep2.ExchangeHosts k} {w : SignedRecutWit k} {u : Fin k}
    (hX : Hs.X = w.X) (hY : Hs.Y = w.Y) (hreach : WitReachable inp u w)
    (heq : inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet) {D : ℝ} (hD : 0 < D)
    (hDle : D ≤ 6400 * ((k : ℝ) + 4) * |inp.mval V u w.X.toSet - inp.mval V u w.Y.toSet|)
    (hP : (OracleDenseProp334.exchangePlacement hk acct run others Hs
      (exEta k K (exG k D (inp.mval V u (TK.slotListSet (run :: others)))))
      (exLam k K (exG k D (inp.mval V u (TK.slotListSet (run :: others)))))).Valid V inp)
    {B₀ Lp L : ℕ} (hB₀ : ∀ t, (Hs.base t).length ≤ B₀) (h1 : Hs.rest₁.length ≤ Lp)
    (h2 : Hs.rest₂.length ≤ Lp) (hLp : 1 ≤ Lp) (hL : others.length + 1 ≤ L)
    (hCw : OracleDenseProp334.C_w_334 * ((2 * (B₀ + 7 * Lp) + 4 * L + 2 + 9 : ℕ) : ℝ) ≤ C_w)
    (hnar : others.length + 2 ≤ 100 * k + 10)
    (hrun : ypow k 40 * inp.mval V inp.r_ref (TK.slotListSet (run :: others)) ≤
      inp.mval V inp.r_ref run.toSet)
    {C_star : ℝ} (hC_star : 1 ≤ C_star)
    (hscale : ScaleConditions C_star K (GlobalComplexity.cutoffD K inp.j))
    {e_h : ℝ} (he_h : 0 ≤ e_h)
    (hint₁ : ∀ a t, |inp.mval V a (TK.slotListSet Hs.rest₁) + inp.mval V a Hs.X.toSet -
      inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hint₂ : ∀ a t, |inp.mval V a (TK.slotListSet Hs.rest₂) + inp.mval V a Hs.Y.toSet -
      inp.mval V a (Hs.bk t).toSet| ≤ e_h / 4 * inp.mval V a (TK.slotListSet (run :: others)))
    (hfl : (k : ℝ) * ypow k 2000 + 2 * k * e_h ≤
      exG k D (inp.mval V u (TK.slotListSet (run :: others))) * ypow k 5)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {t₀ zmax : ℝ}
    (ht₀ : ∀ a, inp.G.rowShortfall (OracleDenseProp334.exBase V inp (run :: others) Hs) M₀ a ≤ t₀)
    (hz : ∀ a, |OracleDenseProp334.exZ V inp (run :: others) Hs a| ≤ zmax) (ht0 : 0 ≤ t₀)
    (haff : 8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * e_h) ≤ 1) :
    SpecDep V (fun o q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        o.Sem C_w V inp ∧ (∃ out, o = .done out) ∧
        OracleDenseNarrowPay.PlFrag (max 1 (3 * acct.E.length)) (others.length + 1)
          (fun _ => B₀ + 7 * Lp) acct.grants o)
      (OracleDenseNarrowPay.runProp334ExchangeNarrow inp hk acct run others Hs
        (exEta k K (exG k D (inp.mval V u (TK.slotListSet (run :: others)))))
        (exLam k K (exG k D (inp.mval V u (TK.slotListSet (run :: others)))))) := by
  have hk2 : 2 ≤ k := hinp.two_le_k
  have hKk : K < 2 * k := hinp.K_lt
  set B := inp.mval V u (TK.slotListSet (run :: others)) with hB
  have hpool : 0 < B := OracleDenseProp334.Placement.Valid.bank_pos hP u
  obtain ⟨R_B, R_T, hret, hrange⟩ := exZ_range_of_wit (pool := run :: others) hX hY hpool hreach
    heq hD hDle
  have hg : 0 < exG k D B := by
    unfold exG
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  obtain ⟨hη, hlam⟩ := exchange_thresholds (K := K) hk2 hKk hg.le he_h hfl
  have hη0 : 0 < exEta k K (exG k D B) := by
    unfold exEta exLam
    positivity
  exact OracleDenseNarrowPay.runProp334ExchangeNarrow_done_any hinp hdense hroute hk hP hB₀ h1 h2
    hLp hL hCw hnar hrun hC_star hscale hret hg hrange rfl hη0 le_rfl he_h hint₁ hint₂ hη hlam
    hM₀ ht₀ hz ht0 haff

end ExchangeOfWit

end LeanCubic.UpperBound.OracleDenseSmallEPay
