import LeanCubic.UpperBound.OracleDenseF5Probe
import LeanCubic.UpperBound.OracleDenseF5Recut
import LeanCubic.UpperBound.OracleDenseNarrowPay

/-!
# The probe of Section F.5 and the stage on the recut grants, joined

`OracleDenseF5Probe` measures, for every row, how far the call's comparisons on the recut grants
stray from what the children's accounts promise, and witnesses every positive demand by a pair of
slots. `OracleDenseF5Recut` runs Section F.5 on the recut grants once it is handed such demands.
This module joins the two. We want one runner that probes, funds the demands with the anchor,
chooses the retained layout from the row that attains the anchor, and calls an exit after close
shares on a small held chart (`runProbeAndF5`). Its specification (`runProbeAndF5_spec`) proves
that every outcome is verified, satisfies the extended fragmentation invariant at level `j`, and
holds at most `divSlotCap K j` slots if it is an account, within `(16/64)` of the level budget.

## What the module proves

1. *A state with the same pieces* (Part 1). The probe may run on a state `st` whose children record
   other tables than those of the ready hand-off `r`, as long as both place the same pieces
   (`SamePhys`). The grants, the reserve and the bank bound then read the same in both states, and
   the spare hosts of the stock meet the probe's hypotheses (`v2_spare_hyp`, from the stock's
   `F`-test `F - δ ≥ (F + δ) / 2`).
2. *The probe's guarantees give `F5Hyp`* (Part 2). The child's tolerance and the slack
   `ξ = N^{-40}` of the transfer fit `a_j / (4k)` (`lastTol_add_xi_le`), which the bounds of `F5Hyp`
   absorb. So the audit data of `mkF5Data` meet `F5Hyp` when the demand funds the compression error,
   the probe's transfer demand, an extra transfer demand and an auxiliary demand
   (`mkF5Data_hyp_probe`). The shortfall bound may carry a packet error of `k N^{-747}` of the
   reserve (`ProbeShort`). Small crops and close shares on a chart with `e_* ≥ N^{-996}` contradict
   the probe's `no_sig_keepFails` (`smallCrops_false_probe`, `sharesClose_sig_false_probe`). The
   fragmentation of the stage's outcomes follows from the children of `st`
   (`f5FragOK_of_samePhys`).
3. *A walk of links ends in a retained heavy component* (Part 3). Class-constant readings that
   differ at two rows joined by links differ by at least `1 / k` of this amount at two rows of one
   retained heavy component (`exists_retained_pair_of_wit`).
4. *The stage on a given marking* (Part 4). `runF5SettleOrDivide` is the marking of the anchor
   followed by `f5Rest` (`runF5_eq`, by definition). On a valid marking, `f5Rest` meets the stage's
   guarantees, and a close-shares outcome holds the anchor cut at the attaining mark
   (`f5Rest_spec`).
5. *The runner* (Part 5). After the probe, the runner marks the anchor once, at the largest of the
   four demands of each row (`demP`). It retains the layout opposite to the attaining row's witness
   (`chooseDst`, `exch_dst`), and runs `f5Rest` on the same marks, so no cut is asked twice. After
   close shares on a small chart, an anchor below `min(1/4, t/4)` of the attaining row's account
   leaves every row's demand unfunded at the trigger `t` (`cal_bound`), and the calibrated exit
   runs. Otherwise the attaining row's demand is positive and the anchor holds exactly `K_tax` times
   it (`PFunded`), and the exit of the demand's kind runs.

## What the module does not discharge

The two payments after close shares on a small chart enter as exits of `ProbeCallbacks`, with the
obligations `exch_spec` (Proposition 3.3.4) and `fit_spec` (Lemma D.1) of `ProbeCallbacks.Valid`.
Each exit receives what the runner learned (`PSmallECtx`, `PFunded`), and the exchange exit can use
`exch_dst` and `exists_retained_pair_of_wit`.

* *The exchange of Proposition 3.3.4 does not follow from the probe's witness.* We meant to grant
  the held chart to the depot and call `OracleDenseNarrowPay.runProp334ExchangeNarrow_done_any` on
  the pool `C ⊔ R`. Its hypotheses need every row's exchange reading
  `z_a = (v_a(Y) - v_a(X)) / v_a(C ⊔ R)` bounded by `zmax` with `8 k² (t₀ + 2 zmax + 2 e_h) ≤ 1`.
  The probe bounds the gap of the attaining row only from below, and its witness slots may be worth
  up to about `F σ_a(W)`, while the pool is worth at most about `(τ_R + F / (200k)) σ_a(W)` in the
  attaining row. So `|z|` can reach the order of `200 k`. Halving both slots keeps half the gap of
  the attaining row, but does not bound the readings of the other rows. The run also needs the
  route hypothesis (`j = 1`, a sparse graph, or `ActivePublicNotRetained`), which the data of
  Section F.5 do not give at an enclosed call, and a new proof that the account stays valid once
  the held chart is granted.
* *The private-price payment of Lemma D.1 is not built.* The plan was to read the scores of the
  granted layout on the attaining row's class as `ρ` times the normalized table plus a column
  constant, so that `fitC` applies to them. A payment by `payLayoutNarrow` would still need a
  certified plan (`LCert`, including `Progress` for the graph after the batch), `ScOK` on the
  holdings, and the validity of the account with the held chart granted at the depot.

## Where this departs from the prompt

* *`lastTol + ξ ≤ a_j / (4k)`, not `a_j / (8k)`.* The tolerance of a division child is exactly
  `a_{j+1} / k = a_j / (8k)` (`OracleDenseF5Recut.lastTol_le`), so the prompt's bound is false.
  The bounds of `F5Hyp` have room for the factor `2`.
* *The packet error does not enter `no_sig_keepFails`.* The probe's guarantee has no packet term,
  so the contradiction of close shares holds for `e_* ≥ N^{-996}` with or without packets, and the
  threshold `N^{-640}` is a corollary (`sharesClose_sig_false_probe_640`).
* *The bridge has its own context `BridgeCtx` on `st`.* `OracleDenseF5Recut.RecutCtx` asks for the
  records of the children of `r.st`, while the probe's children run on `st`. Since the stage's data
  read only the pieces, we restate the steps that read the children (`BridgeCtx.lastFacts`,
  `frag_of_decomp_b`, `crop_le_b`, `crop_card_sum_b`).
* *The retained heavy components take the cutoffs of the exchange run*, namely
  `cutoffD K j` and `retCutNat K j`. At a dense level `levelCutoff K j = cutoffD K j`.
* *One test decides the calibrated exit*: the anchor's share of the attaining row's account. A row
  without positive demand passes it, since its anchor is empty. The test needs `e_* ≤ 1/8` and
  `t ≥ N^{-83}`.
* *`C_w ≥ C_w_f5_probe = 6 · 10^{10}`*, which is the probe's constant and exceeds `100000`. The
  runner uses `(15/64)` of the budget.
-/

namespace LeanCubic.UpperBound.OracleDenseF5ProbeBridge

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
open LeanCubic.UpperBound.OracleDenseHandOff
open LeanCubic.UpperBound.OracleDenseF5Probe
open LeanCubic.UpperBound.OracleDenseF5Recut (spI spareHost mkF5Data shellByPos recHeld recMatch
  recHeld_of recMatch_of retBase homeB F5DoneShape F5Extra F5FragOK SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (atom wI tI wO tO depot₀ AIdx c2Bank)
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: A preliminary state with the same pieces, and the spare hosts

The probe may run on a preliminary state `st` that differs from the ready hand-off `r.st` in
what the children's tables record (their tables, classes and caps) and in the compression error,
as long as both place the same pieces. We record this in `SamePhys r st`. The grants, the reserve
and the bank bound of a layout then read the same in both states, and the spare hosts of the
stock (Lemma A.4) meet the hypotheses of the probe. -/

section SamePhysSec

variable {n K k : ℕ}

/-- **The state `st` places the same pieces as the ready hand-off `r`.** The two states share the
placed pieces, the shell grants, the reserve, the children's working slots, graphs and entry
matchings, the anchor host and the reserve values `c_i^0`. The compression error of `st` still fits
the anchor at `K_tax = N^{1245}`. -/
structure SamePhys (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) : Prop where
  placed : ∀ a, (st.layout a).placed = (r.st.layout a).placed
  shells : ∀ a, (st.layout a).shellGrants = (r.st.layout a).shellGrants
  reserve : ∀ a, (st.layout a).reserve = (r.st.layout a).reserve
  W_slot : ∀ a, (st.layout a).child.W_slot = (r.st.layout a).child.W_slot
  graph : ∀ a, (st.layout a).child.G = (r.st.layout a).child.G ∧
    (st.layout a).child.M₀ = (r.st.layout a).child.M₀
  anchor : st.anchorHost = r.st.anchorHost ∧ st.c0 = r.st.c0
  bErr_fit : ∀ i, KtaxF k * st.bErr i ≤ Fm k * r.full.sv i / (200 * k)

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k} {st : DensePrelimState n K k}

/-- The ready hand-off places its own pieces. -/
theorem samePhys_self (hr : r.Valid j₀ V inp) : SamePhys r r.st :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    fun i => by rw [hr.sv_eq]; exact hr.bErr_strict i⟩

/-- A state that changes only what the children record, and keeps a compression error that fits
the anchor, places the same pieces. -/
theorem samePhys_of_layout {st' : DensePrelimState n K k} (h : SamePhys r st)
    (hpl : ∀ a, (st'.layout a).placed = (st.layout a).placed)
    (hsh : ∀ a, (st'.layout a).shellGrants = (st.layout a).shellGrants)
    (hres : ∀ a, (st'.layout a).reserve = (st.layout a).reserve)
    (hW : ∀ a, (st'.layout a).child.W_slot = (st.layout a).child.W_slot)
    (hG : ∀ a, (st'.layout a).child.G = (st.layout a).child.G)
    (hM : ∀ a, (st'.layout a).child.M₀ = (st.layout a).child.M₀)
    (hA : st'.anchorHost = st.anchorHost) (hc0 : st'.c0 = st.c0)
    (hb : ∀ i, KtaxF k * st'.bErr i ≤ Fm k * r.full.sv i / (200 * k)) : SamePhys r st' :=
  ⟨fun a => (hpl a).trans (h.placed a), fun a => (hsh a).trans (h.shells a),
    fun a => (hres a).trans (h.reserve a), fun a => (hW a).trans (h.W_slot a),
    fun a => ⟨(hG a).trans (h.graph a).1, (hM a).trans (h.graph a).2⟩,
    ⟨hA.trans h.anchor.1, hc0.trans h.anchor.2⟩, hb⟩

lemma SamePhys.intact (h : SamePhys r st) (a : Fin 2) (cg : Fin k → List CakeSlot) :
    intactGrants st a cg = intactGrants r.st a cg := by
  funext x; unfold intactGrants; rw [h.placed a]

lemma SamePhys.layRes (h : SamePhys r st) (a : Fin 2) : layReserve st a = layReserve r.st a := by
  unfold layReserve; rw [h.reserve a]

lemma SamePhys.bankOK_iff (h : SamePhys r st) (a : Fin 2) (t : ChildStep n K k) :
    BankOK V inp st a t ↔ BankOK V inp r.st a t := by
  unfold BankOK; rw [h.layRes a]

lemma SamePhys.keepFails_iff (h : SamePhys r st) (a : Fin 2) (steps : List (ChildStep n K k))
    (cg : Fin k → List CakeSlot) :
    KeepFails V inp st a steps cg ↔ KeepFails V inp r.st a steps cg := by
  unfold KeepFails; rw [h.layRes a, h.intact a]

lemma SamePhys.reserve_le (h : SamePhys r st) (hr : r.Valid j₀ V inp) (a : Fin 2) :
    (st.layout a).reserve.length ≤ 1 := by
  rw [h.reserve a, hr.reserve_eq a]; split_ifs <;> simp

/-- The compression error of `st` fits the anchor, in the call's units. -/
lemma SamePhys.bErr_fit' (h : SamePhys r st) (hr : r.Valid j₀ V inp) (i : Fin k) :
    KtaxF k * st.bErr i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) := by
  have := h.bErr_fit i; rwa [hr.sv_eq] at this

/-- The spare host of layout `a` is the special slot `2` or `3`, and the working slot of layout `a`
is the special slot `0` or `1`. -/
lemma spI_ne_wI (a : Fin 2) : spI a ≠ wI a := by fin_cases a <;> decide

open LeanCubic.UpperBound.OracleDenseC2Prelim (qS ηS δS) in
/-- **The spare hosts meet the hypotheses of the probe** (Lemma A.4): each lies in the working
slot, avoids the working slot of its layout, and is worth at least half of it to every row. The
last fact is the stock's `F`-test, `F - δ ≥ (F + δ) / 2`. -/
theorem v2_spare_hyp (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (h : SamePhys r st) :
    (∀ a, (spareHost r a).toSet ⊆ inp.W_slot.toSet) ∧
    (∀ a, Disjoint (st.layout a).child.W_slot.toSet (spareHost r a).toSet) ∧
    (∀ a row, (V (inp.reader row)).val (st.layout a).child.W_slot.toSet / 2 ≤
      (V (inp.reader row)).val (spareHost r a).toSet) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨h8, hsp⟩ := OracleDenseF5Recut.v2_special hr
  obtain ⟨-, hdisj, -⟩ := OracleDenseF5Recut.v2_special_facts hinp hr
  have hW : ∀ a, (st.layout a).child.W_slot = atom r.lay.S (.sp (wI a)) :=
    fun a => (h.W_slot a).trans (hr.W_slot a)
  -- the `F`-test of a special slot, in the row's measure
  have hF : ∀ (i : Fin 8) (row : Fin k),
      |inp.mval V row (atom r.lay.S (.sp i)).toSet / inp.mval V row inp.W_slot.toSet - Fm k| ≤
        δS k := by
    intro i row
    have h1 := hr.stock_valid.hPubFTest ⟨i.val, Nat.lt_of_lt_of_le i.isLt h8⟩ row
    rw [← hsp i, OracleDenseF5Recut.v2_normVal hinp hr, OracleDenseF5Recut.v2_F hr,
      hr.P_prec.2.2] at h1
    exact h1
  refine ⟨fun a => ?_, fun a => ?_, fun a row => ?_⟩
  · unfold spareHost
    rw [hsp]
    exact hr.stock_valid.hPubSub _
  · rw [hW a]; unfold spareHost
    exact hdisj _ _ (spI_ne_wI a).symm
  · have hδ := OracleDenseC2Prelim.δS_τR_le hk
    have hτ := (OracleDenseC2Prelim.τR_pos hk).le
    rw [← AF5_Fm_eq] at hδ
    have hw := hinp.mval_pos row
    have h1 := (abs_le.mp (hF (wI a) row)).2
    have h2 := (abs_le.mp (hF (spI a) row)).1
    have h1' : inp.mval V row (atom r.lay.S (.sp (wI a))).toSet ≤
        (Fm k + δS k) * inp.mval V row inp.W_slot.toSet := by
      have : inp.mval V row (atom r.lay.S (.sp (wI a))).toSet / inp.mval V row inp.W_slot.toSet ≤
          Fm k + δS k := by linarith
      rwa [div_le_iff₀ hw] at this
    have h2' : (Fm k - δS k) * inp.mval V row inp.W_slot.toSet ≤
        inp.mval V row (atom r.lay.S (.sp (spI a))).toSet := by
      have : Fm k - δS k ≤
          inp.mval V row (atom r.lay.S (.sp (spI a))).toSet / inp.mval V row inp.W_slot.toSet := by
        linarith
      rwa [le_div_iff₀ hw] at this
    have hFp := Fm_pos hk
    have hδ0 : 0 ≤ δS k := (OracleDenseC2Prelim.δS_pos hk).le
    rw [hW a]; unfold spareHost
    show inp.mval V row _ / 2 ≤ inp.mval V row _
    nlinarith

end SamePhysSec


/-! ## Part 2: The probe's guarantees give the hypotheses of Section F.5

The probe bounds every row's shortfall on the intact grants by `(β + ξ) EffVal + b_i + D_i`, where
`β` is the last child's tolerance and `ξ = N^{-40}` is the slack of the transfer
(`RecutProbeRes.Valid.short_bound`). Since `β ≤ a_j / (8k)` and `a_j / k ≥ N^{-22}`, the slack
fits easily: `β + ξ ≤ a_j / (4k)` (`lastTol_add_xi_le`). The bounds of `F5Hyp` have room for
this, so the audit data of `OracleDenseF5Recut.mkF5Data` meet `F5Hyp` when the demand of every row
funds its compression error and its transfer demand (`mkF5Data_hyp_probe`). -/

section XiBridge

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- `a_j / k ≥ N^{-22}`. -/
lemma atol_ge (hinp : inp.Valid j₀ V) : ypow k 22 ≤ a_tol TK.A_trial k inp.j / k := by
  have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
  rwa [ypow_def] at ha

/-- `ξ = N^{-40}` is at most an eighth of `a_j / k`. -/
lemma xiTol_le_atol (hinp : inp.Valid j₀ V) : xiTol k ≤ a_tol TK.A_trial k inp.j / k / 8 := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have ha := atol_ge hinp
  have e : ypow k 40 = ypow k 22 * ypow k 18 := ypow_add' k (by norm_num)
  have h18 : ypow k 18 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hp22 := (ypow_pos hk 22).le
  unfold xiTol
  rw [e]
  nlinarith

/-- **The child's tolerance and the slack of the transfer fit a quarter of `a_j / k`.** The
tolerance alone may reach `a_j / (8k)` exactly (`OracleDenseF5Recut.lastTol_le`), so the sum is
bounded by `a_j / (4k)`, which the bounds of `F5Hyp` absorb. -/
lemma lastTol_add_xi_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (t : ChildStep n K k) :
    lastTol K k inp.j t + xiTol k ≤ a_tol TK.A_trial k inp.j / k / 4 := by
  have h1 := OracleDenseF5Recut.lastTol_le hinp hdense t
  have h2 := xiTol_le_atol hinp
  linarith

/-- The arithmetic of the retained shortfall bound, with the tolerance `τ ≤ α / 4`. -/
lemma short_ret_arith4 {α τ θ Kt ev c b p D dem q : ℝ} (hα : 0 ≤ α) (hτ : τ ≤ α / 4)
    (hev : 0 ≤ ev) (hc : 0 ≤ c) (hb : b ≤ dem) (hD : D ≤ dem) (hdem : 0 ≤ dem)
    (hp : p ≤ q * c) (hq : q ≤ α * (θ / 4) / 2) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1)
    (hKt : 8 ≤ α * (θ / 4) * Kt) :
    τ * ev + b + p + D ≤ α / 2 * (ev + c + Kt * dem) := by
  have h1 : τ * ev ≤ α / 4 * ev := mul_le_mul_of_nonneg_right hτ hev
  have h2 : α / 4 * ev ≤ α / 2 * ev := by nlinarith
  have h3 : q * c ≤ α * (θ / 4) / 2 * c := mul_le_mul_of_nonneg_right hq hc
  have hαθ : α * (θ / 4) ≤ α := by nlinarith
  have h4 : α * (θ / 4) / 2 * c ≤ α / 2 * c := by nlinarith
  have hαθ0 : 0 ≤ α * (θ / 4) := by positivity
  have hKt0 : 0 ≤ Kt := by
    by_contra hn; push Not at hn
    nlinarith
  have hKt' : 8 ≤ α * Kt := le_trans hKt (by nlinarith)
  have h5 : 2 * dem ≤ α / 2 * (Kt * dem) := by nlinarith
  nlinarith

/-- The arithmetic of the source shortfall bound, with the tolerance `τ ≤ α / 4`. -/
lemma short_src_arith4 {α τ θ Kt ev c b p D dem q : ℝ} (hα : 0 ≤ α) (hτ : τ ≤ α / 4)
    (hev : 0 ≤ ev) (hc : 0 ≤ c) (hb : b ≤ dem) (hD : D ≤ dem) (hdem : 0 ≤ dem)
    (hp : p ≤ q * c) (hq : q ≤ α * (θ / 4) / 2) (hθ0 : 0 ≤ θ) (hKt : 8 ≤ α * (θ / 4) * Kt) :
    τ * ev + b + p + D ≤ α * (ev + θ / 4 * (c + Kt * dem)) := by
  have h1 : τ * ev ≤ α / 4 * ev := mul_le_mul_of_nonneg_right hτ hev
  have h2 : α / 4 * ev ≤ α * ev := by nlinarith
  have h3 : q * c ≤ α * (θ / 4) / 2 * c := mul_le_mul_of_nonneg_right hq hc
  have hαθ0 : 0 ≤ α * (θ / 4) := by positivity
  have h4 : α * (θ / 4) / 2 * c ≤ α * (θ / 4) * c := by nlinarith
  have h5 : 2 * dem ≤ α * (θ / 4) * (Kt * dem) := by nlinarith
  nlinarith

/-- A packet error of `k N^{-747}` of the reserve fits the anchor's tax bound. -/
lemma pkt_coef_le (hinp : inp.Valid j₀ V) :
    (k : ℝ) * ypow k 747 ≤ a_tol TK.A_trial k inp.j / k * (θf k / 4) / 2 := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have h := (OracleDenseF5Recut.tax_facts hinp).2
  have h747 : ypow k 747 ≤ ypow k 498 := ypow_anti hk (by norm_num)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact le_trans (mul_le_mul_of_nonneg_left h747 hk0) h

end XiBridge

section Ctx

variable {n K k : ℕ}

/-- **What the bridge knows about the call, the ready hand-off and the probe's state.** These are
the hypotheses of the probe on `st`, with the ready hand-off `r` placing the same pieces. -/
structure BridgeCtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) : Prop where
  hCw : 0 ≤ C_w
  inp_valid : inp.Valid j₀ V
  dense : inp.j ≤ GlobalComplexity.levelsH K
  ready : r.Valid j₀ V inp
  same : SamePhys r st
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp st ext
  record : ∀ a, LayoutRecord.Valid C_w j₀ V inp (st.layout a).child (steps a)
  cover : ∀ a t, (steps a).getLast? = some t →
    SetCover (st.layout a).child.W_slot.toSet (recut a) (outRest t.input.W_slot t.out)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

/-- The hypotheses of the probe give the context of the bridge. -/
theorem BridgeCtx.of_probeHyp {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {sh : Fin 2 → CakeSlot} (hCw : 0 ≤ C_w) (hr : r.Valid j₀ V inp) (hsp : SamePhys r st)
    (h : ProbeHyp C_w j₀ V inp st ext blk sh steps recut) :
    BridgeCtx C_w j₀ V inp r st ext steps recut :=
  ⟨hCw, h.inp_valid, h.dense, hr, hsp, h.st_valid, h.ext_valid, h.record,
    fun a t ht => (h.recut_ok a).1 t ht⟩

lemma BridgeCtx.hk (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) : 1 ≤ k :=
  le_trans (by norm_num) hc.inp_valid.two_le_k

lemma BridgeCtx.last (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2) :
    ∃ t, (steps a).getLast? = some t := by
  obtain ⟨s, rest, hsteps, -⟩ := (hc.record a).head
  rw [hsteps, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
  exact ⟨_, rfl⟩

/-- **The last child's facts on the recut grants**, read on the pieces of the ready hand-off. -/
lemma BridgeCtx.lastFacts (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2)
    {t : ChildStep n K k} (ht : (steps a).getLast? = some t) :
    SlotCover inp.W_slot (intactGrants r.st a (recut a))
        ((lastHeld t).map TK.WeightedSlot.slot ++ (layReserve r.st a).toList) ∧
      HeldOK K inp.j (lastHeld t) ∧ inp.G.IsPerfectMatching (lastMatch t) := by
  have h := OracleDenseF5Recut.last_child_facts hc.hCw hc.inp_valid hc.st_valid hc.ext_valid a
    (hc.same.reserve_le hc.ready a) (hc.record a) ht (hc.cover a t ht)
  rw [hc.same.intact a, hc.same.layRes a] at h
  exact h

end Ctx

section Demand

variable {n K k : ℕ}

/-- **The demand that Section F.5 funds in row `i`**: the largest of the transfer demand `Dt`
(the probe's demand, or a larger one with an extra witness), the compression error and the
auxiliary demand. -/
noncomputable def demOf (st : DensePrelimState n K k) (Dt aux : Fin k → ℝ) (i : Fin k) : ℝ :=
  max (max (Dt i) (st.bErr i)) (aux i)

variable {st : DensePrelimState n K k} {Dt aux : Fin k → ℝ}

lemma le_demOf_D (i : Fin k) : Dt i ≤ demOf st Dt aux i := (le_max_left _ _).trans (le_max_left _ _)
lemma le_demOf_b (i : Fin k) : st.bErr i ≤ demOf st Dt aux i :=
  (le_max_right _ _).trans (le_max_left _ _)
lemma le_demOf_aux (i : Fin k) : aux i ≤ demOf st Dt aux i := le_max_right _ _

/-- The demand is one of its three parts. -/
lemma demOf_cases (i : Fin k) :
    demOf st Dt aux i = aux i ∨ demOf st Dt aux i = st.bErr i ∨ demOf st Dt aux i = Dt i := by
  unfold demOf
  rcases le_total (max (Dt i) (st.bErr i)) (aux i) with h | h
  · left; exact max_eq_right h
  · right
    rw [max_eq_left h]
    rcases le_total (Dt i) (st.bErr i) with h' | h'
    · left; exact max_eq_right h'
    · right; exact max_eq_left h'

/-- The transfer demand with an extra witness: the larger of the probe's demand and an extra
demand. -/
noncomputable def DtOf (res : RecutProbeRes k) (extraD : Fin k → ℝ) (i : Fin k) : ℝ :=
  max (res.D_tr i) (extraD i)

end Demand

section ShortIn

variable {n K k : ℕ}

/-- **The shortfall bound that the bridge uses.** Every row's shortfall on the intact grants of
`st` exceeds the child's tolerance and the slack `ξ` by at most its compression error, a packet
error `pkt i` of at most `k N^{-747}` of the reserve, and the transfer demand `Dt i`. The probe
gives it with `pkt = 0` (`ProbeShort.of_probe`). -/
structure ProbeShort (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (Dt pkt : Fin k → ℝ) : Prop where
  short : ∀ a t, (steps a).getLast? = some t → ∀ i,
    inp.G.rowShortfall (effScoreOf V inp (intactGrants st a (recut a)) (lastHeld t))
        (lastMatch t) i ≤
      (lastTol K k inp.j t + xiTol k) * TK.wslotEffVal (V (inp.reader i)) (lastHeld t) +
        st.bErr i + pkt i + Dt i
  pkt_nonneg : ∀ i, 0 ≤ pkt i
  pkt_le : ∀ i, pkt i ≤ (k : ℝ) * ypow k 747 * inp.mval V i (optSet (layReserve st 0))

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {st : DensePrelimState n K k}
  {ext : DenseAuditExtData n K k} {sh : Fin 2 → CakeSlot} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- The probe's shortfall bound, without packet error. -/
theorem ProbeShort.of_probe (hk : 1 ≤ k) {res : RecutProbeRes k}
    (hres : res.Valid V inp st ext sh steps recut) :
    ProbeShort V inp st steps recut res.D_tr 0 :=
  ⟨fun a t ht i => by simpa using hres.short_bound a t ht i, fun _ => le_rfl,
    fun i => by
      have := mval_nonneg (V := V) (inp := inp) i (optSet (layReserve st 0))
      have := (ypow_pos hk 747).le
      show (0 : ℝ) ≤ _
      positivity⟩

/-- A larger transfer demand keeps the bound. -/
theorem ProbeShort.mono {Dt Dt' pkt : Fin k → ℝ} (h : ProbeShort V inp st steps recut Dt pkt)
    (hD : ∀ i, Dt i ≤ Dt' i) : ProbeShort V inp st steps recut Dt' pkt :=
  ⟨fun a t ht i => (h.short a t ht i).trans (by linarith [hD i]), h.pkt_nonneg, h.pkt_le⟩

end ShortIn


section HypProbe

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

/-- **`F5Hyp` from the probe's guarantees.** The audit data of `OracleDenseF5Recut.mkF5Data`, with
the demand `demOf st Dt aux`, meet every hypothesis of the Section F.5 stage, whatever the retained
layout `dst`, once the recorded effective values and reserve values are exact. The transfer demand
`Dt` may be the probe's demand or a larger one with an extra witness, and the shortfall bound may
carry a packet error (`ProbeShort`). -/
theorem mkF5Data_hyp_probe (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    {Dt pkt aux : Fin k → ℝ} (hsh : ProbeShort V inp st steps recut Dt pkt)
    (hDt0 : ∀ i, 0 ≤ Dt i)
    (hDtfit : ∀ i, KtaxF k * Dt i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    (hauxle : ∀ i, KtaxF k * aux i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k))
    (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ}
    (hsR : ∀ a, sR a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst)))
    (hsS : ∀ a, sS a = TK.wslotEffVal (V (inp.reader a)) (recHeld (steps dst.rev)))
    (hc0 : ∀ a, c0 a = inp.mval V a (optSet (layReserve r.st dst))) :
    F5Hyp V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux)) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hdense := hc.dense
  obtain ⟨t, ht⟩ := hc.last dst
  obtain ⟨u, hu⟩ := hc.last dst.rev
  obtain ⟨hcovR, hheldR, hMR⟩ := hc.lastFacts dst ht
  obtain ⟨hcovS, hheldS, hMS⟩ := hc.lastFacts dst.rev hu
  set dem := demOf st Dt aux with hdem_def
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  have hE : d.E = lastHeld t := recHeld_of ht
  have hM : d.M = lastMatch t := recMatch_of ht
  have hEs : d.srcE = lastHeld u := recHeld_of hu
  have hMs : d.srcM = lastMatch u := recMatch_of hu
  have hCC : layReserve r.st dst.rev = layReserve r.st dst := by
    rw [OracleDenseF5Recut.v2_layReserve hr, OracleDenseF5Recut.v2_layReserve hr dst]
  have hC0 : layReserve st 0 = layReserve r.st dst := by
    rw [hc.same.layRes 0]; exact (OracleDenseF5Recut.v2_layReserve hr dst).symm
  -- the demands
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hdem0 : ∀ a, 0 ≤ dem a := fun a => (hDt0 a).trans (le_demOf_D a)
  have hdemfit : ∀ a, KtaxF k * dem a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    show KtaxF k * max (max (Dt a) (st.bErr a)) (aux a) ≤ _
    rw [mul_max_of_nonneg _ _ hKpos.le, mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (max_le (hDtfit a) (hc.same.bErr_fit' hr a)) (hauxle a)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hFW : ∀ a, 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
    fun a => mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
  -- the tolerances
  have hα : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have := a_tol_nonneg hk TK.A_trial inp.j; positivity
  have hKt := (OracleDenseF5Recut.tax_facts hinp).1
  have hq := pkt_coef_le hinp
  have hθ1 := θf_le_one hk
  -- the retained layout reorders the intact grants
  have hperm := OracleDenseF5Recut.retGrants_perm (steps := steps) (recut := recut) hinp hr dst hP
    sR sS c0 dem
  have hsc : effScoreOf V inp (d.retGrants d.shellGrants [d.anchorHost]) d.E =
      effScoreOf V inp (intactGrants r.st dst (recut dst)) (lastHeld t) := by
    rw [hE]
    exact OracleDenseF5Recut.effScoreOf_congr (fun l => (slotListSet_perm (hperm l)).symm) _
  -- the swaps of the source layout
  obtain ⟨hs, hεA, hεT⟩ := OracleDenseF5Recut.v2_swapHyp hinp hr dst.rev (recut dst.rev)
  rw [Fin.rev_rev] at hs hεT
  have hsrc := src_facts (V := V) (inp := inp) hk d (B₀ := homeB r 0) (B₁ := homeB r 1)
    (dep := depot₀ inp) (g := intactGrants r.st dst.rev (recut dst.rev)) rfl
    (by unfold F5Data.srcRestList; rw [hEs]; exact hcovS) hs (by rw [hMs]; exact hMS)
    (fun i => 5 * r.P.e0 r.lay.S.kind * inp.mval V i r.lay.S.C0.toSet) hεA hεT
    (fun a => by
      rw [hEs, hMs]
      have h1 := hsh.short dst.rev u hu a
      rw [hc.same.intact] at h1
      have h2 := lastTol_add_xi_le hinp hdense u
      have hev := held_effVal_nonneg hheldS hk (V (inp.reader a))
      have hp := hsh.pkt_le a
      rw [hC0] at hp
      have hc' := mval_nonneg (V := V) (inp := inp) a (optSet (layReserve r.st dst))
      refine h1.trans ?_
      show _ ≤ a_tol TK.A_trial k inp.j / k * (_ + θf k / 4 *
        (inp.mval V a (optSet (layReserve r.st dst.rev)) + KtaxF k * dem a))
      rw [hCC]
      exact short_src_arith4 hα h2 hev hc' (le_demOf_b a) (le_demOf_D a) (hdem0 a) hp hq
        (θf_pos hk).le hKt)
    (fun a => OracleDenseF5Recut.v2_interchange_fits hinp hr dst.rev a)
    (fun a => mul_nonneg hKpos.le (hdem0 a))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hsrc.1, ?_, ?_, ?_, hsrc.2, ?_, hKpos, hdem0, ?_, ?_, ?_, ?_⟩
  · -- cover
    have h := cover_perm (SetCover.ofSlotCover hcovR) hperm
    unfold F5Data.retRest
    rw [hE]
    exact h.toSlotCover
  · -- the anchor host is off the shell
    obtain ⟨-, hdisj, -⟩ := OracleDenseF5Recut.v2_special_facts hinp hr
    show Disjoint r.st.anchorHost.toSet (atom r.lay.S (.sp (tI dst))).toSet
    rw [hr.anchor]; exact hdisj 6 (tI dst) (fun h => OracleDenseF5Recut.tI_ne_six dst h.symm)
  · rw [hE]; exact hheldR
  · intro a; exact hsR a
  · rw [hM]; exact hMR
  · -- the retained shortfall
    intro a
    rw [hsc, hM]
    have h1 := hsh.short dst t ht a
    rw [hc.same.intact] at h1
    have h2 := lastTol_add_xi_le hinp hdense t
    have hev := held_effVal_nonneg hheldR hk (V (inp.reader a))
    have hp := hsh.pkt_le a
    rw [hC0] at hp
    have hc' := mval_nonneg (V := V) (inp := inp) a (optSet (layReserve r.st dst))
    refine h1.trans ?_
    rw [hE]
    have := short_ret_arith4 hα h2 hev hc' (le_demOf_b a) (le_demOf_D a) (hdem0 a) hp hq
      (θf_pos hk).le hθ1 hKt
    calc _ ≤ _ := this
      _ = a_tol TK.A_trial k inp.j / k / 2 * (TK.wslotEffVal (V (inp.reader a))
          (lastHeld t) + inp.mval V a (optSet d.C) + d.Ktax * d.demand a) := rfl
  · intro a
    show c0 a ≤ 2 * inp.mval V a (optSet (layReserve r.st dst))
    rw [hc0 a]
    have := mval_nonneg (V := V) (inp := inp) a (optSet (layReserve r.st dst))
    linarith
  · rw [hEs]; exact hheldS
  · intro a; exact hsS a
  · rw [hMs]; exact hMS
  · intro a
    show inp.mval V a (optSet (layReserve r.st dst.rev)) ≤ c0 a
    rw [hc0 a, hCC]
  · -- every demand fits the threshold `F / (100 k)`
    intro a
    have h := hdemfit a
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        Fm k * inp.mval V a inp.W_slot.toSet / (100 * k) :=
      div_le_div_of_nonneg_left (hFW a) (by positivity) (by linarith)
    exact h.trans this
  · -- and the anchor host
    intro a
    have h := hdemfit a
    have hA := OracleDenseF5Recut.v2_anchor_val hinp hr a
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
        99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
      rw [div_le_iff₀ (by positivity)]
      have := hFW a
      nlinarith
    exact h.trans (this.trans hA)
  · intro l
    have := hr.shell_ref hinp dst (shellTitle (depot₀ inp) l)
    rw [← AF5_Fm_eq] at this
    exact this
  · intro a
    show 0 ≤ c0 a
    rw [hc0 a]; exact mval_nonneg _ _

end HypProbe


/-! ### Small crops and close shares on a significant chart cannot occur

Both restorations failed, so by the probe's `no_sig_keepFails` no layout's kept outcome satisfies
the bank bound with every compression error and probe demand below `N^{-100}` of its chart. Small
crops give exactly this for the source layout, and close shares with a significant held chart give
it for the retained layout. The packet error never enters this guarantee of the probe, so the
threshold `e_* ≥ N^{-996}` serves with and without packets. -/

section NoSigProbe

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {sh : Fin 2 → CakeSlot} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

/-- **Small crops cannot follow failed restorations.** -/
theorem smallCrops_false_probe (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext sh steps recut)
    {Dt aux : Fin k → ℝ} (hD : ∀ i, res.D_tr i ≤ Dt i) (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ} {acct : EnclosedAccount k} {held crops : List (TK.WeightedSlot (Fin k))}
    (hx : F5Extra V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux))
      (.smallCrops acct held crops)) : False := by
  obtain ⟨Δ, hΔ, hf⟩ := hx
  obtain ⟨u, hu⟩ := hc.last dst.rev
  obtain ⟨hcovS, hheldS, -⟩ := hc.lastFacts dst.rev hu
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux)
  have hEs : d.srcE = lastHeld u := recHeld_of hu
  have hpw : ((lastHeld u).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet :=
    (List.pairwise_append.mp hcovS.rest_pw).1
  have hθ := θf_pos hk
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  refine hres.no_sig_keepFails dst.rev u hu ((hc.same.bankOK_iff dst.rev u).mpr fun i => ?_)
    (fun i => ?_) (fun i => ?_)
  · obtain ⟨-, hci, -⟩ := hf i
    rw [hEs] at hci
    have hc0' := mval_nonneg (V := V) (inp := inp) i (optSet d.srcC)
    exact bank_smallCrops (c := inp.mval V i (optSet d.srcC)) (D := inp.mval V i (optSet d.srcC))
      hheldS hk (V (inp.reader i)) hpw hc0' (by linarith) (by rw [mul_comm]; exact hci) hΔ
  · have := (hf i).1; rwa [hEs] at this
  · obtain ⟨hspos, hci, hdi⟩ := hf i
    rw [hEs] at hspos hci hdi
    have hc0' := mval_nonneg (V := V) (inp := inp) i (optSet d.srcC)
    have hdem0 : 0 ≤ demOf st Dt aux i :=
      ((hres.D_nonneg i).trans (hD i)).trans (le_demOf_D i)
    have hcs := OracleDenseF5Recut.dStar_div_θ hk hΔ hc0' hci
    have hds := OracleDenseF5Recut.dStar_div_θ hk hΔ (mul_nonneg hKpos.le hdem0) hdi
    have hq0 : (0 : ℝ) ≤ (k : ℝ) * ypow k 498 := by have := (ypow_pos hk 498).le; positivity
    have := OracleDenseF5Recut.small_arith hspos.le hKpos (le_demOf_b i)
      ((hD i).trans (le_demOf_D i)) (p := 0) (mul_nonneg hq0 hc0') hq0 hcs hds
      (OracleDenseF5Recut.small_coef hk)
    simpa using this

/-- The bank bound from a share `e ≥ N^{-1000}` of the bank on the held chart. -/
lemma bank_share {E : List (TK.WeightedSlot (Fin k))} {K' j : ℕ} (h : HeldOK K' j E)
    (hk : 1 ≤ k) (v : CakeValuation)
    (hpw : (E.map TK.WeightedSlot.slot).Pairwise fun (S T : CakeSlot) => Disjoint S.toSet T.toSet)
    {c e : ℝ} (he : ypow k 1000 ≤ e) (hc : 0 ≤ c)
    (hsig : e * (v.val (TK.wslotSet E) + c) ≤ v.val (TK.wslotSet E)) :
    ypow k 2000 * (v.val (TK.wslotSet E) + c) ≤ TK.wslotEffVal v E := by
  have hge := held_effVal_ge h v hpw
  have hP0 := v.val_nonneg (TK.wslotSet E)
  have hPc : 0 ≤ v.val (TK.wslotSet E) + c := by linarith
  have e1 : ypow k 2000 = ypow k 84 * ypow k 1000 * ypow k 916 := by
    rw [← ypow_add' k rfl, ← ypow_add' k rfl]
  have h916 : ypow k 916 ≤ 1 := ypow_le_one hk 916
  have hp84 := (ypow_pos hk 84).le
  have hp1000 := (ypow_pos hk 1000).le
  have h1 : ypow k 2000 * (v.val (TK.wslotSet E) + c) ≤
      ypow k 84 * ypow k 1000 * (v.val (TK.wslotSet E) + c) := by
    rw [e1]
    have := mul_nonneg (mul_nonneg hp84 hp1000) hPc
    nlinarith
  have h2 : ypow k 84 * ypow k 1000 * (v.val (TK.wslotSet E) + c) ≤
      ypow k 84 * (e * (v.val (TK.wslotSet E) + c)) := by
    have := mul_le_mul_of_nonneg_right he hPc
    nlinarith
  have h3 : ypow k 84 * (e * (v.val (TK.wslotSet E) + c)) ≤ ypow k 84 * v.val (TK.wslotSet E) :=
    mul_le_mul_of_nonneg_left hsig hp84
  linarith

/-- `4 / (e K_tax) ≤ N^{-100}` once `e ≥ N^{-996}`. -/
lemma sig_coef0 (hk : 1 ≤ k) {e : ℝ} (he : ypow k 996 ≤ e) :
    4 / (e * KtaxF k) + 2 * (0 : ℝ) / e ≤ ypow k 100 := by
  have hp996 := ypow_pos hk 996
  have he0 : 0 < e := lt_of_lt_of_le hp996 he
  have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
  have key : 4 / (e * KtaxF k) + 2 * (0 : ℝ) / e = 4 * ypow k 1245 / e := by
    rw [hK]; field_simp; ring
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

/-- **Close shares on a significant held chart cannot follow failed restorations.** If some row
keeps more than `e_*` of the retained account on the held chart, with `N^{-996} ≤ e_* ≤ 1`, the
shares give every row more than `e_* / 2`, which is the bank bound with small demands. -/
theorem sharesClose_sig_false_probe (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext sh steps recut)
    {Dt aux : Fin k → ℝ} (hD : ∀ i, res.D_tr i ≤ Dt i) (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ} {acct : EnclosedAccount k} {held : List (TK.WeightedSlot (Fin k))}
    {C : Option CakeSlot} {R : CakeSlot} {eS : ℝ} (heS : ypow k 996 ≤ eS) (heS1 : eS ≤ 1)
    (hsem : F5Outcome.Sem C_w V inp (.sharesClose acct held C R))
    (hx : F5Extra V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux))
      (.sharesClose acct held C R))
    (hsig : ∃ i, eS * acct.effVal V inp i <
      TK.wslotEffVal (V (inp.reader i))
        (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux)).E) : False := by
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux)
  obtain ⟨G', xR, -, hacct, hheld, hC, hRR, hRdem⟩ := hx
  obtain ⟨-, -, hpos, hshare⟩ := hsem
  obtain ⟨t, ht⟩ := hc.last dst
  obtain ⟨hcovR, hheldR, -⟩ := hc.lastFacts dst ht
  have hE : d.E = lastHeld t := recHeld_of ht
  have hpw : ((lastHeld t).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet :=
    (List.pairwise_append.mp hcovR.rest_pw).1
  have hp996 := ypow_pos hk 996
  have heS0 : 0 < eS := lt_of_lt_of_le hp996 heS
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
  refine hres.no_sig_keepFails dst t ht ((hc.same.bankOK_iff dst t).mpr fun a => ?_)
    (fun a => ?_) (fun a => ?_)
  · -- the bank bound
    have hc0' := mval_nonneg (V := V) (inp := inp) a (optSet d.C)
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hevE : ev a = TK.wslotEffVal (V (inp.reader a)) (lastHeld t) := by
      show TK.wslotEffVal _ d.E = _; rw [hE]
    have hphys := held_effVal_le hheldR hk (V (inp.reader a)) hpw
    have h1000 : ypow k 1000 ≤ eS / 4 := by
      have e : ypow k 1000 = ypow k 996 * ypow k 4 := ypow_add' k (by norm_num)
      have h1 : ypow k 4 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
      rw [e]; nlinarith
    have hsg := hshr a
    rw [hUeq] at hsg
    refine bank_share hheldR hk (V (inp.reader a)) hpw h1000 hc0' ?_
    rw [← hevE] at hphys
    have hP0 : 0 ≤ (V (inp.reader a)).val (TK.wslotSet (lastHeld t)) :=
      le_trans (hev0 a) hphys
    have h1 : eS * (V (inp.reader a)).val (TK.wslotSet (lastHeld t)) ≤
        (V (inp.reader a)).val (TK.wslotSet (lastHeld t)) := by nlinarith
    have h2' : eS * inp.mval V a (optSet d.C) ≤ 2 * ev a := by
      nlinarith [mul_nonneg heS0.le hR0, mul_nonneg heS0.le (hev0 a)]
    have h2 : eS * inp.mval V a (optSet (layReserve r.st dst)) ≤ 2 * ev a := h2'
    have hc1 : 0 ≤ inp.mval V a (optSet (layReserve r.st dst)) := hc0'
    nlinarith
  · have := hevpos a
    show 0 < TK.wslotEffVal _ _
    rw [← hE]; exact this
  · have hc0' := mval_nonneg (V := V) (inp := inp) a (optSet d.C)
    have hR0 := mval_nonneg (V := V) (inp := inp) a (d.anchor xR).toSet
    have hKR : KtaxF k * demOf st Dt aux a ≤ inp.mval V a (d.anchor xR).toSet := by
      have := hRdem a; rw [hRR] at this; exact this
    have := OracleDenseF5Recut.sig_arith heS0 hKpos (le_demOf_b a)
      ((hD a).trans (le_demOf_D a)) hKR (p := 0) (q := 0) (by simp) le_rfl hc0' hR0 (hUeq a)
      (hev0 a) (hshr a) (sig_coef0 hk heS)
    show _ ≤ ypow k 100 * TK.wslotEffVal _ _
    rw [← hE]; simpa using this

/-- The same with the packet threshold `e_* ≥ N^{-640}` of Section F.4. -/
theorem sharesClose_sig_false_probe_640 (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    {res : RecutProbeRes k} (hres : res.Valid V inp st ext sh steps recut)
    {Dt aux : Fin k → ℝ} (hD : ∀ i, res.D_tr i ≤ Dt i) (hk : 1 ≤ k) (dst : Fin 2)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    {sR sS c0 : Fin k → ℝ} {acct : EnclosedAccount k} {held : List (TK.WeightedSlot (Fin k))}
    {C : Option CakeSlot} {R : CakeSlot} {eS : ℝ} (heS : ypow k 640 ≤ eS) (heS1 : eS ≤ 1)
    (hsem : F5Outcome.Sem C_w V inp (.sharesClose acct held C R))
    (hx : F5Extra V inp (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux))
      (.sharesClose acct held C R))
    (hsig : ∃ i, eS * acct.effVal V inp i <
      TK.wslotEffVal (V (inp.reader i))
        (mkF5Data inp r hk dst steps recut hP sR sS c0 (demOf st Dt aux)).E) : False :=
  sharesClose_sig_false_probe hc hres hD hk dst hP ((ypow_anti hk (by norm_num)).trans heS) heS1
    hsem hx hsig

end NoSigProbe


/-! ### The fragmentation of the stage's outcomes on the probe's state

`OracleDenseF5Recut.f5FragOK_of` proves `F5FragOK` from the children of `r.st`. The probe's
children run on the layouts of `st`, which place the same pieces. The outcomes of the stage hold
the pieces of `r` and the recut grants, so the proof goes through with the children of `st`: we
restate the steps that read the children (`frag_of_decomp_b`, `crop_le_b`, `crop_card_sum_b`) with
the context `BridgeCtx`. -/

section FragB

open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

/-- **The extended invariant from a decomposition**, with the children of `st`
(`OracleDenseF5Recut.frag_of_decomp`). -/
theorem frag_of_decomp_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2)
    (hshrink : ∀ t ∈ steps a, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hco : ∀ x y, inp.reader x = inp.reader y →
      (st.layout a).child.reader x = (st.layout a).child.reader y)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hstepFrag : ∀ t ∈ steps a, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G (st.layout a).child.reader blk) t.out)
    (hpost : RecutPost V (st.layout a).child.G (st.layout a).child.reader blk
      (listGrants (steps a)) (recut a))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcg : ContigBlk (blk ∘ (stockOrder k).symm))
    (hk : 1 ≤ k) {Ts : CakeSlot} {Fs : Fin k → CakeSlot}
    (hFs : IsConsecutiveShellPartition hk Ts fun i => Fs (shellTitle r.lay.d i))
    (Eh : Finset (Fin k)) (hEh : Eh.card ≤ 2) (X : Fin k → List CakeSlot)
    (hX : ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400)
    {g : Fin k → List CakeSlot} (hpw : GrantsPW g)
    (hg : ∀ l, (g l).Perm (famOf r.lay Fs Eh l ++ X l ++ recut a l)) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk g := by
  have hinp := hc.inp_valid
  have hdense := hc.dense
  have hr := hc.ready
  have hrec := hc.record a
  obtain ⟨s, rest, hsteps, -⟩ := hrec.head
  have hst := hc.st_valid
  set pl : Fin k → List CakeSlot := fun l => famOf r.lay Fs Eh l ++ X l with hpl
  have hperm : ∀ l, (g l).Perm (pl l ++ (recut a l ++ [])) := by
    intro l; simpa [hpl, List.append_assoc] using hg l
  have hpw' : GrantsPW fun l => pl l ++ (recut a l ++ []) := hpw.perm hperm
  have hpwpl : GrantsPW pl := by
    have := hpw'.split.1
    exact this
  obtain ⟨hruns, hlen⟩ := shapeRuns (blk := blk) hk hr.lay_ok hr.P_k hr.pos_eq (hr.base_raw hk) hFs
    hcg Eh X (g := pl) (fun l => List.Perm.refl _) hpwpl
  have hm := hr.P_m
  have hX' : ownX K inp.j = 2000 * GlobalComplexity.stockM K inp.j + 500 := by
    unfold ownX; rw [min_eq_left hdense]
  rw [hsteps] at hrec hshrink hstepFrag hpost
  have hfrag := denseGrantsFrag2_of_layout hinp hdense (hst.child_valid a) (hst.child_j a)
    (hst.child_frame a).2.2.2 hco hrec hshrink blk hstepFrag hpost pl (fun _ => []) hpw'
    (fun l => (X l).length) (fun l => by
      have := hlen l
      simp only [List.length_nil, add_zero]
      unfold P0; omega)
    (by rw [hX']; omega)
    (by
      have e : (fun l => pl l ++ ([] : List CakeSlot)) = pl := funext fun l => List.append_nil _
      rw [e]
      unfold ownRuns
      rw [hX', ← hm]
      have hB3 : 3 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
        have := Nat.mul_le_mul_left 3 hB
        generalize Bmax K = Bm at this ⊢
        omega
      rw [hm] at hruns
      generalize Bmax K = Bm at hB3 ⊢
      omega)
  exact frag2_perm hfrag hperm

/-- Where the family pieces and the recut grants of a layout lie (`famOf_recut_where`). -/
lemma famOf_recut_where_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    (a : Fin 2) (Eh : Finset (Fin k)) (l : Fin k) {y : CakeSlot}
    (hy : y ∈ famOf r.lay (r.lay.sg a) Eh l ++ recut a l) :
    y.toSet ⊆ (atom r.lay.S .baseR).toSet ∨ y.toSet ⊆ (atom r.lay.S (.sp (tI a))).toSet ∨
      (l ∉ Eh ∧ (y = atom r.lay.S (.home l 0) ∨ y = atom r.lay.S (.home l 1))) ∨
      y.toSet ⊆ (atom r.lay.S (.sp (wI a))).toSet := by
  have hr := hc.ready
  rcases List.mem_append.mp hy with hy | hy
  · unfold famOf at hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | hy | hy
    · exact Or.inl (hr.lay_ok.baseS l)
    · split_ifs at hy
      · simp at hy
      · rw [List.mem_singleton] at hy; subst hy; exact Or.inr (Or.inl (hr.lay_ok.sgT a l))
    · split_ifs at hy with hu
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        exact Or.inr (Or.inr (Or.inl ⟨hu.2, hy⟩))
      · simp at hy
  · obtain ⟨t, ht⟩ := hc.last a
    have hsub := (hc.cover a t ht).grant_subset l
    rw [hc.same.W_slot a, hr.W_slot a] at hsub
    exact Or.inr (Or.inr (Or.inr ((OracleDenseAuditG3.subset_slotListSet hy).trans hsub)))

lemma special_not_mem_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2)
    (Eh : Finset (Fin k)) (l : Fin k) {i : Fin 8} (hiT : i ≠ tI a) (hiW : i ≠ wI a) :
    atom r.lay.S (.sp i) ∉ ((famOf r.lay (r.lay.sg a) Eh l ++ recut a l : List CakeSlot) :
      Multiset CakeSlot) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  obtain ⟨hne, hdisj, hdh⟩ := v2_special_facts hinp hr
  obtain ⟨h8, hsp⟩ := v2_special hr
  refine not_mem_of_disj (hne i) fun y hy => ?_
  rcases famOf_recut_where_b hc a Eh l hy with h | h | ⟨-, rfl | rfl⟩ | h
  · rw [hsp i]; exact (hr.stock_valid.hDisjBaseAll.1 _).symm.mono_right h
  · exact (hdisj i (tI a) hiT).mono_right h
  · exact hdh i (l, 0)
  · exact hdh i (l, 1)
  · exact (hdisj i (wI a) hiW).mono_right h

lemma home_not_mem_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) (a : Fin 2)
    {Eh : Finset (Fin k)} {l : Fin k} (hl : l ∈ Eh) (b : Fin 2) :
    atom r.lay.S (.home l b) ∉ ((famOf r.lay (r.lay.sg a) Eh l ++ recut a l : List CakeSlot) :
      Multiset CakeSlot) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  obtain ⟨-, -, hdh⟩ := v2_special_facts hinp hr
  refine not_mem_of_disj (v2_home_nonempty hinp hr (l, b)) fun y hy => ?_
  rcases famOf_recut_where_b hc a Eh l hy with h | h | ⟨hn, -⟩ | h
  · exact (hr.stock_valid.hDisjBaseAll.2.1 (l, b)).symm.mono_right h
  · exact (hdh (tI a) (l, b)).symm.mono_right h
  · exact absurd hl hn
  · exact (hdh (wI a) (l, b)).symm.mono_right h

/-- **The two-crop account holds the source layout's family pieces and recut grants**
(`OracleDenseF5Recut.crop_le`). -/
theorem crop_le_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) {hk : 1 ≤ k} {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (lR lQ : Fin k) (xR : ℝ) (Q : CakeSlot) (l : Fin k) :
    ((famOf r.lay (r.lay.sg dst.rev) {lR, lQ} l : Multiset CakeSlot) + recut dst.rev l) ≤
      ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).cropGrants lR lQ xR Q l :
        Multiset CakeSlot) := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  set src := dst.rev with hsrc
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  obtain ⟨m, a, hma, hm, -, -⟩ := swap_add hinp hr src (recut src) lR lQ l
  obtain ⟨hs, -, -⟩ := v2_swapHyp hinp hr src (recut src)
  have hsr : src.rev = dst := Fin.rev_rev dst
  rw [hsr] at hma hm hs
  obtain ⟨u, hu⟩ := hc.last src
  have h0 := SetCover.ofSlotCover (hc.lastFacts src hu).1
  have hperm := srcGrants_perm h0 hs lR lQ l
  set A := r.st.anchorHost
  set T := atom r.lay.S (.sp (tI dst))
  set S : Multiset CakeSlot := (srcRestOf A T (homeB r 0) (homeB r 1) (depot₀ inp)
    (intactGrants r.st src (recut src)) lR lQ l : Multiset CakeSlot)
  set HA : Multiset CakeSlot := (hostPart [A] [T] lR lQ l : Multiset CakeSlot)
  have hW : (swapGrants A T (homeB r 0) (homeB r 1) (depot₀ inp)
      (intactGrants r.st src (recut src)) lR lQ l : Multiset CakeSlot) = HA + S := by
    rw [Multiset.coe_eq_coe.mpr hperm, ← Multiset.coe_add]
  have hcrop : (d.cropGrants lR lQ xR Q l : Multiset CakeSlot) =
      (hostPart [d.anchorHost.suffixAt xR] [d.shell.prefixAt Q.leftEnd, d.shell.suffixAt Q.rightEnd]
        lR lQ l : Multiset CakeSlot) + S := by
    unfold F5Data.cropGrants
    rw [← Multiset.coe_add]
    rfl
  set F : Multiset CakeSlot := (famOf r.lay (r.lay.sg src) {lR, lQ} l : Multiset CakeSlot) +
    recut src l
  have hFg : F ≤ (intactGrants r.st src (recut src) l : Multiset CakeSlot) := by
    show _ ≤ (((r.st.layout src).placed l ++ recut src l : List CakeSlot) : Multiset CakeSlot)
    rw [← Multiset.coe_add]
    exact add_le_add (famOf_le_placed hr src {lR, lQ} l) le_rfl
  have hG : (intactGrants r.st src (recut src) l : Multiset CakeSlot) ≤ HA + S + m := by
    calc _ ≤ (intactGrants r.st src (recut src) l : Multiset CakeSlot) + a :=
          Multiset.le_add_right _ _
      _ = _ := by rw [← hma, hW]
  have hF : F ≤ (d.cropGrants lR lQ xR Q l : Multiset CakeSlot) + (HA + m) := by
    rw [hcrop]
    calc F ≤ HA + S + m := hFg.trans hG
      _ = S + (HA + m) := by abel
      _ ≤ _ := add_le_add (Multiset.le_add_left _ _) le_rfl
  refine le_of_le_add_disj hF fun x hx => ?_
  have hF' : F = ((famOf r.lay (r.lay.sg src) {lR, lQ} l ++ recut src l : List CakeSlot) :
      Multiset CakeSlot) := by rw [← Multiset.coe_add]
  have hAn : A ∉ F := by
    rw [hF']
    have e : A = atom r.lay.S (.sp 6) := hr.anchor
    rw [e]
    exact special_not_mem_b hc src {lR, lQ} l (tI_ne_six src).symm (six_ne_wI src)
  have hTn : T ∉ F := by
    rw [hF']
    exact special_not_mem_b hc src {lR, lQ} l (tI_rev_ne dst) (tI_ne_wI_rev dst)
  have hB0 : l = lR → homeB r 0 lR ∉ F := by
    rintro rfl
    rw [hF']
    exact home_not_mem_b hc src (by simp) 0
  have hB1 : l = lQ → homeB r 1 lQ ∉ F := by
    rintro rfl
    rw [hF']
    exact home_not_mem_b hc src (by simp) 1
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases mem_hostPart (Multiset.mem_coe.mp hx) with ⟨-, h⟩ | ⟨-, h⟩
    · rw [List.mem_singleton.mp h]; exact hAn
    · rw [List.mem_singleton.mp h]; exact hTn
  · rcases hm x hx with rfl | rfl | ⟨hl, rfl⟩ | ⟨hl, rfl⟩
    · exact hAn
    · exact hTn
    · exact hB0 hl
    · exact hB1 hl

/-- **The two-crop account holds one piece more than the source layout**
(`OracleDenseF5Recut.crop_card_sum`). -/
theorem crop_card_sum_b (hc : BridgeCtx C_w j₀ V inp r st ext steps recut) {hk : 1 ≤ k}
    {dst : Fin 2}
    {hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst)}
    {sR sS c0 dem : Fin k → ℝ} (lR lQ : Fin k) (xR : ℝ) (Q : CakeSlot) :
    ∑ l, ((mkF5Data inp r hk dst steps recut hP sR sS c0 dem).cropGrants lR lQ xR Q l).length =
      ∑ l, (intactGrants r.st dst.rev (recut dst.rev) l).length + 1 := by
  have hinp := hc.inp_valid
  have hr := hc.ready
  set src := dst.rev with hsrc
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem
  have hsr : src.rev = dst := Fin.rev_rev dst
  obtain ⟨hs, -, -⟩ := v2_swapHyp hinp hr src (recut src)
  rw [hsr] at hs
  obtain ⟨u, hu⟩ := hc.last src
  have h0 := SetCover.ofSlotCover (hc.lastFacts src hu).1
  have key : ∀ l, (d.cropGrants lR lQ xR Q l).length +
      ((if l = lR then 1 else 0) + (if l = lQ then 1 else 0)) +
      ((if depot₀ inp ≠ lR ∧ l = depot₀ inp then 1 else 0) + (if depot₀ inp ≠ lQ ∧ l = depot₀ inp then 1 else 0) +
        (if lR ≠ depot₀ inp ∧ l = lR then 1 else 0) + (if lQ ≠ depot₀ inp ∧ l = lQ then 1 else 0)) =
      (intactGrants r.st src (recut src) l).length +
      ((if depot₀ inp ≠ lR ∧ l = lR then 1 else 0) + (if depot₀ inp ≠ lQ ∧ l = lQ then 1 else 0) +
        (if lR ≠ depot₀ inp ∧ l = depot₀ inp then 1 else 0) + (if lQ ≠ depot₀ inp ∧ l = depot₀ inp then 1 else 0)) +
      ((if l = lR then 1 else 0) + (if l = lQ then 2 else 0)) := by
    intro l
    obtain ⟨m, a, hma, -, hcm, hca⟩ := swap_add hinp hr src (recut src) lR lQ l
    rw [hsr] at hma
    have hperm := srcGrants_perm h0 hs lR lQ l
    have n1 := congrArg Multiset.card hma
    rw [Multiset.card_add, Multiset.card_add, Multiset.coe_card, Multiset.coe_card, hcm, hca] at n1
    have n2 := hperm.length_eq
    rw [List.length_append, length_hostPart] at n2
    have n3 : (d.cropGrants lR lQ xR Q l).length =
        (hostPart [d.anchorHost.suffixAt xR] [d.shell.prefixAt Q.leftEnd, d.shell.suffixAt Q.rightEnd]
          lR lQ l).length + (d.srcRest lR lQ l).length := List.length_append
    rw [length_hostPart] at n3
    have n4 : d.srcRest lR lQ l = srcRestOf r.st.anchorHost (atom r.lay.S (.sp (tI dst)))
        (homeB r 0) (homeB r 1) (depot₀ inp) (intactGrants r.st src (recut src)) lR lQ l := rfl
    rw [n4] at n3
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at n2 n3
    omega
  have hsum := congrArg (fun f : Fin k → ℕ => ∑ l, f l) (funext key)
  simp only [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sum_ite_and_eq] at hsum
  omega

end FragB


section FragOKB

open Classical
open LeanCubic.UpperBound.OracleDenseF5Recut

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

/-- **Every outcome of the Section F.5 stage satisfies the extended fragmentation invariant**
(`F5FragOK`), from the children of the probe's state `st` and its recut
(`OracleDenseF5Recut.f5FragOK_of` for any `st` with `SamePhys r st`). -/
theorem f5FragOK_of_samePhys (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    {β : Type*} [DecidableEq β] {blk : Fin k → β} (hch : ChildrenOK C_w j₀ V inp blk st steps)
    (hrok : ∀ a, RecutOK V st blk a (steps a) (recut a))
    (hco : ∀ a x y, inp.reader x = inp.reader y →
      (st.layout a).child.reader x = (st.layout a).child.reader y)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    (dst : Fin 2) : F5FragOK C_w V inp blk r steps recut dst := by
  intro hk hP sR sS c0 dem out hshape hsem
  have hinp := hc.inp_valid
  have hr := hc.ready
  have hdense := hc.dense
  set d := mkF5Data inp r hk dst steps recut hP sR sS c0 dem with hd_def
  have hpw := grantsPW_outGrants hsem
  have hm : r.P.m = GlobalComplexity.stockM K inp.j := hr.P_m
  have hdec : ∀ (a : Fin 2) {Ts : CakeSlot} {Fs : Fin k → CakeSlot},
      IsConsecutiveShellPartition hk Ts (fun i => Fs (shellTitle r.lay.d i)) →
      ∀ (Eh : Finset (Fin k)), Eh.card ≤ 2 → ∀ (X : Fin k → List CakeSlot),
      ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400 →
      ∀ {g : Fin k → List CakeSlot}, GrantsPW g →
      (∀ l, (g l).Perm (famOf r.lay Fs Eh l ++ X l ++ recut a l)) →
      DenseGrantsFrag2 K inp.j inp.G inp.reader blk g :=
    fun a _ _ hFs Eh hEh X hX _ hpw hg => frag_of_decomp_b hc a (hch.shrink a) (hco a) blk
      (hch.frag a) (hrok a).2.2 hB hcontig hk hFs Eh hEh X hX hpw hg
  have hlenE : d.E.length ≤ divSlotCap K (inp.j + 1) + 3 := by
    obtain ⟨t, ht⟩ := hc.last dst
    show (recHeld (steps dst)).length ≤ _
    rw [recHeld_of ht]
    exact lastHeld_length_le (hch.Elen dst t (List.mem_of_getLast? ht))
  have hlenC : d.C.toList.length ≤ 1 := by cases d.C <;> simp
  rcases hshape with ⟨D, i₁, i₂, rfl⟩ | ⟨G', xR, hpart, rfl⟩ | ⟨G', xR, sE, sC, sR', kind, hpart, rfl⟩ |
      ⟨lR, lQ, xR, Q, rate, sC, sR', sQ, kind, hQ, rfl⟩
  · exact denseOutFrag2_discrepancy K inp.j inp.G inp.reader blk D i₁ i₂
  · -- a completion on the rebalanced grants
    have hX := sum_Xret_le hr dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
      (r.st.anchorHost.suffixAt xR)
    unfold DenseOutFrag2 outGrants
    refine hdec dst (Fs := fun t => G' ((shellTitle (depot₀ inp)).symm t)) (rebal_part hr hpart)
      ∅ (by simp)
      (fun l => Xret inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
        (r.st.anchorHost.suffixAt xR) l ++ (if l = depot₀ inp then d.retRest ++ [d.anchor xR] else []))
      ?_ (by simpa [outGrants] using hpw) (fun l => ?_)
    · rw [Finset.sum_congr rfl fun l _ => List.length_append, Finset.sum_add_distrib]
      have e : ∑ l : Fin k, (if l = depot₀ inp then d.retRest ++ [d.anchor xR] else []).length =
          d.retRest.length + 1 := by
        rw [Finset.sum_eq_single (depot₀ inp)]
        · simp
        · intro l _ hl; simp [hl]
        · simp
      rw [e]
      have : d.retRest.length ≤ divSlotCap K (inp.j + 1) + 4 := by
        unfold F5Data.retRest; rw [List.length_append, List.length_map]; omega
      have hcap : divSlotCap K (inp.j + 1) ≤ GlobalComplexity.stockM K inp.j :=
        OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
      omega
    · have h := rebGrants_perm (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
        (c0 := c0) (dem := dem) hinp hr G' xR l
      rw [mkF5Data_depot hk]
      refine (h.append_right _).trans ?_
      simp only [List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
  · -- a division of the retained account
    have hX := sum_Xret_le hr dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
      (r.st.anchorHost.suffixAt xR)
    unfold DenseOutFrag2 outGrants
    refine hdec dst (Fs := fun t => G' ((shellTitle (depot₀ inp)).symm t)) (rebal_part hr hpart)
      ∅ (by simp)
      (fun l => Xret inp r dst (fun t => G' ((shellTitle (depot₀ inp)).symm t))
        (r.st.anchorHost.suffixAt xR) l) (by omega) (by simpa [outGrants] using hpw) (fun l => ?_)
    exact rebGrants_perm (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
        (c0 := c0) (dem := dem) hinp hr G' xR l
  · -- a division of the two-crop account
    set src := dst.rev
    have hFs : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI src)))
        fun i => r.lay.sg src (shellTitle r.lay.d i) := by
      rw [hr.lay_d]; exact (hr.shells src).2 hk
    have hle := fun l => crop_le_b (steps := steps) (recut := recut) (hP := hP) (sR := sR)
      (sS := sS) (c0 := c0) (dem := dem) hc lR lQ xR Q l
    have hperm := fun l => perm_of_le (hle l)
    have hsum : ∑ l, (d.cropGrants lR lQ xR Q l).length =
        ∑ l, (intactGrants r.st src (recut src) l).length + 1 :=
      crop_card_sum_b (steps := steps) (recut := recut) (hP := hP) (sR := sR) (sS := sS)
        (c0 := c0) (dem := dem) hc lR lQ xR Q
    have hpl := sum_placed_le hr src (r.lay.sg src) {lR, lQ}
    have hEh : ({lR, lQ} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    set X : Fin k → List CakeSlot := fun l =>
      (((d.cropGrants lR lQ xR Q l : Multiset CakeSlot) -
        ((famOf r.lay (r.lay.sg src) {lR, lQ} l : Multiset CakeSlot) + recut src l)).toList)
    have hlen : ∀ l, (d.cropGrants lR lQ xR Q l).length =
        (famOf r.lay (r.lay.sg src) {lR, lQ} l).length + (X l).length + (recut src l).length := by
      intro l
      have := (hperm l).length_eq
      simpa only [List.length_append] using this
    have hint : ∀ l, (intactGrants r.st src (recut src) l).length =
        ((r.st.layout src).placed l).length + (recut src l).length := fun l => List.length_append
    have hsX : ∑ l, (X l).length ≤ 1500 * GlobalComplexity.stockM K inp.j + 400 := by
      have h1 : ∑ l, (d.cropGrants lR lQ xR Q l).length =
          ∑ l, (famOf r.lay (r.lay.sg src) {lR, lQ} l).length + ∑ l, (X l).length +
            ∑ l, (recut src l).length := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => hlen l
      have h2 : ∑ l, (intactGrants r.st src (recut src) l).length =
          ∑ l, ((r.st.layout src).placed l).length + ∑ l, (recut src l).length := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => hint l
      omega
    unfold DenseOutFrag2 outGrants
    exact hdec src hFs {lR, lQ} hEh X hsX (by simpa [outGrants] using hpw) hperm

end FragOKB


/-! ## Part 3: A walk of links to a retained heavy component

A signed witness of row `u` is a pair of slots of equal value for the row `rch u` whose measure the
child reads `u` in, and of different value for `u`. The exchange of Proposition 3.3.4 needs two rows
of one retained heavy component whose readings `z` of the pair differ. The row `rch u` is linked to
`u` (`OracleDensePrelim.root_reach`): a walk of links joins them, and along a link the readings
agree, unless the two rows lie in one retained heavy component. So the largest step of a path of
links is a pair of rows in a retained heavy component, and the path has fewer than `k` steps
(`exists_retained_pair_of_wit`). -/

section Walk

open OracleDensePrelim

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k}

/-- Two rows in one retained heavy component at the level's cutoffs. -/
def SameRetained (inp : EnclosedLevelInput n K k) (x y : Fin k) : Prop :=
  ∃ R_B R_T : Finset (Fin k), inp.G.IsRetainedHeavyComponent (GlobalComplexity.cutoffD K inp.j)
    (OracleDensePropBridge.retCutNat K inp.j) R_B R_T ∧ x ∈ R_B ∧ y ∈ R_B

lemma SameRetained.symm {x y : Fin k} (h : SameRetained inp x y) : SameRetained inp y x := by
  obtain ⟨R_B, R_T, hR, hx, hy⟩ := h
  exact ⟨R_B, R_T, hR, hy, hx⟩

/-- **A retained link joins two rows of a retained heavy component.** -/
theorem sameRetained_of_link {a b : Fin k} (ha : InRetained inp a)
    (hab : (GlobalComplexity.heavyGraph inp.G (dLev inp)).Reachable (Sum.inl a) (Sum.inl b)) :
    SameRetained inp a b := by
  classical
  set d := dLev inp with hd
  set H := GlobalComplexity.heavyGraph inp.G d
  obtain ⟨i, hi, hθ⟩ := ha
  -- the heavy component of `a`
  set R_B : Finset (Fin k) := Finset.univ.filter fun x => H.Reachable (Sum.inl x) (Sum.inl a)
  set R_T : Finset (Fin k) := Finset.univ.filter fun l =>
    l ∈ inp.G.heavyTitles d ∧ H.Reachable (Sum.inr l) (Sum.inl a)
  have hpos : 0 < GlobalComplexity.heavyDeg inp.G d i := lt_of_le_of_lt (Nat.zero_le _) hθ
  obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
  rw [GlobalComplexity.mem_heavyNbrs] at hl
  have hadj : H.Adj (Sum.inl i) (Sum.inr l) := GlobalComplexity.heavyGraph_adj_inl_inr.mpr hl
  have hRT : l ∈ R_T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    BipOpenGraph.mem_heavyTitles.mpr hl.2, hadj.reachable.symm.trans hi.symm⟩
  have hcomp : inp.G.IsHeavyComponent d R_B R_T := by
    rw [OracleDensePropBridge.isHeavyComponent_iff_reach]
    refine ⟨⟨l, hRT⟩, fun x hx => (Finset.mem_filter.mp hx).2.1, Sum.inl a, fun x => ?_,
      fun x => ?_⟩
    · simp only [R_B, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
    · simp only [R_T, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
  refine ⟨R_B, R_T, ⟨hcomp, i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩, ?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩
  rw [OracleDensePropBridge.card_heavyFilter_eq]
  unfold OracleDensePropBridge.retCutNat
  have : 100 * K / GlobalComplexity.scaleT inp.j < GlobalComplexity.heavyDeg inp.G d i := hθ
  exact_mod_cast this

/-- Along a link, class-constant readings agree, or the two rows share a retained heavy
component. -/
lemma link_cases {z : Fin k → ℝ} (hz : ∀ x y, inp.cls x = inp.cls y → z x = z y) {a b : Fin k}
    (h : (linkGraph inp).Adj a b) : z a = z b ∨ SameRetained inp a b := by
  rcases (SimpleGraph.fromRel_adj _ a b).mp h with ⟨-, hl | hl⟩
  · rcases hl with hc | ⟨hr, hreach⟩
    · exact Or.inl (hz a b hc)
    · exact Or.inr (sameRetained_of_link hr hreach)
  · rcases hl with hc | ⟨hr, hreach⟩
    · exact Or.inl (hz b a hc).symm
    · exact Or.inr (sameRetained_of_link hr hreach).symm

/-- Along a walk of links, the readings change by at most the walk's length times the largest
change within a retained heavy component. -/
lemma walk_bound {z : Fin k → ℝ} (hz : ∀ x y, inp.cls x = inp.cls y → z x = z y) :
    ∀ {u v : Fin k} (p : (linkGraph inp).Walk u v),
      z u = z v ∨ ∃ x y, SameRetained inp x y ∧ |z u - z v| ≤ p.length * |z x - z y|
  | _, _, .nil => Or.inl rfl
  | u, v, .cons (v := w) h p => by
      have ih := walk_bound hz p
      have hlen : ((SimpleGraph.Walk.cons h p).length : ℝ) = p.length + 1 := by
        simp [SimpleGraph.Walk.length_cons]
      rw [hlen]
      have htri : |z u - z v| ≤ |z u - z w| + |z w - z v| := abs_sub_le _ _ _
      have hL : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
      rcases link_cases hz h with he | hR
      · rcases ih with he' | ⟨x, y, hxy, hb⟩
        · exact Or.inl (he.trans he')
        · refine Or.inr ⟨x, y, hxy, ?_⟩
          rw [he]
          have := abs_nonneg (z x - z y)
          nlinarith
      · rcases ih with he' | ⟨x, y, hxy, hb⟩
        · refine Or.inr ⟨u, w, hR, ?_⟩
          rw [← he']
          have := abs_nonneg (z u - z w)
          nlinarith
        · rcases le_total |z u - z w| |z x - z y| with hle | hle
          · refine Or.inr ⟨x, y, hxy, ?_⟩
            nlinarith
          · refine Or.inr ⟨u, w, hR, ?_⟩
            have := mul_le_mul_of_nonneg_left hle hL
            nlinarith

/-- **The pigeonhole along a path of links** (Proposition 3.3.4 at a signed witness). If the
class-constant readings `z` of two rows `u` and `v` differ, and the rows are joined by a walk of
links or lie in one retained heavy component, then two rows `x` and `y` of one retained heavy
component have readings that differ by at least `1 / k` of `|z u - z v|`. -/
theorem exists_retained_pair_of_wit {z : Fin k → ℝ}
    (hz : ∀ x y, inp.cls x = inp.cls y → z x = z y) {u v : Fin k}
    (hreach : (linkGraph inp).Reachable u v ∨ SameRetained inp u v) (hne : z u ≠ z v) :
    ∃ R_B R_T : Finset (Fin k), inp.G.IsRetainedHeavyComponent
      (GlobalComplexity.cutoffD K inp.j) (OracleDensePropBridge.retCutNat K inp.j) R_B R_T ∧
      ∃ x ∈ R_B, ∃ y ∈ R_B, |z u - z v| ≤ (k : ℝ) * |z x - z y| := by
  rcases hreach with hreach | ⟨R_B, R_T, hR, hu, hv⟩
  · have p := hreach.some
    have hpath := p.bypass_isPath
    have hlt := hpath.length_lt
    rw [Fintype.card_fin] at hlt
    rcases walk_bound hz p.bypass with he | ⟨x, y, ⟨R_B, R_T, hR, hx, hy⟩, hb⟩
    · exact absurd he hne
    · refine ⟨R_B, R_T, hR, x, hx, y, hy, hb.trans ?_⟩
      have : (p.bypass.length : ℝ) ≤ k := by exact_mod_cast hlt.le
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  · refine ⟨R_B, R_T, hR, u, hu, v, hv, ?_⟩
    have hk : (1 : ℝ) ≤ k := by
      have : 0 < k := Fin.pos u
      exact_mod_cast this
    have := abs_nonneg (z u - z v)
    nlinarith

end Walk


/-! ## Part 4: The Section F.5 stage after a given marking of the anchor

The marks of the anchor depend only on the demands, the anchor host and `K_tax`, which are the same
for both choices of the retained layout. So we mark once (`markDem`), find the attaining row, choose
the retained layout from it, and run the rest of the stage on the same marks (`f5Rest`). By
definition, `runF5SettleOrDivide` is the marking followed by `f5Rest` (`runF5_eq`). We restate the
stage's guarantees for `f5Rest` with a valid marking, and add that a close-shares outcome holds the
anchor cut at the attaining mark (`RLeaf`). -/

section Rest

variable {n K k : ℕ}

open Classical in
/-- Mark, in each row with a positive demand, the prefix of the anchor host `A` of value
`K_t D_a` in its reader (`OracleDenseAuditF5.markAnchor`). -/
noncomputable def markDem (inp : EnclosedLevelInput n K k) (A : CakeSlot) (Kt : ℝ)
    (dem : Fin k → ℝ) : RWTree n (Fin k → ℝ) :=
  runFin k fun a => if 0 < dem a then RWTree.askCut (inp.reader a) A.leftEnd (Kt * dem a)
  else .pure A.leftEnd

open Classical in
/-- The attaining row: the row with a positive demand whose mark is latest
(`OracleDenseAuditF5.anchorTop`). -/
noncomputable def topOf (hk : 1 ≤ k) (dem : Fin k → ℝ) (marks : Fin k → ℝ) : Fin k :=
  if hne : (Finset.univ.filter fun a => 0 < dem a).Nonempty then
    (Finset.exists_max_image _ marks hne).choose
  else ⟨0, hk⟩

lemma markAnchor_eq (inp : EnclosedLevelInput n K k) (d : F5Data k) :
    markAnchor inp d = markDem inp d.anchorHost d.Ktax d.demand := rfl

lemma anchorTop_eq (d : F5Data k) (marks : Fin k → ℝ) :
    anchorTop d marks = topOf d.hk d.demand marks := rfl

open Classical in
/-- **The Section F.5 stage after the marking** (`OracleDenseAuditF5.runF5SettleOrDivide`). -/
noncomputable def f5Rest (inp : EnclosedLevelInput n K k) (d : F5Data k)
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

/-- The stage is the marking followed by the rest. -/
lemma runF5_eq (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (plan : Rebalanced k → Option (PayPlan k)) :
    runF5SettleOrDivide inp d plan = (markAnchor inp d).bind (f5Rest inp d plan) := rfl

/-- What a mark of `A` at `K_t D_a` records (`OracleDenseAuditF5.MarkOK`). -/
def MarkOKD (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (A : CakeSlot) (Kt : ℝ)
    (dem : Fin k → ℝ) (a : Fin k) (x : ℝ) : Prop :=
  (0 < dem a → A.leftEnd ≤ x ∧ x ≤ 1 ∧ (V (inp.reader a)).val (Set.Icc A.leftEnd x) = Kt * dem a) ∧
    (¬ 0 < dem a → x = A.leftEnd)

lemma markOK_iff (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (d : F5Data k)
    (a : Fin k) (x : ℝ) : MarkOK V inp d a x ↔ MarkOKD V inp d.anchorHost d.Ktax d.demand a x :=
  Iff.rfl

/-- **The marking asks `k` cuts** and records the marks. -/
lemma markDem_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (A : CakeSlot)
    {Kt : ℝ} {dem : Fin k → ℝ} (hKt : 0 ≤ Kt) (hdem : ∀ a, 0 ≤ dem a)
    (hhost : ∀ a, Kt * dem a ≤ inp.mval V a A.toSet) :
    RWTree.Spec V (fun marks => ∀ a, MarkOKD V inp A Kt dem a (marks a)) k
      (markDem inp A Kt dem) := by
  classical
  have hrun := spec_runFin (V := V) k (fun a x => MarkOKD V inp A Kt dem a x) (fun _ => 1)
    (fun a => if 0 < dem a then RWTree.askCut (inp.reader a) A.leftEnd (Kt * dem a)
      else .pure A.leftEnd) (fun a => by
      by_cases hd : 0 < dem a
      · rw [ite_eq_left hd]
        have hle : Kt * dem a ≤ (V (inp.reader a)).val (Set.Icc A.leftEnd 1) :=
          (hhost a).trans ((V (inp.reader a)).val_mono fun x hx =>
            ⟨hx.1.le, hx.2.trans A.hRight⟩)
        refine (RWTree.Spec.askCut (inp.reader a) A.hLeft (A.hLe.trans A.hRight)
          (mul_nonneg hKt (hdem a)) hle).mono_post fun x hx => ?_
        exact ⟨fun _ => hx, fun hn => absurd hd hn⟩
      · rw [ite_eq_right hd]
        exact .pure ⟨fun hp => absurd hp hd, fun _ => rfl⟩)
  unfold markDem
  simpa using hrun

/-- A close-shares outcome holds the anchor cut at the mark `xR`. -/
def RLeaf (d : F5Data k) (xR : ℝ) (o : F5Outcome k) : Prop :=
  ∀ acct held C R, o = .sharesClose acct held C R → R = d.anchor xR

open OracleDenseNarrowPay in
lemma leaves_shareStage (inp : EnclosedLevelInput n K k) (d : F5Data k) (G' : Fin k → CakeSlot)
    (xR : ℝ) (RV : Fin k → ℝ) :
    Leaves (RLeaf d xR) (shareStage inp d (fun _ => none) G' xR RV) := by
  classical
  unfold shareStage
  refine (Leaves.triv _).bind fun fC _ => ?_
  dsimp only
  split_ifs
  · exact .pure fun _ _ _ _ h => by cases h
  · exact .pure fun _ _ _ _ h => by cases h
  · exact .pure fun _ _ _ _ h => by cases h
  · exact .pure fun _ _ _ _ h => by cases h
  · exact .pure fun _ _ _ _ h => by cases h
  · exact (Leaves.triv _).bind fun sv _ => .pure fun _ _ _ _ h => by cases h; rfl
  · exact .pure fun _ _ _ _ h => by cases h; rfl

open OracleDenseNarrowPay in
lemma leaves_cropStage (inp : EnclosedLevelInput n K k) (d : F5Data k) (xR : ℝ) (RV : Fin k → ℝ)
    (u i : Fin k) (Q : CakeSlot) (w xR' : ℝ) :
    Leaves (RLeaf d xR') (cropStage inp d xR RV u i Q w) := by
  classical
  unfold cropStage
  refine (Leaves.triv _).bind fun fQ _ => (Leaves.triv _).map fun fC _ => ?_
  split_ifs
  · unfold cropDecide
    dsimp only
    split_ifs <;> exact fun _ _ _ _ h => by cases h
  · exact fun _ _ _ _ h => by cases h

open OracleDenseNarrowPay in
/-- **A close-shares outcome of the rest of the stage holds the anchor cut at the attaining mark.** -/
lemma leaves_f5Rest (inp : EnclosedLevelInput n K k) (d : F5Data k) (marks : Fin k → ℝ) :
    Leaves (RLeaf d (marks (anchorTop d marks))) (f5Rest inp d (fun _ => none) marks) := by
  classical
  unfold f5Rest
  refine (Leaves.triv _).bind fun fR _ => ?_
  split_ifs
  · refine (Leaves.triv _).bind fun Wu _ => (Leaves.triv _).bind fun sh _ => ?_
    split_ifs
    · exact .pure fun _ _ _ _ h => by cases h
    · refine (Leaves.triv _).bind fun o _ => ?_
      cases o with
      | failed t Q w i => exact leaves_cropStage inp d _ _ _ _ Q w _
      | passed G' => exact leaves_shareStage inp d G' _ _
  · exact leaves_shareStage inp d _ _ _

end Rest


section RestSpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {d : F5Data k}
  {j₀ : ℕ}

/-- **The rest of the stage meets the stage's guarantees** on a valid marking
(`OracleDenseAuditF5.runF5SettleOrDivide_spec'` after `markAnchor`). -/
theorem f5Rest_sem (C_w : ℝ) (hCw : 0 ≤ C_w) (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {plan : Rebalanced k → Option (PayPlan k)}
    (hplan : PlanSound V inp d plan) {marks : Fin k → ℝ} (hm : ∀ a, MarkOK V inp d a (marks a)) :
    RWTree.Spec V (F5Outcome.Sem C_w V inp) (16 * k + 4 * inp.activeEdges.card + 4)
      (f5Rest inp d plan marks) := by
  classical
  have hk := d.hk
  set act := inp.activeEdges.card
  set Bshare := k + ((k + act) + (8 * k + act + 3)) with hBshare
  set Bc4 := 2 * (k + act) + 2 * k with hBc4
  have hfinal : k + (1 + (k + (Bc4 + Bshare))) ≤ 16 * k + 4 * act + 4 := by omega
  refine RWTree.Spec.mono_budget ?_ hfinal
  unfold f5Rest
  obtain ⟨hdem, hupos, hnone⟩ := anchor_facts h hm
  set u := anchorTop d marks with hu_def
  set xR := marks u with hxR_def
  refine (readSlot_spec V inp (d.anchor xR)).bind fun fR hfR => ?_
  have hRV : ∀ a, (fun a => fR (inp.reader a)) a = inp.mval V a (d.anchor xR).toSet := hfR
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
    · refine RWTree.Spec.pure ?_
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
    · push Not at hbad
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
          exact (cropStage_spec C_w h hinp hRV hdem hQsub ⟨hw0, hw1⟩ hQu hQpos hi).mono_budget
            (by omega)
      | passed G' =>
          obtain ⟨hpart, -, hpair⟩ := ho
          have hreb : RebalOK V inp d G' xR := by
            refine ⟨hpart, fun a l₁ l₂ h1 h2 => ?_⟩
            have := hpair (fun _ _ => 0) a l₁ l₂ h1 h2
            simp only [rawBank_normVal] at this
            rw [abs_le] at this ⊢
            constructor <;> linarith [this.1, this.2]
          exact shareStage_spec C_w hCw h hinp hdense hplan hreb hdem hRV
  · have hx : xR = d.anchorHost.leftEnd := hnone hex
    have hreb : RebalOK V inp d d.shellGrants xR := by rw [hx]; exact rebal_empty h
    exact (shareStage_spec C_w hCw h hinp hdense hplan hreb hdem hRV).mono_budget (by omega)

/-- **What the rest of the stage tells beyond its guarantees** on a valid marking
(`OracleDenseF5Recut.runF5_extra_spec` after `markAnchor`). -/
theorem f5Rest_extra (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V) {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOK V inp d a (marks a)) :
    RWTree.Spec V (F5Extra V inp d) (16 * k + 4 * inp.activeEdges.card + 4)
      (f5Rest inp d (fun _ => none) marks) := by
  classical
  have hk := d.hk
  set act := inp.activeEdges.card
  set Bshare := k + ((k + act) + (8 * k + act + 3)) with hBshare
  set Bc4 := 2 * (k + act) + 2 * k with hBc4
  have hfinal : k + (1 + (k + (Bc4 + Bshare))) ≤ 16 * k + 4 * act + 4 := by omega
  refine RWTree.Spec.mono_budget ?_ hfinal
  unfold f5Rest
  obtain ⟨hdem, hupos, hnone⟩ := anchor_facts h hm
  set u := anchorTop d marks with hu_def
  set xR := marks u with hxR_def
  refine (readSlot_spec V inp (d.anchor xR)).bind fun fR hfR => ?_
  have hRV : ∀ a, (fun a => fR (inp.reader a)) a = inp.mval V a (d.anchor xR).toSet := hfR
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
    · exact RWTree.Spec.pure (Or.inl ⟨_, _, _, rfl⟩)
    · push Not at hbad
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
          obtain ⟨-, hQt, -, -, -, -, -, -, hQpos, -, -⟩ := ho
          have hQsub : Q.toSet ⊆ d.shell.toSet := hQt.trans (d.hPart.subset_shell t)
          simp only [rawBank_normVal] at hQpos
          exact (OracleDenseF5Recut.cropStage_extra h hRV hdem hQsub hQpos).mono_budget
            (by omega)
      | passed G' =>
          obtain ⟨hpart, -, -⟩ := ho
          exact OracleDenseF5Recut.shareStage_extra hpart hdem
  · exact (OracleDenseF5Recut.shareStage_extra d.hPart hdem).mono_budget (by omega)

/-- **The rest of the stage**, with its guarantees, what it tells beyond them, and the anchor of a
close-shares outcome. -/
theorem f5Rest_spec (C_w : ℝ) (hCw : 0 ≤ C_w) (h : F5Hyp V inp d) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOK V inp d a (marks a)) :
    RWTree.Spec V (fun o => (F5Outcome.Sem C_w V inp o ∧ F5Extra V inp d o) ∧
        RLeaf d (marks (anchorTop d marks)) o)
      (16 * k + 4 * inp.activeEdges.card + 4) (f5Rest inp d (fun _ => none) marks) := by
  have hplan : PlanSound V inp d (fun _ => none) := by
    intro _ _ _ _ _ pl hpl; cases hpl
  exact OracleDenseNarrowPay.spec_and_leaves
    (OracleDenseNarrowPay.spec_and (f5Rest_sem C_w hCw h hinp hdense hplan hm) (f5Rest_extra h hinp hm))
    (leaves_f5Rest inp d marks)

end RestSpec


/-! ## Part 5: The turnkey runner: the probe, then Section F.5 with one marking

`runProbeAndF5` runs the probe. On a verified discrepancy it returns it. Otherwise it forms each
row's demand, the largest of the probe's transfer demand, an extra transfer demand, the compression
error and the auxiliary demand (`demP`), and marks the anchor once. The attaining row `u` decides the
retained layout: if `u`'s demand is a transfer demand with a witness on layout `a`, the retained
layout is `a.rev`, so that the witness lies in the source layout and its hosts are whole at the
depot of the retained one (`chooseDst`). The rest of Section F.5 runs on the same marks. Small
crops and close shares on a significant chart cannot occur (Part 2). After close shares on a small
chart, the runner reads the anchor and calls an exit (`ProbeCallbacks`). If the anchor is below
`min(1/4, t/4)` of `u`'s account, no demand is funded at the trigger `t` in any row, and the
calibrated exit runs. Otherwise `u`'s demand is positive and funded exactly by the anchor, and the
exit of its kind runs: the auxiliary exit, the private-price payment of Lemma D.1 for a compression
error, or the exchange of Proposition 3.3.4 for a transfer demand. -/

section Runner

variable {n K k : ℕ}

/-- The exits after close shares on a small held chart, with the constants of the precision mode,
the auxiliary demands, an extra transfer demand with the layout of its witness, and the default
retained layout. -/
structure ProbeCallbacks (n K k : ℕ) where
  /-- The trigger `t` of the precision mode. -/
  mode_t : ℝ
  /-- The significance threshold `e_*` of a held chart. -/
  mode_eStar : ℝ
  /-- The auxiliary demand of each row. -/
  aux_p : Fin k → ℝ
  /-- An extra transfer demand of each row (such as a window demand), and the layout of its
  witness. -/
  extraD : Fin k → ℝ
  extraLay : Fin k → Fin 2
  /-- The retained layout when the attaining demand has no witness. -/
  defaultDst : Fin 2
  /-- The exit that pays a funded auxiliary demand of row `u`. -/
  runAux : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)
  /-- The private-price payment of Lemma D.1 for a funded compression error of row `u`. -/
  runFit : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)
  /-- The exchange of Proposition 3.3.4 for a funded transfer demand of row `u`. -/
  runExch : SmallEData k → Fin k → RWTree n (EnclosedLevelOutcome k)
  /-- The calibrated exit. -/
  runCal : SmallEData k → RWTree n (EnclosedLevelOutcome k)

/-- The demand of row `i`: the largest of the probe's transfer demand, the extra transfer demand,
the compression error and the auxiliary demand. -/
noncomputable def demP (st : DensePrelimState n K k) (res : RecutProbeRes k)
    (cb : ProbeCallbacks n K k) : Fin k → ℝ :=
  demOf st (DtOf res cb.extraD) cb.aux_p

open Classical in
/-- **The retained layout** for the attaining row `u`: the layout opposite to the witness of `u`'s
transfer demand when this demand attains `u`'s demand. -/
noncomputable def chooseDst (cb : ProbeCallbacks n K k) (res : RecutProbeRes k)
    (dem : Fin k → ℝ) (u : Fin k) : Fin 2 :=
  if 0 < dem u then
    if cb.extraD u = dem u then (cb.extraLay u).rev
    else if res.D_tr u = dem u then
      match res.wit u with
      | some w => w.lay.rev
      | none => cb.defaultDst
    else cb.defaultDst
  else cb.defaultDst

/-- The data handed to an exit. -/
def mkSE (d : F5Data k) (acct : EnclosedAccount k) (held : List (TK.WeightedSlot (Fin k)))
    (C : Option CakeSlot) (R : CakeSlot) (cV RV : Fin k → ℝ) : SmallEData k :=
  ⟨d, acct, held, C, R, cV, RV⟩

open Classical in
/-- **The stage after close shares**: read the anchor, check that the held chart is small, and
call the calibrated exit or the exit of the attaining row's demand. -/
noncomputable def smallEStageP (inp : EnclosedLevelInput n K k) (st : DensePrelimState n K k)
    (cb : ProbeCallbacks n K k) (dem : Fin k → ℝ) (u : Fin k) (d : F5Data k) (cV : Fin k → ℝ)
    (acct : EnclosedAccount k) (held : List (TK.WeightedSlot (Fin k))) (C : Option CakeSlot)
    (R : CakeSlot) : RWTree n (EnclosedLevelOutcome k) :=
  (TK.evalSlotListOnFinset [R] (readerSet inp)).bind fun fR =>
    if ∃ i, cb.mode_eStar * (d.sRec i + cV i + fR (inp.reader i)) < d.sRec i then
      .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
    else if fR (inp.reader u) < min (1 / 4) (cb.mode_t / 4) * (d.sRec u + cV u + fR (inp.reader u))
    then cb.runCal (mkSE d acct held C R cV fun a => fR (inp.reader a))
    else if cb.aux_p u = dem u then cb.runAux (mkSE d acct held C R cV fun a => fR (inp.reader a)) u
    else if st.bErr u = dem u then cb.runFit (mkSE d acct held C R cV fun a => fR (inp.reader a)) u
    else cb.runExch (mkSE d acct held C R cV fun a => fR (inp.reader a)) u

/-- The audit data with the retained layout `dst` and the readings `oR`, `oS` of the held charts. -/
noncomputable def dataP (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (hk : 1 ≤ k)
    (dst : Fin 2) (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst))
    (oR oS : RestoreObs n k) (dem : Fin k → ℝ) : F5Data k :=
  mkF5Data inp r hk dst steps recut hP (obsEV inp (recHeld (steps dst)) oR)
    (obsEV inp (recHeld (steps dst.rev)) oS) (fun a => oR.fC (inp.reader a)) dem

open Classical in
/-- **Section F.5 on the marks**, with the retained layout `dst`. -/
noncomputable def afterMarks (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (cb : ProbeCallbacks n K k) (dem : Fin k → ℝ)
    (hk : 1 ≤ k) (marks : Fin k → ℝ) (dst : Fin 2) : RWTree n (EnclosedLevelOutcome k) :=
  if hP : IsConsecutiveShellPartition hk (atom r.lay.S (.sp (tI dst))) (shellByPos inp r.st dst) then
    (readRestore inp ((recHeld (steps dst)).map TK.WeightedSlot.slot) (layReserve r.st dst)
        (fun _ => [])).bind fun oR =>
    (readRestore inp ((recHeld (steps dst.rev)).map TK.WeightedSlot.slot) (layReserve r.st dst.rev)
        (fun _ => [])).bind fun oS =>
      (f5Rest inp (dataP inp r hk dst steps recut hP oR oS dem) (fun _ => none) marks).bind fun o =>
        match o with
        | .done out => .pure out
        | .smallCrops _ _ _ => .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)
        | .sharesClose acct held C R =>
            smallEStageP inp st cb dem (topOf hk dem marks) (dataP inp r hk dst steps recut hP oR oS dem)
              (fun a => oR.fC (inp.reader a)) acct held C R
  else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

/-- **Section F.5 after the probe**: mark the anchor once, choose the retained layout from the
attaining row, and run the rest of the stage on the same marks. -/
noncomputable def afterProbe (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (cb : ProbeCallbacks n K k) (res : RecutProbeRes k) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 1 ≤ k then
    (markDem inp r.st.anchorHost (KtaxF k) (demP st res cb)).bind fun marks =>
      afterMarks inp r st steps recut cb (demP st res cb) hk marks
        (chooseDst cb res (demP st res cb) (topOf hk (demP st res cb) marks))
  else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

/-- **The probe and Section F.5 on the recut grants.** -/
noncomputable def runProbeAndF5 (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : ProbeCallbacks n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (runF5RecutProbe inp st ext (spareHost r) steps recut).bind fun o =>
    match o with
    | .inl out => .pure out
    | .inr res => afterProbe inp r st steps recut cb res

end Runner


section RunnerHyp

open Classical

variable {n K k : ℕ}

/-- **What the runner needs**: the hypotheses of the probe on `st` other than the spare hosts, the
ready hand-off `r` placing the same pieces, and what the fragmentation of the stage's outcomes needs
(`f5FragOK_of_samePhys`). -/
structure RunHyp (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (r : PrelimV2Ready n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) : Prop where
  hCw : 0 ≤ C_w
  inp_valid : inp.Valid j₀ V
  dense : inp.j ≤ GlobalComplexity.levelsH K
  ready : r.Valid j₀ V inp
  same : SamePhys r st
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp st ext
  free : ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []
  children : ChildrenOK C_w j₀ V inp blk st steps
  recut_ok : ∀ a, RecutOK V st blk a (steps a) (recut a)
  no_lift : ∀ a, NoLift V inp (steps a)
  frag : ∀ a, DenseGrantsFrag2 K inp.j inp.G inp.reader blk (intactGrants st a (recut a))
  keep_fails : ∀ a, KeepFails V inp st a (steps a) (recut a)
  co : ∀ a x y, inp.reader x = inp.reader y →
    (st.layout a).child.reader x = (st.layout a).child.reader y
  blocks : (Finset.univ.image blk).card ≤ Bmax K
  contig : ContigBlk (blk ∘ (stockOrder k).symm)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The hypotheses of the probe, with the spare hosts of the stock** (`v2_spare_hyp`). -/
theorem RunHyp.probeHyp (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) :
    ProbeHyp C_w j₀ V inp st ext blk (spareHost r) steps recut := by
  obtain ⟨hs1, hs2, hs3⟩ := v2_spare_hyp hh.inp_valid hh.ready hh.same
  exact ⟨hh.inp_valid, hh.dense, hh.st_valid, hh.ext_valid, hh.free, hs1, hs2, hs3,
    hh.children.record, hh.children.Elen, hh.recut_ok, hh.no_lift, hh.frag, hh.keep_fails⟩

theorem RunHyp.ctx (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) :
    BridgeCtx C_w j₀ V inp r st ext steps recut :=
  ⟨hh.hCw, hh.inp_valid, hh.dense, hh.ready, hh.same, hh.st_valid, hh.ext_valid,
    hh.children.record, fun a t ht => (hh.recut_ok a).1 t ht⟩

theorem RunHyp.fragOK (hh : RunHyp C_w j₀ V inp blk r st ext steps recut) (dst : Fin 2) :
    F5FragOK C_w V inp blk r steps recut dst :=
  f5FragOK_of_samePhys hh.ctx hh.children hh.recut_ok hh.co hh.blocks hh.contig dst

/-- The held charts of both layouts have at most `divSlotCap K (j + 1) + 3` slots. -/
lemma BridgeCtx.recHeld_len (hc : BridgeCtx C_w j₀ V inp r st ext steps recut)
    (hElen : ∀ a, ∀ t ∈ steps a, ∀ acct kind, t.out = .earlyDivision acct kind →
      acct.E.length ≤ divSlotCap K (inp.j + 1)) (a : Fin 2) :
    (recHeld (steps a)).length ≤ divSlotCap K (inp.j + 1) + 3 := by
  obtain ⟨t, ht⟩ := hc.last a
  rw [recHeld_of ht]
  exact OracleDenseF5Recut.lastHeld_length_le (hElen a t (List.mem_of_getLast? ht))

end RunnerHyp

section CallbackSpec

variable {n K k : ℕ}

/-- **What an exit may use after close shares on a small held chart**: the context of the bridge,
the probe's guarantees, `F5Hyp` for the audit data with the retained layout chosen for the
attaining row `u`, the guarantees of the share stage (the account, its funded anchor and the
agreeing shares), exact readings of the reserve and the anchor, and that every row keeps at most
`e_*` of the account on the held chart. -/
structure PSmallECtx (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (r : PrelimV2Ready n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) (cb : ProbeCallbacks n K k) (res : RecutProbeRes k)
    (u : Fin k) (D : SmallEData k) : Prop where
  ctx : BridgeCtx C_w j₀ V inp r st ext steps recut
  probe : res.Valid V inp st ext (spareHost r) steps recut
  hyp : F5Hyp V inp D.d
  data : ∃ (hk : 1 ≤ k) (hP : IsConsecutiveShellPartition hk
      (atom r.lay.S (.sp (tI (chooseDst cb res (demP st res cb) u))))
      (shellByPos inp r.st (chooseDst cb res (demP st res cb) u))) (sR sS : Fin k → ℝ),
    D.d = mkF5Data inp r hk (chooseDst cb res (demP st res cb) u) steps recut hP sR sS D.cV
      (demP st res cb)
  sem : F5Outcome.Sem C_w V inp (.sharesClose D.acct D.held D.C D.R)
  extra : F5Extra V inp D.d (.sharesClose D.acct D.held D.C D.R)
  cV_eq : ∀ a, D.cV a = inp.mval V a (optSet D.C)
  RV_eq : ∀ a, D.RV a = inp.mval V a D.R.toSet
  smallE : ∀ i, TK.wslotEffVal (V (inp.reader i)) D.d.E ≤ cb.mode_eStar * D.acct.effVal V inp i

/-- **The attaining row's demand is funded**: it is positive, the anchor holds exactly
`K_tax D_u` for row `u`, and this is at least `min(1/4, t/4)` of `u`'s account. -/
def PFunded (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (cb : ProbeCallbacks n K k) (res : RecutProbeRes k) (u : Fin k)
    (D : SmallEData k) : Prop :=
  0 < demP st res cb u ∧ D.RV u = KtaxF k * demP st res cb u ∧
    min (1 / 4) (cb.mode_t / 4) * D.acct.effVal V inp u ≤ D.RV u

/-- **The validity of the exits**: the constants of the precision mode, the auxiliary and extra
demands fit the anchor, and each exit returns an outcome with `AuditPost` within `(4/64)` of the
level budget whenever the runner calls it. -/
structure ProbeCallbacks.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (r : PrelimV2Ready n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (cb : ProbeCallbacks n K k) : Prop where
  mode_t_ge : ypow k 83 ≤ cb.mode_t
  eStar_ge : ypow k 996 ≤ cb.mode_eStar
  eStar_le : cb.mode_eStar ≤ 1 / 8
  aux_nonneg : ∀ i, 0 ≤ cb.aux_p i
  aux_le : ∀ i, KtaxF k * cb.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  extra_nonneg : ∀ i, 0 ≤ cb.extraD i
  extra_le : ∀ i, KtaxF k * cb.extraD i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  aux_spec : ∀ res u D, PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D →
    PFunded V inp st cb res u D → cb.aux_p u = demP st res cb u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runAux D u)
  fit_spec : ∀ res u D, PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D →
    PFunded V inp st cb res u D → cb.aux_p u ≠ demP st res cb u →
    st.bErr u = demP st res cb u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runFit D u)
  exch_spec : ∀ res u D, PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D →
    PFunded V inp st cb res u D → cb.aux_p u ≠ demP st res cb u →
    st.bErr u ≠ demP st res cb u → DtOf res cb.extraD u = demP st res cb u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runExch D u)
  cal_spec : ∀ res u D, PSmallECtx C_w j₀ V inp r st ext steps recut cb res u D →
    (∀ a, KtaxF k * demP st res cb a < cb.mode_t * D.cV a) →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (cb.runCal D)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {cb : ProbeCallbacks n K k}

/-- **The retained layout of a funded transfer demand is opposite to its witness.** If the
attaining row's demand is its transfer demand, either the extra demand attains it and the retained
layout is opposite to the extra witness, or the probe's demand attains it, and the probe's witness
lies in the other layout (the source layout of Section F.5). -/
theorem exch_dst {res : RecutProbeRes k} (hres : res.Valid V inp st ext (spareHost r) steps recut)
    {u : Fin k} (hpos : 0 < demP st res cb u) (hDt : DtOf res cb.extraD u = demP st res cb u) :
    (cb.extraD u = demP st res cb u ∧
        chooseDst cb res (demP st res cb) u = (cb.extraLay u).rev) ∨
      (res.D_tr u = demP st res cb u ∧ ∃ w, res.wit u = some w ∧
        chooseDst cb res (demP st res cb) u = w.lay.rev ∧ w.r_other = rch st w.lay u ∧
        inp.reader w.r_other ≠ inp.reader u ∧
        w.X.toSet ⊆ (st.layout w.lay).child.W_slot.toSet ∧ w.Y.toSet ⊆ (spareHost r w.lay).toSet ∧
        Disjoint w.X.toSet w.Y.toSet ∧
        inp.mval V w.r_other w.X.toSet = inp.mval V w.r_other w.Y.toSet ∧
        res.D_tr u ≤ C_probe k * |inp.mval V u w.X.toSet - inp.mval V u w.Y.toSet|) := by
  classical
  by_cases hx : cb.extraD u = demP st res cb u
  · left
    refine ⟨hx, ?_⟩
    unfold chooseDst
    rw [ite_eq_left hpos, ite_eq_left hx]
  · right
    have hD : res.D_tr u = demP st res cb u := by
      unfold DtOf at hDt
      rcases max_choice (res.D_tr u) (cb.extraD u) with h | h
      · rw [h] at hDt; exact hDt
      · rw [h] at hDt; exact absurd hDt hx
    obtain ⟨w, hw, hrest⟩ := hres.wit_spec u (by rw [hD]; exact hpos)
    refine ⟨hD, w, hw, ?_, hrest⟩
    unfold chooseDst
    rw [ite_eq_left hpos, ite_eq_right hx, ite_eq_left hD, hw]

/-- The demands are nonnegative, fit the threshold, and fit the anchor host. -/
lemma demP_facts (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hcb : cb.Valid C_w j₀ V inp blk r st ext steps recut) {res : RecutProbeRes k}
    (hres : res.Valid V inp st ext (spareHost r) steps recut) :
    (∀ a, 0 ≤ DtOf res cb.extraD a) ∧
    (∀ a, KtaxF k * DtOf res cb.extraD a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k)) ∧
    (∀ a, 0 ≤ demP st res cb a) ∧
    (∀ a, KtaxF k * demP st res cb a ≤ inp.mval V a r.st.anchorHost.toSet) := by
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  have hDt0 : ∀ a, 0 ≤ DtOf res cb.extraD a := fun a => (hres.D_nonneg a).trans (le_max_left _ _)
  have hDtfit : ∀ a, KtaxF k * DtOf res cb.extraD a ≤
      Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    intro a
    unfold DtOf
    rw [mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (hres.D_fit a) (hcb.extra_le a)
  refine ⟨hDt0, hDtfit, fun a => (hDt0 a).trans (le_demOf_D a), fun a => ?_⟩
  have hfit : KtaxF k * demP st res cb a ≤ Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) := by
    show KtaxF k * max (max (DtOf res cb.extraD a) (st.bErr a)) (cb.aux_p a) ≤ _
    rw [mul_max_of_nonneg _ _ hKpos.le, mul_max_of_nonneg _ _ hKpos.le]
    exact max_le (max_le (hDtfit a) (hh.same.bErr_fit' hr a)) (hcb.aux_le a)
  have hA := OracleDenseF5Recut.v2_anchor_val hinp hr a
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hFW : 0 ≤ Fm k * inp.mval V a inp.W_slot.toSet :=
    mul_nonneg (Fm_pos hk).le (hinp.mval_pos a).le
  have : Fm k * inp.mval V a inp.W_slot.toSet / (200 * k) ≤
      99 / 100 * (Fm k * inp.mval V a inp.W_slot.toSet) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact hfit.trans (this.trans hA)

/-- The calibrated regime: when the anchor holds less than `min(1/4, t/4)` of the attaining row's
account, no row's demand is funded at the trigger `t`. -/
lemma cal_bound {kt t eS g m U s c R R' U' dem : ℝ} (hU : 0 < U) (hU' : 0 < U')
    (ht : 0 < t) (heS : eS ≤ 1 / 8) (hm : m = min (1 / 4) (t / 4)) (hg : g ≤ t / 4) (hg8 : g ≤ 1 / 8)
    (hUeq : U = s + c + R) (hs : s ≤ eS * U) (hR : kt * dem ≤ R)
    (hshare : |R / U - R' / U'| < g) (hcal : R' < m * U') : kt * dem < t * c := by
  have hm4 : m ≤ 1 / 4 := hm ▸ min_le_left _ _
  have hmt : m ≤ t / 4 := hm ▸ min_le_right _ _
  have h1 : R' / U' < m := by rw [div_lt_iff₀ hU']; exact hcal
  have h2 : R / U < m + g := by have := (abs_lt.mp hshare).2; linarith
  have h3 : R < (m + g) * U := by rwa [div_lt_iff₀ hU] at h2
  have h4 : s ≤ U / 8 := by nlinarith
  have h5 : U / 2 < c := by nlinarith
  have h6 : (m + g) * U ≤ t / 2 * U := by nlinarith
  have h7 : t / 2 * U < t * c := by nlinarith
  linarith

end CallbackSpec


section MainSpec

open Classical

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {r : PrelimV2Ready n K k} {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
  {β : Type*} [DecidableEq β] {blk : Fin k → β} {cb : ProbeCallbacks n K k}

/-- The anchor cut at its left end is empty. -/
lemma mval_anchor_left (d : F5Data k) (a : Fin k) :
    inp.mval V a (d.anchor d.anchorHost.leftEnd).toSet = 0 := by
  have hR : (d.anchor d.anchorHost.leftEnd).toSet = ∅ := by
    unfold F5Data.anchor
    rw [CakeSlot.toSet_eq_empty_iff]
    simp [CakeSlot.prefixAt, d.anchorHost.clamp_eq_of_mem le_rfl d.anchorHost.hLe]
  rw [hR]
  simp [EnclosedLevelInput.mval]

/-- `g_gap ≤ t / 4` and `g_gap ≤ 1 / 8` for a trigger `t ≥ N^{-83}`. -/
lemma gGap_le_t (hk : 1 ≤ k) {t : ℝ} (ht : ypow k 83 ≤ t) : gGap k ≤ t / 4 ∧ gGap k ≤ 1 / 8 := by
  have e : ypow k 19000 = ypow k 83 * ypow k 18917 := ypow_add' k (by norm_num)
  have h1 : ypow k 18917 ≤ 1 / 1000 := (ypow_anti hk (by norm_num)).trans (ypow_one_le hk)
  have hp := (ypow_pos hk 83).le
  have h83 := ypow_le_one hk 83
  unfold gGap
  rw [e]
  constructor <;> nlinarith

/-- **Section F.5 on the marks.** With the marks of the demands, the rest of the stage on the
retained layout chosen for the attaining row returns an outcome with `AuditPost`, and with the `k`
cuts of the marking it fits `(10/64)` of the level budget. -/
theorem afterMarks_spec (hCw : OracleDenseF5Recut.C_w_f5_recut ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hcb : cb.Valid C_w j₀ V inp blk r st ext steps recut) {res : RecutProbeRes k}
    (hres : res.Valid V inp st ext (spareHost r) steps recut) (hk : 1 ≤ k) {marks : Fin k → ℝ}
    (hm : ∀ a, MarkOKD V inp r.st.anchorHost (KtaxF k) (demP st res cb) a (marks a)) :
    SpecDep V (fun out q => ((k + q : ℕ) : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out)
      (afterMarks inp r st steps recut cb (demP st res cb) hk marks
        (chooseDst cb res (demP st res cb) (topOf hk (demP st res cb) marks))) := by
  have hc := hh.ctx
  have hinp := hh.inp_valid
  have hr := hh.ready
  have hdense := hh.dense
  have hCw0 : 0 ≤ C_w := hh.hCw
  obtain ⟨hDt0, hDtfit, hdem0, -⟩ := demP_facts hh hcb hres
  set dem := demP st res cb with hdem_def
  set u := topOf hk dem marks with hu_def
  set dst := chooseDst cb res dem u with hdst_def
  have hP := OracleDenseF5Recut.shellByPos_part hr hk dst
  unfold afterMarks
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  have hElen := hh.children.Elen
  have hH₁ := hc.recHeld_len hElen dst
  have hH₂ := hc.recHeld_len hElen dst.rev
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
  set d := dataP inp r hk dst steps recut hP oR oS dem with hd_def
  have hF : F5Hyp V inp d := mkF5Data_hyp_probe hc
    ((ProbeShort.of_probe hk hres).mono fun i => le_max_left _ _) hDt0 hDtfit hcb.aux_le hk dst hP
    hsR hsS hc0
  have hmd : ∀ a, MarkOK V inp d a (marks a) := fun a => (markOK_iff V inp d a _).mpr (hm a)
  have htop : anchorTop d marks = u := rfl
  refine (SpecDep.of_spec (f5Rest_spec C_w hCw0 hF hinp hdense hmd)).bind
    fun o m₃ ⟨⟨⟨hosem, hoext⟩, hleaf⟩, hm₃⟩ => ?_
  rw [htop] at hleaf
  -- the cost
  have hcost : ∀ m₄ m₅ : ℕ, m₄ ≤ k → (m₅ : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j →
      ((k + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) : ℕ) : ℝ) ≤
        (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    intro m₄ m₅ h4 h5
    have h := OracleDenseF5Recut.f5Recut_cost_le hCw hinp hdense (m₃ := k + m₃)
      (by simpa using hH₁) (by simpa using hH₂) hm₁ hm₂ (by omega) h4 h5
    have e : k + (m₁ + (m₂ + (m₃ + (m₄ + m₅)))) = m₁ + (m₂ + ((k + m₃) + (m₄ + m₅))) := by omega
    rw [e]; exact h
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hCw0 K inp.j
  have hlenC : ∀ a, (layReserve r.st a).toList.length ≤ 1 := by
    intro a; cases layReserve r.st a <;> simp
  cases o with
  | done out =>
      dsimp only
      refine .pure ⟨?_, hosem, hh.fragOK dst hk hP sR sS c0 _ out hoext hosem,
        fun acct kind hout => ?_⟩
      · have := hcost 0 0 (Nat.zero_le _) (by simp; positivity)
        simpa using this
      · have h := OracleDenseF5Recut.doneShape_Elen hoext hH₁ hH₂ (hlenC dst) (hlenC dst.rev)
          acct kind hout
        exact h.trans (OracleDenseF5Recut.divSlotCap_add_six hdense)
  | smallCrops acct held crops =>
      exact (smallCrops_false_probe hc hres (fun i => le_max_left _ _) hk dst hP hoext).elim
  | sharesClose acct held C R =>
      dsimp only
      unfold smallEStageP
      refine (SpecDep.of_spec (readSlot_spec V inp R)).bind fun fR m₄ ⟨hfR, hm₄⟩ => ?_
      have hext := hoext
      obtain ⟨G', xR, hpart, hacct, hheld, hC, hRR, hRdem⟩ := hoext
      have hRtop : R = d.anchor (marks u) := hleaf acct held C R rfl
      have hU : ∀ i, acct.effVal V inp i = d.sRec i + c0 i + fR (inp.reader i) := by
        intro i
        rw [hacct, d.effVal_retAcct G' xR 0 0 0 i, hF.sRec i, hfR i, hRR, hc0 i]
        rfl
      have hpos := hosem.2.2.1
      have hshare := hosem.2.2.2
      have hctx : ∀ (hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
          cb.mode_eStar * acct.effVal V inp i),
          PSmallECtx C_w j₀ V inp r st ext steps recut cb res u
            (mkSE d acct held C R c0 fun a => fR (inp.reader a)) := fun hsmall =>
        { ctx := hc
          probe := hres
          hyp := hF
          data := ⟨hk, hP, sR, sS, rfl⟩
          sem := hosem
          extra := hext
          cV_eq := fun a => by
            show c0 a = inp.mval V a (optSet C)
            rw [hc0 a, hC]; rfl
          RV_eq := hfR
          smallE := hsmall }
      have hk1 : 1 ≤ k := hk
      split_ifs with hsig hcal hAux hFit
      · exfalso
        obtain ⟨i, hi⟩ := hsig
        refine sharesClose_sig_false_probe hc hres (fun i => le_max_left _ _) hk dst hP
          hcb.eStar_ge (hcb.eStar_le.trans (by norm_num)) hosem hext ⟨i, ?_⟩
        show cb.mode_eStar * acct.effVal V inp i < TK.wslotEffVal (V (inp.reader i)) d.E
        rw [hU i, ← hF.sRec i]
        exact hi
      · -- the calibrated exit
        push Not at hsig
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        have ht : 0 < cb.mode_t := lt_of_lt_of_le (ypow_pos hk 83) hcb.mode_t_ge
        obtain ⟨hg4, hg8⟩ := gGap_le_t hk hcb.mode_t_ge
        have hcalb : ∀ a, KtaxF k * dem a < cb.mode_t * c0 a := by
          intro a
          have hRa : KtaxF k * dem a ≤ fR (inp.reader a) := by
            rw [hfR a]; exact hRdem a
          have hsh := (hshare a u).2.2
          rw [← hfR a, ← hfR u, hU a, hU u] at hsh
          have hsa : d.sRec a ≤ cb.mode_eStar * (d.sRec a + c0 a + fR (inp.reader a)) := hsig a
          have hUa := hpos a
          have hUu := hpos u
          rw [hU a] at hUa
          rw [hU u] at hUu
          exact cal_bound hUa hUu ht hcb.eStar_le rfl hg4 hg8 rfl hsa hRa hsh hcal
        exact (hcb.cal_spec res u _ (hctx hsmall) hcalb).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      all_goals
        push Not at hsig hcal
        have hsmall : ∀ i, TK.wslotEffVal (V (inp.reader i)) d.E ≤
            cb.mode_eStar * acct.effVal V inp i := by
          intro i; rw [hU i, ← hF.sRec i]; exact hsig i
        -- the attaining row's demand is positive and funded exactly
        have ht : 0 < cb.mode_t := lt_of_lt_of_le (ypow_pos hk 83) hcb.mode_t_ge
        have hmin : 0 < min (1 / 4 : ℝ) (cb.mode_t / 4) := lt_min (by norm_num) (by positivity)
        have hUu : 0 < d.sRec u + c0 u + fR (inp.reader u) := by rw [← hU u]; exact hpos u
        have hRpos : 0 < fR (inp.reader u) := lt_of_lt_of_le (mul_pos hmin hUu) hcal
        obtain ⟨-, hupos, hnone⟩ := anchor_facts hF hmd
        rw [htop] at hupos hnone
        have hex : ∃ a, 0 < d.demand a := by
          by_contra hno
          have hx := hnone hno
          have : fR (inp.reader u) = 0 := by
            rw [hfR u, hRtop, hx]; exact mval_anchor_left d u
          linarith
        obtain ⟨hdu, hRu⟩ := hupos hex
        have hfund : PFunded V inp st cb res u (mkSE d acct held C R c0 fun a => fR (inp.reader a)) := by
          refine ⟨hdu, ?_, ?_⟩
          · show fR (inp.reader u) = KtaxF k * dem u
            rw [hfR u, hRtop]; exact hRu
          · show min (1 / 4) (cb.mode_t / 4) * acct.effVal V inp u ≤ fR (inp.reader u)
            rw [hU u]; exact hcal
      · exact (hcb.aux_spec res u _ (hctx hsmall) hfund hAux).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · exact (hcb.fit_spec res u _ (hctx hsmall) hfund hAux hFit).mono fun out m₅ ⟨h5, hpost⟩ =>
          ⟨hcost m₄ m₅ hm₄ h5, hpost⟩
      · have hDt : DtOf res cb.extraD u = dem u := by
          rcases demOf_cases (st := st) (Dt := DtOf res cb.extraD) (aux := cb.aux_p) u with
            h | h | h
          · exact absurd h.symm hAux
          · exact absurd h.symm hFit
          · exact h.symm
        exact (hcb.exch_spec res u _ (hctx hsmall) hfund hAux hFit hDt).mono
          fun out m₅ ⟨h5, hpost⟩ => ⟨hcost m₄ m₅ hm₄ h5, hpost⟩

/-- **Section F.5 after the probe**, within `(10/64)` of the level budget. -/
theorem afterProbe_spec (hCw : OracleDenseF5Recut.C_w_f5_recut ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hcb : cb.Valid C_w j₀ V inp blk r st ext steps recut) {res : RecutProbeRes k}
    (hres : res.Valid V inp st ext (spareHost r) steps recut) :
    SpecDep V (fun out q => (q : ℝ) ≤ (10 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (afterProbe inp r st steps recut cb res) := by
  have hinp := hh.inp_valid
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  obtain ⟨-, -, hdem0, hhost⟩ := demP_facts hh hcb hres
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (KtaxF_ge_one hk)
  unfold afterProbe
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  refine (SpecDep.of_spec (markDem_spec V inp r.st.anchorHost hKpos.le hdem0 hhost)).bind
    fun marks m₀ ⟨hm, hm₀⟩ => ?_
  refine (afterMarks_spec hCw hh hcb hres hk hm).mono fun out q ⟨hq, hpost⟩ => ⟨?_, hpost⟩
  have : ((m₀ + q : ℕ) : ℝ) ≤ ((k + q : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hm₀ q
  exact this.trans hq

/-- **The probe and Section F.5 on the recut grants** (Lemmas F.1, A.4, C.4 and Section F.5). For
`C_w ≥ C_w_f5_probe`, with the probe's hypotheses on a state that places the pieces of the ready
hand-off and valid exits, `runProbeAndF5` asks at most `(16/64) levelWorkBudget C_w K j` queries
and returns an outcome with `AuditPost`: verified, satisfying the extended fragmentation invariant at
level `j`, and holding at most `divSlotCap K j` slots if it is an account. -/
theorem runProbeAndF5_spec (hCw : C_w_f5_probe ≤ C_w)
    (hh : RunHyp C_w j₀ V inp blk r st ext steps recut)
    (hcb : cb.Valid C_w j₀ V inp blk r st ext steps recut) :
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runProbeAndF5 inp r st ext steps recut cb) := by
  have hCw' : OracleDenseF5Recut.C_w_f5_recut ≤ C_w := by
    refine le_trans ?_ hCw
    unfold OracleDenseF5Recut.C_w_f5_recut C_w_f5_probe; norm_num
  have hB0 : 0 ≤ levelWorkBudget C_w K inp.j := levelWorkBudget_nonneg hh.hCw K inp.j
  unfold runProbeAndF5
  refine (runF5RecutProbe_spec hCw hh.probeHyp).bind fun o m ⟨hm, hpost⟩ => ?_
  cases o with
  | inl out =>
      refine .pure ⟨?_, hpost⟩
      have : ((m + 0 : ℕ) : ℝ) = m := by simp
      rw [this]; linarith
  | inr res =>
      refine (afterProbe_spec hCw' hh hcb hpost).mono fun out q ⟨hq, hout⟩ => ⟨?_, hout⟩
      push_cast
      linarith

end MainSpec


end LeanCubic.UpperBound.OracleDenseF5ProbeBridge
