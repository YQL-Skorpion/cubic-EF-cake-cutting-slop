import LeanCubic.UpperBound.OracleDenseF1Complete
import LeanCubic.UpperBound.OracleDensePrelimV2

/-!
# Section F.5 on recut grants: the hand-off of a stopped dense pair

`OracleDenseF1Complete` audits a stopped dense pair on the recut grants of Appendix H.1. When
neither lift and neither restoration returns an outcome, it hands the recut grants of both layouts
to Section F.5 and the exits of the preliminary stage, and it asks for the guarantee
`HandOffSpec`: an outcome with `AuditPost` within `(10/64)` of the level budget. This module
builds such a hand-off (`runDenseHandOff`) and proves `HandOffSpec` for it from the validity of
what the preliminary stage hands over (`HandOffPack`, `runDenseHandOff_spec`). With it, the audit
of `OracleDenseF1Complete` holds with the pack's validity in place of `HandOffSpec`
(`runDenseF1Complete_handOff_spec`).

## What the module proves

1. *The child's held chart fits the stock* (Part 1). At every dense level,
   `divSlotCap K (j + 1) ≤ m_j` (`divSlotCap_succ_le_stockM`), since `128^H ≤ K^{1/25} / 2`.
2. *The last child's account on the whole entrance graph* (Part 2). Whatever the last child of a
   layout returned, it leaves an account on its slot (`lastHeld`, `lastMatch`, `lastTol`): the tail
   of a continuation, the tiny tail carved around an unlifted discrepancy, an unspent account, or
   nothing after a completion. In the child's model, every title of the call's graph, refunds
   included, trails the account's matched title by at most `β` times the effective value of the
   held chart (`last_full_graph`). A title that an account pruned even trails it
   (`last_div_bound`), and a completion's matched title is worth at least zero, so its debit is
   never clipped (`last_done_bound`).
3. *The kind of a child's account in the call's readers* (Part 3). The child reads row `i` in the
   call's measure of row `rch st a i`, so once every row of the call values the held chart
   positively, the child's kind survives: a graph division keeps its graph, a null division
   cannot occur, and a measured division separates `rch st a j₁` and `rch st a j₂` by the
   child's own gap (`chooseKind_of_child_pos`). This closes the open item `AcctRegime.kind` of
   `OracleDenseF1Complete` for every kind. A failed restoration of an account with the bank bound
   then fails `DivCheck` itself (`divCheck_fails`).
4. *Verified discrepancies* (Part 4). A candidate discrepancy is read in four queries and returned
   only if it lies in the working slot and its normalized values differ by `N^{-c_disc}`
   (`checkDisc_spec`, `firstDisc_spec`). So a witness search may be arbitrary: whatever it finds
   is checked.
5. *The dichotomy of Section F.5* (Part 5). If a layout's restoration failed while the bank bound
   of its kept outcome holds, then the regime of that outcome fails for every choice of the
   discrepancy bounds: the regime of a significant tail for a continuation or a tiny tail, and the
   regime of a significant account for an account that every row values positively
   (`regimeFails_of_keepFails`).
6. *The hand-off* (Part 6). `runDenseHandOff` checks the witnesses of the pack's search
   (`extraWit`), reads the retained layout's reserve, and calls the pack's exit for a funded
   auxiliary demand (`runAuxFunded`) or its calibrated exit (`runCalibratedExit`). The exits
   receive what the stages learned (`HandOffCtx`): the guarantees of the recut, the failed lifts and
   the failed restorations, the dichotomy of Part 5, the account bounds of Part 2, the kinds of
   Part 3, and that no witness was a discrepancy. For `C_w ≥ C_w_handoff = 200`, the hand-off
   meets `HandOffSpec` (`runDenseHandOff_spec`): the witness search costs at most `A_{j-1}`, the
   checks `8k`, the reading `k`, and each exit `(4/64)` of the level budget.

## What the module does not discharge

The prompt asked for the whole of Section F.5 on the recut grants. The following parts are not
built here, and they enter through the pack's specifications.

* *The probe of the rows' worst comparisons* by Lemma F.1
  (`ChartsAndIntervals.transferSignedComparison`) with the separation of Lemma A.4. It needs a
  bridge from the recut grants and the held charts to chart intervals of the child's slot, which
  no module builds. Here the witness search `extraWit` is a callback with a bound on its queries
  only, and its witnesses are checked (Part 4), so soundness does not depend on it.
* *The funding and the payments of Section F.5*: the anchor marks and the shifts of Lemma C.4, the
  crop and share stages, the private-price payment of Lemma D.1, the signed exchange of
  Proposition 3.3.4, and the return of the held chart and the anchor to the depot. These work on
  an `F5Data` (`OracleDenseAuditF5`) or a `PayLayout` (`OracleDenseNarrowPay`), and no module builds
  either from the recut grants with the facts that their specifications need: `F5Hyp`, and the
  stock geometry of the home backups and spare hosts. Their outcomes would also need the shape
  that `DenseOutFrag2` asks for. So the calibrated exit's specification `cal_spec` must cover
  every case without a funded auxiliary demand, including the private-price and signed attainers
  that the paper pays by Lemma D.1 and Proposition 3.3.4.
* *The claim that small crops and close shares on a significant chart cannot follow a failed
  restoration.* Part 5 proves the form of this claim that holds in this setting: with the bank
  bound, the regime fails. Turning a failed regime into a discrepancy is the probe above. The
  small-crop account of `OracleDenseAuditF5` also lives on the source layout (`F5Data.srcE`), whose
  bank is not that of the kept outcome, so `KeepFails` does not bear on it directly.

Smaller deviations from the prompt. The bound on pruned titles needs only `γ - u ≥ 1`, not
`γ - u ≥ 2` (Part 2). Part 1 gives `divSlotCap K (j + 1) ≤ m_j` itself rather than
`794 m_j`. It is not used here, since the module does not grant the held chart to the depot. The
private prices are stored by row (`fitB`), and `HandOffPack.Valid.fit` ties them to the optimal
private fits of the classes, because a fit depends on the input's classes and the pack is indexed
by `n K k` only.
-/


namespace LeanCubic.UpperBound.OracleDenseHandOff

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
open Set MeasureTheory
open scoped BigOperators


/-! ## Part 1: The child's held chart fits the stock

When Section F.5 grants a child's held chart whole to the depot, we want the depot's title to stay
within the fragmentation invariant, which allows it a number of extra pieces proportional to the
stock size `m_j`. The chart holds at most `divSlotCap K (j + 1)` slots, and this cap is below
`m_j` at every dense level: `100^{H-j+1} T_j ≤ 128^{6H} ≤ K`, since `128^H ≤ K^{1/25} / 2`. -/

section Arith

/-- **A child's held chart fits the stock**: `divSlotCap K (j + 1) ≤ m_j` at every dense level. -/
theorem divSlotCap_succ_le_stockM {K j : ℕ} (hK : K_0_cutoff TK.C_star_trial ≤ K)
    (hj : j ≤ GlobalComplexity.levelsH K) :
    divSlotCap K (j + 1) ≤ GlobalComplexity.stockM K j := by
  have h25 := k25_of_cutoff hK
  have hKp := K_pos_of h25
  set H := GlobalComplexity.levelsH K with hH
  have hHH : H_levels K = H := rfl
  set x : ℝ := (128 : ℝ) ^ H with hxdef
  have hx : x ≤ 1 / 2 * (K : ℝ) ^ ((1 : ℝ) / 25) := pow128_levelsH_le h25
  have hx1 : (1 : ℝ) ≤ x := one_le_pow₀ (by norm_num)
  have hx0 : (0 : ℝ) ≤ x := by linarith
  -- `x^25 ≤ K / 2^25`
  have hx25 : x ^ 25 ≤ (K : ℝ) / 2 ^ 25 := by
    have hroot : ((K : ℝ) ^ ((1 : ℝ) / 25)) ^ (25 : ℕ) = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hKp.le]; norm_num
    calc x ^ 25 ≤ (1 / 2 * (K : ℝ) ^ ((1 : ℝ) / 25)) ^ 25 := pow_le_pow_left₀ hx0 hx 25
      _ = (1 / 2) ^ 25 * ((K : ℝ) ^ ((1 : ℝ) / 25)) ^ (25 : ℕ) := by rw [mul_pow]
      _ = (K : ℝ) / 2 ^ 25 := by rw [hroot]; ring
  have hnat : divSlotCap K (j + 1) * GlobalComplexity.scaleT j ≤ K := by
    have hR : ((divSlotCap K (j + 1) * GlobalComplexity.scaleT j : ℕ) : ℝ) ≤ K := by
      unfold divSlotCap GlobalComplexity.scaleT
      rw [hHH]
      have hsub : H + 1 - (j + 1) = H - j := by omega
      rw [hsub]
      push_cast
      have h1 : (100 : ℝ) ^ (H - j) ≤ x :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (100 : ℝ) ≤ 128) _).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le H j))
      have h2 : (128 : ℝ) ^ (5 * j) ≤ x ^ 5 := by
        rw [hxdef, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : x ^ 6 ≤ x ^ 25 := pow_le_pow_right₀ hx1 (by norm_num)
      have h100 : (0 : ℝ) ≤ (100 : ℝ) ^ (H - j) := by positivity
      have h128 : (0 : ℝ) ≤ (128 : ℝ) ^ (5 * j) := by positivity
      have hprod : (100 : ℝ) ^ (H - j) * (128 : ℝ) ^ (5 * j) ≤ x ^ 6 := by
        have := mul_le_mul h1 h2 h128 hx0
        calc (100 : ℝ) ^ (H - j) * (128 : ℝ) ^ (5 * j) ≤ x * x ^ 5 := this
          _ = x ^ 6 := by ring
      have hK0 : (0 : ℝ) ≤ K := hKp.le
      calc (100 : ℝ) * (100 : ℝ) ^ (H - j) * (128 : ℝ) ^ (5 * j)
          = 100 * ((100 : ℝ) ^ (H - j) * (128 : ℝ) ^ (5 * j)) := by ring
        _ ≤ 100 * x ^ 25 := by nlinarith
        _ ≤ 100 * ((K : ℝ) / 2 ^ 25) := by nlinarith
        _ ≤ K := by
          have : (100 : ℝ) * ((K : ℝ) / 2 ^ 25) = (100 / 2 ^ 25) * K := by ring
          rw [this]
          have hc : (100 / 2 ^ 25 : ℝ) ≤ 1 := by norm_num
          nlinarith
    exact_mod_cast hR
  have hT := GlobalComplexity.scaleT_pos j
  calc divSlotCap K (j + 1) ≤ K / GlobalComplexity.scaleT j := (Nat.le_div_iff_mul_le hT).mpr hnat
    _ ≤ GlobalComplexity.stockM K j := by
        unfold GlobalComplexity.stockM
        exact Nat.div_le_div_right (by omega)

end Arith

/-! ## Part 2: The last child's account on the call's whole entrance graph

Section F.5 compares, in each row, the matched title of a layout's last child with the row's worst
rival among all titles of the call's entrance graph. Before we transfer such a comparison to the
call's measures, we want to know what the child's model says about it. Whatever the last child
returned, it leaves an account on its slot: a held chart `E_a`, a matching `M_a` and a tolerance
`β` (`lastHeld`, `lastMatch`, `lastTol`).

* A continuation holds its tail `T`, with the renewed matching and `β = u_{j+1}`.
* A discrepancy on a tiny tail holds the tail carved around the discrepancy, with the last child's
  entrance matching and `β = u_{j+1}`.
* An unspent account holds its chart, with its own matching and `β = a_{j+1} / k`.
* A completion holds nothing, with its final matching and `β = 0`.

In every case, every comparison of the call's whole entrance graph, refunds included, trails the
account's matched title by at most `β` times the effective value of the held chart, in the child's
model (`last_full_graph`). For the titles that the child closed or pruned, this is where the
margin `γ_{j+1} - u_{j+1} ≥ 1` comes in. The rival's grants and refunds fit beside the held
chart, so the guard's lead pays for them. In addition, a completion's matched title is worth at
least zero (`last_done_bound`), so its debit is never clipped. -/

section Model

variable {k : ℕ}

/-- **A pruned comparison of an account** (division case). A title outside the account's graph
trails a title of the graph by `(γ - u)` times the held chart, and its refund fits beside the
effective value. So it trails the matched title, refunds included, by at least as much as the
shortfall bound allows, and even by a nonnegative amount when `a' ≤ 1`. -/
lemma div_full_bound {X rf : Fin k → ℝ} {ev μE a' γ u : ℝ} {inD inG : Fin k → Prop}
    {m : Fin k} (hrf : ∀ l, 0 ≤ rf l) (hrfev : ∀ l, rf l + ev ≤ μE) (hev : 0 ≤ ev)
    (hγu : 1 ≤ γ - u) (hμE : 0 ≤ μE) (ha' : a' ≤ 1)
    (hC1 : ∀ l, inD l → (X l + rf l) - (X m + rf m) ≤ a' * ev)
    (hguard : ∀ b, inG b → ¬ inD b → ∃ w, inD w ∧ (γ - u) * μE ≤ X w - X b)
    {b : Fin k} (hb : inG b) :
    (X b + rf b) - (X m + rf m) ≤ a' * ev ∧
      (¬ inD b → (X b + rf b) - (X m + rf m) ≤ 0) := by
  by_cases hbD : inD b
  · exact ⟨hC1 b hbD, fun h => absurd hbD h⟩
  · obtain ⟨w, hw, hlead⟩ := hguard b hb hbD
    have h1 := hC1 w hw
    have h2 := hrfev b
    have h3 := hrf w
    have h4 : μE ≤ (γ - u) * μE := le_mul_of_one_le_left hμE hγu
    have h5 : a' * ev ≤ ev := mul_le_of_le_one_left hev ha'
    exact ⟨by linarith, fun _ => by linarith⟩

/-- **A completed child on the whole entrance graph.** The child's final matching is an exact
favorite on its own graph, and an earlier continuation closed every other title with a lead of
`(γ - u)` times the child's slot, which the child's grants to that title cannot undo. So the
matched title leads every title of the call's graph, and it is worth at least zero, since a title
without debit is. -/
lemma done_model {X Xp g : Fin k → ℝ} {μT γ u : ℝ} {inT inG : Fin k → Prop}
    {m m₀ x₀ : Fin k} (hX : ∀ l, X l = Xp l + g l) (hg : ∀ l, 0 ≤ g l) (hgT : ∀ l, g l ≤ μT)
    (hγu : 1 ≤ γ - u) (hμT : 0 ≤ μT) (hfav : ∀ l, inT l → X l ≤ X m) (hm₀ : inT m₀)
    (hC3 : ∀ b, inG b → ¬ inT b → (γ - u) * μT ≤ Xp m₀ - Xp b)
    (hx₀ : inG x₀) (hXp₀ : 0 ≤ Xp x₀) :
    (∀ b, inG b → X b ≤ X m) ∧ 0 ≤ X m := by
  have hall : ∀ b, inG b → X b ≤ X m := by
    intro b hb
    by_cases hbT : inT b
    · exact hfav b hbT
    · have h1 := hC3 b hb hbT
      have h2 := hfav m₀ hm₀
      have h3 : μT ≤ (γ - u) * μT := le_mul_of_one_le_left hμT hγu
      rw [hX b] at ⊢
      rw [hX m₀] at h2
      have := hgT b
      have := hg m₀
      linarith
  refine ⟨hall, ?_⟩
  have := hall x₀ hx₀
  rw [hX x₀] at this
  linarith [hg x₀]

/-- **A list of continuations on the whole entrance graph.** Open comparisons trail the matched
title by at most `u μT`, and closed ones trail it by `(γ - u) μT ≥ 0`. -/
lemma chain_full_bound {X : Fin k → ℝ} {μT γ u : ℝ} {inT inG : Fin k → Prop} {m : Fin k}
    (hγu : 0 ≤ γ - u) (hu : 0 ≤ u) (hμT : 0 ≤ μT)
    (hS : ∀ l, inT l → X l - X m ≤ u * μT)
    (hL : ∀ b, inG b → ¬ inT b → (γ - u) * μT ≤ X m - X b)
    {b : Fin k} (hb : inG b) : X b - X m ≤ u * μT := by
  by_cases hbT : inT b
  · exact hS b hbT
  · have h1 := hL b hb hbT
    have h2 : 0 ≤ (γ - u) * μT := mul_nonneg hγu hμT
    have h3 : 0 ≤ u * μT := mul_nonneg hu hμT
    linarith

end Model

section LastAcct

variable {n K k : ℕ}

/-- The held chart of the account that the last child leaves on its slot: the tail of a
continuation, the tail carved around a discrepancy, the chart of an unspent account, or nothing
after a completion. -/
def lastHeld (t : ChildStep n K k) : List (TK.WeightedSlot (Fin k)) :=
  match t.out with
  | .continued _ T _ _ _ => [plainSlot T]
  | .discrepancy D _ _ => carveE t.input.W_slot D
  | .earlyDivision acct _ => acct.E
  | .completed _ _ => []

/-- The matching of that account. -/
def lastMatch (t : ChildStep n K k) : Fin k ≃ Fin k :=
  match t.out with
  | .continued _ _ _ M' _ => M'
  | .discrepancy _ _ _ => t.input.M₀
  | .earlyDivision acct _ => acct.M_acct
  | .completed _ M => M

/-- The tolerance of that account, in units of the effective value of its held chart. -/
noncomputable def lastTol (K k j : ℕ) (t : ChildStep n K k) : ℝ :=
  match t.out with
  | .continued .. => u_cont_tol TK.T_trial K k (j + 1)
  | .discrepancy .. => u_cont_tol TK.T_trial K k (j + 1)
  | .earlyDivision .. => a_tol TK.A_trial k (j + 1) / k
  | .completed .. => 0

section Eqns

variable {t : ChildStep n K k}

lemma last_of_cont {g : Fin k → List CakeSlot} {T : CakeSlot} {G' : BipOpenGraph (Fin k) (Fin k)}
    {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ} (h : t.out = .continued g T G' M' newA)
    (j : ℕ) : lastHeld t = [plainSlot T] ∧ lastMatch t = M' ∧
      lastTol K k j t = u_cont_tol TK.T_trial K k (j + 1) := by
  unfold lastHeld lastMatch lastTol; rw [h]; exact ⟨rfl, rfl, rfl⟩

lemma last_of_disc {D : CakeSlot} {i₁ i₂ : Fin k} (h : t.out = .discrepancy D i₁ i₂)
    (j : ℕ) :
    lastHeld t = carveE t.input.W_slot D ∧ lastMatch t = t.input.M₀ ∧
      lastTol K k j t = u_cont_tol TK.T_trial K k (j + 1) := by
  unfold lastHeld lastMatch lastTol; rw [h]; exact ⟨rfl, rfl, rfl⟩

lemma last_of_div {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (h : t.out = .earlyDivision acct kind) (j : ℕ) :
    lastHeld t = acct.E ∧ lastMatch t = acct.M_acct ∧
      lastTol K k j t = a_tol TK.A_trial k (j + 1) / k := by
  unfold lastHeld lastMatch lastTol; rw [h]; exact ⟨rfl, rfl, rfl⟩

lemma last_of_done {g : Fin k → List CakeSlot} {M : Fin k ≃ Fin k} (h : t.out = .completed g M)
    (j : ℕ) : lastHeld t = [] ∧ lastMatch t = M ∧ lastTol K k j t = 0 := by
  unfold lastHeld lastMatch lastTol; rw [h]; exact ⟨rfl, rfl, rfl⟩

end Eqns

/-- **The bound of the last child's account on the whole entrance graph**, in the child's model:
in every row `i`, every title `b` of the call's graph, refunds included, trails the account's
matched title by at most `β` times the effective value of the held chart. -/
def LastBound (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (a : Fin 2) (steps : List (ChildStep n K k)) : Prop :=
  ∀ t, steps.getLast? = some t → ∀ i b, (i, b) ∈ inp.G.edges →
    (chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b +
        TK.wslotRefundVal (V ((st.layout a).child.reader i)) (lastHeld t) b) -
      (chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (lastMatch t i) +
        TK.wslotRefundVal (V ((st.layout a).child.reader i)) (lastHeld t) (lastMatch t i)) ≤
      lastTol K k inp.j t * TK.wslotEffVal (V ((st.layout a).child.reader i)) (lastHeld t)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- **A continuation on the whole entrance graph.** -/
theorem last_cont_bound (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {g : Fin k → List CakeSlot} {T : CakeSlot}
    {G' : BipOpenGraph (Fin k) (Fin k)} {M' : Fin k ≃ Fin k} {newA : Fin k → Fin k → ℝ}
    (hout : t.out = .continued g T G' M' newA) (i b : Fin k) (hb : (i, b) ∈ inp.G.edges) :
    chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b -
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (M' i) ≤
      u_cont_tol TK.T_trial K k (inp.j + 1) * (V ((st.layout a).child.reader i)).val T.toSet := by
  have hlev := childLevel hinp hdense
  set c := (st.layout a).child with hcdef
  have hcj : c.j = inp.j + 1 := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  obtain ⟨s, rest, hsteps, hs0⟩ := hrec.head
  subst hsteps
  have hch : FeedsChain (s :: rest) := feedsChain_of_indexed _ hrec.chained
  have hsems : ∀ u ∈ s :: rest, u.out.Sem C_w V u.input := fun u hu => (hrec.valid u hu).2.2
  have htl : t = (s :: rest).getLast (List.cons_ne_nil _ _) := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at ht
    exact (Option.some.inj ht).symm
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
  exact chain_full_bound (inT := fun l => (i, l) ∈ G'.edges)
    (inG := fun l => (i, l) ∈ inp.G.edges)
    (by linarith [hlev.γ_ge, hlev.u_le_a, hlev.a_le_one]) hlev.u_nonneg ((V _).val_nonneg _)
    (fun l hl => hS i l hl) (fun b hb hb' => hL i b hb hb') hb

/-- **A discrepancy on a tiny tail, on the whole entrance graph.** The last child's grants are
nothing, so the scores are those at its entrance, which the continuation before it bounds. -/
theorem last_tail_bound (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (a : Fin 2) {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    {D : CakeSlot} {i₁ i₂ : Fin k} (hout : t.out = .discrepancy D i₁ i₂)
    (hpen : Penultimate steps t) (i b : Fin k) (hb : (i, b) ∈ inp.G.edges) :
    chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b -
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i
          (t.input.M₀ i) ≤
      u_cont_tol TK.T_trial K k (inp.j + 1) *
        (V ((st.layout a).child.reader i)).val t.input.W_slot.toSet := by
  have hlev := childLevel hinp hdense
  set c := (st.layout a).child with hcdef
  have hcj : c.j = inp.j + 1 := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  obtain ⟨-, pre, s, g, G', M', newA, hsplit, -, -, -, -⟩ := hpen
  have hch := entrance_chain hrec hsplit
  rw [hcj] at hch
  have hgr : ∀ x, listGrants steps x = listGrants (pre ++ [s]) x := by
    intro x
    rw [hsplit, show pre ++ [s, t] = (pre ++ [s]) ++ [t] by simp]
    exact listGrants_append_disc _ t hout x
  have hX : ∀ x, chainScore V c.reader c.A_mod steps i x =
      chainScore V c.reader c.A_mod (pre ++ [s]) i x := by
    intro x; unfold chainScore; rw [hgr]
  rw [hX, hX]
  exact chain_full_bound (inT := fun l => (i, l) ∈ t.input.G.edges)
    (inG := fun l => (i, l) ∈ c.G.edges) (by linarith [hlev.γ_ge, hlev.u_le_a, hlev.a_le_one])
    hlev.u_nonneg ((V _).val_nonneg _) (fun l hl => hch.open_le i l hl)
    (fun b hb hb' => hch.closed i b hb hb') (by rw [hGc]; exact hb)

/-- **An unspent account on the whole entrance graph** (Section F.5). Every title of the call's
graph, refunds included, trails the account's matched title by at most `a_{j+1}/k` times the
effective value of the held chart. A title that the account pruned even trails it, since its guard
leads it by `(γ - u)` times the held chart. -/
theorem last_div_bound (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (hout : t.out = .earlyDivision acct kind)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = [])
    (i b : Fin k) (hb : (i, b) ∈ inp.G.edges) :
    (chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b +
        TK.wslotRefundVal (V ((st.layout a).child.reader i)) acct.E b) -
      (chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (acct.M_acct i) +
        TK.wslotRefundVal (V ((st.layout a).child.reader i)) acct.E (acct.M_acct i)) ≤
      a_tol TK.A_trial k (inp.j + 1) / k *
        TK.wslotEffVal (V ((st.layout a).child.reader i)) acct.E ∧
    ((i, b) ∉ acct.G_div.edges →
      (chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b +
          TK.wslotRefundVal (V ((st.layout a).child.reader i)) acct.E b) -
        (chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (acct.M_acct i) +
          TK.wslotRefundVal (V ((st.layout a).child.reader i)) acct.E (acct.M_acct i)) ≤ 0) := by
  have hlev := childLevel hinp hdense
  have hk := hlev.hk
  set c := (st.layout a).child with hcdef
  have hF := lastFacts hrec ht
  have hcj : c.j = inp.j + 1 := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨hV, -⟩ := hs
  set E := acct.E with hEdef
  set G' := acct.G_div with hG'def
  set M := acct.M_acct with hMdef
  have hcovT : SetCover t.input.W_slot.toSet acct.grants (E.map TK.WeightedSlot.slot) :=
    SetCover.ofSlotCover hV.cover
  have hEpw : (E.map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet := hcovT.rest_pw
  have hlg : ∀ x, (acct.grants x).Pairwise fun S T => Disjoint S.toSet T.toSet := hcovT.grants_pw
  obtain ⟨pre, hsplit, htab, hclosed⟩ := last_chain hrec ht
  rw [hcj] at hclosed
  set γ := gamma_margin K (inp.j + 1) with hγdef
  set u := u_cont_tol TK.T_trial K k (inp.j + 1) with hudef
  set a' := a_tol TK.A_trial k (inp.j + 1) / k with ha'def
  have hu1 : u ≤ 1 := hlev.u_le_a.trans hlev.a_le_one
  have hγu : 1 ≤ γ - u := by have := hlev.γ_ge; linarith
  have hXsplit : ∀ i l, chainScore V c.reader c.A_mod steps i l =
      chainScore V c.reader c.A_mod pre i l +
        (V (c.reader i)).val (TK.slotListSet (acct.grants l)) := by
    intro i l
    unfold chainScore
    have e1 : listGrants steps l = listGrants pre l ++ acct.grants l := by
      rw [hsplit]; simp [listGrants, hout, outGrants]
    have e2 : (V (c.reader i)).val (TK.slotListSet (acct.grants l)) =
        listVal (V (c.reader i)) (acct.grants l) := val_slotListSet_of_pw _ (hlg l)
    rw [e1, listVal_append, e2]
    ring
  have hscore : ∀ i l, (i, l) ∈ t.input.G.edges →
      t.input.score V acct.grants i l = chainScore V c.reader c.A_mod steps i l := by
    intro i l hil
    unfold EnclosedLevelInput.score EnclosedLevelInput.mval
    rw [htab i l hil, hXsplit, hF.reader i]
  have hDT : G'.edges ⊆ t.input.G.edges := hV.G_div_sub
  have hMD : ∀ i, (i, M i) ∈ G'.edges := hV.matching
  have hM₀ : ∀ i, (i, t.input.M₀ i) ∈ t.input.G.edges := hF.valid.matching
  have hHeld : HeldOK K inp.j E := by
    refine ⟨hV.refund_nonneg, hV.residual_floor, hV.stat_mem, ?_⟩
    have := hV.refund_titles
    rw [refundTitles_eq, hF.level, hcj] at this
    exact this
  have hC1 : ∀ l, (i, l) ∈ G'.edges →
      (chainScore V c.reader c.A_mod steps i l + TK.wslotRefundVal (V (c.reader i)) E l) -
        (chainScore V c.reader c.A_mod steps i (M i) +
          TK.wslotRefundVal (V (c.reader i)) E (M i)) ≤
        a' * TK.wslotEffVal (V (c.reader i)) E := by
    intro l hl
    have h1 := BipOpenGraph.sub_le_rowShortfall (acct.effScore V t.input) M hl
    have h2 := hV.shortfall i
    unfold EnclosedAccount.effScore at h1
    unfold EnclosedAccount.effVal at h2
    rw [hscore i l (hDT hl), hscore i (M i) (hDT (hMD i)), hF.reader i] at h1
    rw [hF.reader i, hF.level, hcj] at h2
    exact h1.trans h2
  have hC2 : ∀ b, (i, b) ∈ t.input.G.edges → (i, b) ∉ G'.edges →
      ∃ w, (i, w) ∈ G'.edges ∧
      γ * (V (c.reader i)).val (TK.wslotSet E) ≤
        chainScore V c.reader c.A_mod steps i w - chainScore V c.reader c.A_mod steps i b := by
    intro b hb hbD
    obtain ⟨w, hw, hlead⟩ := hV.guarded i b hb hbD
    refine ⟨w, hw, ?_⟩
    rw [hscore i w (hDT hw), hscore i b hb, hF.level, hcj] at hlead
    unfold EnclosedLevelInput.mval at hlead
    rw [hF.reader i] at hlead
    exact hlead
  obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
  have hXp0 : 0 ≤ chainScore V c.reader c.A_mod pre i x₀ := by
    unfold chainScore
    rw [hext.child_table a i x₀ hx₀, hdeb]
    simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add]
    exact listVal_nonneg _ _
  have hmodel := acct_model (X := fun l => chainScore V c.reader c.A_mod steps i l)
      (Xp := fun l => chainScore V c.reader c.A_mod pre i l)
      (g := fun l => (V (c.reader i)).val (TK.slotListSet (acct.grants l)))
      (rf := fun l => TK.wslotRefundVal (V (c.reader i)) E l)
      (ev := TK.wslotEffVal (V (c.reader i)) E) (μE := (V (c.reader i)).val (TK.wslotSet E))
      (μT := (V (c.reader i)).val t.input.W_slot.toSet) (a' := a') (γ := γ) (u := u)
      (inD := fun l => (i, l) ∈ G'.edges) (inT := fun l => (i, l) ∈ t.input.G.edges)
      (inG := fun l => (i, l) ∈ inp.G.edges) (m := M i) (m₀ := t.input.M₀ i) (x₀ := x₀)
      (fun l => hXsplit i l) (fun l => (V _).val_nonneg _)
      (fun l => held_refundVal_nonneg hHeld _ l) (held_effVal_nonneg hHeld hk _)
      (fun l => refund_add_effVal_le hHeld.refund_nonneg hEpw _ l)
      (fun l => setCover_val_le hcovT _ l) ((V _).val_nonneg _) hlev.a_le_one hγu hlev.u_nonneg
      (hM₀ i) hC1 hC2 (fun b hb hbT => hclosed i b (by rw [hGc]; exact hb) hbT) hx₀ hXp0
  exact div_full_bound (X := fun l => chainScore V c.reader c.A_mod steps i l)
    (rf := fun l => TK.wslotRefundVal (V (c.reader i)) E l)
    (inD := fun l => (i, l) ∈ G'.edges) (inG := fun l => (i, l) ∈ inp.G.edges)
    (fun l => held_refundVal_nonneg hHeld _ l)
    (fun l => refund_add_effVal_le hHeld.refund_nonneg hEpw _ l) (held_effVal_nonneg hHeld hk _)
    hγu ((V _).val_nonneg _) hlev.a_le_one hC1 hmodel.2 hb

/-- **A completion on the whole entrance graph.** The completion's matched title leads every title
of the call's graph in the child's model, and it is worth at least zero, so its debit is never
clipped. -/
theorem last_done_bound (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {g : Fin k → List CakeSlot} {M : Fin k ≃ Fin k}
    (hout : t.out = .completed g M)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []) (i : Fin k) :
    (∀ b, (i, b) ∈ inp.G.edges →
      chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i b ≤
        chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (M i)) ∧
    0 ≤ chainScore V (st.layout a).child.reader (st.layout a).child.A_mod steps i (M i) := by
  have hlev := childLevel hinp hdense
  set c := (st.layout a).child with hcdef
  have hF := lastFacts hrec ht
  have hcj : c.j = inp.j + 1 := hst.child_j a
  have hGc : c.G = inp.G := (hst.child_frame a).2.2.2
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨hcov, hMt, hfav⟩ := hs
  have hcovT : SetCover t.input.W_slot.toSet g [] := SetCover.ofSlotCover hcov
  have hlg : ∀ x, (g x).Pairwise fun S T => Disjoint S.toSet T.toSet := hcovT.grants_pw
  obtain ⟨pre, hsplit, htab, hclosed⟩ := last_chain hrec ht
  rw [hcj] at hclosed
  have hγu : 1 ≤ gamma_margin K (inp.j + 1) - u_cont_tol TK.T_trial K k (inp.j + 1) := by
    have := hlev.γ_ge; have := hlev.u_le_a.trans hlev.a_le_one; linarith
  have hXsplit : ∀ l, chainScore V c.reader c.A_mod steps i l =
      chainScore V c.reader c.A_mod pre i l + (V (c.reader i)).val (TK.slotListSet (g l)) := by
    intro l
    unfold chainScore
    have e1 : listGrants steps l = listGrants pre l ++ g l := by
      rw [hsplit]; simp [listGrants, hout, outGrants]
    have e2 : (V (c.reader i)).val (TK.slotListSet (g l)) = listVal (V (c.reader i)) (g l) :=
      val_slotListSet_of_pw _ (hlg l)
    rw [e1, listVal_append, e2]
    ring
  have hscore : ∀ l, (i, l) ∈ t.input.G.edges →
      t.input.score V g i l = chainScore V c.reader c.A_mod steps i l := by
    intro l hil
    unfold EnclosedLevelInput.score EnclosedLevelInput.mval
    rw [htab i l hil, hXsplit, hF.reader i]
  have hgT : ∀ l, (V (c.reader i)).val (TK.slotListSet (g l)) ≤
      (V (c.reader i)).val t.input.W_slot.toSet := fun l => (V _).val_mono (hcovT.grant_subset l)
  obtain ⟨x₀, hx₀, hdeb⟩ := hfree i
  have hXp0 : 0 ≤ chainScore V c.reader c.A_mod pre i x₀ := by
    unfold chainScore
    rw [hext.child_table a i x₀ hx₀, hdeb]
    simp only [listVal, List.map_nil, List.sum_nil, neg_zero, zero_add]
    exact listVal_nonneg _ _
  refine done_model (X := fun l => chainScore V c.reader c.A_mod steps i l)
    (Xp := fun l => chainScore V c.reader c.A_mod pre i l)
    (g := fun l => (V (c.reader i)).val (TK.slotListSet (g l)))
    (μT := (V (c.reader i)).val t.input.W_slot.toSet)
    (inT := fun l => (i, l) ∈ t.input.G.edges) (inG := fun l => (i, l) ∈ inp.G.edges)
    (m := M i) (m₀ := t.input.M₀ i) (x₀ := x₀) hXsplit (fun l => (V _).val_nonneg _) hgT
    hγu ((V _).val_nonneg _) (fun l hl => ?_) (hF.valid.matching i)
    (fun b hb hbT => hclosed i b (by rw [hGc]; exact hb) hbT) hx₀ hXp0
  have h := hfav i l hl
  rw [hscore l hl, hscore (M i) (hMt i)] at h
  exact h

/-- **The last child's account on the whole entrance graph** (Section F.5, all four outcomes).
For a layout whose last child's discrepancy was not lifted (`NoLift`), and whose rows have an
entry title without debit, `LastBound` holds. -/
theorem last_full_graph (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hst : st.Valid j₀ V inp) (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    (hnl : NoLift V inp steps)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []) :
    LastBound V inp st a steps := by
  intro t ht i b hb
  rcases hto : t.out with
    ⟨g, M⟩ | ⟨g, T, G', M', newA⟩ | ⟨acct, kind⟩ | ⟨D, i₁, i₂⟩
  · obtain ⟨h1, h2, h3⟩ := last_of_done (K := K) hto inp.j
    rw [h1, h2, h3]
    have := (last_done_bound hinp hdense hst hext a hrec ht hto hfree i).1 b hb
    simp only [TK.wslotRefundVal, TK.wslotEffVal, List.map_nil, List.sum_nil, add_zero, zero_mul]
    linarith
  · obtain ⟨h1, h2, h3⟩ := last_of_cont (K := K) hto inp.j
    rw [h1, h2, h3, OracleDenseG3Restore.effVal_plain]
    have := last_cont_bound hinp hdense hst a hrec ht hto i b hb
    simp only [TK.wslotRefundVal, plainSlot, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, zero_mul, add_zero]
    exact this
  · obtain ⟨h1, h2, h3⟩ := last_of_div (K := K) hto inp.j
    rw [h1, h2, h3]
    exact (last_div_bound hinp hdense hst hext a hrec ht hto hfree i b hb).1
  · obtain ⟨h1, h2, h3⟩ := last_of_disc (K := K) hto inp.j
    rw [h1, h2, h3, refundVal_carve, refundVal_carve,
      effVal_carve (tail_carved hinp hrec ht hto)]
    have := last_tail_bound hinp hdense hst a hrec hto (hnl t ht D i₁ i₂ hto).2 i b hb
    simpa using this

end LastAcct

/-! ## Part 3: The kind of a child's account in the call's readers

When we keep a child's unspent account, its kind is chosen again on the call's readings
(`chooseKind`). We want to know that it exists. The child reads row `i` in the call's measure of
row `rch st a i` (`reader_rch`), so the child's effective values and means are the call's values
and means of the rows `rch st a i`. Once every row of the call values the held chart positively,
each kind survives. A graph division keeps its graph. A null division cannot occur, since its null
row `j` would make the call's row `rch st a j` null. A measured division separates the rows
`rch st a j₁` and `rch st a j₂` by exactly the child's gap. -/

section Kind

variable {n K k : ℕ}

/-- `chooseKind` returns a kind when every row values the bank positively, and the graph is not
elementary or two rows' effective means are `N^{-c_gap}` apart. -/
lemma chooseKind_isSome_of {G : BipOpenGraph (Fin k) (Fin k)} {ev si : Fin k → ℝ}
    (hpos : ∀ i, 0 < ev i)
    (h : ¬ G.IsElementary ∨ ∃ p : Fin k × Fin k,
      (N_prec k)⁻¹ ^ TK.c_gap_trial ≤ |si p.1 / ev p.1 - si p.2 / ev p.2|) :
    (chooseKind G ev si).isSome := by
  classical
  rcases h with hG | hp
  · exact chooseKind_graph_isSome hpos hG
  · unfold chooseKind
    split_ifs <;> simp_all

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : DensePrelimState n K k}

/-- **The kind of a child's account survives in the call's readers** (Section F.5). If the last
child of layout `a` returned an unspent account, and every row of the call values its held chart
positively, then `chooseKind` returns a kind on the call's readings. This discharges
`AcctRegime.kind` of `OracleDenseF1Complete` for every kind, not only for a graph division. -/
theorem chooseKind_of_child_pos (hst : st.Valid j₀ V inp) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps) {t : ChildStep n K k}
    (ht : steps.getLast? = some t) {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (hout : t.out = .earlyDivision acct kind)
    (hpos : ∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) acct.E) :
    (chooseKind acct.G_div (fun i => TK.wslotEffVal (V (inp.reader i)) acct.E)
      (fun i => TK.wslotStatInt (V (inp.reader i)) acct.E)).isSome := by
  have hF := lastFacts hrec ht
  have hs := hF.sem
  rw [hout] at hs
  obtain ⟨-, hkind⟩ := hs
  have hrd : ∀ i, t.input.reader i = inp.reader (rch st a i) := fun i => by
    rw [hF.reader i, reader_rch hst a i]
  have hev : ∀ i, acct.effVal V t.input i =
      TK.wslotEffVal (V (inp.reader (rch st a i))) acct.E := fun i => by
    unfold EnclosedAccount.effVal; rw [hrd]
  have hmean : ∀ i, acct.effMean V t.input i =
      TK.wslotStatInt (V (inp.reader (rch st a i))) acct.E /
        TK.wslotEffVal (V (inp.reader (rch st a i))) acct.E := fun i => by
    unfold EnclosedAccount.effMean; rw [hev, hrd]
  refine chooseKind_isSome_of hpos ?_
  cases kind with
  | graph => exact Or.inl hkind.2
  | null =>
      obtain ⟨⟨j, hj⟩, -⟩ := hkind
      rw [hev] at hj
      exact absurd hj (hpos (rch st a j)).ne'
  | measured j₁ j₂ =>
      refine Or.inr ⟨(rch st a j₁, rch st a j₂), ?_⟩
      have h := hkind.2
      rw [hmean, hmean] at h
      exact h

/-- **What a failed restoration says about a child's account** (Section F.5). If layout `a` kept
a child's unspent account and the restoration failed (`KeepFails`), while the bank bound holds and
every row of the call values the held chart positively, then the account fails the comparison
checks `DivCheck` themselves on the recut grants: its kind exists by
`chooseKind_of_child_pos`. -/
theorem divCheck_fails (hst : st.Valid j₀ V inp) (a : Fin 2)
    {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hkf : KeepFails V inp st a steps recut)
    {t : ChildStep n K k} (ht : steps.getLast? = some t) {acct : EnclosedAccount k}
    {kind : EnclosedDivKind k} (hout : t.out = .earlyDivision acct kind)
    (hpos : ∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) acct.E)
    (hbank : ∀ i, ypow k 2000 * (inp.mval V i (TK.wslotSet acct.E) +
        inp.mval V i (optSet (layReserve st a))) ≤ TK.wslotEffVal (V (inp.reader i)) acct.E) :
    ¬ DivCheck inp acct.G_div acct.M_acct (inp.score V (intactGrants st a recut))
      (fun i l => TK.wslotRefundVal (V (inp.reader i)) acct.E l)
      (fun i => TK.wslotEffVal (V (inp.reader i)) acct.E)
      (fun i => inp.mval V i (TK.wslotSet acct.E)) := by
  intro hdc
  have hp : keptProp t = some (.div acct.E acct.G_div acct.M_acct kind) := by
    unfold keptProp; rw [hout]
  exact hkf t _ ht hp ⟨hbank, hdc, chooseKind_of_child_pos hst a hrec ht hout hpos⟩

end Kind

/-! ## Part 4: Verified discrepancies from witnesses

Section F.5 may find a pair of intervals that the child reader of a row values equally, while the
row's own reader does not (Lemmas F.1 and A.4). We want to return such a pair as a discrepancy of
the call, but only once we have checked it. So we read both rows' values of the candidate and of
the working slot, four queries, and return the discrepancy only if it lies in the working slot (we
compare endpoints) and its normalized values differ by `N^{-c_disc}` (`checkDisc`). A returned
discrepancy is verified whatever the witness was, and a rejected candidate is known to have a
small gap in the exact measures. -/

section Witness

variable {n K k : ℕ}

/-- The test of a candidate discrepancy `D` between rows `i₁` and `i₂`, on readings of `D` and
of the working slot in both rows. -/
def DiscOK (inp : EnclosedLevelInput n K k) (D : CakeSlot) (v₁D v₁W v₂D v₂W : ℝ) : Prop :=
  inp.W_slot.leftEnd ≤ D.leftEnd ∧ D.rightEnd ≤ inp.W_slot.rightEnd ∧
    ypow k 18000 ≤ |v₁D / v₁W - v₂D / v₂W|

/-- The test of a candidate `(D, i₁, i₂)` on exact values. -/
def DiscExact (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (c : CakeSlot × Fin k × Fin k) : Prop :=
  DiscOK inp c.1 (inp.mval V c.2.1 c.1.toSet) (inp.mval V c.2.1 inp.W_slot.toSet)
    (inp.mval V c.2.2 c.1.toSet) (inp.mval V c.2.2 inp.W_slot.toSet)

open Classical in
/-- **Check a candidate discrepancy** in four queries. -/
noncomputable def checkDisc (inp : EnclosedLevelInput n K k) (D : CakeSlot) (i₁ i₂ : Fin k) :
    RWTree n (Option (EnclosedLevelOutcome k)) :=
  (TK.evalSlotListOnFinset [D] {inp.reader i₁, inp.reader i₂}).bind fun fD =>
    (TK.evalSlotListOnFinset [inp.W_slot] {inp.reader i₁, inp.reader i₂}).map fun fW =>
      if DiscOK inp D (fD (inp.reader i₁)) (fW (inp.reader i₁)) (fD (inp.reader i₂))
          (fW (inp.reader i₂)) then some (.discrepancy D i₁ i₂) else none

/-- Reading one slot in the readers of two rows. -/
lemma readPair_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (S : CakeSlot)
    (i₁ i₂ : Fin k) :
    RWTree.Spec V (fun f => f (inp.reader i₁) = inp.mval V i₁ S.toSet ∧
        f (inp.reader i₂) = inp.mval V i₂ S.toSet) 2
      (TK.evalSlotListOnFinset [S] {inp.reader i₁, inp.reader i₂}) := by
  refine ((TK.evalSlotListOnFinset_spec V [S] {inp.reader i₁, inp.reader i₂}).mono_post
    ?_).mono_budget ?_
  · intro f hf
    refine ⟨?_, ?_⟩
    · rw [hf _ (by simp)]; simp [EnclosedLevelInput.mval]
    · rw [hf _ (by simp)]; simp [EnclosedLevelInput.mval]
  · simpa using Finset.card_le_two

/-- **A checked discrepancy is verified**, and a rejected candidate fails the test on exact values,
within four queries. -/
theorem checkDisc_spec (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (D : CakeSlot) (i₁ i₂ : Fin k) :
    RWTree.Spec V (fun r => (∀ out, r = some out → out = .discrepancy D i₁ i₂ ∧
        out.Sem C_w V inp) ∧ (r = none → ¬ DiscExact V inp (D, i₁, i₂))) 4
      (checkDisc inp D i₁ i₂) := by
  classical
  unfold checkDisc
  show RWTree.Spec V _ (2 + (2 + 0)) _
  refine (readPair_spec V inp D i₁ i₂).bind fun fD hfD => ?_
  obtain ⟨hD₁, hD₂⟩ := hfD
  unfold RWTree.map
  refine (readPair_spec V inp inp.W_slot i₁ i₂).bind fun fW hfW => .pure ?_
  obtain ⟨hW₁, hW₂⟩ := hfW
  beta_reduce
  rw [hD₁, hD₂, hW₁, hW₂]
  refine ⟨fun out hout => ?_, fun hnone => ?_⟩
  · split_ifs at hout with hok
    cases hout
    refine ⟨rfl, ?_, ?_⟩
    · intro x hx
      exact ⟨lt_of_le_of_lt hok.1 hx.1, le_trans hx.2 hok.2.1⟩
    · rw [disc_eq]
      exact hok.2.2
  · split_ifs at hnone with hok
    exact hok

/-- **Check a list of candidates**, and return the first verified discrepancy. -/
noncomputable def firstDisc (inp : EnclosedLevelInput n K k) :
    List (CakeSlot × Fin k × Fin k) → RWTree n (Option (EnclosedLevelOutcome k))
  | [] => .pure none
  | c :: cs => (checkDisc inp c.1 c.2.1 c.2.2).bind fun r =>
      match r with
      | some out => .pure (some out)
      | none => firstDisc inp cs

/-- **The candidates are checked in `4` queries each.** A returned outcome is a verified
discrepancy, and if none is returned, every candidate fails the test on exact values. -/
theorem firstDisc_spec (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    ∀ cs : List (CakeSlot × Fin k × Fin k),
      RWTree.Spec V (fun r => (∀ out, r = some out →
          (∃ D i₁ i₂, out = .discrepancy D i₁ i₂) ∧ out.Sem C_w V inp) ∧
          (r = none → ∀ c ∈ cs, ¬ DiscExact V inp c))
        (4 * cs.length) (firstDisc inp cs)
  | [] => .pure ⟨(fun _ h => by cases h), fun _ c hc => (List.not_mem_nil hc).elim⟩
  | c :: cs => by
      unfold firstDisc
      have e : 4 * (c :: cs).length = 4 + 4 * cs.length := by simp; ring
      rw [e]
      refine (checkDisc_spec C_w V inp c.1 c.2.1 c.2.2).bind fun r ⟨hsome, hnone⟩ => ?_
      rcases r with _ | out
      · refine (firstDisc_spec C_w V inp cs).mono_post fun r ⟨h1, h2⟩ =>
          ⟨h1, fun hr c' hc' => ?_⟩
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hnone rfl
        · exact h2 hr c' hc'
      · obtain ⟨rfl, hsem⟩ := hsome out rfl
        exact .pure ⟨(fun o ho => by cases ho; exact ⟨⟨_, _, _, rfl⟩, hsem⟩),
          (fun h => by cases h)⟩

/-- A witness of a row: the layout, its working slot, its spare host, and a pair of intervals
that the row's child reader values equally (Lemmas F.1 and A.4). -/
abbrev WitOpt := Option (Fin 2 × CakeSlot × CakeSlot × CakeSlot × CakeSlot)

/-- The candidates of the witnesses: each interval of a row's pair, between the row and its
child reader's row. -/
def candsOf (st : DensePrelimState n K k) (w : Fin k → WitOpt) :
    List (Fin k) → List (CakeSlot × Fin k × Fin k)
  | [] => []
  | i :: is =>
      (match w i with
        | none => []
        | some (a, _, _, P₁, P₂) => [(P₁, i, rch st a i), (P₂, i, rch st a i)]) ++
      candsOf st w is

lemma candsOf_length (st : DensePrelimState n K k) (w : Fin k → WitOpt) :
    ∀ is : List (Fin k), (candsOf st w is).length ≤ 2 * is.length
  | [] => by simp [candsOf]
  | i :: is => by
      have ih := candsOf_length st w is
      unfold candsOf
      rw [List.length_append]
      rcases w i with _ | ⟨a, Wa, sp, P₁, P₂⟩
      · simp only [List.length_nil, List.length_cons]; omega
      · simp only [List.length_cons, List.length_nil]; omega

end Witness

/-! ## Part 5: What a failed restoration tells Section F.5

`KeepFails` says that the outcome kept by layout `a` fails the bank bound or the checks of the
restoration. Section F.5 wants to turn this into a dichotomy: either the bank of the kept outcome
is small, or the transfer of Lemma F.1 is not in its regime, so a probe of the rows' worst
comparisons finds a large transfer error. The coverage theorems of `OracleDenseF1Transfer` and
`OracleDenseF1Complete` show that the checks pass in the regime of a significant tail or account,
and for an account Part 3 now supplies the kind. So whenever the bank bound holds, the regime fails
for every choice of the discrepancy bounds `δ` (`regimeFails_of_keepFails`). -/

section Dichotomy

variable {n K k : ℕ}

/-- The bank bound of the restoration, for the account that the last child `t` of layout `a`
leaves. -/
def BankOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (a : Fin 2) (t : ChildStep n K k) : Prop :=
  ∀ i, ypow k 2000 * (inp.mval V i (TK.wslotSet (lastHeld t)) +
    inp.mval V i (optSet (layReserve st a))) ≤ TK.wslotEffVal (V (inp.reader i)) (lastHeld t)

/-- The regime of a significant account (`AcctRegime`) without its field `kind`, which Part 3
supplies once every row values the held chart positively. -/
structure AcctRegimeNK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) (a : Fin 2)
    (cg : Fin k → List CakeSlot) (acct : EnclosedAccount k) (δ : Fin k → ℝ) : Prop where
  small : ∀ i, RowSmall V inp st ext a cg (st.layout a).child.W_slot i (δ i)
  held : ∀ i, dsum V inp (rch st a i) i (acct.E.map TK.WeightedSlot.slot) ≤ δ i
  heldSet : ∀ i, |disc V inp (rch st a i) i (acct.E.map TK.WeightedSlot.slot)| ≤ δ i
  below_F : ∀ i, 7 * δ i < F_slot k
  fits_div : ∀ i, st.bErr i + 15 * inp.mval V i inp.W_slot.toSet * δ i ≤
    a_tol TK.A_trial k inp.j / k / 2 * TK.wslotEffVal (V (inp.reader i)) acct.E
  fits_lead : ∀ i, st.bErr i + 32 * inp.mval V i inp.W_slot.toSet * δ i ≤
    eps_g_tol TK.T_trial k / 2 * inp.mval V i (TK.wslotSet acct.E)

/-- **The dichotomy of Section F.5 for layout `a`.** If the bank bound of the kept outcome holds,
then the regime of that outcome fails for every choice of `δ`: the regime of a significant tail
for a continuation or a tiny tail, and the regime of a significant account (without its kind) for
an account that every row values positively. -/
def RegimeFails (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) (a : Fin 2)
    (steps : List (ChildStep n K k)) (recut : Fin k → List CakeSlot) : Prop :=
  ∀ t, steps.getLast? = some t → BankOK V inp st a t →
    (∀ g T G' M' newA, t.out = .continued g T G' M' newA →
      ∀ δ, ¬ TailRegime V inp st ext a recut T δ) ∧
    (∀ D i₁ i₂, t.out = .discrepancy D i₁ i₂ →
      ∀ δ, ¬ TailRegime V inp st ext a recut t.input.W_slot δ) ∧
    (∀ acct kind, t.out = .earlyDivision acct kind →
      (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) acct.E) →
      ∀ δ, ¬ AcctRegimeNK V inp st ext a recut acct δ)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k}

/-- **A failed restoration gives the dichotomy of Section F.5.** On recut grants, if layout `a`'s
restoration failed (`KeepFails`) and its last discrepancy was not lifted (`NoLift`), then
`RegimeFails` holds. -/
theorem regimeFails_of_keepFails (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hst : st.Valid j₀ V inp)
    (hext : DenseAuditExtValid j₀ V inp st ext) (a : Fin 2) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {steps : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp (st.layout a).child steps)
    {recut : Fin k → List CakeSlot} (hok : RecutOK V st blk a steps recut)
    (hnl : NoLift V inp steps) (hkf : KeepFails V inp st a steps recut)
    (hfree : ∀ i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []) :
    RegimeFails V inp st ext a steps recut := by
  obtain ⟨hpw, hcgW, hval⟩ := recut_transfer_facts hst hrec hok
  intro t ht hbank
  unfold BankOK at hbank
  refine ⟨fun g T G' M' newA hout δ hreg => ?_, fun D i₁ i₂ hout δ hreg => ?_,
    fun acct kind hout hpos δ hreg => ?_⟩
  · have hkeep := keepOK_cont hinp hdense hst hext a hrec ht hout hpw hcgW hval hfree hreg
    have hp : keptProp t = some (.cont T G' M') := by unfold keptProp; rw [hout]
    rw [(last_of_cont (K := K) hout inp.j).1] at hbank
    exact hkf t _ ht hp ⟨hbank, hkeep⟩
  · have hpen := (hnl t ht D i₁ i₂ hout).2
    have hkeep := keepOK_tail_cg hinp hdense hst hext a hrec ht hout hpen hpw hcgW hval hfree hreg
    have hp : keptProp t = some (tailProp t D) := by unfold keptProp; rw [hout]
    rw [(last_of_disc (K := K) hout inp.j).1] at hbank
    exact hkf t _ ht hp ⟨hbank, hkeep⟩
  · have hkd := chooseKind_of_child_pos hst a hrec ht hout hpos
    have hreg' : AcctRegime V inp st ext a recut acct δ :=
      ⟨hreg.small, hreg.held, hreg.heldSet, hreg.below_F, hreg.fits_div, hreg.fits_lead, hkd⟩
    have hkeep := keepOK_div_cg hinp hdense hst hext a hrec ht hout hpw hcgW hval hfree hreg'
    have hp : keptProp t = some (.div acct.E acct.G_div acct.M_acct kind) := by
      unfold keptProp; rw [hout]
    rw [(last_of_div (K := K) hout inp.j).1] at hbank
    exact hkf t _ ht hp ⟨hbank, hkeep⟩

end Dichotomy

/-! ## Part 6: The hand-off of Section F.5 on the recut grants

`OracleDenseF1Complete` hands the recut grants of both layouts to Section F.5 when neither lift and
neither restoration returned an outcome, and it asks for the guarantee `HandOffSpec`. We package
what the preliminary stage gives Section F.5 (`HandOffPack`), and run the hand-off in three steps
(`runDenseHandOff`).

1. We run the witness search of the pack (`extraWit`), at most `A_{j-1}` queries, and check its
   candidates as discrepancies (Part 4), at most `8k` queries. A verified discrepancy is returned.
2. We read every row's value `c_u` of the retained layout's reserve, `k` queries.
3. If some row's auxiliary demand is funded, i.e., `t c_u ≤ K_tax p_u` with `p_u > 0`, the pack's
   funded exit pays it (`runAuxFunded`). Otherwise the pack's calibrated exit takes over
   (`runCalibratedExit`).

The exits receive what the stages learned (`HandOffCtx`): the guarantees of the recut, of the
failed lifts and of the failed restorations, the dichotomy that the failed restorations give
(Part 5), the bounds of both last children's accounts on the whole entrance graph (Part 2), the
kind of a child's account in the call's readers (Part 3), and that no witness gave a
discrepancy. Their specifications are fields of `HandOffPack.Valid`. -/

section Pack

variable {n K k : ℕ}

/-- **What the preliminary stage hands to Section F.5** on the recut grants (Sections C.2, F.2,
F.5 and G.4). -/
structure HandOffPack (n K k : ℕ) where
  st : DensePrelimState n K k
  ext : DenseAuditExtData n K k
  /-- The home backups of each title in the two layouts (Section C.2). -/
  homeBk : Fin k → Fin 2 → CakeSlot
  /-- The spare host of each layout (Lemma A.4). -/
  spareHost : Fin 2 → CakeSlot
  /-- The host of the calibration prefix (Appendix G.4). -/
  calHostZ : CakeSlot
  /-- The retained layout of Section F.5. -/
  dst : Fin 2
  /-- The trigger `t` of the precision mode (Appendix G.4). -/
  mode_t : ℝ
  /-- The significance threshold `e_*` of a held tail (Appendix G.4). -/
  mode_eStar : ℝ
  /-- The tolerance `e_0` of the home backups (Section C.2). -/
  mode_e0 : ℝ
  /-- The private price `b_u` of each row's class (Lemma D.1). -/
  fitB : Fin k → ℝ
  /-- The auxiliary demand `p_u` of each row. -/
  aux_p : Fin k → ℝ
  /-- Optional extra witnesses, for instance from the window tests of a fine root cycle. -/
  extraWit : (Fin 2 → Fin k → List CakeSlot) → RWTree n (Fin k → WitOpt)
  /-- The error of a neutral packet in the fine mode, `0` otherwise. -/
  pktErr : ℝ
  /-- The exit that pays a funded auxiliary demand of row `u`. -/
  runAuxFunded : (Fin 2 → Fin k → List CakeSlot) → (Fin k → WitOpt) → Fin k →
    RWTree n (EnclosedLevelOutcome k)
  /-- The calibrated exit. -/
  runCalibratedExit : (Fin 2 → Fin k → List CakeSlot) → (Fin k → WitOpt) →
    RWTree n (EnclosedLevelOutcome k)

/-- Row `u`'s auxiliary demand is funded on the reserve values `c`: it is positive, and at the tax
`K_tax = N^{1245}` it covers `t` times the row's reserve. -/
def AuxFundedOn (pack : HandOffPack n K k) (c : Fin k → ℝ) (u : Fin k) : Prop :=
  0 < pack.aux_p u ∧ pack.mode_t * c u ≤ KtaxF k * pack.aux_p u

/-- Row `u`'s auxiliary demand is funded on the exact values of the retained layout's reserve. -/
def AuxFunded (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (pack : HandOffPack n K k) (u : Fin k) : Prop :=
  AuxFundedOn pack (fun i => inp.mval V i (optSet (layReserve pack.st pack.dst))) u

/-- **What the hand-off knows when it calls an exit**: the guarantees of the recut, of the failed
lifts and of the failed restorations, the dichotomy of Part 5, the bounds of the last children's
accounts on the whole entrance graph (Part 2), the kind of a child's account in the call's
readers (Part 3), and that no candidate of the witnesses `w` is a discrepancy. -/
structure HandOffCtx (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) {β : Type*}
    [DecidableEq β] (blk : Fin k → β) (pack : HandOffPack n K k)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot)
    (w : Fin k → WitOpt) : Prop where
  recut_ok : ∀ a, RecutOK V pack.st blk a (steps a) (recut a)
  no_lift : ∀ a, NoLift V inp (steps a)
  keep_fails : ∀ a, KeepFails V inp pack.st a (steps a) (recut a)
  regime_fails : ∀ a, RegimeFails V inp pack.st pack.ext a (steps a) (recut a)
  last_bound : ∀ a, LastBound V inp pack.st a (steps a)
  done_free : ∀ a t g M, (steps a).getLast? = some t → t.out = .completed g M → ∀ i,
    0 ≤ chainScore V (pack.st.layout a).child.reader (pack.st.layout a).child.A_mod (steps a) i
      (M i)
  kind_ok : ∀ a t acct kind, (steps a).getLast? = some t → t.out = .earlyDivision acct kind →
    (∀ i, 0 < TK.wslotEffVal (V (inp.reader i)) acct.E) →
    (chooseKind acct.G_div (fun i => TK.wslotEffVal (V (inp.reader i)) acct.E)
      (fun i => TK.wslotStatInt (V (inp.reader i)) acct.E)).isSome
  wit_fail : ∀ c ∈ candsOf pack.st w (List.finRange k), ¬ DiscExact V inp c

/-- **The validity of a hand-off pack**: the facts of the preliminary stage that the audit uses
(as in `PrelimHandOff.Valid`), an entry title without debit in every row, the constants of the
precision mode, the private prices and auxiliary demands, the cost of the witness search, and
the specifications of the two exits. -/
structure HandOffPack.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (steps : Fin 2 → List (ChildStep n K k)) (pack : HandOffPack n K k) : Prop where
  st_valid : pack.st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp pack.st pack.ext
  reserve_le : ∀ a, (pack.st.layout a).reserve.length ≤ 1
  coarse : ∀ a x y, inp.reader x = inp.reader y →
    (pack.st.layout a).child.reader x = (pack.st.layout a).child.reader y
  /-- The layouts' own pieces are cut in block order (`OracleDensePrelimV2.ownPieces`). -/
  own : ∀ a, OwnShape K inp.j blk (pack.st.layout a).placed
  free : ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ pack.ext.debits a i x₀ = []
  mode_t_pos : 0 < pack.mode_t
  eStar_pos : 0 < pack.mode_eStar
  eStar_le_one : pack.mode_eStar ≤ 1
  e0_nonneg : 0 ≤ pack.mode_e0
  pkt_nonneg : 0 ≤ pack.pktErr
  /-- The private price of each class is that of its optimal private fit (Lemma D.1). -/
  fit : ∀ c : Fin inp.numCls, ∃ F : OptimalPrivateFit inp.G
    (OracleDenseStockPrelim.clsSet inp c) (OracleDensePrelim.dLev inp)
    (OracleDensePrelim.normTable inp fun i => inp.mval V i inp.W_slot.toSet),
    ∀ u, inp.cls u = c → pack.fitB u = F.b
  aux_nonneg : ∀ i, 0 ≤ pack.aux_p i
  aux_le : ∀ i, KtaxF k * pack.aux_p i ≤ Fm k * inp.mval V i inp.W_slot.toSet / (200 * k)
  wit_cost : ∀ recut, ∃ q : ℕ, (q : ℝ) ≤ GlobalComplexity.budgetA K (inp.j - 1) ∧
    RWTree.Spec V (fun _ => True) q (pack.extraWit recut)
  aux_spec : ∀ recut w u, HandOffCtx V inp blk pack steps recut w → AuxFunded V inp pack u →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (pack.runAuxFunded recut w u)
  cal_spec : ∀ recut w, HandOffCtx V inp blk pack steps recut w →
    (∀ u, ¬ AuxFunded V inp pack u) →
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (pack.runCalibratedExit recut w)

open Classical in
/-- **The hand-off of Section F.5 on the recut grants.** Check the witnesses, read the retained
layout's reserve, and pay a funded auxiliary demand or take the calibrated exit. -/
noncomputable def runDenseHandOff (pack : HandOffPack n K k) (inp : EnclosedLevelInput n K k)
    (recut : Fin 2 → Fin k → List CakeSlot) : RWTree n (EnclosedLevelOutcome k) :=
  (pack.extraWit recut).bind fun w =>
    (firstDisc inp (candsOf pack.st w (List.finRange k))).bind fun r =>
      match r with
      | some out => .pure out
      | none =>
          (TK.evalSlotListOnFinset (layReserve pack.st pack.dst).toList (readerSet inp)).bind
            fun fC =>
              if h : ∃ u, AuxFundedOn pack (fun i => fC (inp.reader i)) u then
                pack.runAuxFunded recut w h.choose
              else pack.runCalibratedExit recut w

/-- The hand-off of the preliminary stage of `OracleDenseF1Complete`, with `runDenseHandOff` as
its callback. -/
noncomputable def HandOffPack.toPrelim (pack : HandOffPack n K k) (inp : EnclosedLevelInput n K k)
    (stockOrd : Fin k ≃ Fin k) (first : Fin 2) : PrelimHandOff n K k where
  st := pack.st
  ext := pack.ext
  stockOrd := stockOrd
  first := first
  handoff := runDenseHandOff pack inp

/-- Query constant of the hand-off: `(6/64) C_w_handoff` covers `10 A_{j-1}` queries. -/
noncomputable def C_w_handoff : ℝ := 200

lemma C_w_handoff_pos : 0 < C_w_handoff := by unfold C_w_handoff; norm_num

/-- `10 A_{j-1}` fits `(6/64)` of the level budget for `C_w ≥ C_w_handoff`. -/
lemma handoff_cheap_fits {C_w : ℝ} (hCw : C_w_handoff ≤ C_w) (K j : ℕ) :
    10 * GlobalComplexity.budgetA K (j - 1) ≤ (6 / 64 : ℝ) * levelWorkBudget C_w K j := by
  rw [levelWorkBudget_eq_budgetA]
  have hA := budgetA_nonneg' K (j - 1)
  have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
  unfold C_w_handoff at hCw
  have h1 : 200 * GlobalComplexity.budgetA K (j - 1) ≤
      C_w * (128 : ℝ) ^ (j - 1) * GlobalComplexity.budgetA K (j - 1) := by
    have : (200 : ℝ) ≤ C_w * (128 : ℝ) ^ (j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA
  linarith

end Pack

/-! ### The guarantee of the hand-off -/

section Spec

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- The facts of `HandOffCtx` that do not depend on the witnesses: the dichotomy of Part 5, the
account bounds of Part 2 and the kinds of Part 3, for both layouts. -/
lemma ctx_of_records (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {β : Type*} [DecidableEq β] {blk : Fin k → β} {steps : Fin 2 → List (ChildStep n K k)}
    {pack : HandOffPack n K k} (hpack : pack.Valid C_w j₀ V inp blk steps)
    (hrec : ∀ a, LayoutRecord.Valid C_w j₀ V inp (pack.st.layout a).child (steps a))
    {recut : Fin 2 → Fin k → List CakeSlot}
    (hcond : ∀ a, RecutOK V pack.st blk a (steps a) (recut a) ∧ NoLift V inp (steps a) ∧
      KeepFails V inp pack.st a (steps a) (recut a))
    {w : Fin k → WitOpt}
    (hw : ∀ c ∈ candsOf pack.st w (List.finRange k), ¬ DiscExact V inp c) :
    HandOffCtx V inp blk pack steps recut w where
  recut_ok a := (hcond a).1
  no_lift a := (hcond a).2.1
  keep_fails a := (hcond a).2.2
  regime_fails a := regimeFails_of_keepFails hinp hdense hpack.st_valid hpack.ext_valid a (hrec a)
    (hcond a).1 (hcond a).2.1 (hcond a).2.2 (hpack.free a)
  last_bound a := last_full_graph hinp hdense hpack.st_valid hpack.ext_valid a (hrec a)
    (hcond a).2.1 (hpack.free a)
  done_free a _ _ _ ht hout i := (last_done_bound hinp hdense hpack.st_valid hpack.ext_valid a
    (hrec a) ht hout (hpack.free a) i).2
  kind_ok a _ _ _ ht hout hpos := chooseKind_of_child_pos hpack.st_valid a (hrec a) ht hout hpos
  wit_fail := hw

/-- **The hand-off meets `HandOffSpec`** (Section F.5 on the recut grants). For
`C_w ≥ C_w_handoff`, if the pack is valid and the records of both layouts are valid, then on any
recut grants that meet the hypotheses of the hand-off, `runDenseHandOff` returns an outcome with
`AuditPost` (verified, `DenseOutFrag2` at level `j`, at most `divSlotCap K j` held slots) within
`(10/64) levelWorkBudget C_w K j` queries. -/
theorem runDenseHandOff_spec (hCw : C_w_handoff ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type*} [DecidableEq β]
    {blk : Fin k → β}
    {steps : Fin 2 → List (ChildStep n K k)} {pack : HandOffPack n K k}
    (hpack : pack.Valid C_w j₀ V inp blk steps)
    (hrec : ∀ a, LayoutRecord.Valid C_w j₀ V inp (pack.st.layout a).child (steps a))
    (stockOrd : Fin k ≃ Fin k) (first : Fin 2) :
    HandOffSpec C_w V inp blk (pack.toPrelim inp stockOrd first) steps := by
  classical
  intro recut hcond
  show SpecDep V _ (runDenseHandOff pack inp recut)
  set A := GlobalComplexity.budgetA K (inp.j - 1) with hAdef
  set B := levelWorkBudget C_w K inp.j with hBdef
  have hA1 := one_le_A hinp
  have hkA := k_le_A hinp
  have hfit := handoff_cheap_fits hCw K inp.j
  rw [← hAdef, ← hBdef] at hfit
  obtain ⟨qW, hqW, hW⟩ := hpack.wit_cost recut
  unfold runDenseHandOff
  refine (SpecDep.of_spec hW).bind fun w m₁ ⟨_, hm₁⟩ => ?_
  have hm₁R : (m₁ : ℝ) ≤ A := le_trans (by exact_mod_cast hm₁) hqW
  have hlen : (candsOf pack.st w (List.finRange k)).length ≤ 2 * k := by
    have := candsOf_length pack.st w (List.finRange k)
    simpa using this
  refine (SpecDep.of_spec (firstDisc_spec C_w V inp (candsOf pack.st w (List.finRange k)))).bind
    fun r m₂ ⟨⟨hsome, hnone⟩, hm₂⟩ => ?_
  have hm₂R : (m₂ : ℝ) ≤ 8 * k := by
    have : m₂ ≤ 8 * k := by omega
    exact_mod_cast this
  rcases r with _ | out
  · -- no witness gave a discrepancy: the exits take over
    have hctx := ctx_of_records hinp hdense hpack hrec hcond (hnone rfl)
    dsimp only
    refine (SpecDep.of_spec (readOpt_spec V inp (layReserve pack.st pack.dst))).bind
      fun fC m₃ ⟨hfC, hm₃⟩ => ?_
    have hm₃R : (m₃ : ℝ) ≤ k := by exact_mod_cast hm₃
    have hcost : ∀ m₄ : ℕ, (m₄ : ℝ) ≤ 4 / 64 * B →
        ((m₁ + (m₂ + (m₃ + m₄)) : ℕ) : ℝ) ≤ 10 / 64 * B := by
      intro m₄ hm₄
      push_cast
      linarith
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h.choose_spec
      have e := hfC h.choose
      have hu : AuxFunded V inp pack h.choose := by
        refine ⟨h1, ?_⟩
        calc pack.mode_t * inp.mval V h.choose (optSet (layReserve pack.st pack.dst))
            = pack.mode_t * fC (inp.reader h.choose) := by rw [e]
          _ ≤ KtaxF k * pack.aux_p h.choose := h2
      exact (hpack.aux_spec recut w h.choose hctx hu).mono fun out m₄ ⟨hm₄, hpost⟩ =>
        ⟨hcost m₄ hm₄, hpost⟩
    · have hu : ∀ u, ¬ AuxFunded V inp pack u := by
        intro u ⟨h1, h2⟩
        have e := hfC u
        refine h ⟨u, h1, ?_⟩
        calc pack.mode_t * fC (inp.reader u)
            = pack.mode_t * inp.mval V u (optSet (layReserve pack.st pack.dst)) := by rw [e]
          _ ≤ KtaxF k * pack.aux_p u := h2
      exact (hpack.cal_spec recut w hctx hu).mono fun out m₄ ⟨hm₄, hpost⟩ =>
        ⟨hcost m₄ hm₄, hpost⟩
  · -- a verified discrepancy
    obtain ⟨⟨D, i₁, i₂, rfl⟩, hsem⟩ := hsome _ rfl
    refine .pure ⟨?_, hsem, outFrag2_of_nil K inp.j inp.G inp.reader blk (fun l => rfl),
      fun acct kind h => by cases h⟩
    push_cast
    linarith

end Spec

/-! ### The audit of a stopped pair with this hand-off

With the hand-off of this module as the callback of `OracleDenseF1Complete`, the audit of a
stopped pair on recut grants meets its guarantee with no hypothesis `HandOffSpec`: the pack's
validity takes its place. -/

section Glue

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ}

/-- A valid pack gives a valid hand-off of the preliminary stage. -/
lemma HandOffPack.Valid.toPrelim {β : Type*} [DecidableEq β] {blk : Fin k → β}
    {steps : Fin 2 → List (ChildStep n K k)} {pack : HandOffPack n K k}
    (hpack : pack.Valid C_w j₀ V inp blk steps) (stockOrd : Fin k ≃ Fin k) (first : Fin 2) :
    (pack.toPrelim inp stockOrd first).Valid j₀ V inp blk :=
  ⟨hpack.st_valid, hpack.ext_valid, hpack.reserve_le, hpack.coarse, hpack.own⟩

/-- **The audit of a stopped pair on recut grants, with this hand-off** (Sections F.1, F.5, G.3
and H.1). For `C_w ≥ C_w_f1c`, every outcome is verified, its grants satisfy the extended
fragmentation invariant at level `j`, an account holds at most `divSlotCap K j` slots, and the
audit asks at most `(30/64) levelWorkBudget C_w K j` queries. -/
theorem runDenseF1Complete_handOff_spec (hCw : C_w_f1c ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {β : Type*} [DecidableEq β]
    {blk : Fin k → β}
    {steps : Fin 2 → List (ChildStep n K k)} {pack : HandOffPack n K k}
    (hpack : pack.Valid C_w j₀ V inp blk steps) (stockOrd : Fin k ≃ Fin k) (first : Fin 2)
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hcontig : ContigBlk (blk ∘ stockOrd.symm))
    (hch : ChildrenOK C_w j₀ V inp blk pack.st steps) :
    SpecDep V (fun out q => (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Sem C_w V inp ∧ DenseOutFrag2 K inp.j inp.G inp.reader blk out ∧
        ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ divSlotCap K inp.j)
      (runDenseF1Complete inp (pack.toPrelim inp stockOrd first) blk steps) := by
  have hCw' : C_w_handoff ≤ C_w := le_trans (by unfold C_w_handoff C_w_f1c; norm_num) hCw
  exact runDenseF1Complete_spec hCw hinp hdense (hpack.toPrelim stockOrd first) hB hcontig hch
    (runDenseHandOff_spec hCw' hinp hdense hpack hch.record stockOrd first)

end Glue

end LeanCubic.UpperBound.OracleDenseHandOff
