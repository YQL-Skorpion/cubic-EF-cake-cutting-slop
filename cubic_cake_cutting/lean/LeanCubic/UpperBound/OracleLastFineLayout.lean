import LeanCubic.UpperBound.OracleLastStep1
import LeanCubic.UpperBound.OracleLastStep2
import LeanCubic.UpperBound.OracleLastStep2b
import LeanCubic.UpperBound.OracleLastStep2c

/-!
# The last scale, fine stock: the two layouts and their audits

This module builds the two trial layouts of the `.fine` branch of Lemma C.5 at the last scale
(`cubic_cake_cutting.tex`, lines 2170–2213, with Sections F.2 and F.4). It starts from a `.fine` state
satisfying `OracleLastStep1.CalibratedPost` and returns either a verified early outcome or two
completed layouts of `(0, 1] \ C₀`, ready for the Section F.5 decision table.

## Main results

* `runFineLayout` and `runFineLayout_spec`: the builder and its specification. Every result satisfies
  `FineLayoutResult.Valid`: an early outcome is a valid, charged unit outcome reading at most ten
  slots, and a stopped pair satisfies `FineStoppedPair.Valid`.
* `runFineLayout_spec_last`: the instance at the stock parameters of the last scale, within
  `C_fine_lay (|G| + k m + k)` queries for an elementary graph and a minimum-degree depot.
* `special_whole_at_depot` and `anchor_cal_at_depot`: every special slot that a layout does not cut
  is held whole at the depot.

`FineStoppedPair.Valid` records, for each layout `a`, its holdings (`layHold`, the atoms of each
title), the shell grants (consecutive, depot first, of reference value `F / k`), the open-edge
readings, the matching, and one signed witness per row on the working slot `W_a` and its spare, with
`rowShortfall ≤ pList k · v_i(bank) · D_i`. It also records the mode: a failed calibration, a
low-window witness on `W₁` and the calibration host, or the nominated edges of Lemma C.2 (with the
count of `min(m, max deg) / 32` deletions or a nonelementary survivor graph) together with either all
marked gaps at least `markThrL · c_i` or a high-window witness.

## The protocol

1. *Foreground F-test.* A recorded arm reading off `F` by more than `δ_raw` gives `unitMeasured`.
2. *Face prelude* (only when the calibration passed). Every row marks on `W₁` the debits
   `F + δ_raw - v_i(arm)` of all `2m` arms, and the reference reads the marks (`4 k m` queries). A mark
   that the reference values above `thr = (1000 k)^{-40}` gives `unitMeasured`. If the reference values
   the interval between the two marks of some witness below `u H_Z` (`u = q (1000 k)^{-6}`), the
   low-window test of Section A.3 returns a signed pair on `W₁` and the calibration host (`lowWin`),
   and both layouts park the arms at the depot. Otherwise the nominal scores, divided by their largest
   pair difference `M_nom`, satisfy the hypotheses of Lemma C.2 with `η = u H_Z / M_nom`.
3. *Shared cuts* (`runShared`). The reference reads the complement of the reserve, the base
   remainder, the eight special slots, the backups and the arms. It cuts the base remainder so that
   every title has the same reference value before its working grant, and cuts both shells into `k`
   grants of value `F / k`, depot first.
4. *Each layout* (`runLay`). Every open incidence reads the fixed holdings of its title, and a
   holding read off its reference value by more than `thr` gives `unitMeasured`. Each row then marks
   on the working slot one prefix per open title, whose value in that row is exactly the title's
   deficit from the row maximum, clipped at half the slot (`Pref(i, t)`). The reference reads the
   marks, and its model of an entry is minus its mark (and minus its face debits in the first
   nominated layout). A plan (`plainPlan`, or `boostPlan` from Lemma C.2 for the first nominated
   layout) supplies the matching and its supporting subsidies, and the reference cuts the working slot
   by `slotGrant`. For each row with a positive shortfall, two lists of at most `2m + 4` intervals
   inside the working slot are equal in the model and differ in the row by at least the shortfall
   (`lists_compare`). The list alignment of Lemma A.4 and the spare separation turn them into a signed
   witness on the working slot and its spare (`auditRows`).
5. *High window* (`hiStage`, nominated case only). The first nominated edge whose true gap is below
   `markThrL · c_i`, with `markThrL = u / (32 (1000 k)^4)`, gets the high-window test of
   Section A.3.

## Where this module departs from the paper's text

* The paper marks every debit of an entry separately. Here the face debits are marked only where the
  orientation is chosen (the first nominated layout). Elsewhere one exact-deficit mark per open
  incidence covers the whole entry, so every audited comparison is exact in the row's measure.
* A window test costs `O(log N)` queries. Only one low-window test and one high-window test run, on the
  first failing pair or edge, which keeps the budget at `O(|G| + k m + k)`. One witness suffices
  downstream, because any witness rules out the calibrated exit.
* The witnesses bound the shortfall with the coefficient `pList k = 100 k`.
-/

namespace LeanCubic.UpperBound.OracleLastFineLayout

open LeanCubic LeanCubic.UpperBound
open TrialToolkit.TK OracleLastStep1 OracleLastStep2 OracleLastStep2b
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Early exits, loops and constants -/

section Combinators

variable {k : ℕ}

/-- A stage that may return a verified outcome early. -/
abbrev Ex (k : ℕ) (α : Type) := RWTree k (Except (UnitLastOutcome k) α)

/-- Postcondition of a stage: `Q` on an early outcome, `P` on a continuation value. -/
def PostE {α : Type} (Q : UnitLastOutcome k → Prop) (P : α → Prop) :
    Except (UnitLastOutcome k) α → Prop
  | .error o => Q o
  | .ok a => P a

/-- Run the next stage unless the first one returned early. -/
def bindE {α β : Type} (t : Ex k α) (f : α → Ex k β) : Ex k β :=
  t.bind fun r => match r with
    | .error o => .pure (.error o)
    | .ok a => f a

/-- A stage without early outcomes. -/
def okE {α : Type} (t : RWTree k α) : Ex k α := t.map .ok

theorem spec_bindE {V : Fin k → CakeValuation} {α β : Type} {Q : UnitLastOutcome k → Prop}
    {PA : α → Prop} {PB : β → Prop} {q₁ q₂ : ℕ} {t : Ex k α} {f : α → Ex k β}
    (h₁ : RWTree.Spec V (PostE Q PA) q₁ t)
    (h₂ : ∀ a, PA a → RWTree.Spec V (PostE Q PB) q₂ (f a)) :
    RWTree.Spec V (PostE Q PB) (q₁ + q₂) (bindE t f) := by
  refine h₁.bind fun r hr => ?_
  rcases r with o | a
  · exact .pure hr
  · exact h₂ a hr

theorem spec_okE {V : Fin k → CakeValuation} {α : Type} {Q : UnitLastOutcome k → Prop}
    {PA : α → Prop} {q : ℕ} {t : RWTree k α} (h : RWTree.Spec V PA q t) :
    RWTree.Spec V (PostE Q PA) q (okE t) :=
  h.map fun _ ha => ha

theorem spec_pureE {V : Fin k → CakeValuation} {α : Type} {Q : UnitLastOutcome k → Prop}
    {PA : α → Prop} {q : ℕ} {a : α} (h : PA a) :
    RWTree.Spec V (PostE Q PA) q (.pure (.ok a) : Ex k α) :=
  .pure h

open Classical in
/-- A test on recorded data: if some `b` is bad, return the exit for a chosen bad `b`. -/
noncomputable def testE {β : Type} (Bad : β → Prop) (exitT : β → RWTree k (UnitLastOutcome k)) :
    Ex k Unit :=
  if h : ∃ b, Bad b then (exitT h.choose).map .error else .pure (.ok ())

theorem spec_testE {V : Fin k → CakeValuation} {β : Type} {Q : UnitLastOutcome k → Prop}
    {Bad : β → Prop} {exitT : β → RWTree k (UnitLastOutcome k)} {q : ℕ}
    (h : ∀ b, Bad b → RWTree.Spec V Q q (exitT b)) :
    RWTree.Spec V (PostE Q (fun _ => ∀ b, ¬ Bad b)) q (testE Bad exitT) := by
  classical
  unfold testE
  split_ifs with hb
  · exact (h _ hb.choose_spec).map fun _ ho => ho
  · push Not at hb
    exact .pure hb

/-- Run a step for every element of a finite type, collecting the results. -/
noncomputable def runFun {ι α : Type} [Fintype ι] (step : ι → RWTree k α) : RWTree k (ι → α) :=
  (runFin (Fintype.card ι) fun j => step ((Fintype.equivFin ι).symm j)).map
    fun f x => f (Fintype.equivFin ι x)

theorem spec_runFun {V : Fin k → CakeValuation} {ι α : Type} [Fintype ι]
    (post : ι → α → Prop) (q : ι → ℕ) (step : ι → RWTree k α)
    (h : ∀ x, RWTree.Spec V (post x) (q x) (step x)) :
    RWTree.Spec V (fun f => ∀ x, post x (f x)) (∑ x, q x) (runFun step) := by
  have hs := spec_runFin (V := V) (Fintype.card ι)
    (fun j => post ((Fintype.equivFin ι).symm j)) (fun j => q ((Fintype.equivFin ι).symm j))
    (fun j => step ((Fintype.equivFin ι).symm j)) (fun j => h _)
  have hsum : (∑ j : Fin (Fintype.card ι), q ((Fintype.equivFin ι).symm j)) = ∑ x, q x :=
    Equiv.sum_comp (Fintype.equivFin ι).symm q
  rw [hsum] at hs
  refine hs.map fun f hf x => ?_
  have := hf (Fintype.equivFin ι x)
  simpa using this

/-- Conditional steps: the budget of a step that only runs on a set of indices. -/
lemma sum_ite_le {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (c : ℕ) :
    (∑ x, if p x then c else 0) = c * (Finset.univ.filter p).card := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]

end Combinators

/-! ### Validity of an early outcome -/

/-- An early outcome: valid on `(0, 1]`, charged, and reading at most ten slots. -/
def ExitOK {k : ℕ} (W : Fin k → CakeValuation) (G : BipOpenGraph (Fin k) (Fin k))
    (table : Fin k → Fin k → ℝ) (m : ℕ) (out : UnitLastOutcome k) : Prop :=
  UnitLastOutcome.Valid W id (Set.Ioc 0 1) G table out ∧ LastCharge m G out ∧
    OracleLastStep2c.readLen out ≤ 10

/-- The measured exit on the unit slot, with its read length. -/
theorem unitMeasured_exitOK {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B G table M) (m : ℕ) (S : CakeSlot) (hS : S.toSet ⊆ Set.Ioc 0 1)
    (i₁ i₂ : Fin k) (hgap : gapThr k ≤ |B.normVal W i₁ S.toSet - B.normVal W i₂ S.toSet|) :
    RWTree.Spec W (ExitOK W G table m) (k * 3) (unitMeasured table G M S i₁ i₂) := by
  have h := unitMeasured_spec C m S hS i₁ i₂ hgap
  have h2 : RWTree.Spec W (fun out => OracleLastStep2c.readLen out ≤ 10) (k * 3)
      (unitMeasured table G M S i₁ i₂) := by
    unfold unitMeasured
    refine (readSlots_spec W (splitAround unitSlot S)).map fun vals _ => ?_
    simp [OracleLastStep2.measuredExit, OracleLastStep2c.readLen, splitAround]
  have h3 := spec_and h h2
  exact h3.mono_post fun out ho => ⟨ho.1.1, ho.1.2, ho.2⟩

/-! ### Constants -/

/-- Numeric facts about the last-scale stock parameters used in this module. -/
structure FineNum {k : ℕ} (P : StockParams (Fin k) (Fin k)) : Prop where
  hk2 : 2 ≤ k
  hF : P.F = ypow k 3
  hδ : P.δ_raw = ypow k 8300
  hq : P.q = ypow k 498
  hPk : P.k = k

lemma lastStockParams_fineNum {k m : ℕ} (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) :
    FineNum (OracleLastStep1.lastStockParams k m hm1 hmk G r d) where
  hk2 := hk2
  hF := F_eq_ypow k
  hδ := lastDelta_eq_ypow k
  hq := lastQ_eq_ypow k
  hPk := rfl

/-- Reading tolerance of every piece test: `(1000 k)^{-40}`. -/
noncomputable def thr (k : ℕ) : ℝ := ypow k 40

/-- The window scale `u = q N^{-6}` of the low-window test. -/
noncomputable def uWin {k : ℕ} (P : StockParams (Fin k) (Fin k)) : ℝ := P.q * ypow k 6

/-- The model lead `λ = u N^{-3}` of a nominated edge, in units of `H_Z`. -/
noncomputable def lamHW {k : ℕ} (P : StockParams (Fin k) (Fin k)) : ℝ := uWin P * ypow k 3

/-- The marked-gap threshold `h = u / (32 N^4)`. -/
noncomputable def markThrL {k : ℕ} (P : StockParams (Fin k) (Fin k)) : ℝ :=
  uWin P / (32 * (1000 * (k : ℝ)) ^ 4)

/-- The signed-list coefficient `P_list = 100 k`. -/
noncomputable def pList (k : ℕ) : ℝ := 100 * (k : ℝ)


/-! ## Part 2: Numeric facts and chart segments on the unit chart -/

section Numeric

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma kpow_ypow (j a : ℕ) : (k : ℝ) ^ j * ypow k (a + j) = ypow k a * (1 / 1000) ^ j := by
  rw [ypow_add, show ypow k j = ypow k 1 ^ j by rw [ypow_def, ypow_def, ← pow_mul, one_mul],
    ← k_mul_yB hk, mul_pow]
  ring

lemma c_kpow_ypow_le {c : ℝ} (j a : ℕ) (hc : c ≤ 1000 ^ j) :
    c * (k : ℝ) ^ j * ypow k (a + j) ≤ ypow k a := by
  rw [mul_assoc, kpow_ypow hk]
  have ha := (ypow_pos hk a).le
  have h1 : (0 : ℝ) < (1 / 1000) ^ j := by positivity
  by_cases hc0 : c ≤ 0
  · nlinarith [mul_nonneg ha h1.le]
  · push Not at hc0
    calc c * (ypow k a * (1 / 1000) ^ j) ≤ 1000 ^ j * (ypow k a * (1 / 1000) ^ j) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ypow k a := by rw [one_div, inv_pow]; field_simp

lemma ypow_le_of_le {a b : ℕ} (hab : a ≤ b) : ypow k b ≤ ypow k a := ypow_anti hk hab

lemma ypow_succ_le (a : ℕ) : ypow k (a + 1) ≤ ypow k a / 1000 := by
  have h := kpow_ypow hk 1 a
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp := (ypow_pos hk (a + 1)).le
  have : ypow k (a + 1) ≤ (k : ℝ) ^ 1 * ypow k (a + 1) := by rw [pow_one]; nlinarith
  linarith

lemma gapThr_le_thr : gapThr k ≤ thr k := by
  rw [gapThr_eq]; exact ypow_anti hk (by norm_num)

lemma thr_pos : 0 < thr k := ypow_pos hk 40

end Numeric

/-! ### The unit chart -/

/-- The recorded values of the unit chart `[0, 1]`: the bank values. -/
noncomputable def cakeVals {k : ℕ} (B : EntranceBank k (Fin k)) (i : Fin k) : List ℝ :=
  [B.rawBankVal i]

lemma cakeVals_eq {k : ℕ} {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B G table M) (i : Fin k) :
    cakeVals B i = Chart.cake.segs.map (fun s => (W i).val (Set.Icc s.a s.b)) := by
  simp only [cakeVals, Chart.cake, List.map_cons, List.map_nil, ChartSeg.fullCake]
  rw [C.rawBankVal_eq, LastScale.val_Ioc_eq_val_Icc _ zero_le_one]

lemma cake_restrict_toSet {s : ChartSeg} (hs : s.Valid) :
    (Chart.cake.restrict s).toSet = s.toSet := by
  rw [Chart.restrict_toSet, Chart.cake_toSet]
  exact Set.inter_eq_right.mpr hs.subset_cake

lemma val_cake_slotSeg (v : CakeValuation) (S : CakeSlot) :
    v.val (Chart.cake.restrict (OracleLastStep2c.slotSeg S)).toSet = v.val S.toSet := by
  rw [cake_restrict_toSet (OracleLastStep2c.slotSeg_valid S), OracleLastStep2c.slotSeg_val]

lemma sum_val_cake_slotSeg (v : CakeValuation) (L : List CakeSlot) :
    ((L.map OracleLastStep2c.slotSeg).map
        (fun b => v.val (Chart.cake.restrict b).toSet)).sum =
      (L.map fun S => v.val S.toSet).sum := by
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun S _ => val_cake_slotSeg v S

/-- The slot with the ends of a chart segment, clamped into `[0, 1]`. -/
noncomputable def segSlot (s : ChartSeg) : CakeSlot where
  leftEnd := max 0 (min s.a 1)
  rightEnd := max (max 0 (min s.a 1)) (min s.b 1)
  hLeft := le_max_left _ _
  hLe := le_max_left _ _
  hRight := max_le (max_le zero_le_one (min_le_right _ _)) (min_le_right _ _)

lemma segSlot_ends {s : ChartSeg} (hs : s.Valid) :
    (segSlot s).leftEnd = s.a ∧ (segSlot s).rightEnd = s.b := by
  obtain ⟨h0, hab, hb1⟩ := hs
  have ha1 : s.a ≤ 1 := hab.trans hb1
  simp only [segSlot, min_eq_left ha1, max_eq_right h0, min_eq_left hb1, max_eq_right hab,
    and_self]

lemma segSlot_toSet {s : ChartSeg} (hs : s.Valid) : (segSlot s).toSet = Set.Ioc s.a s.b := by
  obtain ⟨h1, h2⟩ := segSlot_ends hs
  simp only [CakeSlot.toSet, h1, h2]

lemma segSlot_val (v : CakeValuation) {s : ChartSeg} (hs : s.Valid) :
    v.val (segSlot s).toSet = v.val s.toSet := by
  rw [segSlot_toSet hs, LastScale.val_Ioc_eq_val_Icc v hs.2.1, ChartSeg.val_toSet v hs.2.1]

lemma segSlot_val_cake (v : CakeValuation) {s : ChartSeg} (hs : s.Valid) :
    v.val (segSlot s).toSet = v.val (Chart.cake.restrict s).toSet := by
  rw [segSlot_val v hs, cake_restrict_toSet hs]

/-- A segment inside a segment `T` gives a slot inside `(T.a, T.b]`. -/
lemma segSlot_subset {s T : ChartSeg} (hs : s.Valid) (h : s.toSet ⊆ T.toSet) :
    (segSlot s).toSet ⊆ Set.Ioc T.a T.b := by
  rw [segSlot_toSet hs]
  intro x hx
  have hab : s.a < s.b := lt_of_lt_of_le hx.1 hx.2
  have haS : s.a ∈ s.toSet := by
    unfold ChartSeg.toSet; split_ifs
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨le_rfl, hab⟩
  have hTa : T.a ≤ s.a := (ChartSeg.mem_toSet_bounds (h haS)).1
  have hTb : s.b ≤ T.b := by
    by_contra hlt
    push Not at hlt
    set y := (max s.a T.b + s.b) / 2 with hy
    have hmax : max s.a T.b < s.b := max_lt hab hlt
    have hyS : y ∈ s.toSet := by
      have h1 : s.a ≤ y := by rw [hy]; linarith [le_max_left s.a T.b]
      have h2 : y < s.b := by rw [hy]; linarith
      unfold ChartSeg.toSet; split_ifs
      · exact ⟨h1, h2.le⟩
      · exact ⟨h1, h2⟩
    have hyT := (ChartSeg.mem_toSet_bounds (h hyS)).2
    have : T.b < y := by rw [hy]; linarith [le_max_right s.a T.b]
    linarith
  exact ⟨lt_of_le_of_lt hTa hx.1, hx.2.trans hTb⟩

lemma segSlot_subset_slot {s : ChartSeg} {H : CakeSlot} (hs : s.Valid)
    (h : s.toSet ⊆ (OracleLastStep2c.slotSeg H).toSet) : (segSlot s).toSet ⊆ H.toSet :=
  segSlot_subset hs h


/-! ## Part 3: The bank atoms and their complement -/



/-- Build a subslot `(max B.leftEnd (min a B.rightEnd), max a' (min b B.rightEnd)] ⊆ B`. -/
def fClampedSlot (B : CakeSlot) (a b : ℝ) : CakeSlot :=
  let a' := B.clamp a
  let b' := max a' (B.clamp b)
  { leftEnd := a'
    rightEnd := b'
    hLeft := B.hLeft.trans (B.leftEnd_le_clamp a)
    hLe := le_max_left _ _
    hRight := (max_le (B.clamp_le_rightEnd a) (B.clamp_le_rightEnd b)).trans B.hRight }

lemma fClampedSlot_toSet_of_bounds (B : CakeSlot) {a b : ℝ}
    (haL : B.leftEnd ≤ a) (hab : a ≤ b) (hbR : b ≤ B.rightEnd) :
    (fClampedSlot B a b).toSet = Set.Ioc a b := by
  dsimp [fClampedSlot, CakeSlot.toSet]
  have h1 : B.clamp a = a := B.clamp_eq_of_mem haL (hab.trans hbR)
  have h2 : B.clamp b = b := B.clamp_eq_of_mem (haL.trans hab) hbR
  rw [h1, h2, max_eq_right hab]

/-- Recursive gap collector from cursor `cur` across a sorted pairwise-disjoint slot list. -/
noncomputable def fSlotGapsAux (B : CakeSlot) : ℝ → List CakeSlot → List CakeSlot
  | cur, [] => [fClampedSlot B cur B.rightEnd]
  | cur, S :: rest => fClampedSlot B cur S.leftEnd :: fSlotGapsAux B S.rightEnd rest

/-- Exact physical complement `B.toSet \ slotListSet active` as `≤ active.length + 1` pairwise
disjoint `CakeSlot`s (`0` queries). -/
noncomputable def fSlotCompl (B : CakeSlot) (active : List CakeSlot) : List CakeSlot :=
  let posActive := sortSlots (active.filter fun S => decide (S.leftEnd < S.rightEnd))
  fSlotGapsAux B B.leftEnd posActive

lemma fSlotGapsAux_spec (B : CakeSlot) :
    ∀ (xs : List CakeSlot) (cur : ℝ),
      B.leftEnd ≤ cur →
      cur ≤ B.rightEnd →
      (∀ S ∈ xs, S.leftEnd < S.rightEnd ∧ S.rightEnd ≤ B.rightEnd) →
      (∀ S ∈ xs, cur ≤ S.leftEnd) →
      xs.Pairwise (fun S₁ S₂ => S₁.rightEnd ≤ S₂.leftEnd) →
      (fSlotGapsAux B cur xs).length = xs.length + 1 ∧
      (∀ G ∈ fSlotGapsAux B cur xs, G.toSet ⊆ Set.Ioc cur B.rightEnd) ∧
      (fSlotGapsAux B cur xs).Pairwise (fun G₁ G₂ => Disjoint G₁.toSet G₂.toSet) ∧
      Disjoint (slotListSet (fSlotGapsAux B cur xs)) (slotListSet xs) ∧
      slotListSet (fSlotGapsAux B cur xs) ∪ slotListSet xs = Set.Ioc cur B.rightEnd
  | [], cur, hL, hR, _, _, _ => by
      have hset := fClampedSlot_toSet_of_bounds B hL hR le_rfl
      have he : fSlotGapsAux B cur [] = [fClampedSlot B cur B.rightEnd] := rfl
      rw [he, slotListSet_singleton, slotListSet_nil, Set.union_empty, hset]
      refine ⟨rfl, ?_, List.pairwise_singleton _ _, disjoint_bot_right, rfl⟩
      intro G hG
      rw [List.mem_singleton.mp hG, hset]
  | S :: rest, cur, hL, _, hbounds, hcur_le, hpw => by
      dsimp [fSlotGapsAux]
      obtain ⟨hS_lt, hS_R⟩ := hbounds S List.mem_cons_self
      have hcur_S : cur ≤ S.leftEnd := hcur_le S List.mem_cons_self
      obtain ⟨hS_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw
      have hhead_set : (fClampedSlot B cur S.leftEnd).toSet = Set.Ioc cur S.leftEnd :=
        fClampedSlot_toSet_of_bounds B hL hcur_S (hS_lt.le.trans hS_R)
      obtain ⟨hlen_tl, hsub_tl, hpw_tl, hdisj_tl, hunion_tl⟩ :=
        fSlotGapsAux_spec B rest S.rightEnd
          (hL.trans (hcur_S.trans hS_lt.le)) hS_R
          (fun T hT => hbounds T (List.mem_cons_of_mem S hT))
          hS_rest hpw_rest
      have hhead_disj_right : Disjoint (Set.Ioc cur S.leftEnd) (Set.Ioc S.leftEnd B.rightEnd) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hS_sub_right : S.toSet ⊆ Set.Ioc S.leftEnd B.rightEnd :=
        Set.Ioc_subset_Ioc_right hS_R
      have htl_sub_right : ∀ T ∈ fSlotGapsAux B S.rightEnd rest,
          T.toSet ⊆ Set.Ioc S.leftEnd B.rightEnd :=
        fun T hT => (hsub_tl T hT).trans (Set.Ioc_subset_Ioc_left hS_lt.le)
      have hrest_sub_right : slotListSet rest ⊆ Set.Ioc S.rightEnd B.rightEnd := by
        rw [← hunion_tl]; exact Set.subset_union_right
      have hS_disj_tl : Disjoint S.toSet (slotListSet (fSlotGapsAux B S.rightEnd rest)) := by
        refine (Set.Ioc_disjoint_Ioc_of_le (le_refl S.rightEnd) :
          Disjoint (Set.Ioc S.leftEnd S.rightEnd) (Set.Ioc S.rightEnd B.rightEnd)).mono_right ?_
        rw [← hunion_tl]; exact Set.subset_union_left
      have hS_disj_rest : Disjoint S.toSet (slotListSet rest) :=
        (Set.Ioc_disjoint_Ioc_of_le le_rfl).mono_right hrest_sub_right
      refine ⟨by simp [hlen_tl], ?_, ?_, ?_, ?_⟩
      · intro G hG
        rcases List.mem_cons.mp hG with rfl | hmem
        · rw [hhead_set]; exact Set.Ioc_subset_Ioc_right (hS_lt.le.trans hS_R)
        · exact (htl_sub_right G hmem).trans (Set.Ioc_subset_Ioc_left hcur_S)
      · refine List.pairwise_cons.mpr ⟨fun T hT => ?_, hpw_tl⟩
        rw [hhead_set]
        exact hhead_disj_right.mono_right (htl_sub_right T hT)
      · rw [slotListSet_cons, slotListSet_cons]
        refine Disjoint.union_left ?_ ?_
        · rw [hhead_set]
          exact Disjoint.union_right
            (hhead_disj_right.mono_right hS_sub_right)
            (hhead_disj_right.mono_right (hrest_sub_right.trans (Set.Ioc_subset_Ioc_left hS_lt.le)))
        · exact Disjoint.union_right hS_disj_tl.symm hdisj_tl
      · rw [slotListSet_cons, slotListSet_cons, hhead_set]
        calc (Set.Ioc cur S.leftEnd ∪ slotListSet (fSlotGapsAux B S.rightEnd rest)) ∪
              (S.toSet ∪ slotListSet rest)
            = Set.Ioc cur S.leftEnd ∪ (S.toSet ∪
                (slotListSet (fSlotGapsAux B S.rightEnd rest) ∪ slotListSet rest)) := by
              ext x; simp only [Set.mem_union]; tauto
          _ = Set.Ioc cur S.leftEnd ∪ (Set.Ioc S.leftEnd S.rightEnd ∪ Set.Ioc S.rightEnd B.rightEnd) := by
              rw [hunion_tl]; rfl
          _ = Set.Ioc cur S.leftEnd ∪ Set.Ioc S.leftEnd B.rightEnd := by
              rw [Set.Ioc_union_Ioc_eq_Ioc S.hLe hS_R]
          _ = Set.Ioc cur B.rightEnd :=
              Set.Ioc_union_Ioc_eq_Ioc hcur_S (hS_lt.le.trans hS_R)

lemma slotListSet_filter_pos (L : List CakeSlot) :
    slotListSet (L.filter (fun S => decide (S.leftEnd < S.rightEnd))) = slotListSet L := by
  induction L with
  | nil => rfl
  | cons S rest ih =>
      by_cases hlt : S.leftEnd < S.rightEnd
      · rw [List.filter_cons_of_pos (by simpa using hlt), slotListSet_cons, slotListSet_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using hlt), slotListSet_cons, ih]
        have heq : S.leftEnd = S.rightEnd := le_antisymm S.hLe (le_of_not_gt hlt)
        have hemp : S.toSet = ∅ := by simp [CakeSlot.toSet, heq]
        rw [hemp, Set.empty_union]

theorem fSlotCompl_spec (B : CakeSlot) (active : List CakeSlot)
    (hpw : active.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (hsub : ∀ S ∈ active, S.toSet ⊆ B.toSet) :
    let comp := fSlotCompl B active
    comp.length ≤ active.length + 1 ∧
    (∀ G ∈ comp, G.toSet ⊆ B.toSet) ∧
    comp.Pairwise (fun G₁ G₂ => Disjoint G₁.toSet G₂.toSet) ∧
    Disjoint (slotListSet comp) (slotListSet active) ∧
    slotListSet comp ∪ slotListSet active = B.toSet := by
  dsimp only [fSlotCompl]
  set flt := active.filter fun S => decide (S.leftEnd < S.rightEnd)
  set posActive := sortSlots flt
  have hflt_set : slotListSet flt = slotListSet active := slotListSet_filter_pos active
  have hpos_set : slotListSet posActive = slotListSet active := by
    rw [← hflt_set]
    ext x
    simp only [slotListSet, Set.mem_iUnion]
    exact ⟨fun ⟨S, hS, hx⟩ => ⟨S, (perm_sortSlots flt).mem_iff.mp hS, hx⟩,
      fun ⟨S, hS, hx⟩ => ⟨S, (perm_sortSlots flt).mem_iff.mpr hS, hx⟩⟩
  have hpw_disj : posActive.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
    (hpw.sublist List.filter_sublist).perm (perm_sortSlots flt).symm
      (by intro a b h; exact Disjoint.symm h)
  have hpw_le : posActive.Pairwise (fun S₁ S₂ => S₁.leftEnd ≤ S₂.leftEnd) :=
    pairwise_le_sortSlots flt
  have hpos_all : ∀ S ∈ posActive,
      B.leftEnd ≤ S.leftEnd ∧ S.leftEnd < S.rightEnd ∧ S.rightEnd ≤ B.rightEnd := by
    intro S hS
    have hm : S ∈ flt := (perm_sortSlots flt).mem_iff.mp hS
    have hlt : S.leftEnd < S.rightEnd := of_decide_eq_true (List.mem_filter.mp hm).2
    have hSB : S.toSet ⊆ B.toSet := hsub S (List.mem_of_mem_filter hm)
    have hR : S.rightEnd ≤ B.rightEnd := (hSB ⟨hlt, le_rfl⟩).2
    have hL : B.leftEnd ≤ S.leftEnd := by
      by_contra hgt
      have hlt_BS : S.leftEnd < B.leftEnd := lt_of_not_ge hgt
      let z := min S.rightEnd B.leftEnd
      have hzB : z ∈ B.toSet := hSB ⟨lt_min hlt hlt_BS, min_le_left _ _⟩
      exact lt_irrefl B.leftEnd (lt_of_lt_of_le hzB.1 (min_le_right _ _))
    exact ⟨hL, hlt, hR⟩
  have hpw_ord : posActive.Pairwise (fun S₁ S₂ => S₁.rightEnd ≤ S₂.leftEnd) := by
    suffices hgen : ∀ (xs : List CakeSlot),
        xs.Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) →
        xs.Pairwise (fun S₁ S₂ => S₁.leftEnd ≤ S₂.leftEnd) →
        (∀ S ∈ xs, S.leftEnd < S.rightEnd) →
        xs.Pairwise (fun S₁ S₂ => S₁.rightEnd ≤ S₂.leftEnd) from
      hgen posActive hpw_disj hpw_le (fun S hS => (hpos_all S hS).2.1)
    intro xs
    induction xs with
    | nil => intros; exact List.Pairwise.nil
    | cons S rest ih =>
        intro hd hl hp
        obtain ⟨hd_h, hd_t⟩ := List.pairwise_cons.mp hd
        obtain ⟨hl_h, hl_t⟩ := List.pairwise_cons.mp hl
        refine List.pairwise_cons.mpr ⟨fun T hT => ?_,
          ih hd_t hl_t (fun U hU => hp U (List.mem_cons_of_mem S hU))⟩
        by_contra hnot
        have hlt_TS : T.leftEnd < S.rightEnd := lt_of_not_ge hnot
        let z := min S.rightEnd T.rightEnd
        have hzS : z ∈ S.toSet :=
          ⟨lt_of_le_of_lt (hl_h T hT) (lt_min hlt_TS (hp T (List.mem_cons_of_mem S hT))),
           min_le_left _ _⟩
        have hzT : z ∈ T.toSet :=
          ⟨lt_min hlt_TS (hp T (List.mem_cons_of_mem S hT)), min_le_right _ _⟩
        exact Set.disjoint_left.mp (hd_h T hT) hzS hzT
  obtain ⟨hlen_g, hsub_g, hpw_g, hdisj_g, hunion_g⟩ :=
    fSlotGapsAux_spec B posActive B.leftEnd le_rfl B.hLe
      (fun S hS => ⟨(hpos_all S hS).2.1, (hpos_all S hS).2.2⟩)
      (fun S hS => (hpos_all S hS).1) hpw_ord
  have hlen_le : posActive.length ≤ active.length := by
    rw [(perm_sortSlots flt).length_eq]
    exact List.length_filter_le _ active
  rw [hpos_set] at hdisj_g hunion_g
  exact ⟨by omega, hsub_g, hpw_g, hdisj_g, hunion_g⟩



section BankAtoms

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- Index of the active stock pieces: the reserve, the base remainder, the eight special slots,
the home backups and the foreground arms. -/
abbrev AIdx (S : PreparedStock P) : Type :=
  Unit ⊕ Unit ⊕ Fin 8 ⊕ (Fin k × Fin 2) ⊕ (Fin S.numForeground × Bool)

/-- The slot of an active stock piece. -/
def aSlot (S : PreparedStock P) : AIdx S → CakeSlot :=
  Sum.elim (fun _ => S.C0) (Sum.elim (fun _ => S.baseRemainder)
    (Sum.elim S.specialSlots.slotAt (Sum.elim S.homeBackup (armSlot S))))

/-- The active stock pieces as a list. -/
noncomputable def activeList (S : PreparedStock P) : List CakeSlot :=
  (Finset.univ : Finset (AIdx S)).toList.map (aSlot S)

/-- The rest of the unit slot: the complement of the active pieces, at most
`|active| + 1` slots. -/
noncomputable def compList (S : PreparedStock P) : List CakeSlot :=
  fSlotCompl unitSlot (activeList S)

/-- Index of all pieces of the bank: the active pieces and the complement pieces. -/
abbrev UIdx (S : PreparedStock P) : Type := AIdx S ⊕ Fin (compList S).length

/-- The slot of a bank piece. -/
noncomputable def uSlot (S : PreparedStock P) : UIdx S → CakeSlot :=
  Sum.elim (aSlot S) (fun j => (compList S).get j)

lemma special_eq_pub {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) :
    ∃ f : Fin 8 → Fin S.publicStockCount, Function.Injective f ∧
      ∀ j, S.specialSlots.slotAt j = S.publicStock (f j) := by
  obtain ⟨h8, hsp⟩ := hS.hSpecialFromPublic
  refine ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt h8⟩, fun a b h => ?_, hsp⟩
  exact Fin.ext (by simpa using congrArg Fin.val h)

lemma C0_sub_Wc {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) : S.C0.toSet ⊆ S.Wc.toSet := by
  rw [hS.hC0Def]; exact S.Wc.prefixAt_subset _

lemma disj_armSlot_of {S : PreparedStock P} {T : Set ℝ}
    (h : ∀ s, Disjoint T (S.fgLeft s).toSet ∧ Disjoint T (S.fgRight s).toSet)
    (x : Fin S.numForeground × Bool) : Disjoint T (armSlot S x).toSet := by
  unfold armSlot; split_ifs
  · exact (h x.1).1
  · exact (h x.1).2

theorem aSlot_disj {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) :
    Pairwise fun a b : AIdx S => Disjoint (aSlot S a).toSet (aSlot S b).toSet := by
  obtain ⟨f, hf, hfeq⟩ := special_eq_pub hS
  have hC := C0_sub_Wc hS
  have hW := hS.hDisjWcAll
  have hBs := hS.hDisjBaseAll
  -- one-sided facts
  have c0b : Disjoint S.C0.toSet S.baseRemainder.toSet := hW.1.mono_left hC
  have c0s : ∀ j, Disjoint S.C0.toSet (S.specialSlots.slotAt j).toSet := fun j => by
    rw [hfeq]; exact (hW.2.1 _).mono_left hC
  have c0h : ∀ jb, Disjoint S.C0.toSet (S.homeBackup jb).toSet := fun jb =>
    (hW.2.2.1 jb).mono_left hC
  have c0a : ∀ x, Disjoint S.C0.toSet (armSlot S x).toSet := fun x =>
    (armSlot_disj_C0 hS x).symm
  have bs : ∀ j, Disjoint S.baseRemainder.toSet (S.specialSlots.slotAt j).toSet := fun j => by
    rw [hfeq]; exact hBs.1 _
  have bh : ∀ jb, Disjoint S.baseRemainder.toSet (S.homeBackup jb).toSet := hBs.2.1
  have ba : ∀ x, Disjoint S.baseRemainder.toSet (armSlot S x).toSet := disj_armSlot_of hBs.2.2
  have ss : ∀ j j', j ≠ j' →
      Disjoint (S.specialSlots.slotAt j).toSet (S.specialSlots.slotAt j').toSet := by
    intro j j' hne; rw [hfeq, hfeq]; exact hS.hDisjPub (hf.ne hne)
  have sh : ∀ j jb, Disjoint (S.specialSlots.slotAt j).toSet (S.homeBackup jb).toSet := by
    intro j jb; rw [hfeq]; exact hS.hDisjPubHome _ jb
  have sa : ∀ j x, Disjoint (S.specialSlots.slotAt j).toSet (armSlot S x).toSet := by
    intro j x; rw [hfeq]; exact disj_armSlot_of (hS.hDisjPubFg _) x
  have hh : ∀ jb jb', jb ≠ jb' → Disjoint (S.homeBackup jb).toSet (S.homeBackup jb').toSet :=
    fun _ _ hne => hS.hDisjHome hne
  have ha : ∀ jb x, Disjoint (S.homeBackup jb).toSet (armSlot S x).toSet :=
    fun jb => disj_armSlot_of (hS.hDisjHomeFg jb)
  have aa := armSlot_cross hS
  rintro (u | u | j | jb | x) (v | v | j' | jb' | x') hne <;>
    simp only [aSlot, Sum.elim_inl, Sum.elim_inr]
  · exact absurd rfl hne
  · exact c0b
  · exact c0s j'
  · exact c0h jb'
  · exact c0a x'
  · exact c0b.symm
  · exact absurd rfl hne
  · exact bs j'
  · exact bh jb'
  · exact ba x'
  · exact (c0s j).symm
  · exact (bs j).symm
  · exact ss j j' (fun h => hne (by rw [h]))
  · exact sh j jb'
  · exact sa j x'
  · exact (c0h jb).symm
  · exact (bh jb).symm
  · exact (sh j' jb).symm
  · exact hh jb jb' (fun h => hne (by rw [h]))
  · exact ha jb x'
  · exact (c0a x).symm
  · exact (ba x).symm
  · exact (sa j' x).symm
  · exact (ha jb' x).symm
  · exact aa (fun h => hne (by rw [h]))

theorem aSlot_sub {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (hbank : B.bank = unitSlot) :
    ∀ a : AIdx S, (aSlot S a).toSet ⊆ unitSlot.toSet := by
  obtain ⟨f, -, hfeq⟩ := special_eq_pub hS
  rw [← hbank]
  rintro (u | u | j | jb | x) <;> simp only [aSlot, Sum.elim_inl, Sum.elim_inr]
  · exact C0_subset_bank hS
  · exact hS.hBaseRemSub
  · rw [hfeq]; exact hS.hPubSub _
  · exact hS.hHomeSub jb
  · exact armSlot_sub hS x

theorem activeList_disj {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) :
    (activeList S).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) := by
  unfold activeList
  rw [List.pairwise_map]
  exact (Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => aSlot_disj hS hab

lemma slotListSet_activeList (S : PreparedStock P) :
    slotListSet (activeList S) = ⋃ a, (aSlot S a).toSet := by
  ext x
  constructor
  · intro hx
    simp only [slotListSet, Set.mem_iUnion] at hx
    obtain ⟨T, hT, hxT⟩ := hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hT
    exact Set.mem_iUnion.mpr ⟨a, hxT⟩
  · intro hx
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hx
    simp only [slotListSet, Set.mem_iUnion]
    exact ⟨aSlot S a, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩, hxa⟩

theorem compList_spec {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (hbank : B.bank = unitSlot) :
    (compList S).length ≤ (activeList S).length + 1 ∧
    (∀ G ∈ compList S, G.toSet ⊆ unitSlot.toSet) ∧
    (compList S).Pairwise (fun G₁ G₂ => Disjoint G₁.toSet G₂.toSet) ∧
    Disjoint (slotListSet (compList S)) (slotListSet (activeList S)) ∧
    slotListSet (compList S) ∪ slotListSet (activeList S) = unitSlot.toSet := by
  refine fSlotCompl_spec unitSlot (activeList S) (activeList_disj hS) ?_
  intro T hT
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hT
  exact aSlot_sub hS hbank a

lemma activeList_length (S : PreparedStock P) :
    (activeList S).length = 10 + 2 * k + 2 * S.numForeground := by
  simp only [activeList, List.length_map, Finset.length_toList, Finset.card_univ,
    Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
  ring

lemma compList_length_le {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (hbank : B.bank = unitSlot) :
    (compList S).length ≤ 11 + 2 * k + 2 * S.numForeground := by
  have h := (compList_spec hS hbank).1
  rw [activeList_length] at h
  omega

theorem uSlot_disj {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (hbank : B.bank = unitSlot) :
    Pairwise fun a b : UIdx S => Disjoint (uSlot S a).toSet (uSlot S b).toSet := by
  obtain ⟨-, -, hpw, hdisj, -⟩ := compList_spec hS hbank
  have hca : ∀ (j : Fin (compList S).length) (a : AIdx S),
      Disjoint ((compList S).get j).toSet (aSlot S a).toSet := by
    intro j a
    refine hdisj.mono ?_ ?_
    · intro x hx; simp only [slotListSet, Set.mem_iUnion]
      exact ⟨_, List.get_mem _ _, hx⟩
    · intro x hx; rw [slotListSet_activeList, Set.mem_iUnion]; exact ⟨a, hx⟩
  have hcc : ∀ i j : Fin (compList S).length, i ≠ j →
      Disjoint ((compList S).get i).toSet ((compList S).get j).toSet := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact List.pairwise_iff_get.mp hpw i j h
    · exact (List.pairwise_iff_get.mp hpw j i h).symm
  rintro (a | i) (b | j) hne <;> simp only [uSlot, Sum.elim_inl, Sum.elim_inr]
  · exact aSlot_disj hS (fun h => hne (by rw [h]))
  · exact (hca j a).symm
  · exact hca i b
  · exact hcc i j (fun h => hne (by rw [h]))

theorem uSlot_cover {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (hbank : B.bank = unitSlot) :
    (⋃ u, (uSlot S u).toSet) = Set.Ioc 0 1 := by
  obtain ⟨-, -, -, -, hcov⟩ := compList_spec hS hbank
  rw [← InnerCtx.unitSlot_toSet, ← hcov]
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hx
    rcases u with a | j
    · right; rw [slotListSet_activeList]; exact Set.mem_iUnion.mpr ⟨a, hu⟩
    · left; simp only [slotListSet, Set.mem_iUnion]; exact ⟨_, List.get_mem _ _, hu⟩
  · rintro (hx | hx)
    · simp only [slotListSet, Set.mem_iUnion] at hx
      obtain ⟨T, hT, hxT⟩ := hx
      obtain ⟨j, rfl⟩ := List.get_of_mem hT
      exact Set.mem_iUnion.mpr ⟨Sum.inr j, hxT⟩
    · rw [slotListSet_activeList] at hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨Sum.inl a, ha⟩

end BankAtoms


/-! ## Part 4: The atoms of a layout and its holdings -/

section LayoutAtoms

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- A family of slots partitioning a slot `H`. -/
structure PartOf (G : Fin k → CakeSlot) (H : CakeSlot) : Prop where
  disj : Pairwise fun t₁ t₂ : Fin k => Disjoint (G t₁).toSet (G t₂).toSet
  cover : (⋃ t, (G t).toSet) = H.toSet

lemma PartOf.sub {G : Fin k → CakeSlot} {H : CakeSlot} (h : PartOf G H) (t : Fin k) :
    (G t).toSet ⊆ H.toSet := by
  rw [← h.cover]; exact Set.subset_iUnion (fun t => (G t).toSet) t

lemma partOf_of_consecutive {hk : 1 ≤ k} {G : Fin k → CakeSlot} {H : CakeSlot}
    (h : IsConsecutiveShellPartition hk H G) (hU : (⋃ t, (G t).toSet) = H.toSet) :
    PartOf G H :=
  ⟨h.pairwise_disjoint, hU⟩

/-- Index of the working slot of layout `a` among the special slots (`W₁`, `W₂`). -/
def wIdx (a : Fin 2) : Fin 8 := ⟨a.val, by omega⟩

/-- Index of the payment shell of layout `a` among the special slots (`T₁`, `T₂`). -/
def tIdx (a : Fin 2) : Fin 8 := ⟨4 + a.val, by omega⟩

/-- The six special slots kept whole at the depot in layout `a`: the other working slot and
shell, both spares, the anchor host and the calibration host. -/
def parkIdx (a : Fin 2) (j : Fin 6) : Fin 8 :=
  if a = 0 then ![1, 2, 3, 5, 6, 7] j else ![0, 2, 3, 4, 6, 7] j

lemma parkIdx_ne_w (a : Fin 2) (j : Fin 6) : parkIdx a j ≠ wIdx a := by
  fin_cases a <;> fin_cases j <;> decide

lemma parkIdx_ne_t (a : Fin 2) (j : Fin 6) : parkIdx a j ≠ tIdx a := by
  fin_cases a <;> fin_cases j <;> decide

lemma tIdx_ne_w (a : Fin 2) : tIdx a ≠ wIdx a := by
  fin_cases a <;> decide

lemma parkIdx_inj (a : Fin 2) {j j' : Fin 6} (h : parkIdx a j = parkIdx a j') : j = j' := by
  fin_cases a <;> fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd h (by decide)

lemma fin8_cases (a : Fin 2) (j : Fin 8) :
    j = wIdx a ∨ j = tIdx a ∨ ∃ j', parkIdx a j' = j := by
  fin_cases a <;> fin_cases j <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨0, rfl⟩)
    | exact Or.inr (Or.inr ⟨1, rfl⟩)
    | exact Or.inr (Or.inr ⟨2, rfl⟩)
    | exact Or.inr (Or.inr ⟨3, rfl⟩)
    | exact Or.inr (Or.inr ⟨4, rfl⟩)
    | exact Or.inr (Or.inr ⟨5, rfl⟩)

/-- Index of the atoms of a layout: base grants, shell grants (by position), working grants,
home backups, parked special slots, complement pieces and foreground arms. -/
abbrev LIdx (S : PreparedStock P) : Type :=
  Fin k ⊕ Fin k ⊕ Fin k ⊕ (Fin k × Fin 2) ⊕ Fin 6 ⊕ Fin (compList S).length ⊕
    (Fin S.numForeground × Bool)

/-- The cut grants of a layout. -/
structure Cuts (k : ℕ) where
  baseG : Fin k → CakeSlot
  shellG : Fin k → CakeSlot
  workG : Fin k → CakeSlot

/-- The slot of an atom. -/
noncomputable def lSlot (S : PreparedStock P) (a : Fin 2) (c : Cuts k) : LIdx S → CakeSlot :=
  Sum.elim c.baseG (Sum.elim c.shellG (Sum.elim c.workG (Sum.elim S.homeBackup
    (Sum.elim (fun j => S.specialSlots.slotAt (parkIdx a j))
      (Sum.elim (fun j => (compList S).get j) (armSlot S))))))

/-- The title holding an atom: base, working grants and backups at home, shell grants in the
title order (depot first), parked slots and complement pieces at the depot `d`, and arms by `own`. -/
def lOwner (S : PreparedStock P) (tOrd : Fin k ≃ Fin k) (d : Fin k)
    (own : Fin S.numForeground × Bool → Fin k) : LIdx S → Fin k :=
  Sum.elim id (Sum.elim tOrd (Sum.elim id (Sum.elim Prod.fst (Sum.elim (fun _ => d)
    (Sum.elim (fun _ => d) own)))))

/-- The bank piece containing an atom. -/
def lParent (S : PreparedStock P) (a : Fin 2) : LIdx S → UIdx S :=
  Sum.elim (fun _ => .inl (.inr (.inl ())))
    (Sum.elim (fun _ => .inl (.inr (.inr (.inl (tIdx a)))))
      (Sum.elim (fun _ => .inl (.inr (.inr (.inl (wIdx a)))))
        (Sum.elim (fun jb => .inl (.inr (.inr (.inr (.inl jb)))))
          (Sum.elim (fun j => .inl (.inr (.inr (.inl (parkIdx a j)))))
            (Sum.elim (fun j => .inr j) (fun x => .inl (.inr (.inr (.inr (.inr x))))))))))

/-- The holdings of a layout. -/
noncomputable def layHold (S : PreparedStock P) (a : Fin 2) (c : Cuts k) (tOrd : Fin k ≃ Fin k)
    (d : Fin k) (own : Fin S.numForeground × Bool → Fin k) (t : Fin k) : List CakeSlot :=
  ownedHold (fun _ => []) (fun x => [lSlot S a c x]) (lOwner S tOrd d own) t

/-- The cuts of layout `a` partition the base remainder, the shell and the working slot. -/
structure CutsOK (S : PreparedStock P) (a : Fin 2) (c : Cuts k) : Prop where
  base : PartOf c.baseG S.baseRemainder
  shell : PartOf c.shellG (S.specialSlots.slotAt (tIdx a))
  work : PartOf c.workG (S.specialSlots.slotAt (wIdx a))

lemma lSlot_sub_parent {S : PreparedStock P} {a : Fin 2} {c : Cuts k} (hc : CutsOK S a c)
    (x : LIdx S) : (lSlot S a c x).toSet ⊆ (uSlot S (lParent S a x)).toSet := by
  rcases x with t | t | t | jb | j | j | x <;>
    simp only [lSlot, lParent, uSlot, aSlot, Sum.elim_inl, Sum.elim_inr, subset_refl]
  · exact hc.base.sub t
  · exact hc.shell.sub t
  · exact hc.work.sub t

/-- Two atoms with the same parent are equal or in the same cut group. -/
lemma lParent_eq {S : PreparedStock P} {a : Fin 2} {x y : LIdx S}
    (h : lParent S a x = lParent S a y) :
    x = y ∨ (∃ t t', x = .inl t ∧ y = .inl t') ∨ (∃ t t', x = .inr (.inl t) ∧ y = .inr (.inl t')) ∨
      (∃ t t', x = .inr (.inr (.inl t)) ∧ y = .inr (.inr (.inl t'))) := by
  have hpw := parkIdx_ne_w a
  have hpt := parkIdx_ne_t a
  have htw := tIdx_ne_w a
  rcases x with t | t | t | jb | j | j | x <;> rcases y with t' | t' | t' | jb' | j' | j' | x' <;>
    simp only [lParent, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at h <;>
    first
    | exact Or.inr (Or.inl ⟨t, t', rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨t, t', rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨t, t', rfl, rfl⟩))
    | exact Or.inl (by rw [h])
    | exact absurd h htw
    | exact absurd h.symm htw
    | exact absurd h (hpt j').symm
    | exact absurd h (hpw j').symm
    | exact absurd h (hpt j)
    | exact absurd h (hpw j)
    | exact Or.inl (by rw [parkIdx_inj a h])

theorem lSlot_disj {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (hbank : B.bank = unitSlot)
    {a : Fin 2} {c : Cuts k} (hc : CutsOK S a c) :
    Pairwise fun x y : LIdx S => Disjoint (lSlot S a c x).toSet (lSlot S a c y).toSet := by
  intro x y hxy
  by_cases hp : lParent S a x = lParent S a y
  · rcases lParent_eq hp with h | ⟨t, t', rfl, rfl⟩ | ⟨t, t', rfl, rfl⟩ | ⟨t, t', rfl, rfl⟩
    · exact absurd h hxy
    · exact hc.base.disj (fun h => hxy (by rw [h]))
    · exact hc.shell.disj (fun h => hxy (by rw [h]))
    · exact hc.work.disj (fun h => hxy (by rw [h]))
  · exact (uSlot_disj hS hbank hp).mono (lSlot_sub_parent hc x) (lSlot_sub_parent hc y)

/-- The C0 index among the bank pieces. -/
def c0Idx (S : PreparedStock P) : UIdx S := .inl (.inl ())

lemma lParent_ne_c0 (S : PreparedStock P) (a : Fin 2) (x : LIdx S) :
    lParent S a x ≠ c0Idx S := by
  rcases x with t | t | t | jb | j | j | x <;>
    simp [lParent, c0Idx]

theorem lSlot_cover {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (hbank : B.bank = unitSlot)
    {a : Fin 2} {c : Cuts k} (hc : CutsOK S a c) :
    (⋃ x, (lSlot S a c x).toSet) = Set.Ioc 0 1 \ S.C0.toSet := by
  have hU := uSlot_cover hS hbank
  have hD := uSlot_disj hS hbank
  have hc0 : (uSlot S (c0Idx S)).toSet = S.C0.toSet := rfl
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
    have hyP := lSlot_sub_parent hc x hx
    refine ⟨hU ▸ Set.mem_iUnion.mpr ⟨_, hyP⟩, fun hyC => ?_⟩
    rw [← hc0] at hyC
    exact Set.disjoint_left.mp (hD (lParent_ne_c0 S a x)) hyP hyC
  · rintro ⟨hy, hyC⟩
    rw [← hU] at hy
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hy
    rcases u with ((⟨⟩ | ⟨⟩ | j | jb | x) | j)
    · exact absurd hu hyC
    · have : y ∈ ⋃ t, (c.baseG t).toSet := by rw [hc.base.cover]; exact hu
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp this
      exact Set.mem_iUnion.mpr ⟨.inl t, ht⟩
    · rcases fin8_cases a j with rfl | rfl | ⟨j', rfl⟩
      · have : y ∈ ⋃ t, (c.workG t).toSet := by rw [hc.work.cover]; exact hu
        obtain ⟨t, ht⟩ := Set.mem_iUnion.mp this
        exact Set.mem_iUnion.mpr ⟨.inr (.inr (.inl t)), ht⟩
      · have : y ∈ ⋃ t, (c.shellG t).toSet := by rw [hc.shell.cover]; exact hu
        obtain ⟨t, ht⟩ := Set.mem_iUnion.mp this
        exact Set.mem_iUnion.mpr ⟨.inr (.inl t), ht⟩
      · exact Set.mem_iUnion.mpr ⟨.inr (.inr (.inr (.inr (.inl j')))), hu⟩
    · exact Set.mem_iUnion.mpr ⟨.inr (.inr (.inr (.inl jb))), hu⟩
    · exact Set.mem_iUnion.mpr ⟨.inr (.inr (.inr (.inr (.inr (.inr x))))), hu⟩
    · exact Set.mem_iUnion.mpr ⟨.inr (.inr (.inr (.inr (.inr (.inl j))))), hu⟩

theorem layout_piecesValid {n : ℕ} {B : EntranceBank n (Fin k)} {W : Fin n → CakeValuation}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (hbank : B.bank = unitSlot)
    {a : Fin 2} {c : Cuts k} (hc : CutsOK S a c) :
    PiecesValid (Set.Ioc 0 1 \ S.C0.toSet) (fun _ : Fin k => []) (fun x => [lSlot S a c x]) where
  base_disj := fun _ => slotsDisjoint_nil
  base_cross := fun _ _ _ => by simp
  piece_disj := fun _ => slotsDisjoint_singleton _
  piece_cross := fun x y hxy => by
    simp only [slotListSet_singleton]; exact lSlot_disj hS hbank hc hxy
  base_piece := fun _ _ => by simp
  cover := by
    rw [← lSlot_cover hS hbank hc]
    simp

end LayoutAtoms


/-! ## Part 5: One layout: readings of the fixed atoms and the exact-deficit marks -/

section LayoutStages

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The atoms fixed before the working slot is cut: all but the working grants and the arms. -/
def isFix (S : PreparedStock P) : LIdx S → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (Sum.elim (fun _ => true)
      (fun _ => false))))))

/-- The owner of a fixed atom (the arm owners play no role). -/
def fixOwner (S : PreparedStock P) (tOrd : Fin k ≃ Fin k) (d : Fin k) : LIdx S → Fin k :=
  lOwner S tOrd d (fun _ => d)

lemma lOwner_of_fix {S : PreparedStock P} {tOrd : Fin k ≃ Fin k} {d : Fin k} {x : LIdx S}
    (hx : isFix S x = true) (own : Fin S.numForeground × Bool → Fin k) :
    lOwner S tOrd d own x = fixOwner S tOrd d x := by
  rcases x with t | t | t | jb | j | j | x <;> simp_all [isFix, lOwner, fixOwner]

lemma lSlot_of_fix {S : PreparedStock P} {a : Fin 2} {c c' : Cuts k} (hb : c.baseG = c'.baseG)
    (hs : c.shellG = c'.shellG) {x : LIdx S} (hx : isFix S x = true) :
    lSlot S a c x = lSlot S a c' x := by
  rcases x with t | t | t | jb | j | j | x <;> simp_all [isFix, lSlot]

/-- Read every fixed atom at every open incidence of its owner, in normalized units. -/
noncomputable def readFix (G : BipOpenGraph (Fin k) (Fin k)) (B : EntranceBank k (Fin k))
    (S : PreparedStock P) (a : Fin 2) (c : Cuts k) (tOrd : Fin k ≃ Fin k) (d : Fin k) :
    RWTree k (Fin k × LIdx S → ℝ) :=
  runFun fun p => if isFix S p.2 = true ∧ (p.1, fixOwner S tOrd d p.2) ∈ G.edges then
    B.evalNormSlot p.1 (lSlot S a c p.2) else .pure 0

/-- The test of the fixed atoms against their reference values. -/
noncomputable def fixTest (table : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (r : Fin k) (S : PreparedStock P) (a : Fin 2) (c : Cuts k)
    (tOrd : Fin k ≃ Fin k) (d : Fin k) (refv : LIdx S → ℝ) (pv : Fin k × LIdx S → ℝ) :
    Ex k Unit :=
  testE (fun p : Fin k × LIdx S => isFix S p.2 = true ∧ (p.1, fixOwner S tOrd d p.2) ∈ G.edges ∧
      thr k < |pv p - refv p.2|)
    (fun p => unitMeasured table G M (lSlot S a c p.2) p.1 r)

/-- Stage L1: read and test the fixed atoms. -/
noncomputable def stageFix (table : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (r : Fin k) (B : EntranceBank k (Fin k)) (S : PreparedStock P)
    (a : Fin 2) (c : Cuts k) (tOrd : Fin k ≃ Fin k) (d : Fin k) (refv : LIdx S → ℝ) :
    Ex k (Fin k × LIdx S → ℝ) :=
  bindE (okE (readFix G B S a c tOrd d)) fun pv =>
    bindE (fixTest table G M r S a c tOrd d refv pv) fun _ => .pure (.ok pv)

/-- Postcondition of stage L1. -/
def FixPost (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (G : BipOpenGraph (Fin k) (Fin k)) (S : PreparedStock P) (a : Fin 2) (c : Cuts k)
    (tOrd : Fin k ≃ Fin k) (d : Fin k) (refv : LIdx S → ℝ) (pv : Fin k × LIdx S → ℝ) : Prop :=
  ∀ i x, isFix S x = true → (i, fixOwner S tOrd d x) ∈ G.edges →
    pv (i, x) = B.normVal W i (lSlot S a c x).toSet ∧ |pv (i, x) - refv x| ≤ thr k

/-- Number of readings of stage L1. -/
noncomputable def fixCount (G : BipOpenGraph (Fin k) (Fin k)) (S : PreparedStock P)
    (tOrd : Fin k ≃ Fin k) (d : Fin k) : ℕ :=
  (Finset.univ.filter fun p : Fin k × LIdx S =>
    isFix S p.2 = true ∧ (p.1, fixOwner S tOrd d p.2) ∈ G.edges).card

theorem stageFix_spec {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    (S : PreparedStock P) (a : Fin 2) (c : Cuts k) (tOrd : Fin k ≃ Fin k) (d : Fin k)
    (refv : LIdx S → ℝ)
    (hsub : ∀ x, (lSlot S a c x).toSet ⊆ Set.Ioc 0 1)
    (href : ∀ x, isFix S x = true → B.normVal W P.r_ref (lSlot S a c x).toSet = refv x) :
    RWTree.Spec W (PostE (ExitOK W P.G table P.m) (FixPost W B P.G S a c tOrd d refv))
      (fixCount P.G S tOrd d + k * 3) (stageFix table P.G M P.r_ref B S a c tOrd d refv) := by
  classical
  unfold stageFix
  have hread : RWTree.Spec W (fun pv => ∀ p : Fin k × LIdx S,
      (isFix S p.2 = true ∧ (p.1, fixOwner S tOrd d p.2) ∈ P.G.edges) →
        pv p = B.normVal W p.1 (lSlot S a c p.2).toSet)
      (fixCount P.G S tOrd d) (readFix P.G B S a c tOrd d) := by
    have h := spec_runFun (V := W)
      (fun (p : Fin k × LIdx S) v => (isFix S p.2 = true ∧ (p.1, fixOwner S tOrd d p.2) ∈ P.G.edges) →
        v = B.normVal W p.1 (lSlot S a c p.2).toSet)
      (fun p => if isFix S p.2 = true ∧ (p.1, fixOwner S tOrd d p.2) ∈ P.G.edges then 1 else 0)
      (fun p => if isFix S p.2 = true ∧ (p.1, fixOwner S tOrd d p.2) ∈ P.G.edges then
        B.evalNormSlot p.1 (lSlot S a c p.2) else .pure 0) ?_
    · rw [sum_ite_le, one_mul] at h
      exact h
    · intro p
      split_ifs with hp
      · exact (B.spec_evalNormSlot W p.1 _).mono_post fun v hv _ => hv
      · exact .pure fun h => absurd h hp
  refine spec_bindE (spec_okE hread) fun pv hpv => ?_
  rw [← add_zero (k * 3)]
  refine spec_bindE (spec_testE fun p hp => ?_) fun _ hok => spec_pureE fun i x hx he => ?_
  · obtain ⟨hx, he, hgt⟩ := hp
    refine unitMeasured_exitOK C P.m _ (hsub p.2) p.1 P.r_ref ?_
    rw [← hpv p ⟨hx, he⟩, href p.2 hx]
    exact (gapThr_le_thr C.hk).trans hgt.le
  · refine ⟨hpv (i, x) ⟨hx, he⟩, ?_⟩
    have := hok (i, x)
    push Not at this
    exact this hx he

/-! ### The exact-deficit marks -/

/-- The modeled entry `a_i(t)` before the working slot, in row `i`'s normalized units: the entrance
score, the fixed atoms of `t`, and the face term of `t`. -/
noncomputable def aN (table : Fin k → Fin k → ℝ) (B : EntranceBank k (Fin k))
    (S : PreparedStock P) (tOrd : Fin k ≃ Fin k) (d : Fin k) (pv : Fin k × LIdx S → ℝ)
    (faceN : Fin k → Fin k → ℝ) (i t : Fin k) : ℝ :=
  table i t / B.rawBankVal i +
    ∑ x ∈ Finset.univ.filter (fun x : LIdx S => isFix S x = true ∧ fixOwner S tOrd d x = t),
      pv (i, x) + faceN i t

/-- The row maximum of the modeled entries over the open titles. -/
noncomputable def rowMaxN (G : BipOpenGraph (Fin k) (Fin k)) (f : Fin k → Fin k → ℝ) (i : Fin k) :
    ℝ :=
  if h : (G.neighbors i).Nonempty then (G.neighbors i).sup' h (f i) else 0

lemma le_rowMaxN {G : BipOpenGraph (Fin k) (Fin k)} {f : Fin k → Fin k → ℝ} {i t : Fin k}
    (ht : (i, t) ∈ G.edges) : f i t ≤ rowMaxN G f i := by
  have hmem : t ∈ G.neighbors i := G.mem_neighbors.mpr ht
  have hne : (G.neighbors i).Nonempty := ⟨t, hmem⟩
  unfold rowMaxN
  rw [dite_eq_left hne]
  exact Finset.le_sup' (f i) hmem

lemma exists_rowMaxN {G : BipOpenGraph (Fin k) (Fin k)} {f : Fin k → Fin k → ℝ} {i t : Fin k}
    (ht : (i, t) ∈ G.edges) : ∃ t', (i, t') ∈ G.edges ∧ f i t' = rowMaxN G f i := by
  have hne : (G.neighbors i).Nonempty := ⟨t, G.mem_neighbors.mpr ht⟩
  obtain ⟨t', ht', heq⟩ := Finset.exists_mem_eq_sup' hne (f i)
  refine ⟨t', G.mem_neighbors.mp ht', ?_⟩
  unfold rowMaxN
  rw [dite_eq_left hne, heq]

/-- The deficit target of the mark `Pref(i, t)`: the deficit from the row maximum, clipped at half
of the working slot. -/
noncomputable def dTgt (G : BipOpenGraph (Fin k) (Fin k)) (f : Fin k → Fin k → ℝ)
    (wv : Fin k → ℝ) (i t : Fin k) : ℝ :=
  min (wv i / 2) (rowMaxN G f i - f i t)

lemma dTgt_nonneg {G : BipOpenGraph (Fin k) (Fin k)} {f : Fin k → Fin k → ℝ} {wv : Fin k → ℝ}
    {i t : Fin k} (ht : (i, t) ∈ G.edges) (hw : 0 ≤ wv i) : 0 ≤ dTgt G f wv i t :=
  le_min (by linarith) (by linarith [le_rowMaxN (f := f) ht])

lemma dTgt_le {G : BipOpenGraph (Fin k) (Fin k)} {f : Fin k → Fin k → ℝ} {wv : Fin k → ℝ}
    {i t : Fin k} (hw : 0 ≤ wv i) : dTgt G f wv i t ≤ wv i :=
  (min_le_left _ _).trans (by linarith)

/-- One mark: cut `Pref(i, t)` on the working slot in `i`'s measure, then read it in `r`. -/
noncomputable def prefStep (G : BipOpenGraph (Fin k) (Fin k)) (B : EntranceBank k (Fin k))
    (r : Fin k) (Wa : CakeSlot) (wv : Fin k → ℝ) (dn : Fin k → Fin k → ℝ) (p : Fin k × Fin k) :
    RWTree k (ℝ × ℝ) :=
  if p ∈ G.edges then
    (B.markNormTarget p.1 Wa (wv p.1) (dn p.1 p.2)).bind fun x =>
      (B.evalNormSlot r (Wa.prefixAt x)).map fun v => (x, v)
  else .pure (Wa.leftEnd, 0)

/-- Test of the marks: the reference reads each mark within `thr` of its target. -/
noncomputable def prefTest (table : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (r : Fin k) (Wa : CakeSlot) (dn : Fin k → Fin k → ℝ)
    (pr : Fin k × Fin k → ℝ × ℝ) : Ex k Unit :=
  testE (fun p : Fin k × Fin k => p ∈ G.edges ∧ thr k < |(pr p).2 - dn p.1 p.2|)
    (fun p => unitMeasured table G M (Wa.prefixAt (pr p).1) p.1 r)

/-- Stage L2: the exact-deficit marks and their test. -/
noncomputable def stagePref (table : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (r : Fin k) (B : EntranceBank k (Fin k)) (Wa : CakeSlot)
    (wv : Fin k → ℝ) (dn : Fin k → Fin k → ℝ) : Ex k (Fin k × Fin k → ℝ × ℝ) :=
  bindE (okE (runFun (prefStep G B r Wa wv dn))) fun pr =>
    bindE (prefTest table G M r Wa dn pr) fun _ => .pure (.ok pr)

/-- Postcondition of stage L2. -/
def PrefPost (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (G : BipOpenGraph (Fin k) (Fin k)) (r : Fin k) (Wa : CakeSlot) (dn : Fin k → Fin k → ℝ)
    (pr : Fin k × Fin k → ℝ × ℝ) : Prop :=
  ∀ p ∈ G.edges, B.MarkPost W p.1 Wa (dn p.1 p.2) (pr p).1 ∧
    (pr p).2 = B.normVal W r (Wa.prefixAt (pr p).1).toSet ∧ |(pr p).2 - dn p.1 p.2| ≤ thr k

theorem stagePref_spec {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    (Wa : CakeSlot) (wv : Fin k → ℝ) (dn : Fin k → Fin k → ℝ)
    (hwv : ∀ i, wv i = B.normVal W i Wa.toSet)
    (hdn : ∀ p ∈ P.G.edges, 0 ≤ dn p.1 p.2 ∧ dn p.1 p.2 ≤ wv p.1) :
    RWTree.Spec W (PostE (ExitOK W P.G table P.m) (PrefPost W B P.G P.r_ref Wa dn))
      (2 * P.G.numEdges + k * 3) (stagePref table P.G M P.r_ref B Wa wv dn) := by
  classical
  unfold stagePref
  have hread : RWTree.Spec W (fun pr => ∀ p : Fin k × Fin k, p ∈ P.G.edges →
      B.MarkPost W p.1 Wa (dn p.1 p.2) (pr p).1 ∧
        (pr p).2 = B.normVal W P.r_ref (Wa.prefixAt (pr p).1).toSet)
      (2 * P.G.numEdges) (runFun (prefStep P.G B P.r_ref Wa wv dn)) := by
    have h := spec_runFun (V := W)
      (fun (p : Fin k × Fin k) (xv : ℝ × ℝ) => p ∈ P.G.edges →
        B.MarkPost W p.1 Wa (dn p.1 p.2) xv.1 ∧
          xv.2 = B.normVal W P.r_ref (Wa.prefixAt xv.1).toSet)
      (fun p => if p ∈ P.G.edges then 2 else 0) (prefStep P.G B P.r_ref Wa wv dn) ?_
    · rw [sum_ite_le] at h
      have he : (Finset.univ.filter fun p : Fin k × Fin k => p ∈ P.G.edges) = P.G.edges := by
        ext p; simp
      rw [he] at h
      exact h
    · intro p
      unfold prefStep
      split_ifs with hp
      · obtain ⟨h0, h1⟩ := hdn p hp
        refine ((B.spec_markNormTarget W p.1 Wa (hwv p.1) h0 h1).bind
          (q₂ := 1) fun x hx => ?_).mono_budget (by norm_num)
        exact (B.spec_evalNormSlot W P.r_ref _).map fun v hv _ => ⟨hx, hv⟩
      · exact .pure fun h => absurd h hp
  refine spec_bindE (spec_okE hread) fun pr hpr => ?_
  rw [← add_zero (k * 3)]
  refine spec_bindE (spec_testE fun p hp => ?_) fun _ hok => spec_pureE fun p hp => ?_
  · obtain ⟨hp, hgt⟩ := hp
    obtain ⟨hmk, hv⟩ := hpr p hp
    have hsub : (Wa.prefixAt (pr p).1).toSet ⊆ Set.Ioc 0 1 := fun x hx =>
      ⟨lt_of_le_of_lt Wa.hLeft hx.1, hx.2.trans ((Wa.clamp_le_rightEnd _).trans Wa.hRight)⟩
    refine unitMeasured_exitOK C P.m _ hsub p.1 P.r_ref ?_
    rw [hmk.2.2.1, ← hv, abs_sub_comm]
    exact (gapThr_le_thr C.hk).trans hgt.le
  · refine ⟨(hpr p hp).1, (hpr p hp).2, ?_⟩
    have := hok p
    push Not at this
    exact this hp

end LayoutStages


/-! ## Part 6: Signed witnesses and the audit of one row -/

/-- A signed witness: two slots `X ⊆ hostX`, `Y ⊆ hostY` of equal reference value, and the
normalized difference `D` of their values in row `row`. -/
structure Wit (k : ℕ) where
  row : Fin k
  X : CakeSlot
  Y : CakeSlot
  hostX : CakeSlot
  hostY : CakeSlot
  D : ℝ

/-- Validity of a witness (the hosts are disjoint whole slots supplied by the caller). -/
def Wit.Valid {k : ℕ} (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (r : Fin k)
    (w : Wit k) : Prop :=
  w.X.toSet ⊆ w.hostX.toSet ∧ w.Y.toSet ⊆ w.hostY.toSet ∧ Disjoint w.hostX.toSet w.hostY.toSet ∧
    B.normVal W r w.X.toSet = B.normVal W r w.Y.toSet ∧
    w.D = |B.normVal W w.row w.X.toSet - B.normVal W w.row w.Y.toSet|

/-- The empty witness of a row without discrepancy. -/
def emptyWit {k : ℕ} (i : Fin k) (H₁ H₂ : CakeSlot) : Wit k :=
  ⟨i, H₁.prefixAt H₁.leftEnd, H₂.prefixAt H₂.leftEnd, H₁, H₂, 0⟩

lemma prefixAt_left_toSet (H : CakeSlot) : (H.prefixAt H.leftEnd).toSet = ∅ := by
  rw [CakeSlot.toSet_eq_empty_iff]
  simp only [CakeSlot.prefixAt]
  rw [H.clamp_eq_of_mem le_rfl H.hLe]

lemma emptyWit_valid {k : ℕ} (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (r : Fin k)
    (i : Fin k) {H₁ H₂ : CakeSlot} (h : Disjoint H₁.toSet H₂.toSet) :
    (emptyWit i H₁ H₂).Valid W B r := by
  refine ⟨?_, ?_, h, ?_, ?_⟩ <;> simp [emptyWit, prefixAt_left_toSet]

lemma slotSeg_mono {S H : CakeSlot} (h : S.toSet ⊆ H.toSet) :
    (OracleLastStep2c.slotSeg S).toSet ⊆ (OracleLastStep2c.slotSeg H).toSet := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := OracleLastStep2c.mem_slotSeg hx
  have hne : S.leftEnd < S.rightEnd := by
    rcases eq_or_lt_of_le h2 with h | h
    · exact (h3 h).1
    · linarith
  have hSr : S.rightEnd ∈ H.toSet := h ⟨hne, le_rfl⟩
  have hHl : H.leftEnd ≤ S.leftEnd := by
    by_contra hlt
    push Not at hlt
    have hy : min S.rightEnd H.leftEnd ∈ S.toSet := ⟨lt_min hne hlt, min_le_left _ _⟩
    have := (h hy).1
    linarith [min_le_right S.rightEnd H.leftEnd]
  rcases lt_or_eq_of_le (h2.trans hSr.2) with hlt | heq
  · exact OracleLastStep2c.Ico_subset_slotSeg H ⟨hHl.trans h1, hlt⟩
  · have hxS : x = S.rightEnd := le_antisymm h2 (by rw [heq]; exact hSr.2)
    have hS1 := (h3 hxS).2
    have hH1 : H.rightEnd = 1 := by rw [← heq, hxS, hS1]
    have hHlt : H.leftEnd < H.rightEnd := lt_of_le_of_lt hHl (hne.trans_le hSr.2)
    have hrc : (OracleLastStep2c.slotSeg H).rc = true := decide_eq_true ⟨hHlt, hH1⟩
    simp only [ChartSeg.toSet, hrc, ↓reduceIte]
    exact ⟨hHl.trans h1, (le_of_eq heq : x ≤ H.rightEnd)⟩

section Audit

variable {k : ℕ}

/-- The audit of one row: align the two lists of the comparison inside the working slot `Wa`,
separate the pair onto `Wa` and the spare, and read the pair in the row. -/
noncomputable def auditPair (B : EntranceBank k (Fin k)) (r : Fin k) (Wa spare : CakeSlot)
    (i : Fin k) (Lr Rr : List CakeSlot) : RWTree k (Wit k) :=
  (intervalListTest Chart.cake r i (cakeVals B r) (cakeVals B i)
      (Lr.map OracleLastStep2c.slotSeg) (Rr.map OracleLastStep2c.slotSeg)).bind fun LR =>
    (separateSameHostPair Chart.cake r i (cakeVals B r) (cakeVals B i) LR.1 LR.2
        (OracleLastStep2c.slotSeg spare)).bind fun LR' =>
      (B.evalNormSlot i (segSlot LR'.1)).bind fun v₁ =>
        (B.evalNormSlot i (segSlot LR'.2)).map fun v₂ =>
          ⟨i, segSlot LR'.1, segSlot LR'.2, Wa, spare, |v₁ - v₂|⟩

/-- Cost of `auditPair`. -/
def auditCost (t : ℕ) : ℕ := 9 * t + 22

theorem auditPair_spec {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B G table M) (r : Fin k) (Wa spare : CakeSlot)
    (hdisj : Disjoint Wa.toSet spare.toSet)
    (hfit : (W r).val Wa.toSet / 2 ≤ (W r).val spare.toSet)
    (i : Fin k) (Lr Rr : List CakeSlot)
    (hL : ∀ S ∈ Lr, S.toSet ⊆ Wa.toSet) (hR : ∀ S ∈ Rr, S.toSet ⊆ Wa.toSet)
    (hμ : (Rr.map fun S => (W r).val S.toSet).sum ≤ (Lr.map fun S => (W r).val S.toSet).sum)
    (hv : (Lr.map fun S => (W i).val S.toSet).sum < (Rr.map fun S => (W i).val S.toSet).sum) :
    RWTree.Spec W (fun w => w.row = i ∧ w.hostX = Wa ∧ w.hostY = spare ∧ w.Valid W B r ∧
        ((Rr.map fun S => (W i).val S.toSet).sum - (Lr.map fun S => (W i).val S.toSet).sum) /
            B.rawBankVal i / (2 * (6 * ((Lr.length + Rr.length : ℕ) : ℝ) + 4)) ≤ w.D)
      (auditCost (Lr.length + Rr.length)) (auditPair B r Wa spare i Lr Rr) := by
  unfold auditPair auditCost
  have hW := Chart.cake_valid
  have hwr := cakeVals_eq C r
  have hwi := cakeVals_eq C i
  set Ls := Lr.map OracleLastStep2c.slotSeg
  set Rs := Rr.map OracleLastStep2c.slotSeg
  have hLv : ∀ b ∈ Ls, b.Valid := fun b hb => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hb; exact OracleLastStep2c.slotSeg_valid S
  have hRv : ∀ b ∈ Rs, b.Valid := fun b hb => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hb; exact OracleLastStep2c.slotSeg_valid S
  have hμ' : (Rs.map (fun b => (W r).val (Chart.cake.restrict b).toSet)).sum ≤
      (Ls.map (fun b => (W r).val (Chart.cake.restrict b).toSet)).sum := by
    rw [sum_val_cake_slotSeg, sum_val_cake_slotSeg]; exact hμ
  have hv' : (Ls.map (fun b => (W i).val (Chart.cake.restrict b).toSet)).sum <
      (Rs.map (fun b => (W i).val (Chart.cake.restrict b).toSet)).sum := by
    rw [sum_val_cake_slotSeg, sum_val_cake_slotSeg]; exact hv
  have hlen : Ls.length + Rs.length = Lr.length + Rr.length := by simp [Ls, Rs]
  have hA := lemma_A4_part1_list_alignment W Chart.cake hW r i (cakeVals B r) (cakeVals B i)
    Ls Rs hwr hwi hLv hRv hμ' hv'
  dsimp only at hA
  rw [hlen] at hA
  have hbud : 9 * (Lr.length + Rr.length) + 9 + (11 + (1 + 1)) =
      9 * (Lr.length + Rr.length) + 22 := by ring
  rw [← hbud]
  refine hA.bind fun LR hLR => ?_
  obtain ⟨hv1, hv2, -, -, hs1, hs2, -, hd12, hμeq, hgap⟩ := hLR
  have hhost : ∀ {b : ChartSeg}, (∃ b₀ ∈ ChartSeg.empty :: (Ls ++ Rs), b.toSet ⊆ b₀.toSet) →
      b.toSet ⊆ (OracleLastStep2c.slotSeg Wa).toSet := by
    rintro b ⟨b₀, hb₀, hsub⟩
    refine hsub.trans ?_
    rcases List.mem_cons.mp hb₀ with rfl | hmem
    · simp
    · rcases List.mem_append.mp hmem with hm | hm
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hm; exact slotSeg_mono (hL S hS)
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hm; exact slotSeg_mono (hR S hS)
  have hdh : Disjoint (Chart.cake.restrict (OracleLastStep2c.slotSeg Wa)).toSet
      (Chart.cake.restrict (OracleLastStep2c.slotSeg spare)).toSet := by
    rw [cake_restrict_toSet (OracleLastStep2c.slotSeg_valid _),
      cake_restrict_toSet (OracleLastStep2c.slotSeg_valid _)]
    exact OracleLastStep2c.slotSeg_disjoint hdisj
  have hfit' : (W r).val (Chart.cake.restrict (OracleLastStep2c.slotSeg Wa)).toSet / 2 ≤
      (W r).val (Chart.cake.restrict (OracleLastStep2c.slotSeg spare)).toSet := by
    rw [val_cake_slotSeg, val_cake_slotSeg]; exact hfit
  have hSep := lemma_A4_spare_host_separation W Chart.cake hW r i (cakeVals B r) (cakeVals B i)
    LR.1 LR.2 (OracleLastStep2c.slotSeg Wa) (OracleLastStep2c.slotSeg spare) hwr hwi hv1 hv2
    (OracleLastStep2c.slotSeg_valid _) (hhost hs1) (hhost hs2) hd12 hdh hμeq hfit'
  refine hSep.bind fun LR' hLR' => ?_
  obtain ⟨hv1', hv2', hsub1, hsub2, -, hμ', hhalf⟩ := hLR'
  refine (B.spec_evalNormSlot W i _).bind (q₂ := 1) fun v₁ hv₁ => ?_
  refine (B.spec_evalNormSlot W i _).map fun v₂ hv₂ => ?_
  have hraw := C.hpos i
  have hrw : B.rawBankVal i = (W i).val (Set.Ioc 0 1) := C.rawBankVal_eq i
  refine ⟨rfl, rfl, rfl, ⟨segSlot_subset_slot hv1' hsub1, segSlot_subset_slot hv2' hsub2, hdisj,
    ?_, by rw [hv₁, hv₂]⟩, ?_⟩
  · rw [C.normVal_eq, C.normVal_eq, segSlot_val_cake _ hv1', segSlot_val_cake _ hv2', hμ']
  · rw [hv₁, hv₂, C.normVal_eq, C.normVal_eq, segSlot_val_cake _ hv1', segSlot_val_cake _ hv2',
      ← sub_div, abs_div, abs_of_pos hraw, ← hrw]
    set t := Lr.length + Rr.length
    set gapv := (Rr.map fun S => (W i).val S.toSet).sum - (Lr.map fun S => (W i).val S.toSet).sum
    have hden : (0 : ℝ) < 6 * (t : ℝ) + 4 := by positivity
    have hg1 : gapv / (6 * (t : ℝ) + 4) ≤
        |(W i).val (Chart.cake.restrict LR.1).toSet - (W i).val (Chart.cake.restrict LR.2).toSet| := by
      have := hgap
      rw [sum_val_cake_slotSeg, sum_val_cake_slotSeg] at this
      exact this
    have hrawpos : 0 < B.rawBankVal i := B.hRawPos i
    rw [div_div, div_le_div_iff₀ (by positivity) hrawpos]
    have h2 : gapv / (6 * (t : ℝ) + 4) / 2 ≤
        |(W i).val (Chart.cake.restrict LR'.1).toSet - (W i).val (Chart.cake.restrict LR'.2).toSet| :=
      (div_le_div_of_nonneg_right hg1 (by norm_num)).trans hhalf
    set Δ := |(W i).val (Chart.cake.restrict LR'.1).toSet -
      (W i).val (Chart.cake.restrict LR'.2).toSet|
    have h4 : gapv ≤ Δ * (2 * (6 * (t : ℝ) + 4)) := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * (6 * (t : ℝ) + 4))
      rwa [show gapv / (6 * (t : ℝ) + 4) / 2 * (2 * (6 * (t : ℝ) + 4)) = gapv by
        field_simp] at this
    calc gapv * B.rawBankVal i ≤ Δ * (2 * (6 * (t : ℝ) + 4)) * B.rawBankVal i :=
          mul_le_mul_of_nonneg_right h4 hrawpos.le
      _ = Δ * (B.rawBankVal i * (2 * (6 * (t : ℝ) + 4))) := by ring

end Audit


/-! ## Part 7: The working slot of a layout and the audit of its rows -/

section LayoutCore

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- A plan for the working slot: arm owners, debit marks per entry (with their recorded reference
values), the matching, its subsidies and the nominated edges. -/
structure Plan (k m' : ℕ) where
  own : Fin m' × Bool → Fin k
  debL : Fin k → Fin k → List (CakeSlot × ℝ)
  M : Fin k ≃ Fin k
  p : Fin k → ℝ
  desig : Finset (Fin k × Fin k)

/-- The model entry in reference units: minus the marks of the entry. -/
noncomputable def modT (pr : Fin k × Fin k → ℝ × ℝ) (debL : Fin k → Fin k → List (CakeSlot × ℝ))
    (i t : Fin k) : ℝ :=
  -(pr (i, t)).2 - ((debL i t).map Prod.snd).sum

/-- Cut the working slot in the reference measure: supporting subsidies plus an equal share of
the surplus. -/
noncomputable def cutWork (hk : 1 ≤ k) (B : EntranceBank k (Fin k)) (r : Fin k) (F : ℝ)
    (Wa : CakeSlot) (p : Fin k → ℝ) : RWTree k (Fin k → CakeSlot) :=
  cutConsecutiveSubslots r k hk Wa (fun t => LastScale.slotGrant k F p t * B.rawBankVal r)

lemma slotGrant_nonneg' {p : Fin k → ℝ} {F : ℝ} (hk : 1 ≤ k) (hp : ∀ t, 0 ≤ p t)
    (hsum : ∑ t, p t ≤ F) (t : Fin k) : 0 ≤ LastScale.slotGrant k F p t := by
  unfold LastScale.slotGrant
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have := hp t
  have : 0 ≤ (F - ∑ t, p t) / k := div_nonneg (by linarith) (by positivity)
  linarith

lemma sum_slotGrant' {p : Fin k → ℝ} {F : ℝ} (hk : 1 ≤ k) :
    ∑ t, LastScale.slotGrant k F p t = F := by
  unfold LastScale.slotGrant
  have : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem cutWork_spec {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B G table M) (r : Fin k) {F : ℝ} (Wa : CakeSlot) (p : Fin k → ℝ)
    (hWa : B.normVal W r Wa.toSet = F) (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t, p t ≤ F) :
    RWTree.Spec W (fun g => PartOf g Wa ∧ ∀ t, B.normVal W r (g t).toSet =
        LastScale.slotGrant k F p t)
      (k - 1) (cutWork C.hk B r F Wa p) := by
  unfold cutWork
  have hraw := B.hRawPos r
  refine (cutConsecutiveSubslots_spec W r k C.hk Wa _ (fun t => mul_nonneg
    (slotGrant_nonneg' C.hk hp hsum t) hraw.le) ?_).mono_post fun g hg => ?_
  · rw [← Finset.sum_mul, sum_slotGrant' C.hk, ← hWa, ← C.raw_mul_normVal]
  · obtain ⟨hpart, hU, hval⟩ := hg
    refine ⟨partOf_of_consecutive hpart hU, fun t => ?_⟩
    unfold EntranceBank.normVal
    rw [C.hidx, hval, mul_div_cancel_right₀ _ hraw.ne']

/-- Read the working grants at the open incidences. -/
noncomputable def readWork (G : BipOpenGraph (Fin k) (Fin k)) (B : EntranceBank k (Fin k))
    (g : Fin k → CakeSlot) : RWTree k (Fin k × Fin k → ℝ) :=
  runFun fun p => if p ∈ G.edges then B.evalNormSlot p.1 (g p.2) else .pure 0

theorem readWork_spec (W : Fin k → CakeValuation) (G : BipOpenGraph (Fin k) (Fin k))
    (B : EntranceBank k (Fin k)) (g : Fin k → CakeSlot) :
    RWTree.Spec W (fun gv => ∀ p ∈ G.edges, gv p = B.normVal W p.1 (g p.2).toSet)
      G.numEdges (readWork G B g) := by
  classical
  have h := spec_runFun (V := W)
    (fun (p : Fin k × Fin k) v => p ∈ G.edges → v = B.normVal W p.1 (g p.2).toSet)
    (fun p => if p ∈ G.edges then 1 else 0)
    (fun p => if p ∈ G.edges then B.evalNormSlot p.1 (g p.2) else .pure 0) ?_
  · rw [sum_ite_le, one_mul] at h
    have he : (Finset.univ.filter fun p : Fin k × Fin k => p ∈ G.edges) = G.edges := by
      ext p; simp
    rw [he] at h
    exact h.mono_post fun gv hgv p hp => hgv p hp
  · intro p
    split_ifs with hp
    · exact (B.spec_evalNormSlot W p.1 _).mono_post fun v hv _ => hv
    · exact .pure fun h => absurd h hp

/-- The normalized value of an arm, from the recorded foreground readings. -/
def fgv {m' : ℕ} (fgL fgR : Fin m' → Fin k → ℝ) (x : Fin m' × Bool) (i : Fin k) : ℝ :=
  if x.2 then fgL x.1 i else fgR x.1 i

/-- The true table of a layout, row `i` in units of its bank. -/
noncomputable def trueN (table : Fin k → Fin k → ℝ) (B : EntranceBank k (Fin k))
    (S : PreparedStock P) (tOrd : Fin k ≃ Fin k) (d : Fin k) (pv : Fin k × LIdx S → ℝ)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (own : Fin S.numForeground × Bool → Fin k)
    (gv : Fin k × Fin k → ℝ) (i t : Fin k) : ℝ :=
  table i t / B.rawBankVal i +
    ∑ x ∈ Finset.univ.filter (fun x : LIdx S => isFix S x = true ∧ fixOwner S tOrd d x = t),
      pv (i, x) +
    ∑ x ∈ Finset.univ.filter (fun x => own x = t), fgv fgL fgR x i + gv (i, t)

/-- The left list of the comparison of row `i` against `t`: the matched grant, the mark of `t`
and the debit marks of `t`. -/
def listL (g : Fin k → CakeSlot) (Wa : CakeSlot) (pr : Fin k × Fin k → ℝ × ℝ)
    (debL : Fin k → Fin k → List (CakeSlot × ℝ)) (M : Fin k ≃ Fin k) (i t : Fin k) :
    List CakeSlot :=
  g (M i) :: Wa.prefixAt (pr (i, t)).1 :: (debL i t).map Prod.fst

/-- The right list: the grant of `t`, the mark of the matched title and its debit marks. -/
def listR (g : Fin k → CakeSlot) (Wa : CakeSlot) (pr : Fin k × Fin k → ℝ × ℝ)
    (debL : Fin k → Fin k → List (CakeSlot × ℝ)) (M : Fin k ≃ Fin k) (i t : Fin k) :
    List CakeSlot :=
  g t :: Wa.prefixAt (pr (i, M i)).1 :: (debL i (M i)).map Prod.fst

open Classical in
/-- An open rival attaining the row shortfall. -/
noncomputable def worstRival (G : BipOpenGraph (Fin k) (Fin k)) (T : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) (i : Fin k) : Fin k :=
  if h : ∃ t, (i, t) ∈ G.edges ∧ T i t - T i (M i) = G.rowShortfall T M i then h.choose else M i

lemma worstRival_spec {G : BipOpenGraph (Fin k) (Fin k)} {T : Fin k → Fin k → ℝ}
    {M : Fin k ≃ Fin k} {i : Fin k} (hM : (i, M i) ∈ G.edges) :
    (i, worstRival G T M i) ∈ G.edges ∧
      T i (worstRival G T M i) - T i (M i) = G.rowShortfall T M i := by
  classical
  have hex : ∃ t, (i, t) ∈ G.edges ∧ T i t - T i (M i) = G.rowShortfall T M i := by
    have hne : (G.neighbors i).Nonempty := ⟨M i, G.mem_neighbors.mpr hM⟩
    obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_sup' hne (fun l => T i l - T i (M i))
    refine ⟨t, G.mem_neighbors.mp ht, ?_⟩
    simp only [BipOpenGraph.rowShortfall, hne, ↓reduceDIte, heq]
  unfold worstRival
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- Audit every row with a positive shortfall. -/
noncomputable def auditRows (G : BipOpenGraph (Fin k) (Fin k)) (B : EntranceBank k (Fin k))
    (r : Fin k) (Wa spare : CakeSlot) (T : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (Lf Rf : Fin k → Fin k → List CakeSlot) : RWTree k (Fin k → Wit k) :=
  runFun fun i => if 0 < G.rowShortfall T M i then
    auditPair B r Wa spare i (Lf i (worstRival G T M i)) (Rf i (worstRival G T M i))
  else .pure (emptyWit i Wa spare)

theorem auditRows_spec {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k}
    (C : InnerCtx W B G table M₀) (r : Fin k) (Wa spare : CakeSlot)
    (hdisj : Disjoint Wa.toSet spare.toSet)
    (hfit : (W r).val Wa.toSet / 2 ≤ (W r).val spare.toSet)
    (T : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (hMp : G.IsPerfectMatching M)
    (Lf Rf : Fin k → Fin k → List CakeSlot) (len : ℕ)
    (hlen : ∀ i t, t ≠ M i → (Lf i t).length + (Rf i t).length ≤ len)
    (hL : ∀ i t, ∀ S ∈ Lf i t, S.toSet ⊆ Wa.toSet) (hR : ∀ i t, ∀ S ∈ Rf i t, S.toSet ⊆ Wa.toSet)
    (hμ : ∀ i t, (i, t) ∈ G.edges → ((Rf i t).map fun S => (W r).val S.toSet).sum ≤
      ((Lf i t).map fun S => (W r).val S.toSet).sum)
    (hcmp : ∀ i t, (i, t) ∈ G.edges → T i t - T i (M i) ≤
      (((Rf i t).map fun S => (W i).val S.toSet).sum -
        ((Lf i t).map fun S => (W i).val S.toSet).sum) / B.rawBankVal i) :
    RWTree.Spec W (fun wit => ∀ i, (wit i).row = i ∧ (wit i).hostX = Wa ∧ (wit i).hostY = spare ∧
        (wit i).Valid W B r ∧
        G.rowShortfall T M i ≤ (2 * (6 * (len : ℝ) + 4)) * (wit i).D)
      (k * auditCost len) (auditRows G B r Wa spare T M Lf Rf) := by
  classical
  have hs := spec_runFun (V := W)
    (fun i (w : Wit k) => w.row = i ∧ w.hostX = Wa ∧ w.hostY = spare ∧ w.Valid W B r ∧
      G.rowShortfall T M i ≤ (2 * (6 * (len : ℝ) + 4)) * w.D)
    (fun _ => auditCost len)
    (fun i => if 0 < G.rowShortfall T M i then
      auditPair B r Wa spare i (Lf i (worstRival G T M i)) (Rf i (worstRival G T M i))
      else .pure (emptyWit i Wa spare)) ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    exact hs
  intro i
  split_ifs with hpos
  · obtain ⟨hedge, hval⟩ := worstRival_spec (T := T) (hMp i)
    set t := worstRival G T M i
    have htne : t ≠ M i := by
      intro h; rw [h, sub_self] at hval; linarith
    have hraw := B.hRawPos i
    have hgap := hcmp i t hedge
    rw [hval] at hgap
    have hv : ((Lf i t).map fun S => (W i).val S.toSet).sum <
        ((Rf i t).map fun S => (W i).val S.toSet).sum := by
      have := lt_of_lt_of_le hpos hgap
      rw [lt_div_iff₀ hraw, zero_mul] at this
      linarith
    refine ((auditPair_spec C r Wa spare hdisj hfit i (Lf i t) (Rf i t) (hL i t) (hR i t)
      (hμ i t hedge) hv).mono_budget ?_).mono_post fun w hw => ?_
    · unfold auditCost; have := hlen i t htne; omega
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hw
      refine ⟨h1, h2, h3, h4, ?_⟩
      have hlen' : (((Lf i t).length + (Rf i t).length : ℕ) : ℝ) ≤ len := by
        exact_mod_cast hlen i t htne
      have hc1 : (0 : ℝ) < 2 * (6 * (((Lf i t).length + (Rf i t).length : ℕ) : ℝ) + 4) := by
        positivity
      have hD0 : 0 ≤ w.D := by rw [h4.2.2.2.2]; exact abs_nonneg _
      have h6 := (div_le_iff₀ hc1).mp h5
      calc G.rowShortfall T M i ≤ (((Rf i t).map fun S => (W i).val S.toSet).sum -
            ((Lf i t).map fun S => (W i).val S.toSet).sum) / B.rawBankVal i := hgap
        _ ≤ w.D * (2 * (6 * (((Lf i t).length + (Rf i t).length : ℕ) : ℝ) + 4)) := h6
        _ ≤ (2 * (6 * (len : ℝ) + 4)) * w.D := by nlinarith
  · refine .pure ⟨rfl, rfl, rfl, emptyWit_valid W B r i hdisj, ?_⟩
    simp only [emptyWit, mul_zero]
    linarith

end LayoutCore


/-! ## Part 8: A complete layout -/

section Layout

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The data recorded by one layout. -/
structure LayRes (k : ℕ) (S : PreparedStock P) where
  pv : Fin k × LIdx S → ℝ
  pr : Fin k × Fin k → ℝ × ℝ
  pl : Plan k S.numForeground
  g : Fin k → CakeSlot
  gv : Fin k × Fin k → ℝ
  wit : Fin k → Wit k

/-- One layout: test the fixed atoms, mark the exact deficits on the working slot, plan, cut the
working slot, read its grants and audit every row. -/
noncomputable def runLay (hk : 1 ≤ k) (table : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (r : Fin k) (B : EntranceBank k (Fin k)) (S : PreparedStock P)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (F : ℝ) (a : Fin 2) (c₀ : Cuts k)
    (tOrd : Fin k ≃ Fin k) (d : Fin k) (refv : LIdx S → ℝ) (faceN : Fin k → Fin k → ℝ)
    (wv : Fin k → ℝ) (spare : CakeSlot)
    (plan : (Fin k × LIdx S → ℝ) → (Fin k × Fin k → ℝ × ℝ) → Plan k S.numForeground) :
    Ex k (LayRes k S) :=
  bindE (stageFix table G M r B S a c₀ tOrd d refv) fun pv =>
    bindE (stagePref table G M r B (S.specialSlots.slotAt (wIdx a)) wv
        (dTgt G (aN table B S tOrd d pv faceN) wv)) fun pr =>
      okE ((cutWork hk B r F (S.specialSlots.slotAt (wIdx a)) (plan pv pr).p).bind fun g =>
        (readWork G B g).bind fun gv =>
          (auditRows G B r (S.specialSlots.slotAt (wIdx a)) spare
            (trueN table B S tOrd d pv fgL fgR (plan pv pr).own gv) (plan pv pr).M
            (listL g (S.specialSlots.slotAt (wIdx a)) pr (plan pv pr).debL (plan pv pr).M)
            (listR g (S.specialSlots.slotAt (wIdx a)) pr (plan pv pr).debL (plan pv pr).M)).map
            fun wit => ⟨pv, pr, plan pv pr, g, gv, wit⟩)

/-- What a plan must satisfy, given the recorded marks `pr`. -/
structure PlanOK (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (G : BipOpenGraph (Fin k) (Fin k)) (r : Fin k) (S : PreparedStock P) (Wa : CakeSlot)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (faceN : Fin k → Fin k → ℝ) (F σ : ℝ)
    (pr : Fin k × Fin k → ℝ × ℝ) (pl : Plan k S.numForeground) : Prop where
  M_perfect : G.IsPerfectMatching pl.M
  p_nonneg : ∀ t, 0 ≤ pl.p t
  p_sum : ∑ t, pl.p t ≤ F / 8
  supp : ∀ i t, (i, t) ∈ G.edges →
    modT pr pl.debL i t + pl.p t ≤ modT pr pl.debL i (pl.M i) + pl.p (pl.M i)
  deb_sub : ∀ i t, ∀ y ∈ pl.debL i t, y.1.toSet ⊆ Wa.toSet
  deb_r : ∀ i t, ∀ y ∈ pl.debL i t, y.2 = B.normVal W r y.1.toSet
  deb_small : ∀ i t, ∀ y ∈ pl.debL i t, y.2 ≤ thr k
  deb_len1 : ∀ i t, (pl.debL i t).length ≤ 2 * S.numForeground
  deb_len : ∀ i t t', t ≠ t' → (pl.debL i t).length + (pl.debL i t').length ≤ 2 * S.numForeground
  face : ∀ i t, faceN i t - ∑ x ∈ Finset.univ.filter (fun x => pl.own x = t), fgv fgL fgR x i =
    ((pl.debL i t).map fun y => B.normVal W i y.1.toSet).sum
  desig_sub : pl.desig ⊆ G.edges
  desig_slack : ∀ i t, (i, t) ∈ pl.desig →
    modT pr pl.debL i t + pl.p t + σ ≤ modT pr pl.debL i (pl.M i) + pl.p (pl.M i)

lemma sum_map_nonneg_le {L : List (CakeSlot × ℝ)} {c : ℝ} (h0 : ∀ y ∈ L, 0 ≤ y.2)
    (h : ∀ y ∈ L, y.2 ≤ c) : 0 ≤ (L.map Prod.snd).sum ∧ (L.map Prod.snd).sum ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons y L ih =>
      have hy0 := h0 y List.mem_cons_self
      have hyc := h y List.mem_cons_self
      obtain ⟨i1, i2⟩ := ih (fun z hz => h0 z (List.mem_cons_of_mem _ hz))
        (fun z hz => h z (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> nlinarith

/-- **The matched deficit is never clipped.** If it were, the matched mark would be worth about half
the working slot in the reference measure, while the model entry of the row maximum is within the
debit marks of zero, and the subsidies cannot cover that difference. -/
theorem unclipped {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {r : Fin k} {S : PreparedStock P} {Wa : CakeSlot}
    {fgL fgR : Fin S.numForeground → Fin k → ℝ} {faceN : Fin k → Fin k → ℝ} {F σ δ : ℝ}
    {pr : Fin k × Fin k → ℝ × ℝ} {pl : Plan k S.numForeground} {an : Fin k → Fin k → ℝ}
    {wv : Fin k → ℝ}
    (hpl : PlanOK W B G r S Wa fgL fgR faceN F σ pr pl)
    (hpr : PrefPost W B G r Wa (dTgt G an wv) pr)
    (hwv : ∀ i, F - δ ≤ wv i) (hFδ : 0 ≤ F - δ)
    (hnum : (2 * (S.numForeground : ℝ) + 1) * thr k + F / 8 < (F - δ) / 2) (i : Fin k) :
    rowMaxN G an i - an i (pl.M i) ≤ wv i / 2 := by
  by_contra hcl
  push Not at hcl
  have hMi := hpl.M_perfect i
  obtain ⟨t₀, ht₀, hmax⟩ := exists_rowMaxN (f := an) hMi
  have hw0 : 0 ≤ wv i := le_trans hFδ (hwv i)
  -- the mark of the row maximum is empty
  have hd0 : dTgt G an wv i t₀ = 0 := by
    unfold dTgt; rw [hmax, sub_self]; exact min_eq_right (by linarith)
  obtain ⟨hmk0, hv0, -⟩ := hpr (i, t₀) ht₀
  have hx0 := hmk0.2.2.2.1 hd0
  have hpr0 : (pr (i, t₀)).2 = 0 := by
    rw [hv0, hx0, prefixAt_left_toSet, EntranceBank.normVal_empty]
  -- the matched mark is clipped
  have hdM : dTgt G an wv i (pl.M i) = wv i / 2 := by
    unfold dTgt; exact min_eq_left hcl.le
  obtain ⟨-, -, hcloseM⟩ := hpr (i, pl.M i) hMi
  have hprM : wv i / 2 - thr k ≤ (pr (i, pl.M i)).2 := by
    rw [hdM] at hcloseM; linarith [(abs_le.mp hcloseM).1]
  -- the debit marks
  have hdeb0 : ∀ t, 0 ≤ ((pl.debL i t).map Prod.snd).sum ∧
      ((pl.debL i t).map Prod.snd).sum ≤ (pl.debL i t).length * thr k := fun t =>
    sum_map_nonneg_le (fun y hy => by rw [hpl.deb_r i t y hy]; exact B.normVal_nonneg W r _)
      (hpl.deb_small i t)
  have hlen : ((pl.debL i t₀).length : ℝ) ≤ 2 * S.numForeground := by
    exact_mod_cast hpl.deb_len1 i t₀
  have hthr := thr_pos (k := k) (by
    rcases Nat.eq_zero_or_pos k with h | h
    · exact absurd (i.isLt) (by omega)
    · exact h)
  have hsupp := hpl.supp i t₀ ht₀
  have hp0 := hpl.p_nonneg t₀
  have hpM : pl.p (pl.M i) ≤ ∑ t, pl.p t :=
    Finset.single_le_sum (fun t _ => hpl.p_nonneg t) (Finset.mem_univ _)
  have hps := hpl.p_sum
  unfold modT at hsupp
  rw [hpr0] at hsupp
  obtain ⟨-, h1⟩ := hdeb0 t₀
  obtain ⟨h2, -⟩ := hdeb0 (pl.M i)
  have h3 : ((pl.debL i t₀).length : ℝ) * thr k ≤ 2 * S.numForeground * thr k :=
    mul_le_mul_of_nonneg_right hlen hthr.le
  have hw := hwv i
  nlinarith

/-- Postcondition of a layout. -/
structure LayPost (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (G : BipOpenGraph (Fin k) (Fin k)) (r : Fin k) (S : PreparedStock P)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (table : Fin k → Fin k → ℝ) (F σ : ℝ) (a : Fin 2)
    (c₀ : Cuts k) (tOrd : Fin k ≃ Fin k) (d : Fin k) (refv : LIdx S → ℝ)
    (faceN : Fin k → Fin k → ℝ) (wv : Fin k → ℝ) (spare : CakeSlot)
    (planF : (Fin k × LIdx S → ℝ) → (Fin k × Fin k → ℝ × ℝ) → Plan k S.numForeground)
    (res : LayRes k S) : Prop where
  fix : FixPost W B G S a c₀ tOrd d refv res.pv
  pref : PrefPost W B G r (S.specialSlots.slotAt (wIdx a))
    (dTgt G (aN table B S tOrd d res.pv faceN) wv) res.pr
  plan : PlanOK W B G r S (S.specialSlots.slotAt (wIdx a)) fgL fgR faceN F σ res.pr res.pl
  work : PartOf res.g (S.specialSlots.slotAt (wIdx a))
  work_val : ∀ t, B.normVal W r (res.g t).toSet = LastScale.slotGrant k F res.pl.p t
  gv : ∀ p ∈ G.edges, res.gv p = B.normVal W p.1 (res.g p.2).toSet
  wit : ∀ i, (res.wit i).row = i ∧ (res.wit i).hostX = S.specialSlots.slotAt (wIdx a) ∧
    (res.wit i).hostY = spare ∧ (res.wit i).Valid W B r ∧
    G.rowShortfall (trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv) res.pl.M i ≤
      (2 * (6 * ((4 + 2 * S.numForeground : ℕ) : ℝ) + 4)) * (res.wit i).D
  pl_eq : res.pl = planF res.pv res.pr

/-- The two comparison lists of a row. -/
theorem lists_compare {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M₀ : Fin k ≃ Fin k} {G : BipOpenGraph (Fin k) (Fin k)}
    (C : InnerCtx W B G table M₀) {r : Fin k} {S : PreparedStock P}
    {fgL fgR : Fin S.numForeground → Fin k → ℝ} {F σ : ℝ} {a : Fin 2}
    {tOrd : Fin k ≃ Fin k} {d : Fin k} {faceN : Fin k → Fin k → ℝ}
    {wv : Fin k → ℝ} {res : LayRes k S}
    (hpref : PrefPost W B G r (S.specialSlots.slotAt (wIdx a))
      (dTgt G (aN table B S tOrd d res.pv faceN) wv) res.pr)
    (hplan : PlanOK W B G r S (S.specialSlots.slotAt (wIdx a)) fgL fgR faceN F σ res.pr res.pl)
    (hwork_val : ∀ t, B.normVal W r (res.g t).toSet = LastScale.slotGrant k F res.pl.p t)
    (hgv : ∀ p ∈ G.edges, res.gv p = B.normVal W p.1 (res.g p.2).toSet)
    (hclip : ∀ i, rowMaxN G (aN table B S tOrd d res.pv faceN) i -
      aN table B S tOrd d res.pv faceN i (res.pl.M i) ≤ wv i / 2)
    (i t : Fin k) (ht : (i, t) ∈ G.edges) :
    (((listL res.g (S.specialSlots.slotAt (wIdx a)) res.pr res.pl.debL res.pl.M i t).map
        fun S => (W r).val S.toSet).sum -
      ((listR res.g (S.specialSlots.slotAt (wIdx a)) res.pr res.pl.debL res.pl.M i t).map
        fun S => (W r).val S.toSet).sum =
      B.rawBankVal r * ((modT res.pr res.pl.debL i (res.pl.M i) + res.pl.p (res.pl.M i)) -
        (modT res.pr res.pl.debL i t + res.pl.p t))) ∧
    trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv i t -
        trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv i (res.pl.M i) ≤
      (((listR res.g (S.specialSlots.slotAt (wIdx a)) res.pr res.pl.debL res.pl.M i t).map
          fun S => (W i).val S.toSet).sum -
        ((listL res.g (S.specialSlots.slotAt (wIdx a)) res.pr res.pl.debL res.pl.M i t).map
          fun S => (W i).val S.toSet).sum) / B.rawBankVal i := by
  set Wa := S.specialSlots.slotAt (wIdx a)
  set an := aN table B S tOrd d res.pv faceN
  set l := res.pl.M i
  have hl : (i, l) ∈ G.edges := hplan.M_perfect i
  have hrw : ∀ (j : Fin k) (X : CakeSlot), (W j).val X.toSet = B.rawBankVal j * B.normVal W j X.toSet :=
    fun j X => by rw [mul_comm, C.raw_mul_normVal]
  have hsumv : ∀ (j : Fin k) (L : List CakeSlot), (L.map fun S => (W j).val S.toSet).sum =
      B.rawBankVal j * (L.map fun S => B.normVal W j S.toSet).sum := by
    intro j L
    induction L with
    | nil => simp
    | cons X L ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, hrw]; ring
  have hdebr : ∀ t', ((res.pl.debL i t').map Prod.fst).map (fun S => B.normVal W r S.toSet) =
      (res.pl.debL i t').map Prod.snd := by
    intro t'
    rw [List.map_map]
    exact List.map_congr_left fun y hy => (hplan.deb_r i t' y hy).symm
  obtain ⟨-, hvt, hct⟩ := hpref (i, t) ht
  obtain ⟨hmkl, hvl, hcl⟩ := hpref (i, l) hl
  obtain ⟨hmkt, -, -⟩ := hpref (i, t) ht
  constructor
  · rw [hsumv, hsumv]
    simp only [listL, listR, List.map_cons, List.sum_cons, hdebr, hwork_val]
    rw [← hvt, ← hvl]
    unfold modT LastScale.slotGrant
    ring
  · -- the true table through the modeled entries
    have htrue : ∀ t', trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv i t' =
        an i t' - ((res.pl.debL i t').map fun y => B.normVal W i y.1.toSet).sum +
          res.gv (i, t') := by
      intro t'
      have hf := hplan.face i t'
      simp only [trueN, an, aN] at hf ⊢
      linarith
    have hdebi : ∀ t', ((res.pl.debL i t').map Prod.fst).map (fun S => B.normVal W i S.toSet) =
        (res.pl.debL i t').map fun y => B.normVal W i y.1.toSet := fun t' => by
      rw [List.map_map]; rfl
    rw [hsumv, hsumv, mul_comm (B.rawBankVal i), mul_comm (B.rawBankVal i), ← sub_mul,
      mul_div_assoc, div_self (B.hRawPos i).ne', mul_one]
    simp only [listL, listR, List.map_cons, List.sum_cons, hdebi]
    rw [hmkt.2.2.1, hmkl.2.2.1, htrue, htrue, ← hgv (i, t) ht, ← hgv (i, l) hl]
    have h1 : an i t ≤ rowMaxN G an i - dTgt G an wv i t := by
      have := min_le_right (wv i / 2) (rowMaxN G an i - an i t)
      unfold dTgt; linarith
    have h2 : dTgt G an wv i l = rowMaxN G an i - an i l := by
      unfold dTgt; exact min_eq_right (hclip i)
    linarith

end Layout


/-! ## Part 9: Specification of a layout -/

section LayoutSpec

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

lemma slot_sub_unit (S : CakeSlot) : S.toSet ⊆ Set.Ioc 0 1 := fun _ hx =>
  ⟨lt_of_le_of_lt S.hLeft hx.1, hx.2.trans S.hRight⟩

/-- Number of queries of one layout. -/
noncomputable def layCost (G : BipOpenGraph (Fin k) (Fin k)) (S : PreparedStock P)
    (tOrd : Fin k ≃ Fin k) (d : Fin k) : ℕ :=
  fixCount G S tOrd d + 3 * G.numEdges + 7 * k + k * auditCost (4 + 2 * S.numForeground)

theorem runLay_spec {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ) {F σ δ : ℝ} (a : Fin 2)
    (c₀ : Cuts k) (tOrd : Fin k ≃ Fin k) (d : Fin k) (refv : LIdx S → ℝ)
    (faceN : Fin k → Fin k → ℝ) (wv : Fin k → ℝ) (spare : CakeSlot)
    (plan : (Fin k × LIdx S → ℝ) → (Fin k × Fin k → ℝ × ℝ) → Plan k S.numForeground)
    (href : ∀ x, isFix S x = true → B.normVal W P.r_ref (lSlot S a c₀ x).toSet = refv x)
    (hwv : ∀ i, wv i = B.normVal W i (S.specialSlots.slotAt (wIdx a)).toSet)
    (hWa : B.normVal W P.r_ref (S.specialSlots.slotAt (wIdx a)).toSet = F)
    (hdisj : Disjoint (S.specialSlots.slotAt (wIdx a)).toSet spare.toSet)
    (hfit : (W P.r_ref).val (S.specialSlots.slotAt (wIdx a)).toSet / 2 ≤
      (W P.r_ref).val spare.toSet)
    (hwvF : ∀ i, F - δ ≤ wv i) (hFδ : 0 ≤ F - δ)
    (hnum : (2 * (S.numForeground : ℝ) + 1) * thr k + F / 8 < (F - δ) / 2)
    (hplan : ∀ pv pr, FixPost W B P.G S a c₀ tOrd d refv pv →
      PrefPost W B P.G P.r_ref (S.specialSlots.slotAt (wIdx a))
        (dTgt P.G (aN table B S tOrd d pv faceN) wv) pr →
      PlanOK W B P.G P.r_ref S (S.specialSlots.slotAt (wIdx a)) fgL fgR faceN F σ pr (plan pv pr)) :
    RWTree.Spec W (PostE (ExitOK W P.G table P.m)
        (LayPost W B P.G P.r_ref S fgL fgR table F σ a c₀ tOrd d refv faceN wv spare plan))
      (layCost P.G S tOrd d)
      (runLay C.hk table P.G M P.r_ref B S fgL fgR F a c₀ tOrd d refv faceN wv spare plan) := by
  unfold runLay
  set Wa := S.specialSlots.slotAt (wIdx a)
  have hbud' : (fixCount P.G S tOrd d + k * 3) +
      ((2 * P.G.numEdges + k * 3) + ((k - 1) + (P.G.numEdges +
        k * auditCost (4 + 2 * S.numForeground)))) ≤ layCost P.G S tOrd d := by
    unfold layCost; have := C.hk; omega
  refine RWTree.Spec.mono_budget ?_ hbud'
  refine spec_bindE (stageFix_spec C S a c₀ tOrd d refv (fun x => slot_sub_unit _) href)
    fun pv hpv => ?_
  set an := aN table B S tOrd d pv faceN
  have hwv0 : ∀ i, 0 ≤ wv i := fun i => by rw [hwv]; exact B.normVal_nonneg W i _
  refine spec_bindE (stagePref_spec C Wa wv (dTgt P.G an wv) hwv
    fun p hp => ⟨dTgt_nonneg hp (hwv0 p.1), dTgt_le (hwv0 p.1)⟩) fun pr hpr => ?_
  have hpl := hplan pv pr hpv hpr
  set pl := plan pv pr
  have hF0 : 0 ≤ F := by
    have := Finset.sum_nonneg (fun t (_ : t ∈ Finset.univ) => hpl.p_nonneg t)
    linarith [hpl.p_sum]
  refine spec_okE ((cutWork_spec C P.r_ref Wa pl.p hWa hpl.p_nonneg
    (hpl.p_sum.trans (by linarith))).bind fun g hg => ?_)
  refine (readWork_spec W P.G B g).bind fun gv hgv => ?_
  have hclip := unclipped hpl hpr hwvF hFδ hnum
  have hcmp := fun i t ht => lists_compare (res := ⟨pv, pr, pl, g, gv, fun i => emptyWit i Wa spare⟩)
    C hpr hpl hg.2 hgv hclip i t ht
  refine (auditRows_spec C P.r_ref Wa spare hdisj hfit
    (trueN table B S tOrd d pv fgL fgR pl.own gv) pl.M hpl.M_perfect
    (listL g Wa pr pl.debL pl.M) (listR g Wa pr pl.debL pl.M) (4 + 2 * S.numForeground)
    ?_ ?_ ?_ ?_ (fun i t ht => (hcmp i t ht).2)).map fun wit hwit =>
    ⟨hpv, hpr, hpl, hg.1, hg.2, hgv, hwit, rfl⟩
  · intro i t htne
    simp only [listL, listR, List.length_cons, List.length_map]
    have := hpl.deb_len i t (pl.M i) htne
    omega
  · intro i t X hX
    simp only [listL, List.mem_cons, List.mem_map] at hX
    rcases hX with rfl | rfl | ⟨y, hy, rfl⟩
    · exact hg.1.sub _
    · exact Wa.prefixAt_subset _
    · exact hpl.deb_sub i t y hy
  · intro i t X hX
    simp only [listR, List.mem_cons, List.mem_map] at hX
    rcases hX with rfl | rfl | ⟨y, hy, rfl⟩
    · exact hg.1.sub _
    · exact Wa.prefixAt_subset _
    · exact hpl.deb_sub i _ y hy
  · intro i t ht
    have h1 := (hcmp i t ht).1
    have h2 := hpl.supp i t ht
    have h3 := B.hRawPos P.r_ref
    have h4 : 0 ≤ B.rawBankVal P.r_ref * ((modT pr pl.debL i (pl.M i) + pl.p (pl.M i)) -
        (modT pr pl.debL i t + pl.p t)) := mul_nonneg h3.le (by linarith)
    linarith

/-! ### The holdings of a layout -/

/-- Physical validity of holdings covering `outside`. -/
def LayoutValid {k : ℕ} (outside : Set ℝ) (hold : Fin k → List CakeSlot) : Prop :=
  (∀ t, SlotsDisjoint (hold t)) ∧
  (Pairwise fun t₁ t₂ : Fin k => Disjoint (slotListSet (hold t₁)) (slotListSet (hold t₂))) ∧
  (⋃ t, slotListSet (hold t)) = outside

/-- The cuts of a completed layout. -/
def layCuts (c₀ : Cuts k) (g : Fin k → CakeSlot) : Cuts k := ⟨c₀.baseG, c₀.shellG, g⟩

/-- The recorded value of an atom in row `i`: fixed atoms from the readings, working grants from
their readings, arms from the foreground readings. -/
noncomputable def atomVal (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (pv : Fin k × LIdx S → ℝ) (gv : Fin k × Fin k → ℝ) (i : Fin k) : LIdx S → ℝ :=
  Sum.elim (fun t => pv (i, .inl t)) (Sum.elim (fun t => pv (i, .inr (.inl t)))
    (Sum.elim (fun t => gv (i, t)) (Sum.elim (fun jb => pv (i, .inr (.inr (.inr (.inl jb)))))
      (Sum.elim (fun j => pv (i, .inr (.inr (.inr (.inr (.inl j))))))
        (Sum.elim (fun j => pv (i, .inr (.inr (.inr (.inr (.inr (.inl j)))))))
          (fun x => fgv fgL fgR x i))))))

/-- The arm part of a function on atoms. -/
def armPart (S : PreparedStock P) (own : Fin S.numForeground × Bool → Fin k) (t : Fin k)
    (f : LIdx S → ℝ) : LIdx S → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
      (fun y => if own y = t then f (.inr (.inr (.inr (.inr (.inr (.inr y)))))) else 0))))))

/-- The working-grant part of a function on atoms. -/
def workPart (S : PreparedStock P) (t : Fin k) (f : LIdx S → ℝ) : LIdx S → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim
    (fun t' => if t' = t then f (.inr (.inr (.inl t'))) else 0) (fun _ => 0)))

lemma sum_lOwner_split (S : PreparedStock P) (tOrd : Fin k ≃ Fin k) (d : Fin k)
    (own : Fin S.numForeground × Bool → Fin k) (f : LIdx S → ℝ) (t : Fin k) :
    ∑ x ∈ Finset.univ.filter (fun x => lOwner S tOrd d own x = t), f x =
      ∑ x ∈ Finset.univ.filter (fun x : LIdx S => isFix S x = true ∧ fixOwner S tOrd d x = t),
        f x + f (.inr (.inr (.inl t))) +
      ∑ x ∈ Finset.univ.filter (fun x => own x = t), f (.inr (.inr (.inr (.inr (.inr (.inr x)))))) := by
  have hpt : ∀ x : LIdx S, (if lOwner S tOrd d own x = t then f x else 0) =
      (if isFix S x = true ∧ fixOwner S tOrd d x = t then f x else 0) +
      workPart S t f x + armPart S own t f x := by
    intro x
    rcases x with t' | t' | t' | jb | j | j | y <;>
      simp only [lOwner, fixOwner, isFix, armPart, workPart, Sum.elim_inl, Sum.elim_inr, id_eq,
        true_and, Bool.false_eq_true, false_and, ↓reduceIte, add_zero, zero_add]
    all_goals rfl
  have hw : ∑ x, workPart S t f x = f (.inr (.inr (.inl t))) := by
    simp only [workPart, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero,
      zero_add, add_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have ha : ∑ x, armPart S own t f x =
      ∑ y, if own y = t then f (.inr (.inr (.inr (.inr (.inr (.inr y)))))) else 0 := by
    simp only [armPart, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero,
      zero_add]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, Finset.sum_add_distrib, hw, ha]

lemma trueN_eq_atomVal (table : Fin k → Fin k → ℝ) (B : EntranceBank k (Fin k))
    (S : PreparedStock P) (tOrd : Fin k ≃ Fin k) (d : Fin k) (pv : Fin k × LIdx S → ℝ)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (own : Fin S.numForeground × Bool → Fin k)
    (gv : Fin k × Fin k → ℝ) (i t : Fin k) :
    trueN table B S tOrd d pv fgL fgR own gv i t = table i t / B.rawBankVal i +
      ∑ x ∈ Finset.univ.filter (fun x => lOwner S tOrd d own x = t),
        atomVal S fgL fgR pv gv i x := by
  rw [sum_lOwner_split]
  unfold trueN
  have hfix : ∑ x ∈ Finset.univ.filter (fun x : LIdx S => isFix S x = true ∧
      fixOwner S tOrd d x = t), atomVal S fgL fgR pv gv i x =
      ∑ x ∈ Finset.univ.filter (fun x : LIdx S => isFix S x = true ∧
        fixOwner S tOrd d x = t), pv (i, x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hfx := (Finset.mem_filter.mp hx).2.1
    rcases x with t' | t' | t' | jb | j | j | x <;> simp_all [atomVal, isFix]
  rw [hfix]
  simp only [atomVal, Sum.elim_inl, Sum.elim_inr]
  ring

/-- The open-edge readings of a layout in raw units. -/
noncomputable def layObs (table : Fin k → Fin k → ℝ) (B : EntranceBank k (Fin k))
    (S : PreparedStock P) (tOrd : Fin k ≃ Fin k) (d : Fin k) (res : LayRes k S)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (i t : Fin k) : ℝ :=
  B.rawBankVal i * (trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv i t -
    table i t / B.rawBankVal i)

theorem lay_facts {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    {S : PreparedStock P} (hS : PreparedStockValid B W P S)
    {fgL fgR : Fin S.numForeground → Fin k → ℝ} (hfg : FgRead B W S fgL fgR) {F σ : ℝ}
    {a : Fin 2} {c₀ : Cuts k} {tOrd : Fin k ≃ Fin k} {d : Fin k} {refv : LIdx S → ℝ}
    {faceN : Fin k → Fin k → ℝ} {wv : Fin k → ℝ} {spare : CakeSlot}
    {planF : (Fin k × LIdx S → ℝ) → (Fin k × Fin k → ℝ × ℝ) → Plan k S.numForeground}
    {res : LayRes k S}
    (h : LayPost W B P.G P.r_ref S fgL fgR table F σ a c₀ tOrd d refv faceN wv spare planF res)
    (hbase : PartOf c₀.baseG S.baseRemainder)
    (hshell : PartOf c₀.shellG (S.specialSlots.slotAt (tIdx a))) :
    CutsOK S a (layCuts c₀ res.g) ∧
    LayoutValid (Set.Ioc 0 1 \ S.C0.toSet)
      (layHold S a (layCuts c₀ res.g) tOrd d res.pl.own) ∧
    (∀ i t, (i, t) ∈ P.G.edges → layObs table B S tOrd d res fgL fgR i t =
      (W i).val (slotListSet (layHold S a (layCuts c₀ res.g) tOrd d res.pl.own t))) ∧
    (∀ i, P.G.rowShortfall (fun i' t => table i' t + layObs table B S tOrd d res fgL fgR i' t)
        res.pl.M i ≤
      B.rawBankVal i * ((2 * (6 * ((4 + 2 * S.numForeground : ℕ) : ℝ) + 4)) * (res.wit i).D)) := by
  have hc : CutsOK S a (layCuts c₀ res.g) := ⟨hbase, hshell, h.work⟩
  have hbank : B.bank = unitSlot := C.hbank
  have hpv := layout_piecesValid hS hbank hc
  refine ⟨hc, ⟨ownedHold_disj hpv _, ownedHold_cross hpv _, ownedHold_cover hpv _⟩, ?_, ?_⟩
  · intro i t hit
    unfold layHold
    rw [val_ownedHold hpv, slotListSet_nil, CakeValuation.val_empty, zero_add]
    unfold layObs
    rw [trueN_eq_atomVal, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hown := (Finset.mem_filter.mp hx).2
    rw [slotListSet_singleton, ← C.raw_mul_normVal, mul_comm]
    congr 1
    rcases x with t' | t' | t' | jb | j | j | x
    · have := (h.fix i (.inl t') rfl (by rw [← lOwner_of_fix rfl res.pl.own, hown]; exact hit)).1
      simpa [atomVal, lSlot, layCuts] using this
    · have := (h.fix i (.inr (.inl t')) rfl (by rw [← lOwner_of_fix rfl res.pl.own, hown]; exact hit)).1
      simpa [atomVal, lSlot, layCuts] using this
    · simp only [lOwner, Sum.elim_inl, Sum.elim_inr, id] at hown
      subst hown
      simp only [atomVal, lSlot, layCuts, Sum.elim_inl, Sum.elim_inr]
      exact h.gv (i, t') hit
    · have := (h.fix i (.inr (.inr (.inr (.inl jb)))) rfl
        (by rw [← lOwner_of_fix rfl res.pl.own, hown]; exact hit)).1
      simpa [atomVal, lSlot, layCuts] using this
    · have := (h.fix i (.inr (.inr (.inr (.inr (.inl j))))) rfl
        (by rw [← lOwner_of_fix rfl res.pl.own, hown]; exact hit)).1
      simpa [atomVal, lSlot, layCuts] using this
    · have := (h.fix i (.inr (.inr (.inr (.inr (.inr (.inl j)))))) rfl
        (by rw [← lOwner_of_fix rfl res.pl.own, hown]; exact hit)).1
      simpa [atomVal, lSlot, layCuts] using this
    · simp only [atomVal, lSlot, layCuts, Sum.elim_inr, fgv, armSlot]
      split_ifs
      · exact (hfg x.1 i).1
      · exact (hfg x.1 i).2
  · intro i
    have hraw := B.hRawPos i
    have hM := h.plan.M_perfect i
    have hs := (h.wit i).2.2.2.2
    have hsc := rowShortfall_scale (G := P.G)
      (X := trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv)
      (Y := fun i' t => table i' t + layObs table B S tOrd d res fgL fgR i' t)
      (c := fun i' => 1 / B.rawBankVal i') (M := res.pl.M) (a := i) (by positivity) hM
      (fun t => by
        unfold layObs
        field_simp
        ring)
    rw [div_div_eq_mul_div, div_one] at hsc
    calc _ ≤ P.G.rowShortfall (trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv)
          res.pl.M i * B.rawBankVal i := hsc
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs hraw.le

end LayoutSpec


/-! ## Part 10: The shared cuts, the entrance bound and the plain plan -/

section Shared

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- Reference value of the fixed atoms of title `t` other than its base grant, plus its arms at `F`
each. -/
noncomputable def rOther (S : PreparedStock P) (F : ℝ) (d : Fin k) (nArm : Fin k → ℕ)
    (compR : Fin (compList S).length → ℝ) (t : Fin k) : ℝ :=
  F / k + 2 * F + nArm t * F + (if t = d then 6 * F + ∑ j, compR j else 0)

/-- The common reference value of every title before the working slot. -/
noncomputable def baseLevel (S : PreparedStock P) (F baseRef : ℝ) (d : Fin k) (nArm : Fin k → ℕ)
    (compR : Fin (compList S).length → ℝ) : ℝ :=
  (baseRef + ∑ t, rOther S F d nArm compR t) / k

/-- The reference value of the base grant of `t`. -/
noncomputable def baseTgt (S : PreparedStock P) (F baseRef : ℝ) (d : Fin k) (nArm : Fin k → ℕ)
    (compR : Fin (compList S).length → ℝ) (t : Fin k) : ℝ :=
  baseLevel S F baseRef d nArm compR - rOther S F d nArm compR t

/-- Reference values of the atoms (`0` for the working grants and the arms). -/
noncomputable def refvOf (S : PreparedStock P) (F : ℝ) (bt : Fin k → ℝ)
    (compR : Fin (compList S).length → ℝ) : LIdx S → ℝ :=
  Sum.elim bt (Sum.elim (fun _ => F / k) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => F)
    (Sum.elim (fun _ => F) (Sum.elim compR (fun _ => 0))))))

/-- The results of the shared stage. -/
structure SharedRes (k : ℕ) (S : PreparedStock P) where
  compR : Fin (compList S).length → ℝ
  baseG : Fin k → CakeSlot
  shell : Fin 2 → Fin k → CakeSlot

/-- The shared stage: read the complement pieces in the reference measure, cut the base remainder
to the base targets and the two shells into `k` grants of value `F / k`. -/
noncomputable def runShared (hk : 1 ≤ k) (B : EntranceBank k (Fin k)) (r : Fin k)
    (S : PreparedStock P) (F baseRef : ℝ) (d : Fin k) (nArm : Fin k → ℕ) :
    RWTree k (SharedRes k S) :=
  (runFun fun j : Fin (compList S).length => B.evalNormSlot r ((compList S).get j)).bind
    fun compR =>
      (cutConsecutiveSubslots r k hk S.baseRemainder
          (fun t => baseTgt S F baseRef d nArm compR t * B.rawBankVal r)).bind fun baseG =>
        (cutConsecutiveSubslots r k hk (S.specialSlots.slotAt (tIdx 0))
            (fun _ => F / k * B.rawBankVal r)).bind fun sh0 =>
          (cutConsecutiveSubslots r k hk (S.specialSlots.slotAt (tIdx 1))
              (fun _ => F / k * B.rawBankVal r)).map fun sh1 =>
            ⟨compR, baseG, fun a => if a = 0 then sh0 else sh1⟩

/-- Postcondition of the shared stage. -/
structure SharedPost (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (r : Fin k)
    (S : PreparedStock P) (F baseRef : ℝ) (d : Fin k) (nArm : Fin k → ℕ) (hk : 1 ≤ k)
    (sh : SharedRes k S) : Prop where
  comp : ∀ j, sh.compR j = B.normVal W r ((compList S).get j).toSet
  base : PartOf sh.baseG S.baseRemainder
  base_val : ∀ t, B.normVal W r (sh.baseG t).toSet = baseTgt S F baseRef d nArm sh.compR t
  shell : ∀ a, PartOf (sh.shell a) (S.specialSlots.slotAt (tIdx a))
  shell_cons : ∀ a, IsConsecutiveShellPartition hk (S.specialSlots.slotAt (tIdx a)) (sh.shell a)
  shell_val : ∀ a t, B.normVal W r (sh.shell a t).toSet = F / k

lemma normVal_of_raw {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B G table M) {r : Fin k} {X : CakeSlot} {v : ℝ}
    (h : (W r).val X.toSet = v * B.rawBankVal r) : B.normVal W r X.toSet = v := by
  unfold EntranceBank.normVal
  rw [C.hidx, h, mul_div_cancel_right₀ _ (B.hRawPos r).ne']

lemma sum_compR_le {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (r : Fin k)
    (compR : Fin (compList S).length → ℝ)
    (h : ∀ j, compR j = B.normVal W r ((compList S).get j).toSet) :
    ∑ j, compR j ≤ 1 - B.normVal W r S.baseRemainder.toSet := by
  obtain ⟨-, -, hpw, hdisj, -⟩ := compList_spec hS C.hbank
  have hsum : ∑ j, compR j = B.normVal W r (slotListSet (compList S)) := by
    simp_rw [h]
    unfold EntranceBank.normVal
    rw [← Finset.sum_div, val_slotListSet_eq_sum _ _ hpw]
    congr 1
    rw [← Fin.sum_univ_fun_getElem]
    rfl
  have hbsub : S.baseRemainder.toSet ⊆ slotListSet (activeList S) := by
    rw [slotListSet_activeList]
    exact Set.subset_iUnion (fun a => (aSlot S a).toSet) (.inr (.inl ()))
  have hd : Disjoint (slotListSet (compList S)) S.baseRemainder.toSet := hdisj.mono_right hbsub
  have hsub : slotListSet (compList S) ∪ S.baseRemainder.toSet ⊆ B.bank.toSet := by
    rw [C.hbank]
    refine Set.union_subset (fun x hx => ?_) ?_
    · exact slotListSet_subset_Ioc _ hx
    · exact slot_sub_unit _
  have h1 := B.normVal_mono W r hsub
  rw [B.normVal_union_disjoint W r hd S.baseRemainder.measurableSet, B.normVal_bank C.hB] at h1
  linarith

theorem runShared_spec {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) (d : Fin k) (nArm : Fin k → ℕ)
    (hnArm : ∀ t, nArm t ≤ 2 * S.numForeground)
    (hTC : ((P.totalCutCount : ℝ) + 2 * S.numForeground + 9) * P.F ≤
      (1 - (P.totalCutCount : ℝ) * P.F) / k) :
    RWTree.Spec W (SharedPost W B P.r_ref S P.F (1 - (P.totalCutCount : ℝ) * P.F) d nArm C.hk)
      ((compList S).length + 3 * (k - 1))
      (runShared C.hk B P.r_ref S P.F (1 - (P.totalCutCount : ℝ) * P.F) d nArm) := by
  classical
  unfold runShared
  have hk := C.hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hraw := B.hRawPos P.r_ref
  have hF := P.hF_pos
  obtain ⟨f8, -, hf8⟩ := special_eq_pub hS
  have hTval : ∀ a, B.normVal W P.r_ref (S.specialSlots.slotAt (tIdx a)).toSet = P.F := fun a => by
    rw [hf8]; exact hS.hPubRef _
  have hread := spec_runFun (V := W)
    (fun j v => v = B.normVal W P.r_ref ((compList S).get j).toSet) (fun _ => 1)
    (fun j : Fin (compList S).length => B.evalNormSlot P.r_ref ((compList S).get j))
    (fun j => B.spec_evalNormSlot W _ _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hread
  have hbud : (compList S).length + ((k - 1) + ((k - 1) + (k - 1))) =
      (compList S).length + 3 * (k - 1) := by ring
  rw [← hbud]
  refine hread.bind fun compR hcomp => ?_
  set baseRef := 1 - (P.totalCutCount : ℝ) * P.F
  -- the base targets
  have hcs := sum_compR_le C hS P.r_ref compR hcomp
  rw [hS.hBaseRemRef] at hcs
  have hcs0 : 0 ≤ ∑ j, compR j := Finset.sum_nonneg fun j _ => by
    rw [hcomp]; exact B.normVal_nonneg W _ _
  have hrO : ∀ t, 0 ≤ rOther S P.F d nArm compR t ∧
      rOther S P.F d nArm compR t ≤ ((P.totalCutCount : ℝ) + 2 * S.numForeground + 9) * P.F := by
    intro t
    have hn : (nArm t : ℝ) ≤ 2 * S.numForeground := by exact_mod_cast hnArm t
    have hFk : P.F / k ≤ P.F := div_le_self hF.le (by exact_mod_cast hk)
    unfold rOther
    constructor
    · have : 0 ≤ (if t = d then 6 * P.F + ∑ j, compR j else 0) := by
        split_ifs <;> positivity
      positivity
    · split_ifs
      · nlinarith
      · nlinarith
  have hbt0 : ∀ t, 0 ≤ baseTgt S P.F baseRef d nArm compR t := by
    intro t
    unfold baseTgt baseLevel
    have hsum0 : 0 ≤ ∑ t', rOther S P.F d nArm compR t' := Finset.sum_nonneg fun t' _ => (hrO t').1
    have hbr : 0 ≤ baseRef := by
      have := hTC; have h9 : 0 ≤ ((P.totalCutCount : ℝ) + 2 * S.numForeground + 9) * P.F := by
        positivity
      have := (div_nonneg_iff.mp (h9.trans hTC)).elim (fun h => h.1) (fun h => by linarith [h.2])
      exact this
    rw [le_sub_iff_add_le, zero_add, le_div_iff₀ hkpos]
    have h1 := (hrO t).2
    have h2 : rOther S P.F d nArm compR t ≤ baseRef / k := h1.trans hTC
    have h3 : rOther S P.F d nArm compR t ≤ ∑ t', rOther S P.F d nArm compR t' :=
      Finset.single_le_sum (fun t' _ => (hrO t').1) (Finset.mem_univ t)
    rw [le_div_iff₀ hkpos] at h2
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hbsum : ∑ t, baseTgt S P.F baseRef d nArm compR t * B.rawBankVal P.r_ref =
      (W P.r_ref).val S.baseRemainder.toSet := by
    rw [← Finset.sum_mul, ← C.raw_mul_normVal, hS.hBaseRemRef]
    unfold baseTgt baseLevel
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  refine (cutConsecutiveSubslots_spec W P.r_ref k hk S.baseRemainder _
    (fun t => mul_nonneg (hbt0 t) hraw.le) hbsum).bind fun baseG hbase => ?_
  have hssum : ∀ a, ∑ _t : Fin k, P.F / k * B.rawBankVal P.r_ref =
      (W P.r_ref).val (S.specialSlots.slotAt (tIdx a)).toSet := fun a => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← C.raw_mul_normVal,
      hTval]
    field_simp
  have hsh0 := cutConsecutiveSubslots_spec W P.r_ref k hk (S.specialSlots.slotAt (tIdx 0)) _
    (fun _ => by positivity) (hssum 0)
  have hsh1 := cutConsecutiveSubslots_spec W P.r_ref k hk (S.specialSlots.slotAt (tIdx 1)) _
    (fun _ => by positivity) (hssum 1)
  refine hsh0.bind fun sh0 h0 => hsh1.map fun sh1 h1 => ?_
  obtain ⟨hb1, hb2, hb3⟩ := hbase
  obtain ⟨h01, h02, h03⟩ := h0
  obtain ⟨h11, h12, h13⟩ := h1
  have hsh : ∀ a : Fin 2, IsConsecutiveShellPartition hk (S.specialSlots.slotAt (tIdx a))
      (if a = 0 then sh0 else sh1) ∧
      (⋃ t, ((if a = 0 then sh0 else sh1) t).toSet) = (S.specialSlots.slotAt (tIdx a)).toSet ∧
      ∀ t, (W P.r_ref).val ((if a = 0 then sh0 else sh1) t).toSet = P.F / k * B.rawBankVal P.r_ref := by
    intro a
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]; exact ⟨h01, h02, h03⟩
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; exact ⟨h11, h12, h13⟩
  exact ⟨hcomp, partOf_of_consecutive hb1 hb2, fun t => normVal_of_raw C (hb3 t),
    fun a => partOf_of_consecutive (hsh a).1 (hsh a).2.1, fun a => (hsh a).1,
    fun a t => normVal_of_raw C ((hsh a).2.2 t)⟩

end Shared


/-! ## Part 11: Reference values, the entrance bound and the plain plan -/

section PlainPlan

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The sum of a function over the fixed atoms of title `t`. -/
lemma sum_fix_owner (S : PreparedStock P) (tOrd : Fin k ≃ Fin k) (d : Fin k) (f : LIdx S → ℝ)
    (t : Fin k) :
    ∑ x ∈ Finset.univ.filter (fun x : LIdx S => isFix S x = true ∧ fixOwner S tOrd d x = t), f x =
      f (.inl t) + f (.inr (.inl (tOrd.symm t))) + f (.inr (.inr (.inr (.inl (t, 0))))) +
        f (.inr (.inr (.inr (.inl (t, 1))))) +
        (if d = t then (∑ j, f (.inr (.inr (.inr (.inr (.inl j)))))) +
          ∑ j, f (.inr (.inr (.inr (.inr (.inr (.inl j)))))) else 0) := by
  rw [Finset.sum_filter]
  simp only [Fintype.sum_sum_type, isFix, fixOwner, lOwner, Sum.elim_inl, Sum.elim_inr, id_eq,
    true_and, Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero,
    Finset.sum_ite_eq', Finset.mem_univ, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hs : (∑ x : Fin k, if tOrd x = t then f (Sum.inr (Sum.inl x)) else 0) =
      f (Sum.inr (Sum.inl (tOrd.symm t))) := by
    rw [← Equiv.sum_comp tOrd.symm]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_ite_eq']
    simp
  rw [hs]
  have hb : (∑ x : Fin k, ((if x = t then f (Sum.inr (Sum.inr (Sum.inr (Sum.inl (x, 0))))) else 0) +
      if x = t then f (Sum.inr (Sum.inr (Sum.inr (Sum.inl (x, 1))))) else 0)) =
      f (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, 0))))) +
        f (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, 1))))) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  rw [hb]
  by_cases hdt : d = t
  · simp only [hdt, ↓reduceIte]
    ring
  · simp only [hdt, ↓reduceIte, Finset.sum_const_zero, add_zero]
    ring

lemma card_fix_owner (S : PreparedStock P) (tOrd : Fin k ≃ Fin k) (d : Fin k) (t : Fin k) :
    ((Finset.univ.filter (fun x : LIdx S => isFix S x = true ∧ fixOwner S tOrd d x = t)).card : ℝ)
      = 4 + (if d = t then 6 + ((compList S).length : ℝ) else 0) := by
  have h := sum_fix_owner S tOrd d (fun _ => 1) t
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The reference values of the fixed atoms of layout `a` are correct. -/
theorem refv_correct {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {S : PreparedStock P} (hS : PreparedStockValid B W P S) {F baseRef : ℝ} {d : Fin k}
    {nArm : Fin k → ℕ} {hk : 1 ≤ k} {sh : SharedRes k S}
    (hsh : SharedPost W B P.r_ref S F baseRef d nArm hk sh) (hFeq : F = P.F) (a : Fin 2)
    (x : LIdx S) (hx : isFix S x = true) :
    B.normVal W P.r_ref (lSlot S a ⟨sh.baseG, sh.shell a, fun _ => S.specialSlots.slotAt (wIdx a)⟩
      x).toSet = refvOf S F (baseTgt S F baseRef d nArm sh.compR) sh.compR x := by
  obtain ⟨f8, -, hf8⟩ := special_eq_pub hS
  rcases x with t | t | t | jb | j | j | y <;>
    simp only [isFix, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true] at hx <;>
    simp only [lSlot, refvOf, Sum.elim_inl, Sum.elim_inr]
  · exact hsh.base_val t
  · exact hsh.shell_val a t
  · rw [hS.hHomeRef jb, hFeq]
  · rw [hf8, hS.hPubRef, hFeq]
  · exact (hsh.comp j).symm

/-- The fixed atoms and the arms of every title have the same reference value. -/
theorem refv_level {S : PreparedStock P} (tOrd : Fin k ≃ Fin k) (d : Fin k) {F baseRef : ℝ}
    (nArm : Fin k → ℕ) (compR : Fin (compList S).length → ℝ) (t : Fin k) :
    ∑ x ∈ Finset.univ.filter (fun x : LIdx S => isFix S x = true ∧ fixOwner S tOrd d x = t),
        refvOf S F (baseTgt S F baseRef d nArm compR) compR x + nArm t * F =
      baseLevel S F baseRef d nArm compR := by
  rw [sum_fix_owner]
  simp only [refvOf, Sum.elim_inl, Sum.elim_inr]
  unfold baseTgt rOther
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hdt : d = t
  · subst hdt; simp only [↓reduceIte]; push_cast; ring
  · have : t ≠ d := fun h => hdt h.symm
    simp only [hdt, this, ↓reduceIte]; ring

/-- **The entrance bound.** Before the working slot, every modeled entry of a row is within the
entrance shortfall and the reading tolerances of its matched entry. -/
theorem aN_entrance {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    {S : PreparedStock P} {a : Fin 2} {c₀ : Cuts k} {tOrd : Fin k ≃ Fin k} {d : Fin k}
    {refv : LIdx S → ℝ} {pv : Fin k × LIdx S → ℝ} (hpv : FixPost W B P.G S a c₀ tOrd d refv pv)
    {F β fdev : ℝ} {nArm : Fin k → ℕ} {faceN : Fin k → Fin k → ℝ}
    (hlev : ∀ t, ∑ x ∈ Finset.univ.filter (fun x : LIdx S => isFix S x = true ∧
      fixOwner S tOrd d x = t), refv x + nArm t * F = β)
    (hface : ∀ i t, |faceN i t - nArm t * F| ≤ fdev) (i : Fin k) :
    rowMaxN P.G (aN table B S tOrd d pv faceN) i - aN table B S tOrd d pv faceN i (M i) ≤
      tau_0_tol 35 k + 2 * ((10 + (compList S).length) * thr k + fdev) := by
  have hMi := C.hM i
  obtain ⟨t, ht, hmax⟩ := exists_rowMaxN (f := aN table B S tOrd d pv faceN) hMi
  rw [← hmax]
  have hraw := B.hRawPos i
  have hthr : 0 ≤ thr k := (thr_pos C.hk).le
  -- the readings of the fixed atoms of an open title are within `thr` of the reference
  have hfix : ∀ t', (i, t') ∈ P.G.edges →
      |∑ x ∈ Finset.univ.filter (fun x : LIdx S => isFix S x = true ∧ fixOwner S tOrd d x = t'),
          pv (i, x) -
        ∑ x ∈ Finset.univ.filter (fun x : LIdx S => isFix S x = true ∧ fixOwner S tOrd d x = t'),
          refv x| ≤ (10 + (compList S).length) * thr k := by
    intro t' ht'
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (thr k) fun x hx => ?_).trans ?_
    · obtain ⟨hfx, hown⟩ := (Finset.mem_filter.mp hx).2
      exact (hpv i x hfx (by rw [hown]; exact ht')).2
    · rw [nsmul_eq_mul, card_fix_owner]
      have : (if d = t' then 6 + ((compList S).length : ℝ) else 0) ≤ 6 + (compList S).length := by
        split_ifs
        · exact le_rfl
        · positivity
      nlinarith
  have hsh : table i t / B.rawBankVal i - table i (M i) / B.rawBankVal i ≤ tau_0_tol 35 k := by
    have h1 := BipOpenGraph.sub_le_rowShortfall table M ht
    have h2 := C.hshort i
    rw [← C.rawBankVal_eq] at h2
    rw [← sub_div, div_le_iff₀ hraw]
    linarith
  have hf1 := hfix t ht
  have hf2 := hfix (M i) hMi
  have hl1 := hlev t
  have hl2 := hlev (M i)
  have hc1 := hface i t
  have hc2 := hface i (M i)
  unfold aN
  rw [abs_le] at hf1 hf2 hc1 hc2
  linarith [hf1.1, hf1.2, hf2.1, hf2.2, hc1.1, hc1.2, hc2.1, hc2.2]

/-- The plain plan: an optimal matching of the model and its minimum subsidies, no debit marks and
no nominations. -/
noncomputable def plainPlan {m' : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (own : Fin m' × Bool → Fin k) (pr : Fin k × Fin k → ℝ × ℝ) : Plan k m' :=
  if hM : G.perfectMatchings.Nonempty then
    ⟨own, fun _ _ => [], Classical.choose (G.exists_max_matching hM (modT pr fun _ _ => [])),
      G.minSubsidy (modT pr fun _ _ => [])
        (Classical.choose (G.exists_max_matching hM (modT pr fun _ _ => []))), ∅⟩
  else ⟨own, fun _ _ => [], Equiv.refl _, fun _ => 0, ∅⟩

/-- The plain plan is valid when the model's shortfall at the entrance matching is small. -/
theorem plainPlan_ok {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    {S : PreparedStock P} {Wa : CakeSlot} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
    {own : Fin S.numForeground × Bool → Fin k} {F σ t₀ : ℝ} {pr : Fin k × Fin k → ℝ × ℝ}
    {dn : Fin k → Fin k → ℝ} (hpr : PrefPost W B P.G P.r_ref Wa dn pr)
    (hdn : ∀ i, dn i (M i) ≤ t₀) (ht₀ : 0 ≤ t₀)
    (hnum : (k : ℝ) ^ 3 * (t₀ + thr k) ≤ F / 8) :
    PlanOK W B P.G P.r_ref S Wa fgL fgR
      (fun i t => ∑ x ∈ Finset.univ.filter (fun x => own x = t), fgv fgL fgR x i) F σ pr
      (plainPlan P.G own pr) := by
  have hM : P.G.perfectMatchings.Nonempty := ⟨M, P.G.mem_perfectMatchings.mpr C.hM⟩
  set T := modT pr fun _ _ => []
  have hopt := Classical.choose_spec (P.G.exists_max_matching hM T)
  set M' := Classical.choose (P.G.exists_max_matching hM T)
  have hplan : plainPlan P.G own pr = ⟨own, fun _ _ => [], M', P.G.minSubsidy T M', ∅⟩ := by
    unfold plainPlan; rw [dite_eq_left hM]
  rw [hplan]
  have hsupp := P.G.isSupportingSubsidy_minSubsidy hM T hopt.1 hopt.2
  have hshort : ∀ i, P.G.rowShortfall T M i ≤ t₀ + thr k := by
    intro i
    refine rowShortfall_le_of_forall (by linarith [thr_pos C.hk]) fun l hl => ?_
    obtain ⟨hmk, hv, hc⟩ := hpr (i, l) hl
    obtain ⟨-, -, hcM⟩ := hpr (i, M i) (C.hM i)
    have h0 : 0 ≤ (pr (i, l)).2 := by rw [hv]; exact B.normVal_nonneg W _ _
    have h1 : (pr (i, M i)).2 ≤ dn i (M i) + thr k := by linarith [(abs_le.mp hcM).2]
    simp only [T, modT, List.map_nil, List.sum_nil, sub_zero]
    linarith [hdn i]
  have hk1 : 1 ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin]; exact C.hk
  have hsum := P.G.sum_minSubsidy_le_cube_mul hM T (P.G.mem_perfectMatchings.mpr C.hM) hopt.1
    hopt.2 hk1 (by linarith [thr_pos C.hk]) hshort
  rw [Fintype.card_fin] at hsum
  refine ⟨P.G.mem_perfectMatchings.mp hopt.1, hsupp.1, hsum.trans hnum, fun i t ht => ?_,
    fun _ _ y hy => by simp at hy, fun _ _ y hy => by simp at hy, fun _ _ y hy => by simp at hy,
    fun _ _ => by simp, fun _ _ _ _ => by simp, fun i t => by simp, by simp,
    fun _ _ h => by simp at h⟩
  exact hsupp.2 i t ht

end PlainPlan


/-! ## Part 12: Face debit marks, the low-window test and the nominal scores -/

section FacePrelude

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The face-debit target of arm `x` in row `i`: the cap `F + δ` less the arm's value. -/
noncomputable def debTgt {m' : ℕ} (F δ : ℝ) (fgL fgR : Fin m' → Fin k → ℝ) (x : Fin m' × Bool)
    (i : Fin k) : ℝ :=
  F + δ - fgv fgL fgR x i

/-- Mark both face debits of pair `s` on `W₁` in row `i`, and read them in the reference measure. -/
noncomputable def debStep {m' : ℕ} (B : EntranceBank k (Fin k)) (r : Fin k) (W1 : CakeSlot)
    (wv1 : Fin k → ℝ) (F δ : ℝ) (fgL fgR : Fin m' → Fin k → ℝ) (p : Fin m' × Fin k) :
    RWTree k (ℝ × ℝ × ℝ × ℝ) :=
  (B.markNormTarget p.2 W1 (wv1 p.2) (debTgt F δ fgL fgR (p.1, true) p.2)).bind fun pT =>
    (B.markNormTarget p.2 W1 (wv1 p.2) (debTgt F δ fgL fgR (p.1, false) p.2)).bind fun pF =>
      (B.evalNormSlot r (W1.prefixAt pT)).bind fun mT =>
        (B.evalNormSlot r (W1.prefixAt pF)).map fun mF => (pT, pF, mT, mF)

/-- The debit mark of arm `x` in row `i`. -/
def debSlot {m' : ℕ} (W1 : CakeSlot) (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) (x : Fin m' × Bool)
    (i : Fin k) : CakeSlot :=
  W1.prefixAt (if x.2 then (dp (x.1, i)).1 else (dp (x.1, i)).2.1)

/-- The recorded reference value of the debit mark of arm `x` in row `i`. -/
def debRef {m' : ℕ} (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) (x : Fin m' × Bool) (i : Fin k) : ℝ :=
  if x.2 then (dp (x.1, i)).2.2.1 else (dp (x.1, i)).2.2.2

/-- Postcondition of the debit marks. -/
def DebPost {m' : ℕ} (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (r : Fin k)
    (W1 : CakeSlot) (F δ : ℝ) (fgL fgR : Fin m' → Fin k → ℝ)
    (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) : Prop :=
  ∀ x i, B.MarkPost W i W1 (debTgt F δ fgL fgR x i)
      (if x.2 then (dp (x.1, i)).1 else (dp (x.1, i)).2.1) ∧
    debRef dp x i = B.normVal W r (debSlot W1 dp x i).toSet

theorem debMarks_spec {m' : ℕ} (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (r : Fin k) (W1 : CakeSlot) (wv1 : Fin k → ℝ) (F δ : ℝ) (fgL fgR : Fin m' → Fin k → ℝ)
    (hwv : ∀ i, wv1 i = B.normVal W i W1.toSet)
    (ht : ∀ x i, 0 ≤ debTgt F δ fgL fgR x i ∧ debTgt F δ fgL fgR x i ≤ wv1 i) :
    RWTree.Spec W (DebPost W B r W1 F δ fgL fgR) (4 * (m' * k))
      (runFun (debStep B r W1 wv1 F δ fgL fgR)) := by
  have h := spec_runFun (V := W)
    (fun (p : Fin m' × Fin k) (v : ℝ × ℝ × ℝ × ℝ) =>
      B.MarkPost W p.2 W1 (debTgt F δ fgL fgR (p.1, true) p.2) v.1 ∧
      B.MarkPost W p.2 W1 (debTgt F δ fgL fgR (p.1, false) p.2) v.2.1 ∧
      v.2.2.1 = B.normVal W r (W1.prefixAt v.1).toSet ∧
      v.2.2.2 = B.normVal W r (W1.prefixAt v.2.1).toSet) (fun _ => 4)
    (debStep B r W1 wv1 F δ fgL fgR) (fun p => by
      unfold debStep
      obtain ⟨h0, h1⟩ := ht (p.1, true) p.2
      obtain ⟨h0', h1'⟩ := ht (p.1, false) p.2
      refine (B.spec_markNormTarget W p.2 W1 (hwv p.2) h0 h1).bind (q₂ := 3) fun pT hT => ?_
      refine (B.spec_markNormTarget W p.2 W1 (hwv p.2) h0' h1').bind (q₂ := 2) fun pF hF => ?_
      refine (B.spec_evalNormSlot W r _).bind (q₂ := 1) fun mT hmT => ?_
      exact (B.spec_evalNormSlot W r _).map fun mF hmF => ⟨hT, hF, hmT, hmF⟩)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at h
  rw [show 4 * (m' * k) = m' * k * 4 by ring]
  refine h.mono_post fun dp hdp x i => ?_
  obtain ⟨hT, hF, hmT, hmF⟩ := hdp (x.1, i)
  unfold debSlot debRef
  rcases x with ⟨s, b⟩
  cases b
  · exact ⟨hF, hmF⟩
  · exact ⟨hT, hmT⟩

/-- The test of the debit marks: each is worth at most `thr` to the reference. -/
noncomputable def debTest {m' : ℕ} (table : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (r : Fin k) (W1 : CakeSlot) (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) :
    Ex k Unit :=
  testE (fun p : (Fin m' × Bool) × Fin k => thr k < debRef dp p.1 p.2)
    (fun p => unitMeasured table G M (debSlot W1 dp p.1 p.2) r p.2)

/-! ### The interval between the two debit marks of a pair -/

/-- The interval between two points of a slot. -/
def ivl (H : CakeSlot) (p q : ℝ) : CakeSlot := (H.prefixAt (max p q)).suffixAt (min p q)

lemma ivl_sub (H : CakeSlot) (p q : ℝ) : (ivl H p q).toSet ⊆ H.toSet :=
  ((H.prefixAt _).suffixAt_subset _).trans (H.prefixAt_subset _)

lemma val_ivl (v : CakeValuation) (H : CakeSlot) {p q : ℝ} (hp : H.leftEnd ≤ p ∧ p ≤ H.rightEnd)
    (hq : H.leftEnd ≤ q ∧ q ≤ H.rightEnd) :
    v.val (ivl H p q).toSet = |v.val (H.prefixAt p).toSet - v.val (H.prefixAt q).toSet| := by
  have key : ∀ a b : ℝ, H.leftEnd ≤ a → a ≤ b → b ≤ H.rightEnd →
      v.val ((H.prefixAt b).suffixAt a).toSet =
        v.val (H.prefixAt b).toSet - v.val (H.prefixAt a).toSet := by
    intro a b ha hab hb
    have hA : (H.prefixAt a).toSet = Set.Ioc H.leftEnd a := by
      simp only [CakeSlot.toSet, CakeSlot.prefixAt, H.clamp_eq_of_mem ha (hab.trans hb)]
    have hcb : H.clamp b = b := H.clamp_eq_of_mem (ha.trans hab) hb
    have hB : (H.prefixAt b).toSet = Set.Ioc H.leftEnd b := by
      simp only [CakeSlot.toSet, CakeSlot.prefixAt, hcb]
    have hS : ((H.prefixAt b).suffixAt a).toSet = Set.Ioc a b := by
      have hca : (H.prefixAt b).clamp a = a := by
        refine CakeSlot.clamp_eq_of_mem _ ha ?_
        simp only [CakeSlot.prefixAt, hcb]; exact hab
      change Set.Ioc ((H.prefixAt b).clamp a) (H.prefixAt b).rightEnd = Set.Ioc a b
      rw [hca]
      simp only [CakeSlot.prefixAt, hcb]
    rw [hA, hB, hS, ← LastScale.val_Ioc_add_val_Ioc v ha hab]
    ring
  unfold ivl
  rcases le_total p q with hpq | hqp
  · rw [max_eq_right hpq, min_eq_left hpq, key p q hp.1 hpq hq.2, abs_sub_comm,
      abs_of_nonneg (by linarith [(v.val_mono (H.prefixAt_mono hpq))])]
  · rw [max_eq_left hqp, min_eq_right hqp, key q p hq.1 hqp hp.2,
      abs_of_nonneg (by linarith [(v.val_mono (H.prefixAt_mono hqp))])]

/-- The witness interval of pair `s`: between the two debit marks of its witness. -/
def pairIvl {m' : ℕ} (W1 : CakeSlot) (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) (wit : Fin m' → Fin k)
    (s : Fin m') : CakeSlot :=
  ivl W1 (dp (s, wit s)).1 (dp (s, wit s)).2.1

/-- The low-window test on pair `s`: compare the witness interval with the calibration prefix `Z`,
then read the resulting pair in the witness row. -/
noncomputable def lowWin {m' : ℕ} (B : EntranceBank k (Fin k)) (r : Fin k) (u : ℝ)
    (W1 Zhost Z : CakeSlot) (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) (wit : Fin m' → Fin k)
    (s : Fin m') : RWTree k (Wit k) :=
  (lowWindowCalibrationCheck Chart.cake r (wit s) (cakeVals B r) (cakeVals B (wit s))
      (OracleLastStep2c.slotSeg Z) (OracleLastStep2c.slotSeg (pairIvl W1 dp wit s)) u).bind
    fun IJ => (B.evalNormSlot (wit s) (pairIvl W1 dp wit s)).bind fun v₁ =>
      (B.evalNormSlot (wit s) (segSlot IJ.2)).map fun v₂ =>
        ⟨wit s, pairIvl W1 dp wit s, segSlot IJ.2, W1, Zhost, |v₁ - v₂|⟩

/-- Cost of the low-window test. -/
noncomputable def lowCost (u : ℝ) : ℕ := 2 * lowWindowScale u + 11

theorem lowWin_spec {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B G table M) (r : Fin k) {u ε : ℝ} {m' : ℕ} (W1 Zhost Z : CakeSlot)
    (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) (wit : Fin m' → Fin k) (s : Fin m') (c : ℝ)
    (hW1Z : Disjoint W1.toSet Zhost.toSet) (hZ : Z.toSet ⊆ Zhost.toSet)
    (hc : 0 < c) (hZr : 0 < (W r).val Z.toSet) (hZw : (W (wit s)).val Z.toSet ≤ 5 * c)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (huε : u ≤ ε / 40)
    (hvI : ε * c ≤ (W (wit s)).val (pairIvl W1 dp wit s).toSet)
    (hμI : (W r).val (pairIvl W1 dp wit s).toSet ≤ u * (W r).val Z.toSet) :
    RWTree.Spec W (fun w => w.row = wit s ∧ w.hostX = W1 ∧ w.hostY = Zhost ∧ w.Valid W B r ∧
        ε * c / 8 / B.rawBankVal (wit s) ≤ w.D)
      (lowCost u) (lowWin B r u W1 Zhost Z dp wit s) := by
  unfold lowWin lowCost
  have hW := Chart.cake_valid
  have hdisj : Disjoint (Chart.cake.restrict (OracleLastStep2c.slotSeg (pairIvl W1 dp wit s))).toSet
      (Chart.cake.restrict (OracleLastStep2c.slotSeg Z)).toSet := by
    rw [cake_restrict_toSet (OracleLastStep2c.slotSeg_valid _),
      cake_restrict_toSet (OracleLastStep2c.slotSeg_valid _)]
    exact OracleLastStep2c.slotSeg_disjoint ((hW1Z.mono_left (ivl_sub _ _ _)).mono_right hZ)
  have hchk := lowWindowCalibrationCheck_spec W Chart.cake hW r (wit s) (cakeVals B r)
    (cakeVals B (wit s)) (OracleLastStep2c.slotSeg Z)
    (OracleLastStep2c.slotSeg (pairIvl W1 dp wit s)) c ε u (cakeVals_eq C r)
    (cakeVals_eq C (wit s)) (OracleLastStep2c.slotSeg_valid _) (OracleLastStep2c.slotSeg_valid _)
    hdisj hc (by rw [val_cake_slotSeg]; exact hZr) (by rw [val_cake_slotSeg]; exact hZw) hu0 hu1
    huε (by rw [val_cake_slotSeg]; exact hvI) (by rw [val_cake_slotSeg, val_cake_slotSeg]; exact hμI)
  rw [show 2 * lowWindowScale u + 11 = (2 * lowWindowScale u + 9) + (1 + 1) by ring]
  refine hchk.bind fun IJ hIJ => ?_
  obtain ⟨h1, -, hv2, -, -, -, hJ, -, hμ, -, hgap⟩ := hIJ
  refine (B.spec_evalNormSlot W (wit s) _).bind (q₂ := 1) fun v₁ hv₁ => ?_
  refine (B.spec_evalNormSlot W (wit s) _).map fun v₂ hv₂ => ?_
  have hraw := B.hRawPos (wit s)
  refine ⟨rfl, rfl, rfl, ⟨ivl_sub _ _ _, (segSlot_subset_slot hv2 hJ).trans hZ, hW1Z, ?_, ?_⟩, ?_⟩
  · rw [C.normVal_eq, C.normVal_eq, segSlot_val_cake _ hv2, ← hμ, h1, val_cake_slotSeg]
  · rw [hv₁, hv₂]
  · rw [hv₁, hv₂, C.normVal_eq, C.normVal_eq, ← C.rawBankVal_eq, ← sub_div, abs_div,
      abs_of_pos hraw]
    refine div_le_div_of_nonneg_right ?_ hraw.le
    rw [segSlot_val_cake _ hv2]
    rw [h1, val_cake_slotSeg] at hgap
    exact hgap.trans (le_abs_self _)

end FacePrelude


/-! ## Part 13: The nominal scores and the boosted plan -/

section BoostedPlan

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The largest nominal pair difference `M_nom = max |m_r(s, P, i) - m_r(s, Q, i)|`. -/
noncomputable def mNom {m' : ℕ} (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin m' × Fin k)).Nonempty then
    Finset.univ.sup' h (fun p => |(dp p).2.2.1 - (dp p).2.2.2|) else 1

lemma le_mNom {m' : ℕ} (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) (p : Fin m' × Fin k) :
    |(dp p).2.2.1 - (dp p).2.2.2| ≤ mNom dp := by
  have h : (Finset.univ : Finset (Fin m' × Fin k)).Nonempty := ⟨p, Finset.mem_univ _⟩
  unfold mNom; rw [dite_eq_left h]
  exact Finset.le_sup' (fun p => |(dp p).2.2.1 - (dp p).2.2.2|) (Finset.mem_univ p)

/-- Nominal scores in units of `M_nom`. -/
noncomputable def zNom {m' : ℕ} (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) (s : Fin m') (i : Fin k) : ℝ :=
  ((dp (s, i)).2.2.2 - (dp (s, i)).2.2.1) / mNom dp

/-- Nominal value of the left arm. -/
noncomputable def valPN {m' : ℕ} (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) (s : Fin m') (i : Fin k) :
    ℝ := -(dp (s, i)).2.2.1 / mNom dp

/-- Nominal value of the right arm. -/
noncomputable def valQN {m' : ℕ} (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) (s : Fin m') (i : Fin k) :
    ℝ := -(dp (s, i)).2.2.2 / mNom dp

lemma valPN_sub_valQN {m' : ℕ} (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) (s : Fin m') (i : Fin k) :
    valPN dp s i - valQN dp s i = zNom dp s i := by
  unfold valPN valQN zNom; ring

/-- The nominal threshold `η = u H_Z / M_nom`. -/
noncomputable def etaNom {m' : ℕ} (u HZ : ℝ) (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) : ℝ :=
  u * HZ / mNom dp

/-- The model family of the first layout in units of `M_nom`. -/
noncomputable def nomT {m' : ℕ} (pr : Fin k × Fin k → ℝ × ℝ) (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ)
    (site₁ site₂ : Fin m' → Fin k) (e : Fin m' → Bool) : Fin k → Fin k → ℝ :=
  physPairTable (fun i t => -(pr (i, t)).2 / mNom dp) (valPN dp) (valQN dp) site₁ site₂ e

/-- The debit marks of entry `(i, t)` for the arm owner `own`. -/
noncomputable def debList {m' : ℕ} (W1 : CakeSlot) (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ)
    (own : Fin m' × Bool → Fin k) (i t : Fin k) : List (CakeSlot × ℝ) :=
  (Finset.univ.filter (fun x => own x = t)).toList.map fun x => (debSlot W1 dp x i, debRef dp x i)

open Classical in
/-- The orientation of the first layout by Lemma C.2. -/
noncomputable def nomOrient {m' : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (ηn : ℝ)
    (pr : Fin k × Fin k → ℝ × ℝ) (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ)
    (site₁ site₂ : Fin m' → Fin k) : Fin m' → Bool :=
  if h : ∃ e, OrientGood G ηn 1 (nomT pr dp site₁ site₂) e then h.choose else fun _ => false

open Classical in
/-- **The boosted plan.** Orient the pairs by Lemma C.2 on the nominal scores, take the matching and
the minimum subsidies of the table raised on the nominated edges, and scale back by `M_nom`. -/
noncomputable def boostPlan {m' : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (M₀ : Fin k ≃ Fin k)
    (W1 : CakeSlot) (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) (site₁ site₂ : Fin m' → Fin k) (ηn : ℝ)
    (pr : Fin k × Fin k → ℝ × ℝ) : Plan k m' :=
  if hM : G.perfectMatchings.Nonempty then
    if h : ∃ M', MatchGood G hM (nomT pr dp site₁ site₂ (nomOrient G ηn pr dp site₁ site₂))
        (ηn / (1000 * (k : ℝ) ^ 2))
        (∑ i, G.rowShortfall (nomT pr dp site₁ site₂ (nomOrient G ηn pr dp site₁ site₂)) M₀ i) M'
    then
      ⟨armOwner site₁ site₂ (nomOrient G ηn pr dp site₁ site₂),
        debList W1 dp (armOwner site₁ site₂ (nomOrient G ηn pr dp site₁ site₂)), h.choose,
        fun t => mNom dp * G.minSubsidy (raisedTable
          (nomT pr dp site₁ site₂ (nomOrient G ηn pr dp site₁ site₂))
          (desig G hM (nomT pr dp site₁ site₂ (nomOrient G ηn pr dp site₁ site₂))
            (ηn / (1000 * (k : ℝ) ^ 2))) (ηn / (1000 * (k : ℝ) ^ 2))) h.choose t,
        desig G hM (nomT pr dp site₁ site₂ (nomOrient G ηn pr dp site₁ site₂))
          (ηn / (1000 * (k : ℝ) ^ 2))⟩
    else ⟨armOwner site₁ site₂ (nomOrient G ηn pr dp site₁ site₂),
      debList W1 dp (armOwner site₁ site₂ (nomOrient G ηn pr dp site₁ site₂)), M₀,
      fun _ => 0, ∅⟩
  else ⟨armOwner site₁ site₂ (nomOrient G ηn pr dp site₁ site₂),
    debList W1 dp (armOwner site₁ site₂ (nomOrient G ηn pr dp site₁ site₂)), M₀, fun _ => 0, ∅⟩

/-- The number of arms at each title does not depend on the orientation. -/
lemma card_armOwner {m' : ℕ} (site₁ site₂ : Fin m' → Fin k) (e e' : Fin m' → Bool) (t : Fin k) :
    (Finset.univ.filter (fun x => armOwner site₁ site₂ e x = t)).card =
      (Finset.univ.filter (fun x => armOwner site₁ site₂ e' x = t)).card := by
  have h1 := sum_armOwner site₁ site₂ e (fun _ => (1 : ℝ)) t
  have h2 := sum_armOwner site₁ site₂ e' (fun _ => (1 : ℝ)) t
  simp only [ite_self, Finset.sum_const, nsmul_eq_mul, mul_one] at h1 h2
  exact_mod_cast h1.trans h2.symm

/-- The number of arms of title `t` (in any orientation). -/
noncomputable def nArmSites {m' : ℕ} (site₁ site₂ : Fin m' → Fin k) (t : Fin k) : ℕ :=
  (Finset.univ.filter (fun x => armOwner site₁ site₂ (fun _ => false) x = t)).card

lemma sum_debList {m' : ℕ} (W1 : CakeSlot) (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ)
    (own : Fin m' × Bool → Fin k) (i t : Fin k) (f : CakeSlot × ℝ → ℝ) :
    ((debList W1 dp own i t).map f).sum =
      ∑ x ∈ Finset.univ.filter (fun x => own x = t), f (debSlot W1 dp x i, debRef dp x i) := by
  unfold debList
  rw [List.map_map, Finset.sum_map_toList]
  rfl

lemma mNom_mul_nomT {m' : ℕ} (pr : Fin k × Fin k → ℝ × ℝ) (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ)
    (W1 : CakeSlot) (site₁ site₂ : Fin m' → Fin k) (e : Fin m' → Bool) (hm : 0 < mNom dp)
    (i t : Fin k) :
    mNom dp * nomT pr dp site₁ site₂ e i t =
      modT pr (debList W1 dp (armOwner site₁ site₂ e)) i t := by
  unfold modT nomT physPairTable
  rw [sum_debList, sum_armOwner]
  simp only [valPN, valQN, debRef]
  rw [mul_add, Finset.mul_sum]
  field_simp
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> first | contradiction | (field_simp; ring)

end BoostedPlan


section BoostedPlanOK

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

lemma card_filter_le_two_m {m' : ℕ} (own : Fin m' × Bool → Fin k) (t : Fin k) :
    (Finset.univ.filter (fun x => own x = t)).card ≤ 2 * m' := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

lemma card_filter_pair_le {m' : ℕ} (own : Fin m' × Bool → Fin k) {t t' : Fin k} (h : t ≠ t') :
    (Finset.univ.filter (fun x => own x = t)).card +
      (Finset.univ.filter (fun x => own x = t')).card ≤ 2 * m' := by
  rw [← Finset.card_union_of_disjoint]
  · refine (Finset.card_le_univ _).trans ?_
    simp [Fintype.card_prod, Fintype.card_bool, mul_comm]
  · rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h (h1.symm.trans h2)

open Classical in
/-- The boosted plan is valid, and its nominated edges carry the Lemma C.2 count. -/
theorem boostPlan_ok {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ} {F δ σ t₀ ηn : ℝ}
    {W1 : CakeSlot} {dp : Fin S.numForeground × Fin k → ℝ × ℝ × ℝ × ℝ}
    (hdp : DebPost W B P.r_ref W1 F δ fgL fgR dp) (hdeb : ∀ x i, debRef dp x i ≤ thr k)
    {site₁ site₂ : Fin S.numForeground → Fin k}
    (hsites : SitesProp P.G (zNom dp) ηn 1 site₁ site₂) (hm : 0 < mNom dp)
    {pr : Fin k × Fin k → ℝ × ℝ} {dn : Fin k → Fin k → ℝ}
    (hpr : PrefPost W B P.G P.r_ref W1 dn pr) (hdn : ∀ i, dn i (M i) ≤ t₀) (ht₀ : 0 ≤ t₀)
    (hσ : σ ≤ mNom dp * (ηn / (1000 * (k : ℝ) ^ 2)) / k)
    (hnum : (k : ℝ) * ((k : ℝ) * (t₀ + (2 * S.numForeground + 1) * thr k) +
      mNom dp * (ηn / (1000 * (k : ℝ) ^ 2))) ≤ F / 8) :
    PlanOK W B P.G P.r_ref S W1 fgL fgR
      (fun _ t => (nArmSites site₁ site₂ t : ℝ) * (F + δ)) F σ pr
      (boostPlan P.G M W1 dp site₁ site₂ ηn pr) ∧
    ∃ hM : P.G.perfectMatchings.Nonempty,
      (boostPlan P.G M W1 dp site₁ site₂ ηn pr).desig =
        desig P.G hM (nomT pr dp site₁ site₂ (nomOrient P.G ηn pr dp site₁ site₂))
          (ηn / (1000 * (k : ℝ) ^ 2)) ∧
      (min S.numForeground (Finset.univ.sup P.G.buyerDeg) ≤
          32 * (boostPlan P.G M W1 dp site₁ site₂ ηn pr).desig.card ∨
        (P.G.filterEdges (fun p : Fin k × Fin k => ¬ P.G.HasForcingLossAtLeast hM
          (nomT pr dp site₁ site₂ (nomOrient P.G ηn pr dp site₁ site₂))
          (ηn / (1000 * (k : ℝ) ^ 2)) p.1 p.2)).HasDivision) := by
  classical
  have hM : P.G.perfectMatchings.Nonempty := ⟨M, P.G.mem_perfectMatchings.mpr C.hM⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast C.hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hthr := thr_pos C.hk
  set e := nomOrient P.G ηn pr dp site₁ site₂ with he_def
  have hexe : ∃ e, OrientGood P.G ηn 1 (nomT pr dp site₁ site₂) e :=
    orientGood_of_sitesProp hsites _ (valPN dp) (valQN dp) (valPN_sub_valQN dp)
  have he : OrientGood P.G ηn 1 (nomT pr dp site₁ site₂) e := by
    rw [he_def]; unfold nomOrient; rw [dite_eq_left hexe]; exact hexe.choose_spec
  obtain ⟨hM', hcount, -, -, hmatch⟩ := he
  set T := nomT pr dp site₁ site₂ e
  set h' := ηn / (1000 * (k : ℝ) ^ 2)
  set own := armOwner site₁ site₂ e
  set dL := debList W1 dp own
  set Sv := ∑ i, P.G.rowShortfall T M i
  have hex : ∃ M', MatchGood P.G hM T h' Sv M' :=
    hmatch M (P.G.mem_perfectMatchings.mpr C.hM) Sv le_rfl
  have hplan : boostPlan P.G M W1 dp site₁ site₂ ηn pr =
      ⟨own, dL, hex.choose, fun t => mNom dp * P.G.minSubsidy (raisedTable T
        (desig P.G hM T h') h') hex.choose t, desig P.G hM T h'⟩ := by
    unfold boostPlan
    rw [dite_eq_left hM, dite_eq_left hex]
  rw [hplan]
  obtain ⟨hMm, hsupp, hslack, hsum, -⟩ := hex.choose_spec
  set M' := hex.choose
  set p' := P.G.minSubsidy (raisedTable T (desig P.G hM T h') h') M'
  have hTmod : ∀ i t, mNom dp * T i t = modT pr dL i t := fun i t =>
    mNom_mul_nomT pr dp W1 site₁ site₂ e hm i t
  -- the debit marks of an entry
  have hdeb0 : ∀ i t, 0 ≤ ((dL i t).map Prod.snd).sum ∧
      ((dL i t).map Prod.snd).sum ≤ 2 * S.numForeground * thr k := by
    intro i t
    rw [sum_debList]
    constructor
    · exact Finset.sum_nonneg fun x _ => by rw [(hdp x i).2]; exact B.normVal_nonneg W _ _
    · refine (Finset.sum_le_card_nsmul _ _ (thr k) fun x _ => hdeb x i).trans ?_
      rw [nsmul_eq_mul]
      have : ((Finset.univ.filter (fun x => own x = t)).card : ℝ) ≤ 2 * S.numForeground := by
        exact_mod_cast card_filter_le_two_m own t
      nlinarith
  -- the model shortfall at the entrance matching
  have hshortT : ∀ i, P.G.rowShortfall (modT pr dL) M i ≤ t₀ + (2 * S.numForeground + 1) * thr k := by
    intro i
    refine rowShortfall_le_of_forall (by positivity) fun l hl => ?_
    obtain ⟨-, hvl, -⟩ := hpr (i, l) hl
    obtain ⟨-, -, hcM⟩ := hpr (i, M i) (C.hM i)
    have h0 : 0 ≤ (pr (i, l)).2 := by rw [hvl]; exact B.normVal_nonneg W _ _
    have h1 : (pr (i, M i)).2 ≤ dn i (M i) + thr k := by linarith [(abs_le.mp hcM).2]
    obtain ⟨hl0, -⟩ := hdeb0 i l
    obtain ⟨-, hM1⟩ := hdeb0 i (M i)
    unfold modT
    linarith [hdn i]
  have hSv : mNom dp * Sv ≤ k * (t₀ + (2 * S.numForeground + 1) * thr k) := by
    rw [Finset.mul_sum]
    calc ∑ i, mNom dp * P.G.rowShortfall T M i
        ≤ ∑ _i : Fin k, (t₀ + (2 * S.numForeground + 1) * thr k) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := rowShortfall_scale (G := P.G) (X := modT pr dL) (Y := T) (c := fun _ => mNom dp)
            (M := M) (a := i) hm (C.hM i) (fun t => (hTmod i t).symm)
          rw [le_div_iff₀ hm] at this
          linarith [hshortT i]
      _ = k * (t₀ + (2 * S.numForeground + 1) * thr k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨⟨P.G.mem_perfectMatchings.mp hMm, fun t => mul_nonneg hm.le (hsupp.1 t), ?_,
    fun i t ht => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hM, rfl, hcount⟩
  · -- the total subsidy
    rw [← Finset.mul_sum]
    have h1 : mNom dp * ∑ t, p' t ≤ mNom dp * ((k : ℝ) * (Sv + h')) :=
      mul_le_mul_of_nonneg_left hsum hm.le
    nlinarith
  · -- support
    have h := hsupp.2 i t ht
    have h2 := mul_le_mul_of_nonneg_left h hm.le
    rw [mul_add, mul_add, hTmod, hTmod] at h2
    exact h2
  · intro i t y hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    exact W1.prefixAt_subset _
  · intro i t y hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    exact (hdp x i).2
  · intro i t y hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    exact hdeb x i
  · intro i t
    simp only [dL, debList, List.length_map, Finset.length_toList]
    exact card_filter_le_two_m own t
  · intro i t t' htt'
    simp only [dL, debList, List.length_map, Finset.length_toList]
    exact card_filter_pair_le own htt'
  · intro i t
    rw [sum_debList]
    have hcard : (nArmSites site₁ site₂ t : ℝ) =
        ((Finset.univ.filter (fun x => own x = t)).card : ℝ) := by
      unfold nArmSites; exact_mod_cast card_armOwner site₁ site₂ (fun _ => false) e t
    rw [hcard]
    have hv : ∀ x ∈ Finset.univ.filter (fun x => own x = t),
        B.normVal W i (debSlot W1 dp x i).toSet = F + δ - fgv fgL fgR x i := by
      intro x _
      have := (hdp x i).1.2.2.1
      unfold debSlot debTgt at *
      exact this
    rw [Finset.sum_congr rfl hv, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro i t ht
    have h := hslack i t ht
    unfold BipOpenGraph.supportSlack at h
    have h2 := mul_le_mul_of_nonneg_left h hm.le
    rw [mul_sub, mul_add, mul_add, hTmod, hTmod] at h2
    have h3 : σ ≤ mNom dp * (h' / k) := by rw [← mul_div_assoc]; exact hσ
    linarith

end BoostedPlanOK


/-! ## Part 14: The high-window test of the nominated edges -/

section HighWindow

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

open Classical in
/-- The two hosts of a pair, among the candidate slots. -/
noncomputable def pickHosts (cands : List CakeSlot) (X Y : ChartSeg) : CakeSlot × CakeSlot :=
  if h : ∃ c₁ ∈ cands, ∃ c₂ ∈ cands, Disjoint c₁.toSet c₂.toSet ∧
      X.toSet ⊆ (OracleLastStep2c.slotSeg c₁).toSet ∧ Y.toSet ⊆ (OracleLastStep2c.slotSeg c₂).toSet
  then (h.choose, h.choose_spec.2.choose) else (unitSlot, unitSlot)

lemma pickHosts_spec {cands : List CakeSlot} {X Y : ChartSeg}
    (h : ∃ c₁ ∈ cands, ∃ c₂ ∈ cands, Disjoint c₁.toSet c₂.toSet ∧
      X.toSet ⊆ (OracleLastStep2c.slotSeg c₁).toSet ∧ Y.toSet ⊆ (OracleLastStep2c.slotSeg c₂).toSet) :
    (pickHosts cands X Y).1 ∈ cands ∧ (pickHosts cands X Y).2 ∈ cands ∧
      Disjoint (pickHosts cands X Y).1.toSet (pickHosts cands X Y).2.toSet ∧
      X.toSet ⊆ (OracleLastStep2c.slotSeg (pickHosts cands X Y).1).toSet ∧
      Y.toSet ⊆ (OracleLastStep2c.slotSeg (pickHosts cands X Y).2).toSet := by
  classical
  unfold pickHosts
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  obtain ⟨h3, h4, h5, h6⟩ := h2.choose_spec
  exact ⟨h1, h3, h4, h5, h6⟩

/-- A slot whose chart segment is disjoint from itself is empty. -/
lemma slot_disj_self {c : CakeSlot}
    (h : Disjoint (OracleLastStep2c.slotSeg c).toSet (OracleLastStep2c.slotSeg c).toSet) :
    Disjoint c.toSet c.toSet := by
  have h' : (OracleLastStep2c.slotSeg c).toSet = ∅ := disjoint_self.mp h
  rw [disjoint_self]
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hlt : c.leftEnd < c.rightEnd := lt_of_lt_of_le hx.1 hx.2
  have : c.leftEnd ∈ (OracleLastStep2c.slotSeg c).toSet :=
    OracleLastStep2c.Ico_subset_slotSeg c ⟨le_rfl, hlt⟩
  rw [h'] at this
  exact this

/-- The high-window test of one comparison: add a high window on `Z` to the trailing list, align,
separate onto distinct hosts among the spare, `W₁` and the calibration host, and read the pair. -/
noncomputable def highWin (B : EntranceBank k (Fin k)) (r : Fin k) (lam : ℝ)
    (W1 Zhost spare Z : CakeSlot) (i : Fin k) (Lr Rr : List CakeSlot) : RWTree k (Wit k) :=
  (highWindowCalibrationSeparated Chart.cake r i (cakeVals B r) (cakeVals B i)
      [OracleLastStep2c.slotSeg W1, OracleLastStep2c.slotSeg Zhost]
      (OracleLastStep2c.slotSeg spare) (OracleLastStep2c.slotSeg Z)
      (Lr.map OracleLastStep2c.slotSeg) (Rr.map OracleLastStep2c.slotSeg) lam).bind fun LR =>
    (B.evalNormSlot i (segSlot LR.1)).bind fun v₁ =>
      (B.evalNormSlot i (segSlot LR.2)).map fun v₂ =>
        ⟨i, segSlot LR.1, segSlot LR.2, (pickHosts [spare, W1, Zhost] LR.1 LR.2).1,
          (pickHosts [spare, W1, Zhost] LR.1 LR.2).2, |v₁ - v₂|⟩

/-- Cost of the high-window test. -/
noncomputable def highCost (lam : ℝ) (t : ℕ) : ℕ := 2 * highWindowScale lam + 9 * (t + 1) + 26

theorem highWin_spec {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {G : BipOpenGraph (Fin k) (Fin k)} {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k}
    (C : InnerCtx W B G table M) (r : Fin k) {lam c : ℝ} (W1 Zhost spare Z : CakeSlot)
    (h1Z : Disjoint W1.toSet Zhost.toSet) (h1s : Disjoint W1.toSet spare.toSet)
    (hZs : Disjoint Zhost.toSet spare.toSet) (hZ : Z.toSet ⊆ Zhost.toSet)
    (hfit1 : (W r).val W1.toSet / 2 ≤ (W r).val spare.toSet)
    (hfitZ : (W r).val Zhost.toSet / 2 ≤ (W r).val spare.toSet)
    (i : Fin k) (Lr Rr : List CakeSlot)
    (hL : ∀ S ∈ Lr, S.toSet ⊆ W1.toSet) (hR : ∀ S ∈ Rr, S.toSet ⊆ W1.toSet)
    (hc : 0 < c) (hZr : 0 < (W r).val Z.toSet) (hZi : c ≤ (W i).val Z.toSet)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hlead : lam * (W r).val Z.toSet ≤
      (Lr.map fun S => (W r).val S.toSet).sum - (Rr.map fun S => (W r).val S.toSet).sum)
    (hsmall : (Lr.map fun S => (W i).val S.toSet).sum - (Rr.map fun S => (W i).val S.toSet).sum ≤
      lam * c / 8) :
    RWTree.Spec W (fun w => w.row = i ∧ w.hostX ∈ [spare, W1, Zhost] ∧
        w.hostY ∈ [spare, W1, Zhost] ∧ w.Valid W B r ∧
        ∀ Pc : ℝ, 6 * ((Lr.length + Rr.length + 1 : ℕ) : ℝ) + 4 ≤ Pc →
          lam * c / (32 * Pc) / B.rawBankVal i ≤ w.D)
      (highCost lam (Lr.length + Rr.length)) (highWin B r lam W1 Zhost spare Z i Lr Rr) := by
  unfold highWin highCost
  have hW := Chart.cake_valid
  set sg := OracleLastStep2c.slotSeg
  have hres : ∀ S : CakeSlot, (Chart.cake.restrict (sg S)).toSet = (sg S).toSet := fun S =>
    cake_restrict_toSet (OracleLastStep2c.slotSeg_valid S)
  have hLv : ∀ b ∈ Lr.map sg, b.Valid := fun b hb => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hb; exact OracleLastStep2c.slotSeg_valid S
  have hRv : ∀ b ∈ Rr.map sg, b.Valid := fun b hb => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hb; exact OracleLastStep2c.slotSeg_valid S
  have hhosts : ∀ H₁ ∈ [sg W1, sg Zhost], ∀ H₂ ∈ [sg W1, sg Zhost], H₁ ≠ H₂ →
      Disjoint (Chart.cake.restrict H₁).toSet (Chart.cake.restrict H₂).toSet := by
    intro H₁ h₁ H₂ h₂ hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact absurd rfl hne
    · rw [hres, hres]; exact OracleLastStep2c.slotSeg_disjoint h1Z
    · rw [hres, hres]; exact OracleLastStep2c.slotSeg_disjoint h1Z.symm
    · exact absurd rfl hne
  have hspd : ∀ H ∈ [sg W1, sg Zhost],
      Disjoint (Chart.cake.restrict H).toSet (Chart.cake.restrict (sg spare)).toSet := by
    intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl <;> rw [hres, hres]
    · exact OracleLastStep2c.slotSeg_disjoint h1s
    · exact OracleLastStep2c.slotSeg_disjoint hZs
  have hspf : ∀ H ∈ [sg W1, sg Zhost],
      (W r).val (Chart.cake.restrict H).toSet / 2 ≤ (W r).val (Chart.cake.restrict (sg spare)).toSet := by
    intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl <;> rw [val_cake_slotSeg, val_cake_slotSeg]
    · exact hfit1
    · exact hfitZ
  have hin : ∀ b ∈ sg Z :: (Lr.map sg ++ Rr.map sg), ∃ H ∈ [sg W1, sg Zhost], b.toSet ⊆ H.toSet := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨sg Zhost, by simp, slotSeg_mono hZ⟩
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hb; exact ⟨sg W1, by simp, slotSeg_mono (hL S hS)⟩
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hb; exact ⟨sg W1, by simp, slotSeg_mono (hR S hS)⟩
  have hspec := highWindowCalibrationSeparated_spec W Chart.cake hW r i (cakeVals B r) (cakeVals B i)
    [sg W1, sg Zhost] (sg spare) (sg Z) (Lr.map sg) (Rr.map sg) c lam (cakeVals_eq C r)
    (cakeVals_eq C i) (OracleLastStep2c.slotSeg_valid _) (OracleLastStep2c.slotSeg_valid _) hLv hRv
    hhosts hspd hspf hin hc (by rw [val_cake_slotSeg]; exact hZr)
    (by rw [val_cake_slotSeg]; exact hZi) hlam0 hlam1
    (by rw [val_cake_slotSeg, sum_val_cake_slotSeg, sum_val_cake_slotSeg]; exact hlead)
    (by rw [sum_val_cake_slotSeg, sum_val_cake_slotSeg]; exact hsmall)
  dsimp only at hspec
  simp only [List.length_map] at hspec
  rw [show 2 * highWindowScale lam + 9 * (Lr.length + Rr.length + 1) + 26 =
    (2 * highWindowScale lam + 9 * (Lr.length + Rr.length + 1) + 24) + (1 + 1) by ring]
  refine hspec.bind fun LR hLR => ?_
  obtain ⟨hv1, hv2, -, -, ⟨H₁, hH₁, H₂, hH₂, hd12, hs1, hs2⟩, -, hμ, hgap⟩ := hLR
  refine (B.spec_evalNormSlot W i _).bind (q₂ := 1) fun v₁ hv₁ => ?_
  refine (B.spec_evalNormSlot W i _).map fun v₂ hv₂ => ?_
  -- the hosts
  have hcands : ∀ H ∈ sg spare :: [sg W1, sg Zhost], ∃ c₀ ∈ [spare, W1, Zhost], H = sg c₀ := by
    intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl
    · exact ⟨spare, by simp, rfl⟩
    · exact ⟨W1, by simp, rfl⟩
    · exact ⟨Zhost, by simp, rfl⟩
  have hpair : ∀ c₁ ∈ [spare, W1, Zhost], ∀ c₂ ∈ [spare, W1, Zhost],
      Disjoint (sg c₁).toSet (sg c₂).toSet → Disjoint c₁.toSet c₂.toSet := by
    intro c₁ h₁ c₂ h₂ hd
    by_cases heq : c₁ = c₂
    · subst heq; exact slot_disj_self hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      have hs : Disjoint spare.toSet W1.toSet := h1s.symm
      have hz : Disjoint spare.toSet Zhost.toSet := hZs.symm
      have hz1 : Disjoint Zhost.toSet W1.toSet := h1Z.symm
      rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;> rw [h₁, h₂] at heq ⊢
      all_goals first | exact absurd rfl heq | assumption
  obtain ⟨c₁, hc₁, rfl⟩ := hcands H₁ hH₁
  obtain ⟨c₂, hc₂, rfl⟩ := hcands H₂ hH₂
  have hex : ∃ c₁ ∈ [spare, W1, Zhost], ∃ c₂ ∈ [spare, W1, Zhost], Disjoint c₁.toSet c₂.toSet ∧
      LR.1.toSet ⊆ (sg c₁).toSet ∧ LR.2.toSet ⊆ (sg c₂).toSet := by
    refine ⟨c₁, hc₁, c₂, hc₂, hpair c₁ hc₁ c₂ hc₂ ?_, hs1, hs2⟩
    rw [hres, hres] at hd12; exact hd12
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := pickHosts_spec hex
  have hraw := B.hRawPos i
  refine ⟨rfl, hp1, hp2, ⟨segSlot_subset_slot hv1 hp4, segSlot_subset_slot hv2 hp5, hp3, ?_, ?_⟩,
    fun Pc hPc => ?_⟩
  · rw [C.normVal_eq, C.normVal_eq, segSlot_val_cake _ hv1, segSlot_val_cake _ hv2, hμ]
  · rw [hv₁, hv₂]
  · rw [hv₁, hv₂, C.normVal_eq, C.normVal_eq, segSlot_val_cake _ hv1, segSlot_val_cake _ hv2,
      ← sub_div, abs_div, ← C.rawBankVal_eq, abs_of_pos hraw]
    exact div_le_div_of_nonneg_right (hgap Pc hPc) hraw.le

end HighWindow


/-! ## Part 15: Numeric facts for the last-scale constants -/

section FineNumeric

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma kr_pos : (0 : ℝ) < k := by exact_mod_cast hk
lemma kr_ge_one : (1 : ℝ) ≤ k := by exact_mod_cast hk

/-- `c k y^{a+1} ≤ y^a` for `c ≤ 1000`. -/
lemma ck_ypow_le {c : ℝ} (a : ℕ) (hc : c ≤ 1000) : c * k * ypow k (a + 1) ≤ ypow k a := by
  have := c_kpow_ypow_le hk (c := c) 1 a (by norm_num; exact hc)
  simpa using this

/-- `c k² y^{a+2} ≤ y^a` for `c ≤ 10⁶`. -/
lemma ck2_ypow_le {c : ℝ} (a : ℕ) (hc : c ≤ 1000000) : c * k ^ 2 * ypow k (a + 2) ≤ ypow k a :=
  c_kpow_ypow_le hk 2 a (by norm_num; exact hc)

/-- `c k³ y^{a+3} ≤ y^a` for `c ≤ 10⁹`. -/
lemma ck3_ypow_le {c : ℝ} (a : ℕ) (hc : c ≤ 1000000000) : c * k ^ 3 * ypow k (a + 3) ≤ ypow k a :=
  c_kpow_ypow_le hk 3 a (by norm_num; exact hc)

lemma ypow_le_ypow_div {a b : ℕ} (hab : a + 1 ≤ b) : ypow k b ≤ ypow k a / 1000 :=
  (ypow_anti hk hab).trans (ypow_succ_le hk a)

/-- The deviation of the modeled entries: `(10 + L) thr + 2 m δ` with `L ≤ 11 + 2k + 2m`. -/
lemma dev_le {m' L : ℕ} (hm : m' ≤ k) (hL : L ≤ 11 + 2 * k + 2 * m') :
    ((10 : ℝ) + L) * ypow k 40 + 2 * m' * ypow k 8300 ≤ ypow k 38 := by
  have hk1 := kr_ge_one hk
  have hL' : ((10 : ℝ) + L) ≤ 25 * k := by
    have : (L : ℝ) ≤ 11 + 2 * k + 2 * m' := by exact_mod_cast hL
    have : (m' : ℝ) ≤ k := by exact_mod_cast hm
    linarith
  have hm' : (m' : ℝ) ≤ k := by exact_mod_cast hm
  have h1 : ((10 : ℝ) + L) * ypow k 40 ≤ 25 * k * ypow k 40 :=
    mul_le_mul_of_nonneg_right hL' (ypow_pos hk 40).le
  have h2 : 2 * (m' : ℝ) * ypow k 8300 ≤ 2 * k * ypow k 40 := by
    have := ypow_anti hk (show 40 ≤ 8300 by norm_num) (k := k)
    have h0 := (ypow_pos hk 8300).le
    nlinarith
  have h3 := ck_ypow_le hk (c := 27) 39 (by norm_num)
  have h4 := ypow_succ_le hk 38
  have h5 := (ypow_pos hk 38).le
  nlinarith

/-- The entrance bound of the plain plan fits: `k³ (τ₀ + 2 dev + thr) ≤ F / 8`. -/
lemma plain_fit {m' L : ℕ} (hm : m' ≤ k) (hL : L ≤ 11 + 2 * k + 2 * m') :
    (k : ℝ) ^ 3 * ((tau_0_tol 35 k + 2 * ((10 + L) * thr k + 2 * m' * ypow k 8300)) + thr k) ≤
      ypow k 3 / 8 := by
  have hd := dev_le hk hm hL
  rw [tau0_eq_ypow]
  unfold thr
  have h1 : ypow k 40 ≤ ypow k 38 := ypow_anti hk (by norm_num)
  have h2 : ypow k 38 ≤ ypow k 35 := ypow_anti hk (by norm_num)
  have h3 : (k : ℝ) ^ 3 * (4 * ypow k 35) ≤ ypow k 32 / 1000 := by
    have := ck3_ypow_le hk (c := 4000) 32 (by norm_num)
    nlinarith [ypow_pos hk 35]
  have h4 : ypow k 32 ≤ ypow k 3 := ypow_anti hk (by norm_num)
  have hk3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
  have h5 : (k : ℝ) ^ 3 * ((ypow k 35 + 2 * ((10 + L) * ypow k 40 + 2 * m' * ypow k 8300)) +
      ypow k 40) ≤ (k : ℝ) ^ 3 * (4 * ypow k 35) := by
    apply mul_le_mul_of_nonneg_left _ hk3
    linarith
  have h6 := ypow_pos hk 3
  linarith

/-- The boosted plan fits: `k (k (t₀ + (2m + 1) thr) + u H_Z / (1000 k²)) ≤ F / 8` when `H_Z ≤ F`. -/
lemma boost_fit {m' L : ℕ} (hm : m' ≤ k) (hL : L ≤ 11 + 2 * k + 2 * m') {uHZ : ℝ}
    (hu : uHZ ≤ ypow k 3) :
    (k : ℝ) * ((k : ℝ) * ((tau_0_tol 35 k + 2 * ((10 + L) * thr k + 2 * m' * ypow k 8300)) +
      (2 * m' + 1) * thr k) + uHZ / (1000 * (k : ℝ) ^ 2)) ≤ ypow k 3 / 8 := by
  have hk1 := kr_ge_one hk
  have hkp := kr_pos hk
  have hd := dev_le hk hm hL
  have hm' : (m' : ℝ) ≤ k := by exact_mod_cast hm
  rw [tau0_eq_ypow]
  unfold thr
  have h1 : (2 * (m' : ℝ) + 1) * ypow k 40 ≤ ypow k 38 := by
    have := ck_ypow_le hk (c := 3) 39 (by norm_num)
    have := ypow_succ_le hk 38
    have := (ypow_pos hk 40).le
    nlinarith
  have h2 : ypow k 38 ≤ ypow k 35 := ypow_anti hk (by norm_num)
  have h3 : (k : ℝ) * ((k : ℝ) * (4 * ypow k 35)) ≤ ypow k 33 / 1000 := by
    have := ck2_ypow_le hk (c := 4000) 33 (by norm_num)
    nlinarith [ypow_pos hk 35]
  have h4 : (k : ℝ) * (uHZ / (1000 * (k : ℝ) ^ 2)) ≤ ypow k 3 / 1000 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have e1 : (k : ℝ) * uHZ ≤ (k : ℝ) * ypow k 3 := mul_le_mul_of_nonneg_left hu hkp.le
    have e2 : (k : ℝ) * ypow k 3 ≤ (k : ℝ) ^ 2 * ypow k 3 :=
      mul_le_mul_of_nonneg_right hkk (ypow_pos hk 3).le
    nlinarith
  have h5 : ypow k 33 ≤ ypow k 3 := ypow_anti hk (by norm_num)
  have h6 : (k : ℝ) * ((ypow k 35 + 2 * ((10 + L) * ypow k 40 + 2 * m' * ypow k 8300)) +
      (2 * m' + 1) * ypow k 40) ≤ (k : ℝ) * (4 * ypow k 35) := by
    apply mul_le_mul_of_nonneg_left _ hkp.le; linarith
  have h7 := mul_le_mul_of_nonneg_left h6 hkp.le
  have h8 := ypow_pos hk 3
  nlinarith

/-- The unclipped margin: `(2m + 1) thr + F / 8 < (F - δ) / 2`. -/
lemma clip_fit {m' : ℕ} (hm : m' ≤ k) :
    (2 * (m' : ℝ) + 1) * thr k + ypow k 3 / 8 < (ypow k 3 - ypow k 8300) / 2 := by
  have hm' : (m' : ℝ) ≤ k := by exact_mod_cast hm
  unfold thr
  have h1 : (2 * (m' : ℝ) + 1) * ypow k 40 ≤ ypow k 39 := by
    have := ck_ypow_le hk (c := 3) 39 (by norm_num)
    have := (ypow_pos hk 40).le
    have hk1 := kr_ge_one hk
    nlinarith
  have h2 : ypow k 39 ≤ ypow k 4 / 1000 := ypow_le_ypow_div hk (by norm_num)
  have h3 : ypow k 8300 ≤ ypow k 4 / 1000 := ypow_le_ypow_div hk (by norm_num)
  have h4 : ypow k 4 ≤ ypow k 3 / 1000 := ypow_succ_le hk 3
  have h5 := ypow_pos hk 3
  linarith

/-- The base targets fit: `(TC + 2m + 9) F ≤ (1 - TC F) / k` with `TC = 1000 m + 101 + 2k`. -/
lemma base_fit {m : ℕ} (hm : m ≤ k) :
    (((1000 * m + 101 + 2 * k : ℕ) : ℝ) + 2 * m + 9) * ypow k 3 ≤
      (1 - ((1000 * m + 101 + 2 * k : ℕ) : ℝ) * ypow k 3) / k := by
  have hk1 := kr_ge_one hk
  have hkp := kr_pos hk
  have hm' : (m : ℝ) ≤ k := by exact_mod_cast hm
  push_cast
  have hT : (1000 * (m : ℝ) + 101 + 2 * k) ≤ 1103 * k := by linarith
  have hy : (k : ℝ) ^ 2 * ypow k 3 ≤ 1 / 1000000000 := by
    have := ck2_ypow_le hk (c := 1000000) 1 (by norm_num)
    have h1 := yB_le hk
    nlinarith
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have h0 := (ypow_pos hk 3).le
  have hy1 : (k : ℝ) * ypow k 3 ≤ 1 / 1000000000 :=
    (mul_le_mul_of_nonneg_right hkk h0).trans hy
  have hmk : (m : ℝ) * k * ypow k 3 ≤ (k : ℝ) ^ 2 * ypow k 3 := by
    have : (m : ℝ) * k ≤ (k : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this h0
  have hmy : (m : ℝ) * ypow k 3 ≤ (k : ℝ) * ypow k 3 := mul_le_mul_of_nonneg_right hm' h0
  rw [le_div_iff₀ hkp]
  have e : ((1000 * (m : ℝ) + 101 + 2 * k + 2 * m + 9) * ypow k 3) * k +
      (1000 * (m : ℝ) + 101 + 2 * k) * ypow k 3 =
      1002 * ((m : ℝ) * k * ypow k 3) + 110 * ((k : ℝ) * ypow k 3) +
        2 * ((k : ℝ) ^ 2 * ypow k 3) + 1000 * ((m : ℝ) * ypow k 3) + 101 * ypow k 3 +
          2 * ((k : ℝ) * ypow k 3) := by ring
  have hy3 : ypow k 3 ≤ (k : ℝ) * ypow k 3 := by nlinarith
  nlinarith

end FineNumeric


/-! ## Part 16: The result, its validity and the protocol -/

section AssemblyDefs

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- Index of the comparison spare of layout `a` among the special slots (`spare₁`, `spare₂`). -/
def sIdx (a : Fin 2) : Fin 8 := ⟨2 + a.val, by omega⟩

/-- The title order of the shell grants: the depot first. -/
def tOrdOf (hk : 1 ≤ k) (d : Fin k) : Fin k ≃ Fin k := Equiv.swap ⟨0, hk⟩ d

lemma tOrdOf_zero (hk : 1 ≤ k) (d : Fin k) : tOrdOf hk d ⟨0, hk⟩ = d := by
  unfold tOrdOf; exact Equiv.swap_apply_left _ _

/-- One completed layout: its cuts, the arm owners, the holdings (the atoms of each title), the
open-edge readings in raw units, the matching and one signed witness per row. -/
structure FineLay (k : ℕ) (S : PreparedStock P) where
  cuts : Cuts k
  own : Fin S.numForeground × Bool → Fin k
  hold : Fin k → List CakeSlot
  obs : Fin k → Fin k → ℝ
  M : Fin k ≃ Fin k
  wit : Fin k → Wit k

/-- How the foreground was used: the calibration failed, a low-window witness was found (both with
the arms parked at the depot), or the pairs were placed at Lemma C.2 sites with nominated edges and,
possibly, a high-window witness. -/
inductive FineMode (k : ℕ)
  | uncal
  | low (w : Wit k)
  | nominated (desig : Finset (Fin k × Fin k)) (hi : Option (Wit k))

/-- The two completed layouts of the fine branch. -/
structure FineStoppedPair (k : ℕ) (S : PreparedStock P) where
  tOrd : Fin k ≃ Fin k
  lay : Fin 2 → FineLay k S
  mode : FineMode k

/-- Result of the fine layout builder. -/
inductive FineLayoutResult (S : PreparedStock P)
  | earlyExit (out : UnitLastOutcome k)
  | stopped (pair : FineStoppedPair k S)

/-- Validity of layout `a`. -/
structure FineLay.Valid (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (P : StockParams (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (S : PreparedStock P)
    (hk : 1 ≤ k) (tOrd : Fin k ≃ Fin k) (a : Fin 2) (L : FineLay k S) : Prop where
  hold_eq : L.hold = layHold S a L.cuts tOrd P.d_dep L.own
  cuts : CutsOK S a L.cuts
  shell_cons : IsConsecutiveShellPartition hk (S.specialSlots.slotAt (tIdx a)) L.cuts.shellG
  shell_val : ∀ t, B.normVal W P.r_ref (L.cuts.shellG t).toSet = P.F / k
  layout : LayoutValid (Set.Ioc 0 1 \ S.C0.toSet) L.hold
  obs : ∀ i t, (i, t) ∈ P.G.edges → L.obs i t = (W i).val (slotListSet (L.hold t))
  matching : P.G.IsPerfectMatching L.M
  short : ∀ i, P.G.rowShortfall (fun i' t => table i' t + L.obs i' t) L.M i ≤
    pList k * B.rawBankVal i * (L.wit i).D
  wit : ∀ i, (L.wit i).row = i ∧ (L.wit i).hostX = S.specialSlots.slotAt (wIdx a) ∧
    (L.wit i).hostY = S.specialSlots.slotAt (sIdx a) ∧ (L.wit i).Valid W B P.r_ref

/-- Validity of the mode. -/
def FineMode.Valid (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (P : StockParams (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (S : PreparedStock P)
    (cal : CalibrationPrefixResult (Fin k)) (lay : Fin 2 → FineLay k S) : FineMode k → Prop
  | .uncal => cal.passed = false ∧ ∀ a, (lay a).own = fun _ => P.d_dep
  | .low w => cal.passed = true ∧ (∀ a, (lay a).own = fun _ => P.d_dep) ∧
      w.Valid W B P.r_ref ∧ w.hostX = S.specialSlots.slotAt (wIdx 0) ∧
      w.hostY = S.specialSlots.calHostZ ∧ P.q * S.bVal w.row / 8 ≤ w.D
  | .nominated D hi => cal.passed = true ∧ (lay 0).own = (lay 1).own ∧ D ⊆ P.G.edges ∧
      (min P.m (Finset.univ.sup P.G.buyerDeg) ≤ 32 * D.card ∨
        ¬ (P.G.filterEdges (· ∉ D)).IsElementary) ∧
      (hi = none → ∀ i t, (i, t) ∈ D → markThrL P * (W i).val S.C0.toSet ≤
        (table i ((lay 0).M i) + (lay 0).obs i ((lay 0).M i)) - (table i t + (lay 0).obs i t)) ∧
      (∀ w, hi = some w → w.Valid W B P.r_ref ∧
        w.hostX ∈ [S.specialSlots.slotAt (sIdx 0), S.specialSlots.slotAt (wIdx 0),
          S.specialSlots.calHostZ] ∧
        w.hostY ∈ [S.specialSlots.slotAt (sIdx 0), S.specialSlots.slotAt (wIdx 0),
          S.specialSlots.calHostZ] ∧
        markThrL P * S.bVal w.row / pList k ≤ w.D)

/-- Validity of a stopped pair. -/
def FineStoppedPair.Valid (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (P : StockParams (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (S : PreparedStock P)
    (cal : CalibrationPrefixResult (Fin k)) (hk : 1 ≤ k) (pr : FineStoppedPair k S) : Prop :=
  pr.tOrd ⟨0, hk⟩ = P.d_dep ∧ (∀ a, (pr.lay a).Valid W B P table S hk pr.tOrd a) ∧
    pr.mode.Valid W B P table S cal pr.lay

/-- Validity of the result. -/
def FineLayoutResult.Valid (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (P : StockParams (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (S : PreparedStock P)
    (cal : CalibrationPrefixResult (Fin k)) (hk : 1 ≤ k) : FineLayoutResult S → Prop
  | .earlyExit out => ExitOK W P.G table P.m out
  | .stopped pr => pr.Valid W B P table S cal hk

/-! ### The protocol -/

/-- The foreground `F`-test on the recorded arm readings. -/
noncomputable def fgTest (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (S : PreparedStock P)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) : Ex k Unit :=
  testE (fun p : (Fin S.numForeground × Bool) × Fin k => P.δ_raw < |fgv fgL fgR p.1 p.2 - P.F|)
    (fun p => unitMeasured table P.G M (armSlot S p.1) p.2 P.r_ref)

/-- Read both working slots in every row. -/
noncomputable def readWv (B : EntranceBank k (Fin k)) (S : PreparedStock P) :
    RWTree k (Fin 2 × Fin k → ℝ) :=
  runFun fun p => B.evalNormSlot p.2 (S.specialSlots.slotAt (wIdx p.1))

/-- The outcome of the face prelude. -/
inductive PreMode (k m' : ℕ)
  | uncal
  | low (w : Wit k)
  | nom (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ)

open Classical in
/-- The face prelude: on a passed calibration, mark the face debits on `W₁`, test them, and run the
low-window test on the first pair whose witness interval the reference sees below `u H_Z`. -/
noncomputable def prelude (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (B : EntranceBank k (Fin k)) (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (cal : CalibrationPrefixResult (Fin k)) (wv : Fin 2 × Fin k → ℝ) :
    Ex k (PreMode k S.numForeground) :=
  if cal.passed = true then
    bindE (okE (runFun (debStep B P.r_ref (S.specialSlots.slotAt (wIdx 0)) (fun i => wv (0, i))
        P.F P.δ_raw fgL fgR))) fun dp =>
      bindE (debTest table P.G M P.r_ref (S.specialSlots.slotAt (wIdx 0)) dp) fun _ =>
        if h : ∃ s, |debRef dp (s, true) (S.fgWitness s) - debRef dp (s, false) (S.fgWitness s)| <
            uWin P * cal.zVal P.r_ref then
          okE ((lowWin B P.r_ref (uWin P) (S.specialSlots.slotAt (wIdx 0)) S.specialSlots.calHostZ
            cal.Z dp S.fgWitness h.choose).map PreMode.low)
        else .pure (.ok (.nom dp))
  else .pure (.ok .uncal)

/-- A completed layout from its run. -/
noncomputable def toLay (table : Fin k → Fin k → ℝ) (B : EntranceBank k (Fin k))
    (S : PreparedStock P) (tOrd : Fin k ≃ Fin k) (d : Fin k)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (a : Fin 2) (c₀ : Cuts k) (res : LayRes k S) :
    FineLay k S :=
  ⟨layCuts c₀ res.g, res.pl.own, layHold S a (layCuts c₀ res.g) tOrd d res.pl.own,
    layObs table B S tOrd d res fgL fgR, res.pl.M, res.wit⟩

/-- The initial cuts of layout `a` from the shared stage. -/
def cutsOf (S : PreparedStock P) (sh : SharedRes k S) (a : Fin 2) : Cuts k :=
  ⟨sh.baseG, sh.shell a, fun _ => S.specialSlots.slotAt (wIdx a)⟩

/-- The arm counts of the fixed placement: all arms at the depot. -/
def nArmDepot (S : PreparedStock P) (d t : Fin k) : ℕ := if t = d then 2 * S.numForeground else 0

/-- The face term of plain layouts: the arm values at their owner. -/
noncomputable def faceOwn (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (own : Fin S.numForeground × Bool → Fin k) (i t : Fin k) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => own x = t), fgv fgL fgR x i

/-- The two fixed-placement layouts, with the arms parked at the depot. -/
noncomputable def runFixedPair (hk : 1 ≤ k) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (B : EntranceBank k (Fin k)) (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (wv : Fin 2 × Fin k → ℝ) (mode : FineMode k) : Ex k (FineStoppedPair k S) :=
  bindE (okE (runShared hk B P.r_ref S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep
      (nArmDepot S P.d_dep))) fun sh =>
    bindE (runLay hk table P.G M P.r_ref B S fgL fgR P.F 0 (cutsOf S sh 0) (tOrdOf hk P.d_dep)
        P.d_dep (refvOf S P.F (baseTgt S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep
          (nArmDepot S P.d_dep) sh.compR) sh.compR)
        (faceOwn S fgL fgR (fun _ => P.d_dep)) (fun i => wv (0, i))
        (S.specialSlots.slotAt (sIdx 0)) (fun _ pr => plainPlan P.G (fun _ => P.d_dep) pr))
      fun res0 =>
      bindE (runLay hk table P.G M P.r_ref B S fgL fgR P.F 1 (cutsOf S sh 1) (tOrdOf hk P.d_dep)
          P.d_dep (refvOf S P.F (baseTgt S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep
            (nArmDepot S P.d_dep) sh.compR) sh.compR)
          (faceOwn S fgL fgR (fun _ => P.d_dep)) (fun i => wv (1, i))
          (S.specialSlots.slotAt (sIdx 1)) (fun _ pr => plainPlan P.G (fun _ => P.d_dep) pr))
        fun res1 => .pure (.ok ⟨tOrdOf hk P.d_dep, fun a => if a = 0 then
          toLay table B S (tOrdOf hk P.d_dep) P.d_dep fgL fgR 0 (cutsOf S sh 0) res0 else
          toLay table B S (tOrdOf hk P.d_dep) P.d_dep fgL fgR 1 (cutsOf S sh 1) res1, mode⟩)

open Classical in
/-- The high-window stage: test the least marked gap of each row, and run the high-window test on
the first nominated edge whose true gap is below `h c_i`. -/
noncomputable def hiStage (B : EntranceBank k (Fin k)) (r : Fin k) (lam mark : ℝ) (bVal : Fin k → ℝ)
    (W1 Zhost spare Z : CakeSlot) (T : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (D : Finset (Fin k × Fin k)) (Lf Rf : Fin k → Fin k → List CakeSlot) :
    RWTree k (Option (Wit k)) :=
  if h : ∃ p : Fin k × Fin k, p ∈ D ∧ T p.1 (M p.1) - T p.1 p.2 < mark * bVal p.1 then
    (highWin B r lam W1 Zhost spare Z h.choose.1 (Lf h.choose.1 h.choose.2)
      (Rf h.choose.1 h.choose.2)).map some
  else .pure none

/-- The nominated layouts: Lemma C.2 sites, the boosted first layout, the plain second layout in the
same placement, and the high-window stage. -/
noncomputable def runNomPair (hk : 1 ≤ k) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (B : EntranceBank k (Fin k)) (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (cal : CalibrationPrefixResult (Fin k)) (wv : Fin 2 × Fin k → ℝ)
    (dp : Fin S.numForeground × Fin k → ℝ × ℝ × ℝ × ℝ) : Ex k (FineStoppedPair k S) :=
  bindE (okE (runShared hk B P.r_ref S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep
      (nArmSites (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).1
        (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).2)))
    fun sh =>
    bindE (runLay hk table P.G M P.r_ref B S fgL fgR P.F 0 (cutsOf S sh 0) (tOrdOf hk P.d_dep)
        P.d_dep (refvOf S P.F (baseTgt S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep
          (nArmSites (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).1
            (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).2)
          sh.compR) sh.compR)
        (fun _ t => (nArmSites
          (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).1
          (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).2 t : ℝ) *
            (P.F + P.δ_raw))
        (fun i => wv (0, i)) (S.specialSlots.slotAt (sIdx 0))
        (fun _ pr => boostPlan P.G M (S.specialSlots.slotAt (wIdx 0)) dp
          (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).1
          (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).2
          (etaNom (uWin P) (cal.zVal P.r_ref) dp) pr))
      fun res0 =>
      bindE (runLay hk table P.G M P.r_ref B S fgL fgR P.F 1 (cutsOf S sh 1) (tOrdOf hk P.d_dep)
          P.d_dep (refvOf S P.F (baseTgt S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep
            (nArmSites
              (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).1
              (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).2)
            sh.compR) sh.compR)
          (faceOwn S fgL fgR res0.pl.own) (fun i => wv (1, i)) (S.specialSlots.slotAt (sIdx 1))
          (fun _ pr => plainPlan P.G res0.pl.own pr))
        fun res1 =>
        bindE (okE (hiStage B P.r_ref (lamHW P) (markThrL P) S.bVal (S.specialSlots.slotAt (wIdx 0))
            S.specialSlots.calHostZ (S.specialSlots.slotAt (sIdx 0)) cal.Z
            (trueN table B S (tOrdOf hk P.d_dep) P.d_dep res0.pv fgL fgR res0.pl.own res0.gv)
            res0.pl.M res0.pl.desig
            (listL res0.g (S.specialSlots.slotAt (wIdx 0)) res0.pr res0.pl.debL res0.pl.M)
            (listR res0.g (S.specialSlots.slotAt (wIdx 0)) res0.pr res0.pl.debL res0.pl.M)))
          fun hi => .pure (.ok ⟨tOrdOf hk P.d_dep, fun a => if a = 0 then
            toLay table B S (tOrdOf hk P.d_dep) P.d_dep fgL fgR 0 (cutsOf S sh 0) res0 else
            toLay table B S (tOrdOf hk P.d_dep) P.d_dep fgL fgR 1 (cutsOf S sh 1) res1,
            .nominated res0.pl.desig hi⟩)

/-- **The fine layout builder.** -/
noncomputable def runFineLayout (hk : 1 ≤ k) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (B : EntranceBank k (Fin k)) (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (cal : CalibrationPrefixResult (Fin k)) : RWTree k (FineLayoutResult S) :=
  (bindE (fgTest table M S fgL fgR) fun _ =>
    bindE (okE (readWv B S)) fun wv =>
      bindE (prelude table M B S fgL fgR cal wv) fun pm =>
        match pm with
        | .uncal => runFixedPair hk table M B S fgL fgR wv .uncal
        | .low w => runFixedPair hk table M B S fgL fgR wv (.low w)
        | .nom dp => runNomPair hk table M B S fgL fgR cal wv dp).map fun e =>
    match e with
    | .error o => .earlyExit o
    | .ok pr => .stopped pr

end AssemblyDefs


/-! ## Part 17: Specifications of the stages -/

section StageSpecs

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The facts of the fine branch used by the layout builder. -/
structure FineCtx (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (P : StockParams (Fin k) (Fin k)) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (S : PreparedStock P) (fgL fgR : Fin S.numForeground → Fin k → ℝ)
    (cal : CalibrationPrefixResult (Fin k)) : Prop where
  C : InnerCtx W B P.G table M
  num : FineNum P
  hS : PreparedStockValid B W P S
  hfine : S.kind = .fine
  hfg : FgRead B W S fgL fgR
  hbpos : ∀ i, 0 < S.bVal i
  hwitq : ∀ s, P.q * S.bVal (S.fgWitness s) ≤
    |B.normVal W (S.fgWitness s) (S.fgLeft s).toSet - B.normVal W (S.fgWitness s) (S.fgRight s).toSet|
  hZsub : cal.Z.toSet ⊆ S.specialSlots.calHostZ.toSet
  hbZ : ∀ i, S.bVal i ≤ B.normVal W i cal.Z.toSet
  hzVal : ∀ i, cal.zVal i = B.normVal W i cal.Z.toSet
  hZr : 0 < B.normVal W P.r_ref cal.Z.toSet
  hpass : cal.passed = true → ∀ i, B.normVal W i cal.Z.toSet ≤ 2 * S.bVal i
  hElem : P.G.IsElementary

theorem fineCtx_of_post {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} (C : InnerCtx W B P.G table M)
    (hnum : FineNum P) (hElem : P.G.IsElementary) {S : PreparedStock P}
    {fgL fgR : Fin S.numForeground → Fin k → ℝ} {thr' : Fin S.numForeground → ℝ}
    {zHost : Fin k → ℝ} {cal : CalibrationPrefixResult (Fin k)}
    (h : OracleLastStep1.CalibratedPost B W P (.fine S fgL fgR thr' zHost cal)) :
    FineCtx W B P table M S fgL fgR cal := by
  obtain ⟨hS, hfine, hfg, hpos, -, -, -, -, hZsub, hzVal, -, hbZ, hZr, hpass, -⟩ := h
  exact ⟨C, hnum, hS, hfine, hfg, hpos, fun s => ((hS.hFine hfine).2 s).1, hZsub, hbZ, hzVal, hZr,
    fun hp i => (hpass hp i).2, hElem⟩

namespace FineCtx

variable {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
  {cal : CalibrationPrefixResult (Fin k)}

lemma hk (FC : FineCtx W B P table M S fgL fgR cal) : 1 ≤ k := FC.C.hk

lemma m_eq (FC : FineCtx W B P table M S fgL fgR cal) : S.numForeground = P.m :=
  (FC.hS.hNonemptyCutoff (by rw [FC.hfine]; decide)).2.2.1

lemma m_le (FC : FineCtx W B P table M S fgL fgR cal) : S.numForeground ≤ k := by
  have h1 := P.hmk; have h2 := FC.num.hPk; have h3 := FC.m_eq; omega

lemma m_pos (FC : FineCtx W B P table M S fgL fgR cal) : 1 ≤ S.numForeground := by
  rw [FC.m_eq]; exact P.hm1

lemma spec_ref (FC : FineCtx W B P table M S fgL fgR cal) (j : Fin 8) :
    B.normVal W P.r_ref (S.specialSlots.slotAt j).toSet = P.F := by
  obtain ⟨f8, -, hf8⟩ := special_eq_pub FC.hS
  rw [hf8]; exact FC.hS.hPubRef _

lemma spec_ftest (FC : FineCtx W B P table M S fgL fgR cal) (j : Fin 8) (i : Fin k) :
    |B.normVal W i (S.specialSlots.slotAt j).toSet - P.F| ≤ P.δ_raw := by
  obtain ⟨f8, -, hf8⟩ := special_eq_pub FC.hS
  rw [hf8]; exact FC.hS.hPubFTest _ i

lemma spec_disj (FC : FineCtx W B P table M S fgL fgR cal) {j j' : Fin 8} (h : j ≠ j') :
    Disjoint (S.specialSlots.slotAt j).toSet (S.specialSlots.slotAt j').toSet := by
  obtain ⟨f8, hinj, hf8⟩ := special_eq_pub FC.hS
  rw [hf8, hf8]; exact FC.hS.hDisjPub (hinj.ne h)

lemma spec_raw (FC : FineCtx W B P table M S fgL fgR cal) (j : Fin 8) :
    (W P.r_ref).val (S.specialSlots.slotAt j).toSet = P.F * B.rawBankVal P.r_ref := by
  rw [← FC.C.raw_mul_normVal, FC.spec_ref]

lemma calHost_eq (S : PreparedStock P) : S.specialSlots.calHostZ = S.specialSlots.slotAt 7 := rfl

lemma fg_arm (FC : FineCtx W B P table M S fgL fgR cal) (x : Fin S.numForeground × Bool)
    (i : Fin k) : fgv fgL fgR x i = B.normVal W i (armSlot S x).toSet := by
  unfold fgv armSlot; split_ifs
  · exact (FC.hfg x.1 i).1
  · exact (FC.hfg x.1 i).2

lemma fg_ref (FC : FineCtx W B P table M S fgL fgR cal) (x : Fin S.numForeground × Bool) :
    fgv fgL fgR x P.r_ref = P.F := by
  rw [FC.fg_arm]; unfold armSlot; split_ifs
  · exact (FC.hS.hFgRef x.1).1
  · exact (FC.hS.hFgRef x.1).2

end FineCtx

theorem fgTest_spec {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} {S : PreparedStock P}
    {fgL fgR : Fin S.numForeground → Fin k → ℝ} {cal : CalibrationPrefixResult (Fin k)}
    (FC : FineCtx W B P table M S fgL fgR cal) :
    RWTree.Spec W (PostE (ExitOK W P.G table P.m)
        (fun _ => ∀ x i, |fgv fgL fgR x i - P.F| ≤ P.δ_raw))
      (k * 3) (fgTest table M S fgL fgR) := by
  refine (spec_testE (Q := ExitOK W P.G table P.m) fun p hp => ?_).mono_post fun r hr => ?_
  · have hsub : (armSlot S p.1).toSet ⊆ Set.Ioc 0 1 := slot_sub_unit _
    refine unitMeasured_exitOK FC.C P.m _ hsub p.2 P.r_ref ?_
    have h1 : B.normVal W P.r_ref (armSlot S p.1).toSet = P.F := by
      rw [← FC.fg_arm]; exact FC.fg_ref p.1
    rw [← FC.fg_arm, h1]
    have h2 : gapThr k ≤ P.δ_raw := by
      rw [FC.num.hδ, gapThr_eq]; exact ypow_anti FC.hk (by norm_num)
    exact h2.trans hp.le
  · rcases r with o | u
    · exact hr
    · intro x i; have := hr (x, i); push Not at this; exact this

theorem readWv_spec (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (S : PreparedStock P) :
    RWTree.Spec W (fun wv => ∀ a i, wv (a, i) = B.normVal W i (S.specialSlots.slotAt (wIdx a)).toSet)
      (2 * k) (readWv B S) := by
  have h := spec_runFun (V := W)
    (fun (p : Fin 2 × Fin k) v => v = B.normVal W p.2 (S.specialSlots.slotAt (wIdx p.1)).toSet)
    (fun _ => 1) (fun p => B.evalNormSlot p.2 (S.specialSlots.slotAt (wIdx p.1)))
    (fun p => B.spec_evalNormSlot W _ _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul, mul_one] at h
  exact h.mono_post fun wv hwv a i => hwv (a, i)

/-- Postcondition of the prelude. -/
def PrePost (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (S : PreparedStock P)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (cal : CalibrationPrefixResult (Fin k)) :
    PreMode k S.numForeground → Prop
  | .uncal => cal.passed = false
  | .low w => cal.passed = true ∧ w.Valid W B P.r_ref ∧
      w.hostX = S.specialSlots.slotAt (wIdx 0) ∧ w.hostY = S.specialSlots.calHostZ ∧
      P.q * S.bVal w.row / 8 ≤ w.D
  | .nom dp => cal.passed = true ∧
      DebPost W B P.r_ref (S.specialSlots.slotAt (wIdx 0)) P.F P.δ_raw fgL fgR dp ∧
      (∀ x i, debRef dp x i ≤ thr k) ∧
      (∀ s, uWin P * cal.zVal P.r_ref ≤
        |debRef dp (s, true) (S.fgWitness s) - debRef dp (s, false) (S.fgWitness s)|)

/-- Cost of the prelude. -/
noncomputable def preCost (P : StockParams (Fin k) (Fin k)) (m' : ℕ) : ℕ :=
  4 * (m' * k) + k * 3 + lowCost (uWin P)

theorem prelude_spec {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)}
    {table : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} {S : PreparedStock P}
    {fgL fgR : Fin S.numForeground → Fin k → ℝ} {cal : CalibrationPrefixResult (Fin k)}
    (FC : FineCtx W B P table M S fgL fgR cal) (wv : Fin 2 × Fin k → ℝ)
    (hwv : ∀ a i, wv (a, i) = B.normVal W i (S.specialSlots.slotAt (wIdx a)).toSet)
    (hft : ∀ x i, |fgv fgL fgR x i - P.F| ≤ P.δ_raw) :
    RWTree.Spec W (PostE (ExitOK W P.G table P.m) (PrePost W B S fgL fgR cal))
      (preCost P S.numForeground) (prelude table M B S fgL fgR cal wv) := by
  classical
  have hk := FC.hk
  have hF := FC.num.hF
  have hδ := FC.num.hδ
  set W1 := S.specialSlots.slotAt (wIdx 0)
  unfold prelude preCost
  split_ifs with hp
  ·
    -- the debit targets fit in `W₁`
    have hfit : ∀ x i, 0 ≤ debTgt P.F P.δ_raw fgL fgR x i ∧
        debTgt P.F P.δ_raw fgL fgR x i ≤ wv (0, i) := by
      intro x i
      have h1 := abs_le.mp (hft x i)
      have h2 := abs_le.mp (FC.spec_ftest (wIdx 0) i)
      rw [← hwv] at h2
      have h3 : 3 * P.δ_raw ≤ P.F := by
        rw [hF, hδ]
        have := ypow_le_ypow_div hk (show 3 + 1 ≤ 8300 by norm_num)
        have := (ypow_pos hk 3).le
        linarith
      unfold debTgt
      constructor <;> linarith [h1.1, h1.2, h2.1]
    have hmarks := debMarks_spec W B P.r_ref W1 (fun i => wv (0, i)) P.F P.δ_raw fgL fgR
      (fun i => hwv 0 i) hfit
    rw [show 4 * (S.numForeground * k) + k * 3 + lowCost (uWin P) =
      4 * (S.numForeground * k) + (k * 3 + lowCost (uWin P)) by ring]
    refine spec_bindE (spec_okE hmarks) fun dp hdp => ?_
    rw [show k * 3 + lowCost (uWin P) = k * 3 + lowCost (uWin P) by rfl]
    refine spec_bindE (spec_testE (Q := ExitOK W P.G table P.m) fun p hbad => ?_) fun _ hok => ?_
    · -- a debit mark the reference values above `thr`
      refine unitMeasured_exitOK FC.C P.m _ (slot_sub_unit _) P.r_ref p.2 ?_
      obtain ⟨hmk, hr⟩ := hdp p.1 p.2
      have hni : B.normVal W p.2 (debSlot W1 dp p.1 p.2).toSet =
          debTgt P.F P.δ_raw fgL fgR p.1 p.2 := hmk.2.2.1
      rw [← hr, hni]
      have h1 := hfit p.1 p.2
      have h2 : debTgt P.F P.δ_raw fgL fgR p.1 p.2 ≤ 2 * P.δ_raw := by
        have := abs_le.mp (hft p.1 p.2); unfold debTgt; linarith
      have h3 : gapThr k ≤ thr k - 2 * P.δ_raw := by
        rw [gapThr_eq, hδ]; unfold thr
        have := ypow_le_ypow_div hk (show 40 + 1 ≤ 8300 by norm_num)
        have := ypow_anti hk (show 8300 ≤ 19000 by norm_num)
        have := (ypow_pos hk 40).le
        linarith
      have h4 := gapThr_pos hk
      rw [abs_of_pos (by linarith)]
      linarith
    · have hsmall : ∀ x i, debRef dp x i ≤ thr k := fun x i => by
        have := hok (x, i); push Not at this; exact this
      split_ifs with hlow
      · -- the low-window test
        set s₀ := hlow.choose
        set wt := S.fgWitness s₀
        have hlow₀ := hlow.choose_spec
        have hraw := B.hRawPos wt
        have hrawr := B.hRawPos P.r_ref
        have hc : (W wt).val S.C0.toSet = S.bVal wt * B.rawBankVal wt := by
          rw [FC.hS.hbVal, FC.C.raw_mul_normVal]
        have hcpos : 0 < (W wt).val S.C0.toSet := by rw [hc]; exact mul_pos (FC.hbpos wt) hraw
        have hW1Z : Disjoint W1.toSet S.specialSlots.calHostZ.toSet :=
          FC.spec_disj (j := wIdx 0) (j' := 7) (by decide)
        obtain ⟨hmT, -⟩ := hdp (s₀, true) wt
        obtain ⟨hmF, -⟩ := hdp (s₀, false) wt
        simp only [↓reduceIte, Bool.false_eq_true] at hmT hmF
        have hivl : ∀ v : CakeValuation, v.val (pairIvl W1 dp S.fgWitness s₀).toSet =
            |v.val (W1.prefixAt (dp (s₀, wt)).1).toSet - v.val (W1.prefixAt (dp (s₀, wt)).2.1).toSet| :=
          fun v => val_ivl v W1 ⟨hmT.1, hmT.2.1⟩ ⟨hmF.1, hmF.2.1⟩
        have hu := ypow_pos hk 504
        have huW : uWin P = ypow k 504 := by
          unfold uWin; rw [FC.num.hq, ← ypow_add]
        have hq : P.q = ypow k 498 := FC.num.hq
        refine (spec_okE ((lowWin_spec FC.C P.r_ref (ε := P.q) (c := (W wt).val S.C0.toSet) W1
          S.specialSlots.calHostZ cal.Z dp S.fgWitness s₀ hW1Z FC.hZsub hcpos ?_ ?_ ?_ ?_ ?_ ?_ ?_).map
            fun w hw => ?_)).mono_budget (le_refl _)
        · rw [← FC.C.raw_mul_normVal]; exact mul_pos FC.hZr hrawr
        · rw [← FC.C.raw_mul_normVal, hc]
          have := FC.hpass hp wt
          nlinarith [FC.hbpos wt]
        · rw [huW]; exact hu
        · rw [huW]; exact (ypow_anti hk (Nat.zero_le _)).trans (by rw [ypow_def, pow_zero])
        · rw [huW, hq]
          have := ypow_le_ypow_div hk (show 498 + 1 ≤ 504 by norm_num)
          have := (ypow_pos hk 498).le
          linarith
        · have e1 : (W wt).val (W1.prefixAt (dp (s₀, wt)).1).toSet =
              debTgt P.F P.δ_raw fgL fgR (s₀, true) wt * B.rawBankVal wt := by
            rw [← FC.C.raw_mul_normVal, hmT.2.2.1]
          have e2 : (W wt).val (W1.prefixAt (dp (s₀, wt)).2.1).toSet =
              debTgt P.F P.δ_raw fgL fgR (s₀, false) wt * B.rawBankVal wt := by
            rw [← FC.C.raw_mul_normVal, hmF.2.2.1]
          rw [hivl, e1, e2, hc, ← sub_mul, abs_mul, abs_of_pos hraw]
          have hw := FC.hwitq s₀
          rw [← (FC.hfg s₀ wt).1, ← (FC.hfg s₀ wt).2] at hw
          unfold debTgt fgv
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [show P.F + P.δ_raw - fgL s₀ wt - (P.F + P.δ_raw - fgR s₀ wt) = -(fgL s₀ wt - fgR s₀ wt)
            by ring, abs_neg]
          nlinarith
        · obtain ⟨-, hrT⟩ := hdp (s₀, true) wt
          obtain ⟨-, hrF⟩ := hdp (s₀, false) wt
          simp only [debSlot, debRef, ↓reduceIte, Bool.false_eq_true] at hrT hrF
          have e1 : (W P.r_ref).val (W1.prefixAt (dp (s₀, wt)).1).toSet =
              (dp (s₀, wt)).2.2.1 * B.rawBankVal P.r_ref := by
            rw [← FC.C.raw_mul_normVal, ← hrT]
          have e2 : (W P.r_ref).val (W1.prefixAt (dp (s₀, wt)).2.1).toSet =
              (dp (s₀, wt)).2.2.2 * B.rawBankVal P.r_ref := by
            rw [← FC.C.raw_mul_normVal, ← hrF]
          have e3 : (W P.r_ref).val cal.Z.toSet = B.normVal W P.r_ref cal.Z.toSet *
              B.rawBankVal P.r_ref := (FC.C.raw_mul_normVal _ _).symm
          rw [hivl, e1, e2, e3, ← sub_mul, abs_mul, abs_of_pos hrawr]
          have h1 : |(dp (s₀, wt)).2.2.1 - (dp (s₀, wt)).2.2.2| <
              uWin P * B.normVal W P.r_ref cal.Z.toSet := by
            have := hlow₀
            simp only [debRef, ↓reduceIte, Bool.false_eq_true] at this
            rw [← FC.hzVal]; exact this
          have h2 := mul_le_mul_of_nonneg_right h1.le hrawr.le
          rw [mul_assoc] at h2
          exact h2
        · obtain ⟨hrow, hx, hy, hv, hD⟩ := hw
          refine ⟨hp, hv, hx, hy, ?_⟩
          rw [hrow]
          rw [hc] at hD
          have : P.q * (S.bVal wt * B.rawBankVal wt) / 8 / B.rawBankVal wt = P.q * S.bVal wt / 8 := by
            field_simp
          rw [this] at hD
          exact hD
      · exact .pure ⟨hp, hdp, hsmall, fun s => by push Not at hlow; exact hlow s⟩
  · exact .pure (show cal.passed = false by simpa using hp)

end StageSpecs


/-! ## Part 18: The layouts under the fine context -/

section LayoutsCtx

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}
variable {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
  {cal : CalibrationPrefixResult (Fin k)}

/-- The reference values of a layout run. -/
noncomputable def refvSh (S : PreparedStock P) (d : Fin k) (nArm : Fin k → ℕ) (sh : SharedRes k S) :
    LIdx S → ℝ :=
  refvOf S P.F (baseTgt S P.F (1 - (P.totalCutCount : ℝ) * P.F) d nArm sh.compR) sh.compR

lemma wIdx_ne_sIdx (a : Fin 2) : wIdx a ≠ sIdx a := by fin_cases a <;> decide

lemma pList_ge {m' : ℕ} (hk : 1 ≤ k) (hm : m' ≤ k) :
    (2 * (6 * ((4 + 2 * m' : ℕ) : ℝ) + 4)) ≤ pList k := by
  unfold pList
  have : (m' : ℝ) ≤ k := by exact_mod_cast hm
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  linarith

theorem runLay_ctx (FC : FineCtx W B P table M S fgL fgR cal) {nArm : Fin k → ℕ}
    {sh : SharedRes k S}
    (hsh : SharedPost W B P.r_ref S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep nArm FC.hk sh)
    (a : Fin 2) (faceN : Fin k → Fin k → ℝ) (σ : ℝ) (wv : Fin 2 × Fin k → ℝ)
    (hwv : ∀ a i, wv (a, i) = B.normVal W i (S.specialSlots.slotAt (wIdx a)).toSet)
    (plan : (Fin k × LIdx S → ℝ) → (Fin k × Fin k → ℝ × ℝ) → Plan k S.numForeground)
    (hplan : ∀ pv pr, FixPost W B P.G S a (cutsOf S sh a) (tOrdOf FC.hk P.d_dep) P.d_dep
        (refvSh S P.d_dep nArm sh) pv →
      PrefPost W B P.G P.r_ref (S.specialSlots.slotAt (wIdx a))
        (dTgt P.G (aN table B S (tOrdOf FC.hk P.d_dep) P.d_dep pv faceN) (fun i => wv (a, i))) pr →
      PlanOK W B P.G P.r_ref S (S.specialSlots.slotAt (wIdx a)) fgL fgR faceN P.F σ pr (plan pv pr)) :
    RWTree.Spec W (PostE (ExitOK W P.G table P.m)
        (LayPost W B P.G P.r_ref S fgL fgR table P.F σ a (cutsOf S sh a) (tOrdOf FC.hk P.d_dep)
          P.d_dep (refvSh S P.d_dep nArm sh) faceN (fun i => wv (a, i))
          (S.specialSlots.slotAt (sIdx a)) plan))
      (layCost P.G S (tOrdOf FC.hk P.d_dep) P.d_dep)
      (runLay FC.hk table P.G M P.r_ref B S fgL fgR P.F a (cutsOf S sh a) (tOrdOf FC.hk P.d_dep)
        P.d_dep (refvSh S P.d_dep nArm sh) faceN (fun i => wv (a, i))
        (S.specialSlots.slotAt (sIdx a)) plan) := by
  have hk := FC.hk
  have hF := FC.num.hF
  have hδ := FC.num.hδ
  have hFpos := P.hF_pos
  have hrawr := B.hRawPos P.r_ref
  refine runLay_spec FC.C S fgL fgR (δ := P.δ_raw) a (cutsOf S sh a) (tOrdOf hk P.d_dep) P.d_dep
    (refvSh S P.d_dep nArm sh) faceN (fun i => wv (a, i)) (S.specialSlots.slotAt (sIdx a)) plan
    (fun x hx => refv_correct FC.hS hsh rfl a x hx) (fun i => hwv a i) (FC.spec_ref _)
    (FC.spec_disj (wIdx_ne_sIdx a)) ?_ (fun i => ?_) ?_ ?_ hplan
  · rw [FC.spec_raw, FC.spec_raw]
    nlinarith
  · have := abs_le.mp (FC.spec_ftest (wIdx a) i)
    rw [hwv]; linarith
  · rw [hF, hδ]
    have := ypow_anti hk (show 3 ≤ 8300 by norm_num)
    linarith
  · rw [hF, hδ]; exact clip_fit hk FC.m_le

theorem lay_valid (FC : FineCtx W B P table M S fgL fgR cal) {nArm : Fin k → ℕ}
    {sh : SharedRes k S}
    (hsh : SharedPost W B P.r_ref S P.F (1 - (P.totalCutCount : ℝ) * P.F) P.d_dep nArm FC.hk sh)
    {a : Fin 2} {faceN : Fin k → Fin k → ℝ} {σ : ℝ} {wv : Fin k → ℝ}
    {planF : (Fin k × LIdx S → ℝ) → (Fin k × Fin k → ℝ × ℝ) → Plan k S.numForeground}
    {res : LayRes k S}
    (h : LayPost W B P.G P.r_ref S fgL fgR table P.F σ a (cutsOf S sh a) (tOrdOf FC.hk P.d_dep)
      P.d_dep (refvSh S P.d_dep nArm sh) faceN wv (S.specialSlots.slotAt (sIdx a)) planF res) :
    (toLay table B S (tOrdOf FC.hk P.d_dep) P.d_dep fgL fgR a (cutsOf S sh a) res).Valid W B P table S
      FC.hk (tOrdOf FC.hk P.d_dep) a := by
  obtain ⟨hc, hlv, hobs, hshort⟩ := lay_facts FC.C FC.hS FC.hfg h hsh.base (hsh.shell a)
  refine ⟨rfl, hc, hsh.shell_cons a, hsh.shell_val a, hlv, hobs, h.plan.M_perfect, fun i => ?_,
    fun i => ?_⟩
  · refine (hshort i).trans ?_
    have hD : 0 ≤ (res.wit i).D := by
      rw [((h.wit i).2.2.2.1).2.2.2.2]; exact abs_nonneg _
    have hp := pList_ge FC.hk FC.m_le
    have hr := (B.hRawPos i).le
    change B.rawBankVal i * ((2 * (6 * ((4 + 2 * S.numForeground : ℕ) : ℝ) + 4)) * (res.wit i).D) ≤
      pList k * B.rawBankVal i * (res.wit i).D
    nlinarith [mul_le_mul_of_nonneg_right hp hD]
  · obtain ⟨h1, h2, h3, h4, -⟩ := h.wit i
    exact ⟨h1, h2, h3, h4⟩

/-- The face term of a plain layout is within `2 m δ` of `n_t F`. -/
lemma faceOwn_dev (hft : ∀ x i, |fgv fgL fgR x i - P.F| ≤ P.δ_raw) (own : Fin S.numForeground × Bool → Fin k)
    (nArm : Fin k → ℕ) (hcard : ∀ t, (Finset.univ.filter (fun x => own x = t)).card = nArm t)
    (i t : Fin k) :
    |faceOwn S fgL fgR own i t - nArm t * P.F| ≤ 2 * S.numForeground * P.δ_raw := by
  have hδ0 : 0 ≤ P.δ_raw := P.hδ_pos.le
  unfold faceOwn
  rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ P.δ_raw fun x _ => hft x i).trans ?_
  rw [nsmul_eq_mul]
  have : ((Finset.univ.filter (fun x => own x = t)).card : ℝ) ≤ 2 * S.numForeground := by
    exact_mod_cast card_filter_le_two_m own t
  nlinarith

/-- The common entrance bound `t₀`. -/
noncomputable def tZero (S : PreparedStock P) : ℝ :=
  tau_0_tol 35 k + 2 * ((10 + (compList S).length) * thr k + 2 * S.numForeground * P.δ_raw)

lemma tZero_nonneg (FC : FineCtx W B P table M S fgL fgR cal) : 0 ≤ tZero (k := k) S := by
  unfold tZero
  have := thr_pos FC.hk
  have := P.hδ_pos
  have : 0 ≤ tau_0_tol 35 k := by rw [tau0_eq_ypow]; exact (ypow_pos FC.hk 35).le
  positivity

/-- The matched deficit of every row is at most `t₀`. -/
lemma dTgt_le_tZero (FC : FineCtx W B P table M S fgL fgR cal) {nArm : Fin k → ℕ}
    {sh : SharedRes k S} {a : Fin 2} {faceN : Fin k → Fin k → ℝ} {wv : Fin k → ℝ}
    {pv : Fin k × LIdx S → ℝ}
    (hpv : FixPost W B P.G S a (cutsOf S sh a) (tOrdOf FC.hk P.d_dep) P.d_dep
      (refvSh S P.d_dep nArm sh) pv)
    (hface : ∀ i t, |faceN i t - nArm t * P.F| ≤ 2 * S.numForeground * P.δ_raw) (i : Fin k) :
    dTgt P.G (aN table B S (tOrdOf FC.hk P.d_dep) P.d_dep pv faceN) wv i (M i) ≤ tZero S := by
  have h1 := aN_entrance FC.C hpv (F := P.F) (β := baseLevel S P.F (1 - (P.totalCutCount : ℝ) * P.F)
    P.d_dep nArm sh.compR) (nArm := nArm)
    (fun t => refv_level (tOrdOf FC.hk P.d_dep) P.d_dep nArm sh.compR t) hface i
  have h2 := min_le_right (wv i / 2)
    (rowMaxN P.G (aN table B S (tOrdOf FC.hk P.d_dep) P.d_dep pv faceN) i -
      aN table B S (tOrdOf FC.hk P.d_dep) P.d_dep pv faceN i (M i))
  unfold dTgt tZero
  linarith

/-- The plain plan is valid in every layout. -/
theorem plain_hplan (FC : FineCtx W B P table M S fgL fgR cal)
    (hft : ∀ x i, |fgv fgL fgR x i - P.F| ≤ P.δ_raw) {nArm : Fin k → ℕ} {sh : SharedRes k S}
    (a : Fin 2) (own : Fin S.numForeground × Bool → Fin k)
    (hcard : ∀ t, (Finset.univ.filter (fun x => own x = t)).card = nArm t) (wv : Fin k → ℝ)
    (pv : Fin k × LIdx S → ℝ) (pr : Fin k × Fin k → ℝ × ℝ)
    (hpv : FixPost W B P.G S a (cutsOf S sh a) (tOrdOf FC.hk P.d_dep) P.d_dep
      (refvSh S P.d_dep nArm sh) pv)
    (hpr : PrefPost W B P.G P.r_ref (S.specialSlots.slotAt (wIdx a))
      (dTgt P.G (aN table B S (tOrdOf FC.hk P.d_dep) P.d_dep pv (faceOwn S fgL fgR own)) wv) pr) :
    PlanOK W B P.G P.r_ref S (S.specialSlots.slotAt (wIdx a)) fgL fgR (faceOwn S fgL fgR own)
      P.F 0 pr (plainPlan P.G own pr) := by
  have hface := faceOwn_dev hft own nArm hcard
  refine plainPlan_ok FC.C hpr (fun i => dTgt_le_tZero FC hpv hface i) (tZero_nonneg FC) ?_
  have := plain_fit FC.hk FC.m_le (compList_length_le FC.hS FC.C.hbank)
  rw [FC.num.hF]
  unfold tZero
  rw [FC.num.hδ]
  exact this

end LayoutsCtx


/-! ## Part 19: The fixed-placement pair -/

section FixedPair

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}
variable {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
  {cal : CalibrationPrefixResult (Fin k)}

lemma plainPlan_own {m' : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (own : Fin m' × Bool → Fin k)
    (pr : Fin k × Fin k → ℝ × ℝ) : (plainPlan G own pr).own = own := by
  unfold plainPlan; split_ifs <;> rfl

lemma card_depot (S : PreparedStock P) (d t : Fin k) :
    (Finset.univ.filter (fun _ : Fin S.numForeground × Bool => d = t)).card = nArmDepot S d t := by
  unfold nArmDepot
  by_cases h : t = d
  · subst h
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  · have : ¬ d = t := fun h' => h h'.symm
    simp [h, this]

lemma totalCutCount_real (FC : FineCtx W B P table M S fgL fgR cal) :
    (P.totalCutCount : ℝ) = ((1000 * P.m + 101 + 2 * k : ℕ) : ℝ) := by
  rw [P.totalCutCount_eq, FC.num.hPk]

lemma hTC_of (FC : FineCtx W B P table M S fgL fgR cal) :
    ((P.totalCutCount : ℝ) + 2 * S.numForeground + 9) * P.F ≤
      (1 - (P.totalCutCount : ℝ) * P.F) / k := by
  rw [totalCutCount_real FC, FC.num.hF, FC.m_eq]
  have := P.hmk
  rw [FC.num.hPk] at this
  exact base_fit FC.hk this

/-- Number of queries of a pair of layouts. -/
noncomputable def pairCost (P : StockParams (Fin k) (Fin k)) (S : PreparedStock P) (hk : 1 ≤ k) :
    ℕ :=
  ((compList S).length + 3 * (k - 1)) + (layCost P.G S (tOrdOf hk P.d_dep) P.d_dep +
    (layCost P.G S (tOrdOf hk P.d_dep) P.d_dep +
      highCost (lamHW P) (4 + 2 * S.numForeground)))

theorem runFixedPair_spec (FC : FineCtx W B P table M S fgL fgR cal)
    (hft : ∀ x i, |fgv fgL fgR x i - P.F| ≤ P.δ_raw) (wv : Fin 2 × Fin k → ℝ)
    (hwv : ∀ a i, wv (a, i) = B.normVal W i (S.specialSlots.slotAt (wIdx a)).toSet)
    (mode : FineMode k)
    (hmode : ∀ lay : Fin 2 → FineLay k S, (∀ a, (lay a).own = fun _ => P.d_dep) →
      mode.Valid W B P table S cal lay) :
    RWTree.Spec W (PostE (ExitOK W P.G table P.m)
        (fun pr => pr.Valid W B P table S cal FC.hk))
      (pairCost P S FC.hk) (runFixedPair FC.hk table M B S fgL fgR wv mode) := by
  unfold runFixedPair pairCost
  have hnArm : ∀ t, nArmDepot S P.d_dep t ≤ 2 * S.numForeground := fun t => by
    unfold nArmDepot; split_ifs <;> omega
  refine spec_bindE (spec_okE (runShared_spec FC.C FC.hS P.d_dep (nArmDepot S P.d_dep) hnArm
    (hTC_of FC))) fun sh hsh => ?_
  have hcard := card_depot S P.d_dep
  refine spec_bindE (runLay_ctx FC hsh 0 (faceOwn S fgL fgR fun _ => P.d_dep) 0 wv hwv
    (fun _ pr => plainPlan P.G (fun _ => P.d_dep) pr)
    (fun pv pr hpv hpr => plain_hplan FC hft 0 (fun _ => P.d_dep) hcard _ pv pr hpv hpr))
    fun res0 h0 => ?_
  have hb : layCost P.G S (tOrdOf FC.hk P.d_dep) P.d_dep + 0 ≤ layCost P.G S (tOrdOf FC.hk P.d_dep)
      P.d_dep + highCost (lamHW P) (4 + 2 * S.numForeground) := by omega
  refine RWTree.Spec.mono_budget ?_ hb
  refine spec_bindE (q₂ := 0) (runLay_ctx FC hsh 1 (faceOwn S fgL fgR fun _ => P.d_dep) 0 wv hwv
    (fun _ pr => plainPlan P.G (fun _ => P.d_dep) pr)
    (fun pv pr hpv hpr => plain_hplan FC hft 1 (fun _ => P.d_dep) hcard _ pv pr hpv hpr))
    fun res1 h1 => spec_pureE ?_
  have hv0 := lay_valid FC hsh h0
  have hv1 := lay_valid FC hsh h1
  refine ⟨tOrdOf_zero FC.hk P.d_dep, fun a => ?_, hmode _ fun a => ?_⟩
  · fin_cases a
    · simpa using hv0
    · simpa using hv1
  · fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, toLay]
      rw [h0.pl_eq]; exact plainPlan_own _ _ _
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, toLay]
      rw [h1.pl_eq]; exact plainPlan_own _ _ _

end FixedPair


/-! ## Part 20: The high-window stage and the nominated pair -/

section NomPair

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}
variable {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
  {cal : CalibrationPrefixResult (Fin k)}

lemma lamHW_eq (FC : FineCtx W B P table M S fgL fgR cal) : lamHW P = ypow k 507 := by
  unfold lamHW uWin; rw [FC.num.hq, ← ypow_add, ← ypow_add]

lemma uWin_eq (FC : FineCtx W B P table M S fgL fgR cal) : uWin P = ypow k 504 := by
  unfold uWin; rw [FC.num.hq, ← ypow_add]

lemma markThrL_le (FC : FineCtx W B P table M S fgL fgR cal) :
    markThrL P ≤ lamHW P / 32 := by
  have hk := FC.hk
  unfold markThrL
  rw [lamHW_eq FC, uWin_eq FC]
  have e : ypow k 504 / (32 * (1000 * (k : ℝ)) ^ 4) = ypow k 508 / 32 := by
    rw [show (508 : ℕ) = 504 + 4 from rfl, ypow_add, ypow_def k 4, inv_pow]
    have : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (ypow_anti hk (by norm_num)) (by norm_num)

lemma highCost_mono (lam : ℝ) {t t' : ℕ} (h : t ≤ t') : highCost lam t ≤ highCost lam t' := by
  unfold highCost; omega


/-- Postcondition of the high-window stage. -/
def HiPost (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (S : PreparedStock P)
    (T : Fin k → Fin k → ℝ) (M' : Fin k ≃ Fin k) (D : Finset (Fin k × Fin k)) (hi : Option (Wit k)) :
    Prop :=
  (hi = none → ∀ i t, (i, t) ∈ D → markThrL P * S.bVal i ≤ T i (M' i) - T i t) ∧
  (∀ w, hi = some w → w.Valid W B P.r_ref ∧
    w.hostX ∈ [S.specialSlots.slotAt (sIdx 0), S.specialSlots.slotAt (wIdx 0),
      S.specialSlots.calHostZ] ∧
    w.hostY ∈ [S.specialSlots.slotAt (sIdx 0), S.specialSlots.slotAt (wIdx 0),
      S.specialSlots.calHostZ] ∧
    markThrL P * S.bVal w.row / pList k ≤ w.D)

theorem hiStage_spec (FC : FineCtx W B P table M S fgL fgR cal) {tOrd : Fin k ≃ Fin k}
    {d : Fin k} {faceN : Fin k → Fin k → ℝ} {wv : Fin k → ℝ} {σ : ℝ} (res : LayRes k S)
    (hpref : PrefPost W B P.G P.r_ref (S.specialSlots.slotAt (wIdx 0))
      (dTgt P.G (aN table B S tOrd d res.pv faceN) wv) res.pr)
    (hplan : PlanOK W B P.G P.r_ref S (S.specialSlots.slotAt (wIdx 0)) fgL fgR faceN P.F σ res.pr
      res.pl)
    (hwork : PartOf res.g (S.specialSlots.slotAt (wIdx 0)))
    (hwork_val : ∀ t, B.normVal W P.r_ref (res.g t).toSet = LastScale.slotGrant k P.F res.pl.p t)
    (hgv : ∀ p ∈ P.G.edges, res.gv p = B.normVal W p.1 (res.g p.2).toSet)
    (hclip : ∀ i, rowMaxN P.G (aN table B S tOrd d res.pv faceN) i -
      aN table B S tOrd d res.pv faceN i (res.pl.M i) ≤ wv i / 2)
    (hσ : lamHW P * cal.zVal P.r_ref ≤ σ) :
    RWTree.Spec W (HiPost W B S (trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv)
        res.pl.M res.pl.desig)
      (highCost (lamHW P) (4 + 2 * S.numForeground))
      (hiStage B P.r_ref (lamHW P) (markThrL P) S.bVal (S.specialSlots.slotAt (wIdx 0))
        S.specialSlots.calHostZ (S.specialSlots.slotAt (sIdx 0)) cal.Z
        (trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv) res.pl.M res.pl.desig
        (listL res.g (S.specialSlots.slotAt (wIdx 0)) res.pr res.pl.debL res.pl.M)
        (listR res.g (S.specialSlots.slotAt (wIdx 0)) res.pr res.pl.debL res.pl.M)) := by
  classical
  have hk := FC.hk
  set T := trueN table B S tOrd d res.pv fgL fgR res.pl.own res.gv
  set W1 := S.specialSlots.slotAt (wIdx 0)
  unfold hiStage
  split_ifs with h
  · obtain ⟨hD, hlt⟩ := h.choose_spec
    set i := h.choose.1
    set t := h.choose.2
    have hit : (i, t) ∈ P.G.edges := hplan.desig_sub hD
    have hcmp := lists_compare FC.C hpref hplan hwork_val hgv hclip i t hit
    have hslack := hplan.desig_slack i t hD
    have htne : t ≠ res.pl.M i := by
      intro he
      rw [he] at hslack
      have : 0 < σ := lt_of_lt_of_le (by
        rw [lamHW_eq FC, FC.hzVal]; exact mul_pos (ypow_pos hk 507) FC.hZr) hσ
      linarith
    have hraw := B.hRawPos i
    have hrawr := B.hRawPos P.r_ref
    have hc : (W i).val S.C0.toSet = S.bVal i * B.rawBankVal i := by
      rw [FC.hS.hbVal, FC.C.raw_mul_normVal]
    have hcpos : 0 < (W i).val S.C0.toSet := by rw [hc]; exact mul_pos (FC.hbpos i) hraw
    have hlam := lamHW_eq FC
    have hspec := highWin_spec FC.C P.r_ref (lam := lamHW P) (c := (W i).val S.C0.toSet) W1
      S.specialSlots.calHostZ (S.specialSlots.slotAt (sIdx 0)) cal.Z
      (FC.spec_disj (j := wIdx 0) (j' := 7) (by decide))
      (FC.spec_disj (j := wIdx 0) (j' := sIdx 0) (by decide))
      (FC.spec_disj (j := 7) (j' := sIdx 0) (by decide)) FC.hZsub
      (by rw [FC.spec_raw, FC.spec_raw]; nlinarith [P.hF_pos])
      (by rw [FineCtx.calHost_eq S, FC.spec_raw, FC.spec_raw]; nlinarith [P.hF_pos]) i
      (listL res.g W1 res.pr res.pl.debL res.pl.M i t) (listR res.g W1 res.pr res.pl.debL res.pl.M i t)
      (by
        intro X hX
        simp only [listL, List.mem_cons, List.mem_map] at hX
        rcases hX with rfl | rfl | ⟨y, hy, rfl⟩
        · exact hwork.sub _
        · exact W1.prefixAt_subset _
        · exact hplan.deb_sub i t y hy)
      (by
        intro X hX
        simp only [listR, List.mem_cons, List.mem_map] at hX
        rcases hX with rfl | rfl | ⟨y, hy, rfl⟩
        · exact hwork.sub _
        · exact W1.prefixAt_subset _
        · exact hplan.deb_sub i _ y hy)
      hcpos (by rw [← FC.C.raw_mul_normVal]; exact mul_pos FC.hZr hrawr)
      (by
        have e : (W i).val cal.Z.toSet = B.normVal W i cal.Z.toSet * B.rawBankVal i :=
          (FC.C.raw_mul_normVal _ _).symm
        rw [hc, e]
        exact mul_le_mul_of_nonneg_right (FC.hbZ i) hraw.le)
      (by rw [hlam]; exact ypow_pos hk 507)
      (by rw [hlam]; exact (ypow_anti hk (Nat.zero_le _)).trans (by rw [ypow_def, pow_zero]))
      (by
        rw [hcmp.1, ← FC.C.raw_mul_normVal, ← FC.hzVal]
        have h1 : lamHW P * cal.zVal P.r_ref ≤
            (modT res.pr res.pl.debL i (res.pl.M i) + res.pl.p (res.pl.M i)) -
              (modT res.pr res.pl.debL i t + res.pl.p t) := by linarith
        nlinarith)
      (by
        have h2 := hcmp.2
        rw [le_div_iff₀ hraw] at h2
        have h3 : T i (res.pl.M i) - T i t < markThrL P * S.bVal i := hlt
        have h4 := markThrL_le FC
        rw [hc]
        have h5 : markThrL P * S.bVal i * B.rawBankVal i ≤
            lamHW P / 32 * S.bVal i * B.rawBankVal i := by
          have := FC.hbpos i
          apply mul_le_mul_of_nonneg_right _ hraw.le
          exact mul_le_mul_of_nonneg_right h4 this.le
        have h6 : (T i (res.pl.M i) - T i t) * B.rawBankVal i <
            markThrL P * S.bVal i * B.rawBankVal i := by
          have := mul_lt_mul_of_pos_right h3 hraw
          linarith
        nlinarith [lamHW_eq FC ▸ ypow_pos hk 507, FC.hbpos i])
    have hlen : (listL res.g W1 res.pr res.pl.debL res.pl.M i t).length +
        (listR res.g W1 res.pr res.pl.debL res.pl.M i t).length ≤ 4 + 2 * S.numForeground := by
      simp only [listL, listR, List.length_cons, List.length_map]
      have := hplan.deb_len i t (res.pl.M i) htne
      omega
    refine ((hspec.mono_budget (highCost_mono _ hlen)).map fun w hw => ?_)
    refine ⟨fun hne => absurd hne (Option.some_ne_none _), fun w' hw' => ?_⟩
    rw [Option.some.injEq] at hw'
    subst hw'
    obtain ⟨hrow, hx, hy, hv, hD'⟩ := hw
    refine ⟨hv, by simpa using hx, by simpa using hy, ?_⟩
    have hP : 6 * ((((listL res.g W1 res.pr res.pl.debL res.pl.M i t).length +
        (listR res.g W1 res.pr res.pl.debL res.pl.M i t).length + 1 : ℕ)) : ℝ) + 4 ≤ pList k := by
      unfold pList
      have h1 : ((((listL res.g W1 res.pr res.pl.debL res.pl.M i t).length +
          (listR res.g W1 res.pr res.pl.debL res.pl.M i t).length + 1 : ℕ)) : ℝ) ≤
          5 + 2 * S.numForeground := by exact_mod_cast (by omega : _ ≤ 5 + 2 * S.numForeground)
      have h2 : (S.numForeground : ℝ) ≤ k := by exact_mod_cast FC.m_le
      have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h1 := hD' (pList k) hP
    rw [hc] at h1
    rw [hrow]
    have hpl : 0 < pList k := by
      unfold pList
      have : (0 : ℝ) < k := by exact_mod_cast hk
      linarith
    calc markThrL P * S.bVal i / pList k ≤ lamHW P / 32 * S.bVal i / pList k := by
          apply div_le_div_of_nonneg_right _ hpl.le
          exact mul_le_mul_of_nonneg_right (markThrL_le FC) (FC.hbpos i).le
      _ = lamHW P * (S.bVal i * B.rawBankVal i) / (32 * pList k) / B.rawBankVal i := by
          field_simp
      _ ≤ w.D := h1
  · refine .pure ⟨fun _ i t hit => ?_, fun w hw => absurd hw (by simp)⟩
    push Not at h
    exact h (i, t) hit

end NomPair


section NomPairSpec

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}
variable {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
  {cal : CalibrationPrefixResult (Fin k)}

lemma boostPlan_own {m' : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (M₀ : Fin k ≃ Fin k)
    (W1 : CakeSlot) (dp : Fin m' × Fin k → ℝ × ℝ × ℝ × ℝ) (site₁ site₂ : Fin m' → Fin k) (ηn : ℝ)
    (pr : Fin k × Fin k → ℝ × ℝ) :
    (boostPlan G M₀ W1 dp site₁ site₂ ηn pr).own =
      armOwner site₁ site₂ (nomOrient G ηn pr dp site₁ site₂) := by
  unfold boostPlan; split_ifs <;> rfl

/-- The facts behind the Lemma C.2 sites of the nominal scores. -/
theorem nom_facts (FC : FineCtx W B P table M S fgL fgR cal) {dp : Fin S.numForeground × Fin k → ℝ × ℝ × ℝ × ℝ}
    (hdp : DebPost W B P.r_ref (S.specialSlots.slotAt (wIdx 0)) P.F P.δ_raw fgL fgR dp)
    (hrange : ∀ s, uWin P * cal.zVal P.r_ref ≤
      |debRef dp (s, true) (S.fgWitness s) - debRef dp (s, false) (S.fgWitness s)|) :
    0 < mNom dp ∧ 0 < cal.zVal P.r_ref ∧
      SitesProp P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1
        (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).1
        (chooseSites P.G (zNom dp) (etaNom (uWin P) (cal.zVal P.r_ref) dp) 1 P.d_dep).2 := by
  have hk := FC.hk
  have hHZ : 0 < cal.zVal P.r_ref := by rw [FC.hzVal]; exact FC.hZr
  have hu : 0 < uWin P := by rw [uWin_eq FC]; exact ypow_pos hk 504
  have huH := mul_pos hu hHZ
  set s₀ : Fin S.numForeground := ⟨0, FC.m_pos⟩
  have hm : 0 < mNom dp := by
    have h1 := hrange s₀
    have h2 := le_mNom dp (s₀, S.fgWitness s₀)
    simp only [debRef, ↓reduceIte, Bool.false_eq_true] at h1
    linarith
  refine ⟨hm, hHZ, chooseSites_spec _ (exists_sites FC.hElem _ ?_ ?_ (fun s => ?_) (fun s i => ?_))⟩
  · unfold etaNom; positivity
  · unfold etaNom
    rw [div_le_one hm]
    have h1 := hrange s₀
    have h2 := le_mNom dp (s₀, S.fgWitness s₀)
    simp only [debRef, ↓reduceIte, Bool.false_eq_true] at h1
    linarith
  · -- the reference row scores zero, the witness row scores at least `η`
    have href : zNom dp s P.r_ref = 0 := by
      have hT := (hdp (s, true) P.r_ref)
      have hF := (hdp (s, false) P.r_ref)
      have e1 : debRef dp (s, true) P.r_ref = debTgt P.F P.δ_raw fgL fgR (s, true) P.r_ref := by
        rw [hT.2]; exact hT.1.2.2.1
      have e2 : debRef dp (s, false) P.r_ref = debTgt P.F P.δ_raw fgL fgR (s, false) P.r_ref := by
        rw [hF.2]; exact hF.1.2.2.1
      simp only [debRef, debTgt, ↓reduceIte, Bool.false_eq_true] at e1 e2
      unfold zNom
      rw [e1, e2, FC.fg_ref, FC.fg_ref, sub_self, zero_div]
    have hw : etaNom (uWin P) (cal.zVal P.r_ref) dp ≤ |zNom dp s (S.fgWitness s)| := by
      unfold etaNom zNom
      rw [abs_div, abs_of_pos hm, abs_sub_comm]
      have := hrange s
      simp only [debRef, ↓reduceIte, Bool.false_eq_true] at this
      exact div_le_div_of_nonneg_right this hm.le
    rcases le_total 0 (zNom dp s (S.fgWitness s)) with h0 | h0
    · rw [abs_of_nonneg h0] at hw
      exact ⟨P.r_ref, S.fgWitness s, by rw [href]; linarith⟩
    · rw [abs_of_nonpos h0] at hw
      exact ⟨S.fgWitness s, P.r_ref, by rw [href]; linarith⟩
  · unfold zNom
    rw [abs_div, abs_of_pos hm, div_le_one hm, abs_sub_comm]
    exact le_mNom dp (s, i)


lemma filterEdges_desig_eq {G : BipOpenGraph (Fin k) (Fin k)} (Pr : Fin k × Fin k → Prop)
    [DecidablePred Pr] :
    G.filterEdges (· ∉ G.edges.filter Pr) = G.filterEdges (fun p => ¬ Pr p) := by
  unfold BipOpenGraph.filterEdges
  congr 1
  ext p
  simp only [Finset.mem_filter]
  tauto

open Classical in
lemma count_convert {G : BipOpenGraph (Fin k) (Fin k)} (hM : G.perfectMatchings.Nonempty)
    (T : Fin k → Fin k → ℝ) (h : ℝ) (m : ℕ)
    (hc : min m (Finset.univ.sup G.buyerDeg) ≤ 32 * (desig G hM T h).card ∨
      (G.filterEdges (fun p : Fin k × Fin k => ¬ G.HasForcingLossAtLeast hM T h p.1 p.2)).HasDivision) :
    min m (Finset.univ.sup G.buyerDeg) ≤ 32 * (desig G hM T h).card ∨
      ¬ (G.filterEdges (· ∉ desig G hM T h)).IsElementary := by
  rcases hc with hc | hc
  · exact Or.inl hc
  · refine Or.inr fun hE => hc.not_connected ?_
    have := hE.1
    unfold desig at this
    rw [filterEdges_desig_eq] at this
    convert this using 2

theorem runNomPair_spec (FC : FineCtx W B P table M S fgL fgR cal)
    (hft : ∀ x i, |fgv fgL fgR x i - P.F| ≤ P.δ_raw) (wv : Fin 2 × Fin k → ℝ)
    (hwv : ∀ a i, wv (a, i) = B.normVal W i (S.specialSlots.slotAt (wIdx a)).toSet)
    (dp : Fin S.numForeground × Fin k → ℝ × ℝ × ℝ × ℝ)
    (hpre : PrePost W B S fgL fgR cal (.nom dp)) :
    RWTree.Spec W (PostE (ExitOK W P.G table P.m)
        (fun pr => pr.Valid W B P table S cal FC.hk))
      (pairCost P S FC.hk) (runNomPair FC.hk table M B S fgL fgR cal wv dp) := by
  classical
  obtain ⟨hp, hdp, hdeb, hrange⟩ := hpre
  have hk := FC.hk
  obtain ⟨hm, hHZ, hsites⟩ := nom_facts FC hdp hrange
  set HZ := cal.zVal P.r_ref
  set ηn := etaNom (uWin P) HZ dp
  set s₁ := (chooseSites P.G (zNom dp) ηn 1 P.d_dep).1
  set s₂ := (chooseSites P.G (zNom dp) ηn 1 P.d_dep).2
  set nArm := nArmSites s₁ s₂
  set W1 := S.specialSlots.slotAt (wIdx 0)
  have hnArm : ∀ t, nArm t ≤ 2 * S.numForeground := fun t => card_filter_le_two_m _ t
  have hu : uWin P = ypow k 504 := uWin_eq FC
  have hmη : mNom dp * ηn = uWin P * HZ := by
    unfold ηn etaNom; field_simp
  have hHZF : HZ ≤ P.F := by
    rw [show HZ = B.normVal W P.r_ref cal.Z.toSet from FC.hzVal _, ← FC.spec_ref 7]
    exact B.normVal_mono W _ FC.hZsub
  unfold runNomPair pairCost
  refine spec_bindE (spec_okE (runShared_spec FC.C FC.hS P.d_dep nArm hnArm (hTC_of FC)))
    fun sh hsh => ?_
  -- the first layout
  set σ := lamHW P * HZ
  have hface0 : ∀ (i t : Fin k), |(fun (_ : Fin k) (t : Fin k) => (nArm t : ℝ) * (P.F + P.δ_raw)) i t -
      nArm t * P.F| ≤
      2 * S.numForeground * P.δ_raw := by
    intro i t
    have h1 : ((nArm t : ℕ) : ℝ) ≤ 2 * S.numForeground := by exact_mod_cast hnArm t
    show |(nArm t : ℝ) * (P.F + P.δ_raw) - nArm t * P.F| ≤ _
    rw [show (nArm t : ℝ) * (P.F + P.δ_raw) - nArm t * P.F = nArm t * P.δ_raw by ring,
      abs_of_nonneg (by have := P.hδ_pos; positivity)]
    exact mul_le_mul_of_nonneg_right h1 P.hδ_pos.le
  have hσ : σ ≤ mNom dp * (ηn / (1000 * (k : ℝ) ^ 2)) / k := by
    rw [← mul_div_assoc, hmη, hu]
    have hkp : (0 : ℝ) < k := by exact_mod_cast hk
    have hl : σ = ypow k 504 * ypow k 3 * HZ := by
      show lamHW P * HZ = _
      rw [lamHW_eq FC, show (507 : ℕ) = 504 + 3 from rfl, ypow_add]
    rw [hl, div_div, le_div_iff₀ (by positivity)]
    have h3 : ypow k 3 * (1000 * (k : ℝ) ^ 2 * k) ≤ 1 := by
      rw [ypow_def]
      have : ((1000 * (k : ℝ))⁻¹) ^ 3 * (1000 * (k : ℝ) ^ 2 * k) = 1 / 1000000 := by
        field_simp; ring
      rw [this]; norm_num
    have h5 := ypow_pos hk 504
    calc ypow k 504 * ypow k 3 * HZ * (1000 * (k : ℝ) ^ 2 * k) =
        (ypow k 504 * HZ) * (ypow k 3 * (1000 * (k : ℝ) ^ 2 * k)) := by ring
      _ ≤ (ypow k 504 * HZ) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ypow k 504 * HZ := by ring
  have hnum : (k : ℝ) * ((k : ℝ) * (tZero S + (2 * S.numForeground + 1) * thr k) +
      mNom dp * (ηn / (1000 * (k : ℝ) ^ 2))) ≤ P.F / 8 := by
    have h1 := boost_fit hk FC.m_le (compList_length_le FC.hS FC.C.hbank) (uHZ := uWin P * HZ)
      (by
        rw [hu]
        have := ypow_anti hk (show 0 ≤ 504 by norm_num) (k := k)
        rw [ypow_def k 0, pow_zero] at this
        have h0 : 0 ≤ HZ := hHZ.le
        calc ypow k 504 * HZ ≤ 1 * HZ := mul_le_mul_of_nonneg_right this h0
          _ = HZ := one_mul _
          _ ≤ P.F := hHZF
          _ = ypow k 3 := FC.num.hF)
    rw [show mNom dp * (ηn / (1000 * (k : ℝ) ^ 2)) = uWin P * HZ / (1000 * (k : ℝ) ^ 2) by
      rw [← hmη]; ring]
    unfold tZero
    rw [FC.num.hF, FC.num.hδ]
    exact h1
  have hplan0 : ∀ pv pr, FixPost W B P.G S 0 (cutsOf S sh 0) (tOrdOf hk P.d_dep) P.d_dep
      (refvSh S P.d_dep nArm sh) pv →
      PrefPost W B P.G P.r_ref W1 (dTgt P.G (aN table B S (tOrdOf hk P.d_dep) P.d_dep pv
        (fun _ t => (nArm t : ℝ) * (P.F + P.δ_raw))) (fun i => wv (0, i))) pr →
      PlanOK W B P.G P.r_ref S W1 fgL fgR (fun _ t => (nArm t : ℝ) * (P.F + P.δ_raw)) P.F σ pr
        (boostPlan P.G M W1 dp s₁ s₂ ηn pr) := fun pv pr hpv hpr =>
    (boostPlan_ok FC.C hdp hdeb hsites hm hpr (fun i => dTgt_le_tZero FC hpv hface0 i)
      (tZero_nonneg FC) hσ hnum).1
  refine spec_bindE (runLay_ctx FC hsh 0 (fun _ t => (nArm t : ℝ) * (P.F + P.δ_raw)) σ wv hwv
    (fun _ pr => boostPlan P.G M W1 dp s₁ s₂ ηn pr) hplan0) fun res0 h0 => ?_
  -- the second layout
  have hcard : ∀ t, (Finset.univ.filter (fun x => res0.pl.own x = t)).card = nArm t := by
    intro t
    rw [h0.pl_eq, boostPlan_own]
    exact card_armOwner s₁ s₂ _ _ t
  refine spec_bindE (runLay_ctx FC hsh 1 (faceOwn S fgL fgR res0.pl.own) 0 wv hwv
    (fun _ pr => plainPlan P.G res0.pl.own pr)
    (fun pv pr hpv hpr => plain_hplan FC hft 1 res0.pl.own hcard _ pv pr hpv hpr))
    fun res1 h1 => ?_
  -- the high-window stage
  have hclip0 := unclipped h0.plan h0.pref (δ := P.δ_raw) (fun i => by
      have := abs_le.mp (FC.spec_ftest (wIdx 0) i); rw [hwv]; linarith)
    (by rw [FC.num.hF, FC.num.hδ]; linarith [ypow_anti hk (show 3 ≤ 8300 by norm_num) (k := k)])
    (by rw [FC.num.hF, FC.num.hδ]; exact clip_fit hk FC.m_le)
  rw [← add_zero (highCost (lamHW P) (4 + 2 * S.numForeground))]
  refine spec_bindE (spec_okE (hiStage_spec FC res0 h0.pref h0.plan h0.work h0.work_val h0.gv hclip0
    le_rfl)) fun hi hhi => spec_pureE ?_
  -- assembling the pair
  have hv0 := lay_valid FC hsh h0
  have hv1 := lay_valid FC hsh h1
  have hown1 : res1.pl.own = res0.pl.own := by rw [h1.pl_eq]; exact plainPlan_own _ _ _
  have hbo := boostPlan_ok FC.C hdp hdeb hsites hm h0.pref
    (fun i => dTgt_le_tZero FC h0.fix hface0 i) (tZero_nonneg FC) hσ hnum
  refine ⟨tOrdOf_zero hk P.d_dep, fun a => ?_, ?_⟩
  · fin_cases a
    · simpa using hv0
    · simpa using hv1
  · simp only [FineMode.Valid, toLay, ↓reduceIte, Fin.isValue, one_ne_zero]
    refine ⟨hp, hown1.symm, h0.plan.desig_sub, ?_, fun hnone i t hit => ?_, fun w hw => ?_⟩
    · obtain ⟨hM, hD, hc⟩ := hbo.2
      rw [hD] at hc
      rw [← h0.pl_eq] at hD
      rw [hD, ← FC.m_eq]
      exact count_convert hM _ _ _ hc
    · have h := hhi.1 hnone i t hit
      have hraw := B.hRawPos i
      have hc : (W i).val S.C0.toSet = S.bVal i * B.rawBankVal i := by
        rw [FC.hS.hbVal, FC.C.raw_mul_normVal]
      rw [hc]
      unfold layObs
      have e : ∀ t', table i t' + B.rawBankVal i *
          (trueN table B S (tOrdOf hk P.d_dep) P.d_dep res0.pv fgL fgR res0.pl.own res0.gv i t' -
            table i t' / B.rawBankVal i) = B.rawBankVal i *
          trueN table B S (tOrdOf hk P.d_dep) P.d_dep res0.pv fgL fgR res0.pl.own res0.gv i t' := by
        intro t'; field_simp; ring
      rw [e, e]
      nlinarith
    · exact hhi.2 w hw

end NomPairSpec


/-! ## Part 21: The main theorem and the cost -/

section Main

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}
variable {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
  {M : Fin k ≃ Fin k} {S : PreparedStock P} {fgL fgR : Fin S.numForeground → Fin k → ℝ}
  {cal : CalibrationPrefixResult (Fin k)}

/-- The query budget of the fine layout builder. -/
noncomputable def fineBudget (P : StockParams (Fin k) (Fin k)) (S : PreparedStock P) (hk : 1 ≤ k) :
    ℕ :=
  k * 3 + (2 * k + (preCost P S.numForeground + pairCost P S hk))

/-- **Specification of the fine layout builder.** Every run either returns early with a valid,
charged measured division reading at most ten slots, or returns two valid stopped layouts. -/
theorem runFineLayout_spec (FC : FineCtx W B P table M S fgL fgR cal) :
    RWTree.Spec W (FineLayoutResult.Valid W B P table S cal FC.hk) (fineBudget P S FC.hk)
      (runFineLayout FC.hk table M B S fgL fgR cal) := by
  unfold runFineLayout fineBudget
  refine RWTree.Spec.map (postA := PostE (ExitOK W P.G table P.m)
    (fun pr : FineStoppedPair k S => pr.Valid W B P table S cal FC.hk)) ?_ fun e he => ?_
  · refine spec_bindE (fgTest_spec FC) fun _ hft => ?_
    refine spec_bindE (spec_okE (readWv_spec W B S)) fun wv hwv => ?_
    refine spec_bindE (prelude_spec FC wv hwv hft) fun pm hpm => ?_
    rcases pm with _ | w | dp
    · exact runFixedPair_spec FC hft wv hwv .uncal fun lay hown => ⟨hpm, hown⟩
    · obtain ⟨hp, hv, hx, hy, hD⟩ := hpm
      exact runFixedPair_spec FC hft wv hwv (.low w) fun lay hown => ⟨hp, hown, hv, hx, hy, hD⟩
    · exact runNomPair_spec FC hft wv hwv dp hpm
  · rcases e with o | pr
    · exact he
    · exact he

/-! ### The cost -/

lemma logb_two_le_of_le {x : ℝ} {N : ℕ} (hx : 0 < x) (h : x ≤ (2 : ℝ) ^ N) : Real.logb 2 x ≤ N :=
  (Real.logb_le_iff_le_rpow one_lt_two hx).mpr (by rw [Real.rpow_natCast]; exact h)

lemma thousand_k_le (hk : 1 ≤ k) : (1000 * (k : ℝ)) ≤ (2 : ℝ) ^ (10 + k) := by
  have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  rw [pow_add]
  have : (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
  have h2 : (0 : ℝ) ≤ k := by positivity
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]

lemma ypow_inv_le (hk : 1 ≤ k) (a : ℕ) : (ypow k a)⁻¹ ≤ (2 : ℝ) ^ (a * (10 + k)) := by
  rw [ypow_def, inv_pow, inv_inv, pow_mul']
  have h0 : (0 : ℝ) ≤ 1000 * k := by positivity
  exact pow_le_pow_left₀ h0 (thousand_k_le hk) a

lemma lowScale_le (FC : FineCtx W B P table M S fgL fgR cal) :
    lowWindowScale (uWin P) ≤ 504 * (10 + k) := by
  unfold lowWindowScale
  refine Nat.floor_le_of_le (logb_two_le_of_le ?_ ?_)
  · rw [uWin_eq FC]; exact div_pos one_pos (ypow_pos FC.hk 504)
  · rw [uWin_eq FC, one_div]; exact_mod_cast ypow_inv_le FC.hk 504

lemma highScale_le (FC : FineCtx W B P table M S fgL fgR cal) :
    highWindowScale (lamHW P) ≤ 507 * (10 + k) + 1 := by
  unfold highWindowScale
  refine Nat.ceil_le.mpr (logb_two_le_of_le ?_ ?_)
  · rw [lamHW_eq FC]; exact div_pos two_pos (ypow_pos FC.hk 507)
  · rw [lamHW_eq FC, div_eq_mul_inv]
    have := ypow_inv_le FC.hk 507
    generalize 507 * (10 + k) = N at this ⊢
    rw [pow_succ]
    linarith

lemma fixCount_eq (G : BipOpenGraph (Fin k) (Fin k)) (S : PreparedStock P) (tOrd : Fin k ≃ Fin k)
    (d : Fin k) :
    fixCount G S tOrd d = 4 * G.numEdges + (6 + (compList S).length) * G.titleDeg d := by
  unfold fixCount
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have hdeg : ∀ t : Fin k, (∑ i : Fin k, if (i, t) ∈ G.edges then 1 else 0) = G.titleDeg t := by
    intro t
    unfold BipOpenGraph.titleDeg BipOpenGraph.readers
    rw [Finset.card_filter]
  have hpt : ∀ x : LIdx S, (∑ i : Fin k, if isFix S x = true ∧ (i, fixOwner S tOrd d x) ∈ G.edges
      then 1 else 0) = if isFix S x = true then G.titleDeg (fixOwner S tOrd d x) else 0 := by
    intro x
    split_ifs with hx
    · rw [← hdeg]; simp [hx]
    · simp [hx]
  rw [Finset.sum_congr rfl fun x _ => hpt x]
  simp only [Fintype.sum_sum_type, isFix, fixOwner, lOwner, Sum.elim_inl, Sum.elim_inr, id_eq,
    ↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, add_zero, zero_add]
  have h1 := G.sum_titleDeg
  have h2 : ∑ x : Fin k, G.titleDeg (tOrd x) = G.numEdges := by
    rw [Equiv.sum_comp tOrd G.titleDeg]; exact G.sum_titleDeg
  unfold BipOpenGraph.numEdges at h1 h2 ⊢
  rw [← Finset.mul_sum, h1, h2]
  ring

lemma numEdges_ge (FC : FineCtx W B P table M S fgL fgR cal) : k ≤ P.G.numEdges := by
  have h := P.G.sum_buyerDeg
  have hpos : ∀ i, 1 ≤ P.G.buyerDeg i := fun i => by
    unfold BipOpenGraph.buyerDeg
    exact Finset.card_pos.mpr ⟨M i, P.G.mem_neighbors.mpr (FC.C.hM i)⟩
  have : ∑ _i : Fin k, 1 ≤ ∑ i : Fin k, P.G.buyerDeg i := Finset.sum_le_sum fun i _ => hpos i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

/-- The constant of the query bound. -/
def C_fine_lay : ℕ := 30000

theorem fineBudget_le (FC : FineCtx W B P table M S fgL fgR cal)
    (hdep : ∀ l, P.G.titleDeg P.d_dep ≤ P.G.titleDeg l) :
    fineBudget P S FC.hk ≤ C_fine_lay * (P.G.numEdges + k * P.m + k) := by
  have hk := FC.hk
  have hm := FC.m_le
  have hmP := FC.m_eq
  have hL := compList_length_le FC.hS FC.C.hbank
  have hlow := lowScale_le FC
  have hhigh := highScale_le FC
  have hE := numEdges_ge FC
  have hdk : k * P.G.titleDeg P.d_dep ≤ P.G.numEdges := by
    have := LastScale.minDegree_depot_mul_le P.G hdep
    rw [Fintype.card_fin] at this
    exact this
  have hd1 : P.G.titleDeg P.d_dep ≤ P.G.numEdges := by
    calc P.G.titleDeg P.d_dep ≤ k * P.G.titleDeg P.d_dep := Nat.le_mul_of_pos_left _ hk
      _ ≤ _ := hdk
  have hfix := fixCount_eq P.G S (tOrdOf hk P.d_dep) P.d_dep
  set m' := S.numForeground
  set L := (compList S).length
  set E := P.G.numEdges
  set dd := P.G.titleDeg P.d_dep
  have hLd : (6 + L) * dd ≤ 17 * E + 4 * E := by
    have h1 : (6 + L) * dd ≤ 17 * dd + 2 * (k * dd) + 2 * (m' * dd) := by
      have : 6 + L ≤ 17 + 2 * k + 2 * m' := by omega
      calc (6 + L) * dd ≤ (17 + 2 * k + 2 * m') * dd := Nat.mul_le_mul_right _ this
        _ = 17 * dd + 2 * (k * dd) + 2 * (m' * dd) := by ring
    have h2 : m' * dd ≤ k * dd := Nat.mul_le_mul_right _ hm
    omega
  have hmk : m' * k ≤ k * P.m := by rw [hmP, mul_comm]
  unfold fineBudget preCost pairCost layCost lowCost highCost auditCost C_fine_lay
  rw [hfix]
  have e1 : k * (9 * (4 + 2 * m') + 22) = 58 * k + 18 * (m' * k) := by ring
  have e2 : 4 * (m' * k) ≤ 4 * (k * P.m) := by omega
  rw [e1]
  generalize (6 + L) * dd = A at hLd ⊢
  generalize m' * k = Bk at hmk ⊢
  generalize k * P.m = Cc at hmk ⊢
  omega

end Main

/-! ## Part 22: The last-scale instance -/

section LastInstance

variable {k m : ℕ}

/-- **The fine layout builder at the last scale.** With the stock parameters of the last scale, an
elementary graph and a minimum-degree depot, a `.fine` state satisfying `CalibratedPost` yields either
a valid early outcome or two valid stopped layouts, within `C_fine_lay (|G| + k m + k)` queries. -/
theorem runFineLayout_spec_last (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) (hElem : G.IsElementary)
    (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l)
    {W : Fin k → CakeValuation} {B : EntranceBank k (Fin k)} {table : Fin k → Fin k → ℝ}
    {M : Fin k ≃ Fin k}
    (C : InnerCtx W B (OracleLastStep1.lastStockParams k m hm1 hmk G r d).G table M)
    {S : PreparedStock (OracleLastStep1.lastStockParams k m hm1 hmk G r d)}
    {fgL fgR : Fin S.numForeground → Fin k → ℝ} {thr' : Fin S.numForeground → ℝ}
    {zHost : Fin k → ℝ} {cal : CalibrationPrefixResult (Fin k)}
    (hpost : OracleLastStep1.CalibratedPost B W (OracleLastStep1.lastStockParams k m hm1 hmk G r d)
      (.fine S fgL fgR thr' zHost cal)) :
    RWTree.Spec W (FineLayoutResult.Valid W B (OracleLastStep1.lastStockParams k m hm1 hmk G r d)
        table S cal C.hk)
      (C_fine_lay * (G.numEdges + k * m + k))
      (runFineLayout C.hk table M B S fgL fgR cal) := by
  have FC := fineCtx_of_post C (lastStockParams_fineNum hk2 hm1 hmk G r d) hElem hpost
  exact (runFineLayout_spec FC).mono_budget (fineBudget_le FC hd)

end LastInstance


/-! ## Part 23: Whole slots at the depot -/

section Depot

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

lemma lSlot_mem_layHold (S : PreparedStock P) (a : Fin 2) (c : Cuts k) (tOrd : Fin k ≃ Fin k)
    (d : Fin k) (own : Fin S.numForeground × Bool → Fin k) (x : LIdx S) :
    lSlot S a c x ∈ layHold S a c tOrd d own (lOwner S tOrd d own x) := by
  unfold layHold ownedHold
  simp only [List.nil_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, List.mem_singleton]
  exact ⟨x, rfl, rfl⟩

/-- Every special slot that layout `a` does not cut (the other working slot and shell, both spares,
the anchor host and the calibration host) is held whole at the depot. -/
theorem special_whole_at_depot (S : PreparedStock P) (a : Fin 2) (c : Cuts k)
    (tOrd : Fin k ≃ Fin k) (d : Fin k) (own : Fin S.numForeground × Bool → Fin k) (j : Fin 8)
    (hw : j ≠ wIdx a) (ht : j ≠ tIdx a) :
    S.specialSlots.slotAt j ∈ layHold S a c tOrd d own d := by
  rcases fin8_cases a j with h | h | ⟨j', rfl⟩
  · exact absurd h hw
  · exact absurd h ht
  · exact lSlot_mem_layHold S a c tOrd d own (.inr (.inr (.inr (.inr (.inl j')))))

/-- In both layouts the anchor host and the calibration host are held whole at the depot. -/
theorem anchor_cal_at_depot (S : PreparedStock P) (a : Fin 2) (c : Cuts k)
    (tOrd : Fin k ≃ Fin k) (d : Fin k) (own : Fin S.numForeground × Bool → Fin k) :
    S.specialSlots.anchorHost ∈ layHold S a c tOrd d own d ∧
      S.specialSlots.calHostZ ∈ layHold S a c tOrd d own d := by
  have h6 : S.specialSlots.anchorHost = S.specialSlots.slotAt 6 := rfl
  have h7 : S.specialSlots.calHostZ = S.specialSlots.slotAt 7 := rfl
  rw [h6, h7]
  exact ⟨special_whole_at_depot S a c tOrd d own 6 (by fin_cases a <;> decide)
      (by fin_cases a <;> decide),
    special_whole_at_depot S a c tOrd d own 7 (by fin_cases a <;> decide)
      (by fin_cases a <;> decide)⟩

end Depot

end LeanCubic.UpperBound.OracleLastFineLayout
