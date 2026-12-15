import LeanCubic.Model
import LeanCubic.UpperBound.RWTree
import LeanCubic.UpperBound.GraphDefs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Stock Cutting with Interchangeable Backups, Calibration Prefix, and Shell Boundary Shifts

This module formalizes Appendices C.2 and C.3 (pp. 37–40, lines 1967–2133, together with the
special-slot interface used in Section F.2, lines 2589–2607) of
*Optimal Query Complexity of Exact Envy-Free Cake Cutting*:

* **Section C.2 (Stock Panel Cutting, Promotion, Cutoff Reserve `C_0`, and Classification)**:
  cutting `1000 * m + 100` public slots, calibration slot `W_c`, and `2` local backups per title
  of reference value `F = N⁻³` (`N = 1000 * k`), testing audiences against `F` to tolerance
  `δ_raw`, computing row medians `w_i`, promoting up to `100 * m` local backups at scales `4 * q`
  and `4 * η`, cutting the `(|𝒮| - 20 * m)`-th mark cutoff `C_0 = B`, classifying into Equal /
  Comparable / Fine stock, proving the `4 * e_0 * b_i` and `5 * e_0 * b_i` unpromoted local backup
  bounds, replacing promoted backups from eligible public stock, and bounding total queries by
  `O(k * m + G.numEdges + k * G.titleDeg d_dep)`.
* **Section C.2 (Reserve Funding Estimate & Lemma C.3 `res:C.3`)**:
  proving `c_i / B'_i ≤ (α * K_tax)⁻¹ + ω` and `R_i / B'_i ≥ 1 - 2 * e_* - (α * K_tax)⁻¹ - ω`,
  cutting the calibration prefix `Z` on its dedicated depot slot, and proving both the immediate
  entrance-bank separation and the small-tail audit separation of `Q = (1 + 1_Z - 1_C) / 2` on
  `B' ⊔ Z` by `≥ 1 / (5 * K_tax)` with depot-only shortfall increase `≤ 2 / K_tax + ω`.
* **Section C.3 (Two-Arm Whole-Slot Delivery & Lemma C.4 `res:C.4`)**:
  delivering two equal-reference arms `X, Y` via whole-slot swaps with home backups / public
  replacements to realize `±(z_{M⁻¹(j)} - z_{M⁻¹(h)})` up to `O(e_0 * b_i)` per changed column,
  and withdrawing an anchor `R` by shifting consecutive payment-shell boundaries within
  `≤ 2 * G.numEdges + O(k)` queries so every open incidence loses `(1 / k) * v_i(R)` up to
  `≤ 6 * θ * (c_i^0 + v_i(R))`, or finding a disjoint crop `Q_t` satisfying Lemma A.2.
-/

namespace LeanCubic.UpperBound

open Set MeasureTheory
open scoped BigOperators

/-! ## Section 1: Interval Slots, Entrance Bank Normalization, and RW Query Primitives -/

/-- Functorial `Spec` rule for `RWTree.map`. -/
lemma RWTree.Spec.map {n : ℕ} {V : Fin n → CakeValuation} {α β : Type}
    {postA : α → Prop} {postB : β → Prop} {q : ℕ} {t : RWTree n α} {f : α → β}
    (ht : RWTree.Spec V postA q t) (hf : ∀ x, postA x → postB (f x)) :
    RWTree.Spec V postB q (t.map f) := by
  have h := ht.bind (q₂ := 0) (t₂ := fun x => .pure (f x)) (fun x hx => .pure (hf x hx))
  simpa [RWTree.map] using h

/-- Because every `CakeValuation` is nonatomic, `(a, b]` and `[a, b]` have identical measure
whenever `a ≤ b`. -/
lemma val_Ioc_eq_val_Icc (v : CakeValuation) {a b : ℝ} (hab : a ≤ b) :
    v.val (Set.Ioc a b) = v.val (Set.Icc a b) := by
  have hunion : Set.Icc a b = ({a} : Set ℝ) ∪ Set.Ioc a b := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hab⟩
      · exact ⟨h1.le, h2⟩
  have hdisj : Disjoint ({a} : Set ℝ) (Set.Ioc a b) := by
    simp
  rw [hunion, v.val_union_disjoint hdisj measurableSet_Ioc, v.val_singleton, zero_add]

/-- A physical slot `(leftEnd, rightEnd] ⊆ [0, 1]` on the cake. Using half-open intervals `(a, b]`
makes consecutive slots strictly disjoint sets and makes `(a, x] = ∅ ↔ x = a`, while having the
exact same nonatomic measure as `[a, b]`. -/
structure CakeSlot where
  leftEnd : ℝ
  rightEnd : ℝ
  hLeft : 0 ≤ leftEnd
  hLe : leftEnd ≤ rightEnd
  hRight : rightEnd ≤ 1

namespace CakeSlot

/-- Physical subset `(leftEnd, rightEnd] ⊆ Cake` represented by a slot. -/
def toSet (S : CakeSlot) : Set ℝ :=
  Set.Ioc S.leftEnd S.rightEnd

lemma subset_cake (S : CakeSlot) : S.toSet ⊆ Cake := by
  intro x hx
  exact ⟨S.hLeft.trans hx.1.le, hx.2.trans S.hRight⟩

lemma isCakeInterval (S : CakeSlot) : IsCakeInterval S.toSet :=
  ⟨S.subset_cake, S.leftEnd, S.rightEnd, Or.inr (Or.inr (Or.inl rfl))⟩

lemma isCakeBundle (S : CakeSlot) : IsCakeBundle S.toSet :=
  ⟨[S.toSet], fun I hI => by simp at hI; subst hI; exact S.isCakeInterval, by simp⟩

lemma measurableSet (S : CakeSlot) : MeasurableSet S.toSet :=
  measurableSet_Ioc

@[simp]
lemma toSet_eq_empty_iff (S : CakeSlot) : S.toSet = ∅ ↔ S.leftEnd = S.rightEnd := by
  rw [toSet, Set.Ioc_eq_empty_iff, not_lt]
  exact ⟨fun h => le_antisymm S.hLe h, fun h => h.ge⟩

lemma toSet_nonempty_iff (S : CakeSlot) : S.toSet.Nonempty ↔ S.leftEnd < S.rightEnd := by
  rw [Set.nonempty_iff_ne_empty, Ne, S.toSet_eq_empty_iff]
  exact ⟨fun h => lt_of_le_of_ne S.hLe h, fun h => ne_of_lt h⟩

/-- Clamp an arbitrary real `x` to `[S.leftEnd, S.rightEnd]`. -/
def clamp (S : CakeSlot) (x : ℝ) : ℝ :=
  max S.leftEnd (min x S.rightEnd)

lemma leftEnd_le_clamp (S : CakeSlot) (x : ℝ) : S.leftEnd ≤ S.clamp x :=
  le_max_left _ _

lemma clamp_le_rightEnd (S : CakeSlot) (x : ℝ) : S.clamp x ≤ S.rightEnd :=
  max_le S.hLe (min_le_right _ _)

lemma clamp_eq_of_mem (S : CakeSlot) {x : ℝ} (hx1 : S.leftEnd ≤ x) (hx2 : x ≤ S.rightEnd) :
    S.clamp x = x := by
  simp only [clamp, min_eq_left hx2, max_eq_right hx1]

/-- Prefix `(S.leftEnd, clamp x]` of `S` ending at `x` (clamped for total syntax; equals `(S.leftEnd, x]`
whenever `S.leftEnd ≤ x ≤ S.rightEnd`). -/
def prefixAt (S : CakeSlot) (x : ℝ) : CakeSlot where
  leftEnd := S.leftEnd
  rightEnd := S.clamp x
  hLeft := S.hLeft
  hLe := S.leftEnd_le_clamp x
  hRight := (S.clamp_le_rightEnd x).trans S.hRight

/-- Remaining suffix `(clamp x, S.rightEnd]` of `S` starting at `x`. -/
def suffixAt (S : CakeSlot) (x : ℝ) : CakeSlot where
  leftEnd := S.clamp x
  rightEnd := S.rightEnd
  hLeft := S.hLeft.trans (S.leftEnd_le_clamp x)
  hLe := S.clamp_le_rightEnd x
  hRight := S.hRight

lemma prefixAt_subset (S : CakeSlot) (x : ℝ) : (S.prefixAt x).toSet ⊆ S.toSet :=
  Set.Ioc_subset_Ioc_right (S.clamp_le_rightEnd x)

lemma suffixAt_subset (S : CakeSlot) (x : ℝ) : (S.suffixAt x).toSet ⊆ S.toSet :=
  Set.Ioc_subset_Ioc_left (S.leftEnd_le_clamp x)

lemma prefixAt_mono (S : CakeSlot) {x y : ℝ} (hxy : x ≤ y) :
    (S.prefixAt x).toSet ⊆ (S.prefixAt y).toSet := by
  apply Set.Ioc_subset_Ioc_right
  exact max_le_max_left _ (min_le_min_right _ hxy)

lemma disjoint_of_right_le_left {S T : CakeSlot} (h : S.rightEnd ≤ T.leftEnd) :
    Disjoint S.toSet T.toSet := by
  rw [Set.disjoint_iff]
  intro x ⟨hxS, hxT⟩
  linarith [hxS.2, hxT.1]

lemma prefixAt_union_suffixAt (S : CakeSlot) (x : ℝ) :
    (S.prefixAt x).toSet ∪ (S.suffixAt x).toSet = S.toSet :=
  Set.Ioc_union_Ioc_eq_Ioc (S.leftEnd_le_clamp x) (S.clamp_le_rightEnd x)

lemma disjoint_prefixAt_suffixAt (S : CakeSlot) (x : ℝ) :
    Disjoint (S.prefixAt x).toSet (S.suffixAt x).toSet :=
  disjoint_of_right_le_left le_rfl

end CakeSlot

/-- Indexed monadic loop running `step idx` sequentially for `idx = 0, ..., M - 1` and collecting
results into a function `Fin M → α`. -/
def runFin {n : ℕ} {α : Type} : (M : ℕ) → (Fin M → RWTree n α) → RWTree n (Fin M → α)
  | 0, _ => .pure Fin.elim0
  | M + 1, step =>
      (step 0).bind fun v0 =>
        (runFin M (fun j => step j.succ)).map fun rest idx =>
          Fin.cases v0 rest idx

lemma spec_runFin {n : ℕ} {V : Fin n → CakeValuation} {α : Type} :
    ∀ (M : ℕ) (post : Fin M → α → Prop) (q : Fin M → ℕ) (step : Fin M → RWTree n α),
      (∀ idx : Fin M, RWTree.Spec V (post idx) (q idx) (step idx)) →
      RWTree.Spec V (fun res => ∀ idx : Fin M, post idx (res idx))
        (∑ idx : Fin M, q idx) (runFin M step)
  | 0, _, _, _, _ => by
      simp only [runFin, Finset.univ_eq_empty, Finset.sum_empty]
      exact .pure (fun idx => Fin.elim0 idx)
  | M + 1, post, q, step, hstep => by
      simp only [runFin, Fin.sum_univ_succ]
      refine (hstep 0).bind fun v0 hv0 => ?_
      have ih := spec_runFin M (fun j => post j.succ) (fun j => q j.succ)
        (fun j => step j.succ) (fun j => hstep j.succ)
      refine ih.map fun rest hrest idx => ?_
      rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
      · simpa using hv0
      · simpa using hrest j

/-- An entrance bank on `[0, 1]` with positive recorded bank values for each active buyer `i`,
normalizing each active buyer's row so that the entrance bank has normalized value `1`
(Section C.2, line 1976). -/
structure EntranceBank (n : ℕ) (Buyer : Type) where
  bank : CakeSlot
  buyerIdx : Buyer → Fin n
  rawBankVal : Buyer → ℝ
  hRawPos : ∀ i : Buyer, 0 < rawBankVal i

namespace EntranceBank

variable {n : ℕ} {Buyer : Type}

/-- Agreement between the recorded `rawBankVal` and the true profile `V`. -/
def ValidFor (B : EntranceBank n Buyer) (V : Fin n → CakeValuation) : Prop :=
  ∀ i : Buyer, B.rawBankVal i = (V (B.buyerIdx i)).val B.bank.toSet

/-- Buyer `i`'s valuation normalized to entrance-bank units (`v_i(S)` in Section C.2–C.3). -/
noncomputable def normVal (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (i : Buyer) (S : Set ℝ) : ℝ :=
  (V (B.buyerIdx i)).val S / B.rawBankVal i

@[simp]
lemma normVal_empty (B : EntranceBank n Buyer) (V : Fin n → CakeValuation) (i : Buyer) :
    B.normVal V i ∅ = 0 := by
  simp [normVal]

lemma normVal_nonneg (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (i : Buyer) (S : Set ℝ) :
    0 ≤ B.normVal V i S :=
  div_nonneg ((V (B.buyerIdx i)).val_nonneg S) (B.hRawPos i).le

lemma normVal_mono (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (i : Buyer) {S T : Set ℝ} (hST : S ⊆ T) :
    B.normVal V i S ≤ B.normVal V i T :=
  div_le_div_of_nonneg_right ((V (B.buyerIdx i)).val_mono hST) (B.hRawPos i).le

lemma normVal_union_disjoint (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (i : Buyer) {S T : Set ℝ} (hd : Disjoint S T) (hT : MeasurableSet T) :
    B.normVal V i (S ∪ T) = B.normVal V i S + B.normVal V i T := by
  simp only [normVal, (V (B.buyerIdx i)).val_union_disjoint hd hT, add_div]

lemma normVal_bank (B : EntranceBank n Buyer) {V : Fin n → CakeValuation}
    (hV : B.ValidFor V) (i : Buyer) :
    B.normVal V i B.bank.toSet = 1 := by
  simp only [normVal, ← hV i]
  exact div_self (B.hRawPos i).ne'

lemma normVal_slot_eq_raw_div (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (i : Buyer) (S : CakeSlot) :
    B.normVal V i S.toSet = (V (B.buyerIdx i)).val (Set.Icc S.leftEnd S.rightEnd) / B.rawBankVal i := by
  simp only [normVal, CakeSlot.toSet, val_Ioc_eq_val_Icc (V (B.buyerIdx i)) S.hLe]

/-- Single `eval` query reading `S` in buyer `i`'s normalized entrance-bank units (`1` query). -/
noncomputable def evalNormSlot (B : EntranceBank n Buyer) (i : Buyer) (S : CakeSlot) :
    RWTree n ℝ :=
  .eval (B.buyerIdx i) S.leftEnd S.rightEnd (fun r => .pure (r / B.rawBankVal i))

lemma spec_evalNormSlot (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (i : Buyer) (S : CakeSlot) :
    RWTree.Spec V (fun v => v = B.normVal V i S.toSet) 1 (B.evalNormSlot i S) :=
  .eval S.hLeft S.hLe S.hRight (.pure (B.normVal_slot_eq_raw_div V i S).symm)

/-- Mark target `t` (in buyer `i`'s normalized units) on slot `S`, given `valS = v_i(S)` (`0 ≤ t ≤ valS`).
Follows line 1992 ("Use the start when a target is zero"):
* If `t ≤ 0`, returns `S.leftEnd` (`0` queries).
* If `0 < t < valS`, issues `askCut` (`1` query); because `t < valS` is strict, *every* legal cut
  reply `x` (even on zero-measure plateaus) satisfies `S.leftEnd < x < S.rightEnd` by monotonicity!
* If `valS ≤ t` (i.e. `t = valS`), returns `S.rightEnd` (`0` queries). -/
noncomputable def markNormTarget (B : EntranceBank n Buyer) (i : Buyer) (S : CakeSlot)
    (valS t : ℝ) : RWTree n ℝ :=
  if t ≤ 0 then
    .pure S.leftEnd
  else if t < valS then
    RWTree.askCut (B.buyerIdx i) S.leftEnd (t * B.rawBankVal i)
  else
    .pure S.rightEnd

/-- Full postcondition of `markNormTarget`, valid for every legal reply on plateaus. -/
def MarkPost (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (i : Buyer) (S : CakeSlot) (t x : ℝ) : Prop :=
  S.leftEnd ≤ x ∧ x ≤ S.rightEnd ∧
  B.normVal V i (S.prefixAt x).toSet = t ∧
  (t = 0 → x = S.leftEnd) ∧
  (0 < t → S.leftEnd < x)

lemma spec_markNormTarget (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (i : Buyer) (S : CakeSlot) {valS t : ℝ}
    (hvalS : valS = B.normVal V i S.toSet) (ht0 : 0 ≤ t) (htS : t ≤ valS) :
    RWTree.Spec V (B.MarkPost V i S t) 1 (B.markNormTarget i S valS t) := by
  unfold markNormTarget
  split_ifs with hle0 hlt
  · have ht_eq : t = 0 := le_antisymm hle0 ht0
    refine .pure ⟨le_rfl, S.hLe, ?_, fun _ => rfl, fun hpos => absurd ht_eq hpos.ne'⟩
    subst ht_eq
    have hemp : (S.prefixAt S.leftEnd).toSet = ∅ := by
      rw [CakeSlot.toSet_eq_empty_iff]
      dsimp [CakeSlot.prefixAt]
      rw [S.clamp_eq_of_mem le_rfl S.hLe]
    rw [hemp, B.normVal_empty]
  · have ht_pos : 0 < t := lt_of_not_ge hle0
    have hraw_pos : 0 < B.rawBankVal i := B.hRawPos i
    have hraw_t_pos : 0 < t * B.rawBankVal i := mul_pos ht_pos hraw_pos
    have hS_raw : valS * B.rawBankVal i = (V (B.buyerIdx i)).val (Set.Icc S.leftEnd S.rightEnd) := by
      rw [hvalS, B.normVal_slot_eq_raw_div, div_mul_cancel₀ _ hraw_pos.ne']
    have hraw_lt : t * B.rawBankVal i < (V (B.buyerIdx i)).val (Set.Icc S.leftEnd S.rightEnd) := by
      calc t * B.rawBankVal i < valS * B.rawBankVal i := mul_lt_mul_of_pos_right hlt hraw_pos
        _ = (V (B.buyerIdx i)).val (Set.Icc S.leftEnd S.rightEnd) := hS_raw
    have hraw_le1 : t * B.rawBankVal i ≤ (V (B.buyerIdx i)).val (Set.Icc S.leftEnd 1) := by
      refine hraw_lt.le.trans ((V (B.buyerIdx i)).val_mono ?_)
      exact Set.Icc_subset_Icc_right S.hRight
    have hcut := RWTree.Spec.askCut (V := V) (B.buyerIdx i) S.hLeft (S.hLe.trans S.hRight)
      hraw_t_pos.le hraw_le1
    refine hcut.mono_post ?_
    rintro x ⟨hx1, _, hvalx⟩
    have hx_lt_right : x < S.rightEnd := by
      by_contra hnot
      have hge : S.rightEnd ≤ x := not_lt.mp hnot
      have hsub : Set.Icc S.leftEnd S.rightEnd ⊆ Set.Icc S.leftEnd x :=
        Set.Icc_subset_Icc_right hge
      have hmono := (V (B.buyerIdx i)).val_mono hsub
      linarith
    have hx_gt_left : S.leftEnd < x := by
      by_contra hnot
      have hle : x ≤ S.leftEnd := not_lt.mp hnot
      have hx_eq : x = S.leftEnd := le_antisymm hle hx1
      rw [hx_eq, Set.Icc_self, (V (B.buyerIdx i)).val_singleton] at hvalx
      linarith
    refine ⟨hx1, hx_lt_right.le, ?_, fun h0 => absurd h0 ht_pos.ne', fun _ => hx_gt_left⟩
    rw [B.normVal_slot_eq_raw_div]
    dsimp [CakeSlot.prefixAt]
    rw [S.clamp_eq_of_mem hx1 hx_lt_right.le, hvalx, mul_div_cancel_right₀ _ hraw_pos.ne']
  · have ht_pos : 0 < t := lt_of_not_ge hle0
    have ht_eq : t = valS := le_antisymm htS (le_of_not_gt hlt)
    have hS_pos : S.leftEnd < S.rightEnd := by
      by_contra hnot
      have hge : S.rightEnd ≤ S.leftEnd := not_lt.mp hnot
      have heq : S.leftEnd = S.rightEnd := le_antisymm S.hLe hge
      have hemp : S.toSet = ∅ := S.toSet_eq_empty_iff.mpr heq
      rw [hemp, B.normVal_empty] at hvalS
      linarith
    refine .pure ⟨S.hLe, le_rfl, ?_, fun h0 => absurd h0 ht_pos.ne', fun _ => hS_pos⟩
    have hpref : (S.prefixAt S.rightEnd).toSet = S.toSet := by
      simp only [CakeSlot.toSet, CakeSlot.prefixAt, S.clamp_eq_of_mem S.hLe le_rfl]
    rw [hpref, ← hvalS, ht_eq]

/-- Evaluate slot `S` for every buyer in a list `l`, returning a lookup function `Buyer → ℝ`. -/
noncomputable def evalSlotOnList [DecidableEq Buyer] (B : EntranceBank n Buyer) (S : CakeSlot) :
    List Buyer → RWTree n (Buyer → ℝ)
  | [] => .pure (fun _ => 0)
  | i :: rest =>
      (B.evalNormSlot i S).bind fun v =>
        (B.evalSlotOnList S rest).map fun fn j => if j = i then v else fn j

lemma spec_evalSlotOnList [DecidableEq Buyer] (B : EntranceBank n Buyer)
    (V : Fin n → CakeValuation) (S : CakeSlot) :
    ∀ (l : List Buyer),
      RWTree.Spec V (fun fn => ∀ j ∈ l, fn j = B.normVal V j S.toSet)
        l.length (B.evalSlotOnList S l)
  | [] => .pure (fun _ h => nomatch h)
  | i :: rest => by
      simp only [evalSlotOnList, List.length_cons, Nat.add_comm rest.length 1]
      refine (B.spec_evalNormSlot V i S).bind fun v hv => ?_
      refine (B.spec_evalSlotOnList V S rest).map fun fn hfn j hj => ?_
      by_cases hji : j = i
      · subst hji; simp [hv]
      · simp only [List.mem_cons, hji, false_or] at hj
        simp [hji, hfn j hj]

/-- Evaluate slot `S` for every buyer in `aud : Finset Buyer` (`aud.card` queries). -/
noncomputable def evalSlotOnFinset [DecidableEq Buyer] (B : EntranceBank n Buyer)
    (S : CakeSlot) (aud : Finset Buyer) : RWTree n (Buyer → ℝ) :=
  B.evalSlotOnList S aud.toList

lemma spec_evalSlotOnFinset [DecidableEq Buyer] (B : EntranceBank n Buyer)
    (V : Fin n → CakeValuation) (S : CakeSlot) (aud : Finset Buyer) :
    RWTree.Spec V (fun fn => ∀ j ∈ aud, fn j = B.normVal V j S.toSet)
      aud.card (B.evalSlotOnFinset S aud) := by
  unfold evalSlotOnFinset
  have h := B.spec_evalSlotOnList V S aud.toList
  rw [Finset.length_toList] at h
  exact h.mono_post fun fn hfn j hj => hfn j (Finset.mem_toList.mpr hj)

/-- Mark buyer-dependent targets `target i` on slot `S` (given `valS i = v_i(S)`) for every buyer
in list `l`, returning `Buyer → ℝ` (defaulting to `S.leftEnd` outside `l`). -/
noncomputable def markSlotOnList [DecidableEq Buyer] (B : EntranceBank n Buyer)
    (S : CakeSlot) (valS target : Buyer → ℝ) : List Buyer → RWTree n (Buyer → ℝ)
  | [] => .pure (fun _ => S.leftEnd)
  | i :: rest =>
      (B.markNormTarget i S (valS i) (target i)).bind fun x =>
        (B.markSlotOnList S valS target rest).map fun fn j => if j = i then x else fn j

lemma spec_markSlotOnList [DecidableEq Buyer] (B : EntranceBank n Buyer)
    (V : Fin n → CakeValuation) (S : CakeSlot) (valS target : Buyer → ℝ) :
    ∀ (l : List Buyer),
      (∀ i ∈ l, valS i = B.normVal V i S.toSet ∧ 0 ≤ target i ∧ target i ≤ valS i) →
      RWTree.Spec V (fun fn => ∀ j ∈ l, B.MarkPost V j S (target j) (fn j))
        l.length (B.markSlotOnList S valS target l)
  | [], _ => .pure (fun _ h => nomatch h)
  | i :: rest, hok => by
      simp only [markSlotOnList, List.length_cons, Nat.add_comm rest.length 1]
      obtain ⟨hval, ht0, htS⟩ := hok i (List.mem_cons_self ..)
      refine (B.spec_markNormTarget V i S hval ht0 htS).bind fun x hx => ?_
      have ih := B.spec_markSlotOnList V S valS target rest
        (fun j hj => hok j (List.mem_cons_of_mem i hj))
      refine ih.map fun fn hfn j hj => ?_
      by_cases hji : j = i
      · subst hji; simpa using hx
      · simp only [List.mem_cons, hji, false_or] at hj
        simpa [hji] using hfn j hj

/-- Mark buyer-dependent targets `target i` on slot `S` for all `i ∈ aud` (`aud.card` queries). -/
noncomputable def markSlotOnFinset [DecidableEq Buyer] (B : EntranceBank n Buyer)
    (S : CakeSlot) (valS target : Buyer → ℝ) (aud : Finset Buyer) : RWTree n (Buyer → ℝ) :=
  B.markSlotOnList S valS target aud.toList

lemma spec_markSlotOnFinset [DecidableEq Buyer] (B : EntranceBank n Buyer)
    (V : Fin n → CakeValuation) (S : CakeSlot) (valS target : Buyer → ℝ) (aud : Finset Buyer)
    (hok : ∀ i ∈ aud, valS i = B.normVal V i S.toSet ∧ 0 ≤ target i ∧ target i ≤ valS i) :
    RWTree.Spec V (fun fn => ∀ j ∈ aud, B.MarkPost V j S (target j) (fn j))
      aud.card (B.markSlotOnFinset S valS target aud) := by
  unfold markSlotOnFinset
  have h := B.spec_markSlotOnList V S valS target aud.toList
    (fun i hi => hok i (Finset.mem_toList.mp hi))
  rw [Finset.length_toList] at h
  exact h.mono_post fun fn hfn j hj => hfn j (Finset.mem_toList.mpr hj)

/-- Sequentially cut `M` consecutive slots of `r_ref`-normalized value `F` from `rem`, returning
the `M` slots and the uncut remainder (`M` queries). -/
noncomputable def cutConsecutiveSlots (B : EntranceBank n Buyer) (r_ref : Buyer) (F : ℝ) :
    (M : ℕ) → CakeSlot → ℝ → RWTree n ((Fin M → CakeSlot) × CakeSlot)
  | 0, rem, _ => .pure (Fin.elim0, rem)
  | M + 1, rem, remVal =>
      (B.markNormTarget r_ref rem remVal F).bind fun x =>
        let head := rem.prefixAt x
        let tail := rem.suffixAt x
        (B.cutConsecutiveSlots r_ref F M tail (remVal - F)).map fun ⟨rest, finalRem⟩ =>
          (Fin.cases head rest, finalRem)

/-- Postcondition for `cutConsecutiveSlots`: consecutive endpoints inside `rem`, pairwise disjoint
physical sets, each cut slot having `r_ref`-value `F`, and remainder having value `remVal - M * F`. -/
def ConsecutiveSlotsPost (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (r_ref : Buyer) (F : ℝ) (M : ℕ) (rem : CakeSlot) (remVal : ℝ)
    (res : (Fin M → CakeSlot) × CakeSlot) : Prop :=
  let slots := res.1
  let finalRem := res.2
  rem.leftEnd ≤ finalRem.leftEnd ∧
  (∀ p : Fin M, rem.leftEnd ≤ (slots p).leftEnd ∧ (slots p).rightEnd ≤ finalRem.leftEnd) ∧
  finalRem.rightEnd = rem.rightEnd ∧
  (∀ p q : Fin M, p < q → (slots p).rightEnd ≤ (slots q).leftEnd) ∧
  Pairwise (fun p q : Fin M => Disjoint (slots p).toSet (slots q).toSet) ∧
  (∀ p : Fin M, Disjoint (slots p).toSet finalRem.toSet) ∧
  (∀ p : Fin M, (slots p).toSet ⊆ rem.toSet) ∧
  finalRem.toSet ⊆ rem.toSet ∧
  (∀ p : Fin M, B.normVal V r_ref (slots p).toSet = F) ∧
  B.normVal V r_ref finalRem.toSet = remVal - (M : ℝ) * F

lemma spec_cutConsecutiveSlots (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (r_ref : Buyer) {F : ℝ} (hF0 : 0 ≤ F) :
    ∀ (M : ℕ) (rem : CakeSlot) (remVal : ℝ),
      remVal = B.normVal V r_ref rem.toSet →
      (M : ℝ) * F ≤ remVal →
      RWTree.Spec V (B.ConsecutiveSlotsPost V r_ref F M rem remVal)
        M (B.cutConsecutiveSlots r_ref F M rem remVal)
  | 0, rem, remVal, hremVal, _ => by
      refine .pure ?_
      refine ⟨le_rfl, fun p => Fin.elim0 p, rfl, fun p => Fin.elim0 p, fun p => Fin.elim0 p,
        fun p => Fin.elim0 p, fun p => Fin.elim0 p, Subset.rfl, fun p => Fin.elim0 p, ?_⟩
      simp [hremVal]
  | M + 1, rem, remVal, hremVal, hfit => by
      simp only [cutConsecutiveSlots, Nat.add_comm M 1]
      have hF_le : F ≤ remVal := by
        have h1 : (1 : ℝ) * F ≤ ((M + 1 : ℕ) : ℝ) * F := by
          gcongr
          exact_mod_cast Nat.succ_pos M
        linarith
      refine (B.spec_markNormTarget V r_ref rem hremVal hF0 hF_le).bind fun x hx => ?_
      rcases hx with ⟨_, _, hheadVal, _, _⟩
      let head := rem.prefixAt x
      let tail := rem.suffixAt x
      have htailVal : remVal - F = B.normVal V r_ref tail.toSet := by
        have hunion : head.toSet ∪ tail.toSet = rem.toSet := rem.prefixAt_union_suffixAt x
        have hdisj : Disjoint head.toSet tail.toSet := rem.disjoint_prefixAt_suffixAt x
        have hsum := B.normVal_union_disjoint V r_ref hdisj tail.measurableSet
        rw [hunion, ← hremVal, hheadVal] at hsum
        linarith
      have hfit' : (M : ℝ) * F ≤ remVal - F := by
        push_cast at hfit
        linarith
      have ih := B.spec_cutConsecutiveSlots V r_ref hF0 M tail (remVal - F) htailVal hfit'
      refine ih.map fun ⟨rest, finalRem⟩ hrest => ?_
      rcases hrest with ⟨htailL_le_finL, hbnds, hfinR, hord, _, hdisjFin,
        hsubRest, hsubFin, hvalRest, hvalFin⟩
      dsimp at htailL_le_finL hbnds hfinR hord hdisjFin hsubRest hsubFin hvalRest hvalFin
      have hheadR : head.rightEnd = tail.leftEnd := rfl
      have hremL_le_tailL : rem.leftEnd ≤ tail.leftEnd := rem.leftEnd_le_clamp x
      have hslots_ord : ∀ p q : Fin (M + 1), p < q →
          ((Fin.cases head rest : Fin (M + 1) → CakeSlot) p).rightEnd ≤
          ((Fin.cases head rest : Fin (M + 1) → CakeSlot) q).leftEnd := by
        intro p q hpq
        rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩
        · exact absurd hpq (lt_irrefl 0)
        · simp only [Fin.cases_zero, Fin.cases_succ]
          exact hheadR.le.trans (hbnds j).1
        · exact absurd hpq (Nat.not_lt_zero _)
        · simp only [Fin.cases_succ]
          exact hord i j (Fin.succ_lt_succ_iff.mp hpq)
      refine ⟨hremL_le_tailL.trans htailL_le_finL, ?_, hfinR, hslots_ord, ?_, ?_, ?_,
        hsubFin.trans (rem.suffixAt_subset x), ?_, ?_⟩
      · intro p
        rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨j, rfl⟩
        · simp only [Fin.cases_zero]
          exact ⟨le_rfl, hheadR.le.trans htailL_le_finL⟩
        · simp only [Fin.cases_succ]
          exact ⟨hremL_le_tailL.trans (hbnds j).1, (hbnds j).2⟩
      · intro p q hpq
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · exact CakeSlot.disjoint_of_right_le_left (hslots_ord p q hlt)
        · exact (CakeSlot.disjoint_of_right_le_left (hslots_ord q p hgt)).symm
      · intro p
        rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨j, rfl⟩
        · simp only [Fin.cases_zero]
          exact CakeSlot.disjoint_of_right_le_left (hheadR.le.trans htailL_le_finL)
        · simp only [Fin.cases_succ]
          exact hdisjFin j
      · intro p
        rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨j, rfl⟩
        · simp only [Fin.cases_zero]
          exact rem.prefixAt_subset x
        · simp only [Fin.cases_succ]
          exact (hsubRest j).trans (rem.suffixAt_subset x)
      · intro p
        rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨j, rfl⟩
        · simp only [Fin.cases_zero]
          exact hheadVal
        · simp only [Fin.cases_succ]
          exact hvalRest j
      · rw [hvalFin]
        push_cast
        ring

end EntranceBank

/-! ## Section 2: Finite Combinatorial Helpers (Even-Panel Medians & Maximum Matchings) -/

section EvenMedian

/-- Median `(x_{(K-1)} + x_{(K)}) / 2` of a real tuple of even length `2 * K` (`K > 0`). -/
noncomputable def evenMedian {K : ℕ} (hK : 0 < K) (f : Fin (2 * K) → ℝ) : ℝ :=
  let σ := Tuple.sort f
  (f (σ ⟨K - 1, by omega⟩) + f (σ ⟨K, by omega⟩)) / 2

lemma evenMedian_ge_sorted_low {K : ℕ} (hK : 0 < K) (f : Fin (2 * K) → ℝ) :
    f (Tuple.sort f ⟨K - 1, by omega⟩) ≤ evenMedian hK f := by
  unfold evenMedian
  have hmono := Tuple.monotone_sort f
  have hle : (⟨K - 1, by omega⟩ : Fin (2 * K)) ≤ ⟨K, by omega⟩ := by
    rw [Fin.le_iff_val_le_val]; dsimp; omega
  have hf : f (Tuple.sort f ⟨K - 1, by omega⟩) ≤ f (Tuple.sort f ⟨K, by omega⟩) := hmono hle
  linarith

lemma evenMedian_le_sorted_high {K : ℕ} (hK : 0 < K) (f : Fin (2 * K) → ℝ) :
    evenMedian hK f ≤ f (Tuple.sort f ⟨K, by omega⟩) := by
  unfold evenMedian
  have hmono := Tuple.monotone_sort f
  have hle : (⟨K - 1, by omega⟩ : Fin (2 * K)) ≤ ⟨K, by omega⟩ := by
    rw [Fin.le_iff_val_le_val]; dsimp; omega
  have hf : f (Tuple.sort f ⟨K - 1, by omega⟩) ≤ f (Tuple.sort f ⟨K, by omega⟩) := hmono hle
  linarith

lemma abs_evenMedian_sub_le {K : ℕ} (hK : 0 < K) (f : Fin (2 * K) → ℝ) {F δ : ℝ}
    (h : ∀ p : Fin (2 * K), |f p - F| ≤ δ) :
    |evenMedian hK f - F| ≤ δ := by
  unfold evenMedian
  have h1 := abs_le.mp (h (Tuple.sort f ⟨K - 1, by omega⟩))
  have h2 := abs_le.mp (h (Tuple.sort f ⟨K, by omega⟩))
  rw [abs_le]
  constructor <;> linarith

/-- At least half (`K`) of an even panel of size `2 * K` lies weakly below `evenMedian`. -/
lemma card_le_evenMedian {K : ℕ} (hK : 0 < K) (f : Fin (2 * K) → ℝ) :
    K ≤ (Finset.univ.filter (fun p : Fin (2 * K) => f p ≤ evenMedian hK f)).card := by
  let σ := Tuple.sort f
  let emb : Fin K ↪ Fin (2 * K) :=
    ⟨fun j => ⟨j.val, by omega⟩, fun a b hab => Fin.ext (Fin.mk.inj hab)⟩
  let lowIdx : Finset (Fin (2 * K)) := Finset.univ.map emb
  have hcard_low : lowIdx.card = K := by
    simp [lowIdx]
  have hsub : lowIdx.image σ ⊆ Finset.univ.filter (fun p => f p ≤ evenMedian hK f) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    rcases Finset.mem_map.mp hj with ⟨j₀, _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hj_le : emb j₀ ≤ (⟨K - 1, by omega⟩ : Fin (2 * K)) := by
      rw [Fin.le_iff_val_le_val]
      change j₀.val ≤ K - 1
      omega
    exact (Tuple.monotone_sort f hj_le).trans (evenMedian_ge_sorted_low hK f)
  calc K = lowIdx.card := hcard_low.symm
    _ = (lowIdx.image σ).card := (Finset.card_image_of_injective _ σ.injective).symm
    _ ≤ (Finset.univ.filter (fun p => f p ≤ evenMedian hK f)).card := Finset.card_le_card hsub

/-- At least half (`K`) of an even panel of size `2 * K` lies weakly above `evenMedian`. -/
lemma card_ge_evenMedian {K : ℕ} (hK : 0 < K) (f : Fin (2 * K) → ℝ) :
    K ≤ (Finset.univ.filter (fun p : Fin (2 * K) => evenMedian hK f ≤ f p)).card := by
  let σ := Tuple.sort f
  let emb : Fin K ↪ Fin (2 * K) :=
    ⟨fun j => ⟨K + j.val, by omega⟩, fun a b hab => Fin.ext (by have := Fin.mk.inj hab; omega)⟩
  let highIdx : Finset (Fin (2 * K)) := Finset.univ.map emb
  have hcard_high : highIdx.card = K := by
    simp [highIdx]
  have hsub : highIdx.image σ ⊆ Finset.univ.filter (fun p => evenMedian hK f ≤ f p) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    rcases Finset.mem_map.mp hj with ⟨j₀, _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hj_ge : (⟨K, by omega⟩ : Fin (2 * K)) ≤ emb j₀ := by
      rw [Fin.le_iff_val_le_val]
      change K ≤ K + j₀.val
      omega
    exact (evenMedian_le_sorted_high hK f).trans (Tuple.monotone_sort f hj_ge)
  calc K = highIdx.card := hcard_high.symm
    _ = (highIdx.image σ).card := (Finset.card_image_of_injective _ σ.injective).symm
    _ ≤ (Finset.univ.filter (fun p => evenMedian hK f ≤ f p)).card := Finset.card_le_card hsub

/-- Opposite weak side of `evenMedian`: if `|vP - w| ≥ d` and `|vP - w| > 0`, at least `K` elements
of the `2 * K` panel satisfy `|vP - f p| ≥ d` and `|vP - f p| > 0` (even if `d = 0`). -/
lemma card_opposite_weak_side {K : ℕ} (hK : 0 < K) (f : Fin (2 * K) → ℝ)
    {vP d : ℝ} (hd : d ≤ |vP - evenMedian hK f|) (hpos : 0 < |vP - evenMedian hK f|) :
    K ≤ (Finset.univ.filter (fun p : Fin (2 * K) => d ≤ |vP - f p| ∧ 0 < |vP - f p|)).card := by
  rcases lt_trichotomy vP (evenMedian hK f) with hlt | heq | hgt
  · have hsub : Finset.univ.filter (fun p => evenMedian hK f ≤ f p) ⊆
        Finset.univ.filter (fun p => d ≤ |vP - f p| ∧ 0 < |vP - f p|) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have habs1 : |vP - evenMedian hK f| = -(vP - evenMedian hK f) :=
        abs_of_neg (sub_neg.mpr hlt)
      have habs2 : |vP - f p| = -(vP - f p) :=
        abs_of_neg (sub_neg.mpr (hlt.trans_le hp))
      rw [habs1] at hd hpos
      rw [habs2]
      exact ⟨by linarith, by linarith⟩
    exact (card_ge_evenMedian hK f).trans (Finset.card_le_card hsub)
  · rw [heq, sub_self, abs_zero] at hpos
    exact absurd hpos (lt_irrefl 0)
  · have hsub : Finset.univ.filter (fun p => f p ≤ evenMedian hK f) ⊆
        Finset.univ.filter (fun p => d ≤ |vP - f p| ∧ 0 < |vP - f p|) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have habs1 : |vP - evenMedian hK f| = vP - evenMedian hK f := abs_of_pos (sub_pos.mpr hgt)
      have habs2 : |vP - f p| = vP - f p := abs_of_pos (sub_pos.mpr (hp.trans_lt hgt))
      rw [habs1] at hd hpos
      rw [habs2]
      exact ⟨by linarith, by linarith⟩
    exact (card_le_evenMedian hK f).trans (Finset.card_le_card hsub)

/-- If strictly more than half (`K < E.card`) of the `2 * K` panel remains in `E`, then `evenMedian`
lies between the extreme remaining values in `E` (Section C.2, lines 2029–2030). -/
lemma exists_le_and_ge_evenMedian_of_card_gt {K : ℕ} (hK : 0 < K) (f : Fin (2 * K) → ℝ)
    (E : Finset (Fin (2 * K))) (hE : K < E.card) :
    (∃ p₁ ∈ E, f p₁ ≤ evenMedian hK f) ∧ (∃ p₂ ∈ E, evenMedian hK f ≤ f p₂) := by
  have huniv : (Finset.univ : Finset (Fin (2 * K))).card = 2 * K := Finset.card_fin (2 * K)
  constructor
  · let Low := Finset.univ.filter (fun p => f p ≤ evenMedian hK f)
    have hLow : K ≤ Low.card := card_le_evenMedian hK f
    have hunion : (E ∪ Low).card ≤ 2 * K := by
      calc (E ∪ Low).card ≤ (Finset.univ : Finset (Fin (2 * K))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 2 * K := huniv
    have hinter : 0 < (E ∩ Low).card := by
      have hadd := Finset.card_union_add_card_inter E Low
      omega
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp hinter
    rw [Finset.mem_inter] at hp₁
    exact ⟨p₁, hp₁.1, (Finset.mem_filter.mp hp₁.2).2⟩
  · let High := Finset.univ.filter (fun p => evenMedian hK f ≤ f p)
    have hHigh : K ≤ High.card := card_ge_evenMedian hK f
    have hunion : (E ∪ High).card ≤ 2 * K := by
      calc (E ∪ High).card ≤ (Finset.univ : Finset (Fin (2 * K))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 2 * K := huniv
    have hinter : 0 < (E ∩ High).card := by
      have hadd := Finset.card_union_add_card_inter E High
      omega
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp hinter
    rw [Finset.mem_inter] at hp₂
    exact ⟨p₂, hp₂.1, (Finset.mem_filter.mp hp₂.2).2⟩

end EvenMedian

section DisjointPairMatching

open Classical

/-- Endpoints of a set of pairs `M : Finset (Fin S × Fin S)`. -/
def pairEndpoints {S : ℕ} (M : Finset (Fin S × Fin S)) : Finset (Fin S) :=
  M.biUnion (fun e => {e.1, e.2})

/-- `M` is a valid disjoint pair matching for relation `adj` if every `(u, v) ∈ M` satisfies
`u < v` and `adj u v`, and distinct pairs in `M` have disjoint endpoints. -/
def IsDisjointPairMatching {S : ℕ} (adj : Fin S → Fin S → Prop)
    (M : Finset (Fin S × Fin S)) : Prop :=
  (∀ e ∈ M, e.1 < e.2 ∧ adj e.1 e.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint ({e₁.1, e₁.2} : Finset (Fin S)) {e₂.1, e₂.2})

lemma card_pairEndpoints {S : ℕ} {adj : Fin S → Fin S → Prop}
    {M : Finset (Fin S × Fin S)} (hM : IsDisjointPairMatching adj M) :
    (pairEndpoints M).card = 2 * M.card := by
  unfold pairEndpoints
  rw [Finset.card_biUnion]
  · have htwo : ∀ e ∈ M, ({e.1, e.2} : Finset (Fin S)).card = 2 := by
      intro e he
      exact Finset.card_pair (hM.1 e he).1.ne
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e₁ he₁ e₂ he₂ hne
    exact hM.2 e₁ he₁ e₂ he₂ hne

lemma exists_maxDisjointPairMatching {S : ℕ} (adj : Fin S → Fin S → Prop) :
    ∃ M ∈ (Finset.univ : Finset (Fin S × Fin S)).powerset.filter (IsDisjointPairMatching adj),
      ∀ M' ∈ (Finset.univ : Finset (Fin S × Fin S)).powerset.filter (IsDisjointPairMatching adj),
        M'.card ≤ M.card := by
  refine Finset.exists_max_image _ Finset.card ⟨∅, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.empty_subset _, ⟨by simp, by simp⟩⟩

/-- Classical maximum-cardinality disjoint pair matching on `Fin S` for relation `adj`. -/
noncomputable def maxDisjointPairMatching {S : ℕ} (adj : Fin S → Fin S → Prop) :
    Finset (Fin S × Fin S) :=
  Classical.choose (exists_maxDisjointPairMatching adj)

lemma maxDisjointPairMatching_spec {S : ℕ} (adj : Fin S → Fin S → Prop) :
    IsDisjointPairMatching adj (maxDisjointPairMatching adj) ∧
    ∀ M', IsDisjointPairMatching adj M' → M'.card ≤ (maxDisjointPairMatching adj).card := by
  unfold maxDisjointPairMatching
  have hspec := Classical.choose_spec (exists_maxDisjointPairMatching adj)
  have hmem := hspec.1
  have hmax := hspec.2
  rw [Finset.mem_filter, Finset.mem_powerset] at hmem
  refine ⟨hmem.2, fun M' hM' => hmax M' ?_⟩
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.subset_univ _, hM'⟩

/-- Any two distinct unmatched vertices `u ≠ v` outside `pairEndpoints (maxDisjointPairMatching adj)`
cannot satisfy a symmetric relation `adj` (Section C.2, line 2014). -/
lemma not_adj_outside_maxDisjointPairMatching {S : ℕ} {adj : Fin S → Fin S → Prop}
    (hsym : ∀ x y, adj x y → adj y x) {u v : Fin S} (huv : u ≠ v)
    (hu : u ∉ pairEndpoints (maxDisjointPairMatching adj))
    (hv : v ∉ pairEndpoints (maxDisjointPairMatching adj)) :
    ¬ adj u v := by
  intro hadj
  obtain ⟨hvalid, hmax⟩ := maxDisjointPairMatching_spec adj
  let e : Fin S × Fin S := if u < v then (u, v) else (v, u)
  have he_lt : e.1 < e.2 := by
    dsimp [e]
    split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (le_of_not_gt hlt) huv.symm
  have he_adj : adj e.1 e.2 := by
    dsimp [e]
    split_ifs with hlt
    · exact hadj
    · exact hsym u v hadj
  have he_not_mem : e ∉ maxDisjointPairMatching adj := by
    intro hmem
    have h1 : e.1 ∈ pairEndpoints (maxDisjointPairMatching adj) := by
      unfold pairEndpoints
      exact Finset.mem_biUnion.mpr ⟨e, hmem, by simp⟩
    dsimp [e] at h1
    split_ifs at h1 <;> contradiction
  have hdisj_e : ∀ e' ∈ maxDisjointPairMatching adj,
      Disjoint ({e.1, e.2} : Finset (Fin S)) {e'.1, e'.2} := by
    intro e' he'
    have he'1 : e'.1 ∈ pairEndpoints (maxDisjointPairMatching adj) :=
      Finset.mem_biUnion.mpr ⟨e', he', by simp⟩
    have he'2 : e'.2 ∈ pairEndpoints (maxDisjointPairMatching adj) :=
      Finset.mem_biUnion.mpr ⟨e', he', by simp⟩
    rw [Finset.disjoint_left]
    intro x hx hxe'
    have hxu : x = u ∨ x = v := by
      dsimp [e] at hx
      split_ifs at hx <;> simpa [or_comm] using hx
    have hxp : x ∈ pairEndpoints (maxDisjointPairMatching adj) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe'
      rcases hxe' with rfl | rfl <;> assumption
    rcases hxu with rfl | rfl <;> contradiction
  have hins : IsDisjointPairMatching adj (insert e (maxDisjointPairMatching adj)) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨he_lt, he_adj⟩
      · exact hvalid.1 x hx'
    · intro x₁ hx₁ x₂ hx₂ hne
      rcases Finset.mem_insert.mp hx₁ with rfl | hx₁' <;>
      rcases Finset.mem_insert.mp hx₂ with rfl | hx₂'
      · exact absurd rfl hne
      · exact hdisj_e x₂ hx₂'
      · exact (hdisj_e x₁ hx₁').symm
      · exact hvalid.2 x₁ hx₁' x₂ hx₂' hne
  have hle := hmax _ hins
  rw [Finset.card_insert_of_notMem he_not_mem] at hle
  omega

/-- Discarding pairs from a disjoint matching `M` that meet a bad set `Bad` discards at most
`Bad.card` pairs, leaving at least `M.card - Bad.card` pairs disjoint from `Bad`
(Section C.2, lines 2009–2010). -/
lemma card_filter_disjoint_bad {S : ℕ} {adj : Fin S → Fin S → Prop}
    {M : Finset (Fin S × Fin S)} (hM : IsDisjointPairMatching adj M)
    (Bad : Finset (Fin S)) :
    M.card - Bad.card ≤ (M.filter (fun e => e.1 ∉ Bad ∧ e.2 ∉ Bad)).card := by
  let hit := M.filter (fun e => ¬ (e.1 ∉ Bad ∧ e.2 ∉ Bad))
  have hpart : (M.filter (fun e => e.1 ∉ Bad ∧ e.2 ∉ Bad)).card + hit.card = M.card :=
    Finset.card_filter_add_card_filter_not _
  have hhit_le : hit.card ≤ Bad.card := by
    have hchoose : ∀ e ∈ hit, ∃ b ∈ Bad, b ∈ ({e.1, e.2} : Finset (Fin S)) := by
      intro e he
      simp only [hit, Finset.mem_filter, not_and_or, not_not] at he
      rcases he.2 with h1 | h2
      · exact ⟨e.1, h1, by simp⟩
      · exact ⟨e.2, h2, by simp⟩
    let f : {e // e ∈ hit} → {b // b ∈ Bad} := fun ⟨e, he⟩ =>
      ⟨Classical.choose (hchoose e he), (Classical.choose_spec (hchoose e he)).1⟩
    have hinj : Function.Injective f := by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hfeq
      by_contra hne
      have hne' : e₁ ≠ e₂ := fun h => hne (Subtype.ext h)
      have hb1 := (Classical.choose_spec (hchoose e₁ he₁)).2
      have hb2 := (Classical.choose_spec (hchoose e₂ he₂)).2
      have heq_val : Classical.choose (hchoose e₁ he₁) = Classical.choose (hchoose e₂ he₂) :=
        congrArg Subtype.val hfeq
      rw [heq_val] at hb1
      have hdisj := hM.2 e₁ (Finset.mem_of_mem_filter e₁ he₁) e₂ (Finset.mem_of_mem_filter e₂ he₂) hne'
      exact Finset.disjoint_left.mp hdisj hb1 hb2
    simpa using Fintype.card_le_of_injective f hinj
  omega

end DisjointPairMatching

section OrderStatAndGreedyPick

/-- Constructive greedy selection of `R` distinct elements `pick : Fin R → Fin N` from candidate
families `cand : Fin R → Finset (Fin N)` whenever every `cand r` has cardinality at least `R`. -/
def greedyPick {N : ℕ} :
    ∀ (R : ℕ) (cand : Fin R → Finset (Fin N)),
      (∀ r : Fin R, R ≤ (cand r).card) →
      { pick : Fin R → Fin N // Function.Injective pick ∧ ∀ r : Fin R, pick r ∈ cand r }
  | 0, _, _ =>
      ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | R + 1, cand, hcard =>
      let ⟨rest, hInjRest, hMemRest⟩ :=
        greedyPick R (fun j => cand j.succ) (fun j => Nat.le_of_succ_le (hcard j.succ))
      let used : Finset (Fin N) := Finset.univ.image rest
      have hused : used.card ≤ R := by
        calc used.card ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_image_le
          _ = R := Finset.card_fin R
      have hpos : 0 < (cand 0 \ used).card := by
        have h0 := hcard 0
        have hsdiff := Finset.le_card_sdiff used (cand 0)
        omega
      let x0 : Fin N := (cand 0 \ used).min' (Finset.card_pos.mp hpos)
      have hx0_mem_sdiff : x0 ∈ cand 0 \ used := Finset.min'_mem _ _
      ⟨Fin.cases x0 rest,
        by
          intro a b hab
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
          · rfl
          · simp only [Fin.cases_zero, Fin.cases_succ] at hab
            have hmem_used : x0 ∈ used :=
              Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hab.symm⟩
            exact absurd hmem_used (Finset.mem_sdiff.mp hx0_mem_sdiff).2
          · simp only [Fin.cases_zero, Fin.cases_succ] at hab
            have hmem_used : x0 ∈ used :=
              Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hab⟩
            exact absurd hmem_used (Finset.mem_sdiff.mp hx0_mem_sdiff).2
          · simp only [Fin.cases_succ] at hab
            exact congrArg Fin.succ (hInjRest hab),
        by
          intro r
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
          · simp only [Fin.cases_zero]
            exact (Finset.mem_sdiff.mp hx0_mem_sdiff).1
          · simp only [Fin.cases_succ]
            exact hMemRest j⟩

/-- Promote the `min P L` indices in `Fin L` with the largest values of `score : Fin L → ℝ`
(breaking ties canonically via `Tuple.sort (-score)`). -/
noncomputable def topKLatest {L : ℕ} (P : ℕ) (score : Fin L → ℝ) : Finset (Fin L) :=
  let ρ := Tuple.sort (fun i => -score i)
  (Finset.univ.filter (fun j : Fin L => j.val < P)).image ρ

lemma card_topKLatest_le {L : ℕ} (P : ℕ) (score : Fin L → ℝ) :
    (topKLatest P score).card ≤ P := by
  unfold topKLatest
  rw [Finset.card_image_of_injective _ (Tuple.sort _).injective]
  by_cases hPL : P ≤ L
  · have hbij : Finset.univ.filter (fun j : Fin L => j.val < P) =
        Finset.univ.map ⟨fun j : Fin P => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hPL⟩,
          fun a b hab => Fin.ext (Fin.mk.inj hab)⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  · calc (Finset.univ.filter (fun j : Fin L => j.val < P)).card
        ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
      _ = L := Finset.card_fin L
      _ ≤ P := Nat.le_of_not_le hPL

/-- Key promotion property (Section C.2, lines 1993–1994, 2023–2028): if an index `u : Fin L` was
*not* promoted in `topKLatest P score`, then `topKLatest P score` has full cardinality `P` and
every promoted index `v ∈ topKLatest P score` satisfies `score u ≤ score v`. -/
lemma unpromoted_le_topKLatest {L : ℕ} {P : ℕ} {score : Fin L → ℝ} {u : Fin L}
    (hu : u ∉ topKLatest P score) :
    (topKLatest P score).card = P ∧ ∀ v ∈ topKLatest P score, score u ≤ score v := by
  let ρ := Tuple.sort (fun i => -score i)
  let ju := ρ.symm u
  have hju_eq : ρ ju = u := ρ.apply_symm_apply u
  have hju_ge : P ≤ ju.val := by
    by_contra hlt
    have hlt' : ju.val < P := not_le.mp hlt
    have hmem : u ∈ topKLatest P score := by
      unfold topKLatest
      exact Finset.mem_image.mpr ⟨ju, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, hju_eq⟩
    exact hu hmem
  have hPL : P ≤ L := hju_ge.trans ju.isLt.le
  constructor
  · unfold topKLatest
    rw [Finset.card_image_of_injective _ ρ.injective]
    have hbij : Finset.univ.filter (fun j : Fin L => j.val < P) =
        Finset.univ.map ⟨fun j : Fin P => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hPL⟩,
          fun a b hab => Fin.ext (Fin.mk.inj hab)⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  · intro v hv
    unfold topKLatest at hv
    rcases Finset.mem_image.mp hv with ⟨jv, hjv, rfl⟩
    have hjv_lt : jv.val < P := (Finset.mem_filter.mp hjv).2
    have hle_idx : jv ≤ ju := by
      rw [Fin.le_iff_val_le_val]
      exact hjv_lt.le.trans hju_ge
    have hmono := Tuple.monotone_sort (fun i => -score i) hle_idx
    dsimp at hmono
    rw [← hju_eq]
    linarith

/-- The `(S - T)`-th smallest value (1-indexed, i.e., 0-indexed rank `S - T - 1`) of `xMark : Fin S → ℝ`
when `T + 1 ≤ S` (used with `T = 20 * m` on `𝒮` in Section C.2, line 1997). -/
noncomputable def cutoffOrderStat {S T : ℕ} (hST : T + 1 ≤ S) (xMark : Fin S → ℝ) : ℝ :=
  xMark (Tuple.sort xMark ⟨S - T - 1, by omega⟩)

lemma exists_eq_cutoffOrderStat {S T : ℕ} (hST : T + 1 ≤ S) (xMark : Fin S → ℝ) :
    ∃ v : Fin S, xMark v = cutoffOrderStat hST xMark :=
  ⟨Tuple.sort xMark ⟨S - T - 1, by omega⟩, rfl⟩

/-- At most `T` elements of `Fin S` lie strictly beyond `cutoffOrderStat hST xMark`
(Section C.2, line 2009: at most `20 * m` slots strictly beyond the cutoff). -/
lemma card_gt_cutoffOrderStat_le {S T : ℕ} (hST : T + 1 ≤ S) (xMark : Fin S → ℝ) :
    (Finset.univ.filter (fun v : Fin S => cutoffOrderStat hST xMark < xMark v)).card ≤ T := by
  let τ := Tuple.sort xMark
  let emb : Fin T ↪ Fin S :=
    ⟨fun j => ⟨S - T + j.val, by omega⟩, fun a b hab => Fin.ext (by have := Fin.mk.inj hab; omega)⟩
  let tailIdx : Finset (Fin S) := (Finset.univ.map emb).image τ
  have hsub : Finset.univ.filter (fun v : Fin S => cutoffOrderStat hST xMark < xMark v) ⊆ tailIdx := by
    intro v hv
    have hgt : cutoffOrderStat hST xMark < xMark v := (Finset.mem_filter.mp hv).2
    let j := τ.symm v
    have hj_eq : τ j = v := τ.apply_symm_apply v
    have hnot_le : ¬ (j ≤ (⟨S - T - 1, by omega⟩ : Fin S)) := by
      intro hle
      have hm := Tuple.monotone_sort xMark hle
      dsimp at hm
      rw [hj_eq] at hm
      unfold cutoffOrderStat at hgt
      linarith
    have hj_gt : S - T ≤ j.val := by
      rw [Fin.le_iff_val_le_val] at hnot_le
      change ¬ j.val ≤ S - T - 1 at hnot_le
      omega
    refine Finset.mem_image.mpr ⟨j, ?_, hj_eq⟩
    refine Finset.mem_map.mpr ⟨⟨j.val - (S - T), by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    change S - T + (j.val - (S - T)) = j.val
    omega
  calc (Finset.univ.filter (fun v : Fin S => cutoffOrderStat hST xMark < xMark v)).card
      ≤ tailIdx.card := Finset.card_le_card hsub
    _ = (Finset.univ.map emb).card := Finset.card_image_of_injective _ τ.injective
    _ = T := by simp

/-- At least `T + 1` elements of `Fin S` lie at or past `cutoffOrderStat hST xMark`, and we can
explicitly pick `m` (`m ≤ T + 1`) distinct indices at or past the cutoff
(Section C.2, lines 2004–2006). -/
noncomputable def pickAtOrPastCutoff {S T m : ℕ} (hST : T + 1 ≤ S) (hm : m ≤ T + 1)
    (xMark : Fin S → ℝ) : Fin m → Fin S :=
  fun s => Tuple.sort xMark ⟨S - T - 1 + s.val, by omega⟩

lemma pickAtOrPastCutoff_injective {S T m : ℕ} (hST : T + 1 ≤ S) (hm : m ≤ T + 1)
    (xMark : Fin S → ℝ) :
    Function.Injective (pickAtOrPastCutoff hST hm xMark) := by
  intro s₁ s₂ heq
  have h1 := (Tuple.sort xMark).injective heq
  have h2 := Fin.mk.inj h1
  exact Fin.ext (by omega)

lemma cutoffOrderStat_le_pickAtOrPastCutoff {S T m : ℕ} (hST : T + 1 ≤ S) (hm : m ≤ T + 1)
    (xMark : Fin S → ℝ) (s : Fin m) :
    cutoffOrderStat hST xMark ≤ xMark (pickAtOrPastCutoff hST hm xMark s) := by
  unfold cutoffOrderStat pickAtOrPastCutoff
  apply Tuple.monotone_sort xMark
  rw [Fin.le_iff_val_le_val]
  dsimp
  omega

lemma card_ge_cutoffOrderStat {S T : ℕ} (hST : T + 1 ≤ S) (xMark : Fin S → ℝ) :
    T + 1 ≤ (Finset.univ.filter (fun v : Fin S => cutoffOrderStat hST xMark ≤ xMark v)).card := by
  let fn := pickAtOrPastCutoff hST (le_refl (T + 1)) xMark
  have hinj := pickAtOrPastCutoff_injective hST (le_refl (T + 1)) xMark
  have hsub : Finset.univ.image fn ⊆
      Finset.univ.filter (fun v : Fin S => cutoffOrderStat hST xMark ≤ xMark v) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      cutoffOrderStat_le_pickAtOrPastCutoff hST (le_refl (T + 1)) xMark s⟩
  calc T + 1 = (Finset.univ : Finset (Fin (T + 1))).card := (Finset.card_fin _).symm
    _ = (Finset.univ.image fn).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.filter (fun v : Fin S => cutoffOrderStat hST xMark ≤ xMark v)).card :=
      Finset.card_le_card hsub

end OrderStatAndGreedyPick

/-! ## Section 3: Stock Cutting, Promotion, Cutoff Reserve `C_0`, and Classification (Section C.2) -/

/-- Inverse-polynomial base `N = 1000 * k` of Section C.2 (line 1983). -/
def stockUnitN (k : ℕ) : ℕ := 1000 * k

/-- Reference value `F = N⁻³` of each full slot in Section C.2 (line 1981). -/
noncomputable def stockSlotValF (k : ℕ) : ℝ :=
  ((stockUnitN k : ℝ)) ^ (-3 : ℤ)

lemma stockSlotValF_eq_inv_cube (k : ℕ) :
    stockSlotValF k = ((1000 * (k : ℝ)) ^ 3)⁻¹ := by
  unfold stockSlotValF stockUnitN
  push_cast
  rw [zpow_neg, zpow_ofNat]

lemma stockSlotValF_pos {k : ℕ} (hk : 1 ≤ k) : 0 < stockSlotValF k := by
  rw [stockSlotValF_eq_inv_cube]
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  positivity

/-- Cutting `1000 * m + 100` public slots, `W_c`, and `2 * k` local backups of value `F` uses
strictly less than `1` of the reference buyer's entrance bank whenever `1 ≤ m ≤ k`
(Section C.2, lines 1981–1983). -/
lemma stockTotalMass_lt_one {m k : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ((1000 * m + 101 + 2 * k : ℕ) : ℝ) * stockSlotValF k < 1 := by
  have hk1 : 1 ≤ k := hm1.trans hmk
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
  rw [stockSlotValF_eq_inv_cube]
  have hdenom_pos : (0 : ℝ) < (1000 * (k : ℝ)) ^ 3 := by positivity
  rw [ ← div_eq_mul_inv, div_lt_one hdenom_pos]
  have hnum_le : ((1000 * m + 101 + 2 * k : ℕ) : ℝ) ≤ 1103 * (k : ℝ) := by
    push_cast
    nlinarith
  have hcube_ge : 1000000000 * (k : ℝ) ≤ (1000 * (k : ℝ)) ^ 3 := by
    have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- Parameters for stock preparation in Section C.2 (lines 1981–1990). -/
structure StockParams (Buyer Title : Type) [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] where
  k : ℕ
  m : ℕ
  hm1 : 1 ≤ m
  hmk : m ≤ k
  hCardBuyer : Fintype.card Buyer = k
  hCardTitle : Fintype.card Title = k
  q : ℝ
  η : ℝ
  δ_raw : ℝ
  hη_pos : 0 < η
  hη_le_q : η ≤ q
  hδ_pos : 0 < δ_raw
  hMarkFit : 2 * δ_raw / η < stockSlotValF k - δ_raw
  G : BipOpenGraph Buyer Title
  r_ref : Buyer
  d_dep : Title

/-- The three stock classifications returned by Section C.2 (lines 1970–1974, 2002–2021, 2031). -/
inductive StockKind where
  | equal
  | comparable
  | fine
  deriving DecidableEq

namespace StockParams

variable {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
  [Fintype Title] [DecidableEq Title]

/-- Reference slot value `F = (1000 * k)⁻³`. -/
noncomputable def F (P : StockParams Buyer Title) : ℝ :=
  stockSlotValF P.k

/-- Half the original panel size (`500 * m + 50`). -/
def panelHalf (P : StockParams Buyer Title) : ℕ :=
  500 * P.m + 50

/-- Original public panel size (`2 * (500 * m + 50) = 1000 * m + 100`). -/
def panelSize (P : StockParams Buyer Title) : ℕ :=
  2 * P.panelHalf

lemma panelSize_eq (P : StockParams Buyer Title) : P.panelSize = 1000 * P.m + 100 := by
  unfold panelSize panelHalf; omega

/-- Total number of full slots cut initially (`1000 * m + 100` public + `W_c` + `2 * k` local). -/
def totalCutCount (P : StockParams Buyer Title) : ℕ :=
  P.panelSize + 1 + 2 * P.k

lemma totalCutCount_eq (P : StockParams Buyer Title) :
    P.totalCutCount = 1000 * P.m + 101 + 2 * P.k := by
  unfold totalCutCount; rw [P.panelSize_eq]

/-- Scale coefficient `e_0 = 0, q, η` in Equal, Comparable, and Fine stock (Section C.2, line 2031). -/
def e0 (P : StockParams Buyer Title) : StockKind → ℝ
  | .equal => 0
  | .comparable => P.q
  | .fine => P.η

lemma e0_nonneg (P : StockParams Buyer Title) (kind : StockKind) : 0 ≤ P.e0 kind := by
  cases kind
  · exact le_rfl
  · exact (P.hη_pos.trans_le P.hη_le_q).le
  · exact P.hη_pos.le

lemma hk1 (P : StockParams Buyer Title) : 1 ≤ P.k :=
  P.hm1.trans P.hmk

lemma hq_pos (P : StockParams Buyer Title) : 0 < P.q :=
  P.hη_pos.trans_le P.hη_le_q

lemma hF_pos (P : StockParams Buyer Title) : 0 < P.F :=
  stockSlotValF_pos P.hk1

lemma hTotalMass_lt_one (P : StockParams Buyer Title) :
    ((P.totalCutCount : ℕ) : ℝ) * P.F < 1 := by
  rw [P.totalCutCount_eq]
  exact stockTotalMass_lt_one P.hm1 P.hmk

lemma hMarkFit_q (P : StockParams Buyer Title) :
    2 * P.δ_raw / P.q < P.F - P.δ_raw := by
  have h1 : 2 * P.δ_raw / P.q ≤ 2 * P.δ_raw / P.η := by
    apply div_le_div_of_nonneg_left (by linarith [P.hδ_pos]) P.hη_pos P.hη_le_q
  exact h1.trans_lt P.hMarkFit

lemma hMarkFit_4η (P : StockParams Buyer Title) :
    2 * P.δ_raw / (4 * P.η) < P.F - P.δ_raw := by
  have h1 : 2 * P.δ_raw / (4 * P.η) < 2 * P.δ_raw / P.η := by
    have hnum : (0 : ℝ) < 2 * P.δ_raw := by linarith [P.hδ_pos]
    exact div_lt_div_of_pos_left hnum P.hη_pos (by linarith [P.hη_pos])
  exact h1.trans P.hMarkFit

lemma hMarkFit_4q (P : StockParams Buyer Title) :
    2 * P.δ_raw / (4 * P.q) < P.F - P.δ_raw := by
  have h1 : 2 * P.δ_raw / (4 * P.q) ≤ 2 * P.δ_raw / (4 * P.η) := by
    apply div_le_div_of_nonneg_left (by linarith [P.hδ_pos]) (by linarith [P.hη_pos])
      (by linarith [P.hη_le_q])
  exact h1.trans_lt P.hMarkFit_4η

/-- Canonical enumeration `Fin (2 * k) ≃ Title × Fin 2` of the `2` local backup slots per title. -/
noncomputable def localIdxEquiv (P : StockParams Buyer Title) : Fin (2 * P.k) ≃ Title × Fin 2 :=
  (finCongr (Nat.mul_comm 2 P.k)).trans
    (finProdFinEquiv.symm.trans ((Fintype.equivFinOfCardEq P.hCardTitle).symm.prodCongr (Equiv.refl _)))

/-- Local audience `G.readers j ∪ G.readers d_dep` reading local backup `l : Fin (2 * k)`
(Section C.2, lines 1985–1986). -/
noncomputable def locAud (P : StockParams Buyer Title) (l : Fin (2 * P.k)) : Finset Buyer :=
  P.G.readers (P.localIdxEquiv l).1 ∪ P.G.readers P.d_dep

lemma sum_locAud_card_le (P : StockParams Buyer Title) :
    (∑ l : Fin (2 * P.k), (P.locAud l).card) ≤
      2 * P.G.numEdges + 2 * P.k * P.G.titleDeg P.d_dep := by
  have hreidx : (∑ l : Fin (2 * P.k), (P.locAud l).card) =
      ∑ jb : Title × Fin 2, (P.G.readers jb.1 ∪ P.G.readers P.d_dep).card :=
    Equiv.sum_comp P.localIdxEquiv (fun jb => (P.G.readers jb.1 ∪ P.G.readers P.d_dep).card)
  rw [hreidx, Fintype.sum_prod_type]
  have hper_title : ∀ j : Title,
      (∑ _ : Fin 2, (P.G.readers j ∪ P.G.readers P.d_dep).card) ≤
        2 * P.G.titleDeg j + 2 * P.G.titleDeg P.d_dep := by
    intro j
    have hu : (P.G.readers j ∪ P.G.readers P.d_dep).card ≤
        P.G.titleDeg j + P.G.titleDeg P.d_dep := Finset.card_union_le _ _
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    omega
  calc (∑ j : Title, ∑ _ : Fin 2, (P.G.readers j ∪ P.G.readers P.d_dep).card)
      ≤ ∑ j : Title, (2 * P.G.titleDeg j + 2 * P.G.titleDeg P.d_dep) :=
        Finset.sum_le_sum (fun j _ => hper_title j)
    _ = 2 * (∑ j : Title, P.G.titleDeg j) + (∑ _ : Title, 2 * P.G.titleDeg P.d_dep) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * P.G.numEdges + 2 * P.k * P.G.titleDeg P.d_dep := by
        rw [P.G.sum_titleDeg, Finset.sum_const, Finset.card_univ, P.hCardTitle, smul_eq_mul]
        ring

/-- Explicit query-complexity bound `O(k * m + G.numEdges + k * G.titleDeg d_dep)` for stock
preparation in Section C.2. -/
def queryBound (P : StockParams Buyer Title) : ℕ :=
  4000 * P.k * P.m + 6 * P.G.numEdges + 6 * P.k * P.G.titleDeg P.d_dep

end StockParams

/-- Failure witness when a slot fails the `F`-test against tolerance `δ_raw` (Section C.2,
lines 1977–1979, 1986–1987, 1995): a physical slot `slot` inside the entrance bank, read publicly
in all active buyers (`pubVal`), whose `r_ref`-value is `F` while `discrepantBuyer` differs from `F`
by strictly more than `δ_raw`. -/
structure DiscrepantSlotWitness (Buyer : Type) where
  slot : CakeSlot
  pubVal : Buyer → ℝ
  discrepantBuyer : Buyer

/-- Validity of a `DiscrepantSlotWitness` on profile `V`. -/
def DiscrepantSlotValid {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (P : StockParams Buyer Title) (W : DiscrepantSlotWitness Buyer) : Prop :=
  W.slot.toSet ⊆ B.bank.toSet ∧
  B.normVal V P.r_ref W.slot.toSet = P.F ∧
  (∀ i : Buyer, W.pubVal i = B.normVal V i W.slot.toSet) ∧
  P.δ_raw < |B.normVal V W.discrepantBuyer W.slot.toSet - P.F| ∧
  P.δ_raw < |B.normVal V W.discrepantBuyer W.slot.toSet - B.normVal V P.r_ref W.slot.toSet|

/-- Verified raw transcript data produced by all RW queries of Section C.2 when both `F`-tests pass,
prior to pure combinatorial classification into Equal / Comparable / Fine stock. -/
structure RawStockTranscript {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (P : StockParams Buyer Title) where
  allSlots : Fin P.totalCutCount → CakeSlot
  baseRemainder : CakeSlot
  origVal : Fin P.panelSize → Buyer → ℝ
  wcVal : Buyer → ℝ
  locVal : Fin (2 * P.k) → Buyer → ℝ
  marks4q : Fin (2 * P.k) → Buyer → ℝ
  marks4eta : Fin (2 * P.k) → Buyer → ℝ
  promCount : ℕ
  promIdx : Fin promCount → Fin (2 * P.k)
  promPubVal : Fin promCount → Buyer → ℝ
  qMarks : Fin (P.panelSize + promCount) → Buyer → ℝ
  bVal : Buyer → ℝ

namespace RawStockTranscript

variable {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
  [Fintype Title] [DecidableEq Title] {P : StockParams Buyer Title}

def origSlot (raw : RawStockTranscript P) (p : Fin P.panelSize) : CakeSlot :=
  raw.allSlots ⟨p.val, by unfold StockParams.totalCutCount; omega⟩

def Wc (raw : RawStockTranscript P) : CakeSlot :=
  raw.allSlots ⟨P.panelSize, by unfold StockParams.totalCutCount; omega⟩

def localSlot (raw : RawStockTranscript P) (l : Fin (2 * P.k)) : CakeSlot :=
  raw.allSlots ⟨P.panelSize + 1 + l.val, by unfold StockParams.totalCutCount; omega⟩

lemma panelHalf_pos (P : StockParams Buyer Title) : 0 < P.panelHalf := by
  unfold StockParams.panelHalf; omega

noncomputable def wMedian (raw : RawStockTranscript P) (i : Buyer) : ℝ :=
  evenMedian (panelHalf_pos P) (fun p => raw.origVal p i)

noncomputable def maxMark4q (raw : RawStockTranscript P) (l : Fin (2 * P.k)) : ℝ :=
  if h : (P.locAud l).Nonempty then
    (P.locAud l).sup' h (raw.marks4q l)
  else
    raw.Wc.leftEnd

noncomputable def maxMark4eta (raw : RawStockTranscript P) (l : Fin (2 * P.k)) : ℝ :=
  if h : (P.locAud l).Nonempty then
    (P.locAud l).sup' h (raw.marks4eta l)
  else
    raw.Wc.leftEnd

noncomputable def prom4qSet (raw : RawStockTranscript P) : Finset (Fin (2 * P.k)) :=
  topKLatest (100 * P.m) raw.maxMark4q

noncomputable def prom4etaSet (raw : RawStockTranscript P) : Finset (Fin (2 * P.k)) :=
  topKLatest (100 * P.m) raw.maxMark4eta

noncomputable def promotedSet (raw : RawStockTranscript P) : Finset (Fin (2 * P.k)) :=
  raw.prom4qSet ∪ raw.prom4etaSet

/-- Combined pool `𝒮` (original panel followed by promoted slots). -/
def sSlot (raw : RawStockTranscript P) (v : Fin (P.panelSize + raw.promCount)) : CakeSlot :=
  if h : v.val < P.panelSize then
    raw.origSlot ⟨v.val, h⟩
  else
    raw.localSlot (raw.promIdx ⟨v.val - P.panelSize, by omega⟩)

def sVal (raw : RawStockTranscript P) (v : Fin (P.panelSize + raw.promCount)) (i : Buyer) : ℝ :=
  if h : v.val < P.panelSize then
    raw.origVal ⟨v.val, h⟩ i
  else
    raw.promPubVal ⟨v.val - P.panelSize, by omega⟩ i

noncomputable def xMark (raw : RawStockTranscript P)
    (v : Fin (P.panelSize + raw.promCount)) : ℝ :=
  Finset.univ.sup' ⟨P.r_ref, Finset.mem_univ P.r_ref⟩ (raw.qMarks v)

lemma hCutoffBound (raw : RawStockTranscript P) :
    20 * P.m + 1 ≤ P.panelSize + raw.promCount := by
  have h1 := P.hm1
  have h2 := P.panelSize_eq
  omega

noncomputable def cutoff (raw : RawStockTranscript P) : ℝ :=
  cutoffOrderStat raw.hCutoffBound raw.xMark

noncomputable def C0 (raw : RawStockTranscript P) : CakeSlot :=
  raw.Wc.prefixAt raw.cutoff

end RawStockTranscript

/-- Semantic invariant guaranteeing that `raw : RawStockTranscript P` came from legal Robertson–Webb
replies on profile `V` and passed both `F`-tests. -/
structure RawStockValid {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (P : StockParams Buyer Title) (raw : RawStockTranscript P) : Prop where
  hSlots : B.ConsecutiveSlotsPost V P.r_ref P.F P.totalCutCount B.bank 1
    (raw.allSlots, raw.baseRemainder)
  hOrigVal : ∀ (p : Fin P.panelSize) (i : Buyer),
    raw.origVal p i = B.normVal V i (raw.origSlot p).toSet
  hWcVal : ∀ i : Buyer, raw.wcVal i = B.normVal V i raw.Wc.toSet
  hLocVal : ∀ (l : Fin (2 * P.k)) (i : Buyer), i ∈ P.locAud l →
    raw.locVal l i = B.normVal V i (raw.localSlot l).toSet
  hOrigTest : ∀ (p : Fin P.panelSize) (i : Buyer), |raw.origVal p i - P.F| ≤ P.δ_raw
  hWcTest : ∀ i : Buyer, |raw.wcVal i - P.F| ≤ P.δ_raw
  hLocTest : ∀ (l : Fin (2 * P.k)) (i : Buyer), i ∈ P.locAud l →
    |raw.locVal l i - P.F| ≤ P.δ_raw
  hMarks4q : ∀ (l : Fin (2 * P.k)) (i : Buyer), i ∈ P.locAud l →
    B.MarkPost V i raw.Wc (|raw.locVal l i - raw.wMedian i| / (4 * P.q)) (raw.marks4q l i)
  hMarks4eta : ∀ (l : Fin (2 * P.k)) (i : Buyer), i ∈ P.locAud l →
    B.MarkPost V i raw.Wc (|raw.locVal l i - raw.wMedian i| / (4 * P.η)) (raw.marks4eta l i)
  hPromCount : raw.promCount = raw.promotedSet.card
  hPromInj : Function.Injective raw.promIdx
  hPromMem : ∀ r : Fin raw.promCount, raw.promIdx r ∈ raw.promotedSet
  hPromSurj : ∀ l ∈ raw.promotedSet, ∃ r : Fin raw.promCount, raw.promIdx r = l
  hPromPubVal : ∀ (r : Fin raw.promCount) (i : Buyer),
    raw.promPubVal r i = B.normVal V i (raw.localSlot (raw.promIdx r)).toSet
  hPromTest : ∀ (r : Fin raw.promCount) (i : Buyer),
    |raw.promPubVal r i - P.F| ≤ P.δ_raw
  hqMarks : ∀ (v : Fin (P.panelSize + raw.promCount)) (i : Buyer),
    B.MarkPost V i raw.Wc (|raw.sVal v i - raw.wMedian i| / P.q) (raw.qMarks v i)
  hbVal : ∀ i : Buyer, raw.bVal i = B.normVal V i raw.C0.toSet

section StockQueryPhase

open Classical

/-- Phase A of Section C.2: executes all Robertson–Webb cuts, evaluations, promotions, and `F`-tests,
returning either a verified `DiscrepantSlotWitness` (already read publicly in all buyers) or a
verified `RawStockTranscript`. -/
noncomputable def queryStockDataTree {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer) (P : StockParams Buyer Title) :
    RWTree n (DiscrepantSlotWitness Buyer ⊕ RawStockTranscript P) :=
  (B.cutConsecutiveSlots P.r_ref P.F P.totalCutCount B.bank 1).bind fun ⟨allSlots, baseRemainder⟩ =>
    let origSlot (p : Fin P.panelSize) : CakeSlot :=
      allSlots ⟨p.val, by unfold StockParams.totalCutCount; omega⟩
    let Wc : CakeSlot :=
      allSlots ⟨P.panelSize, by unfold StockParams.totalCutCount; omega⟩
    let localSlot (l : Fin (2 * P.k)) : CakeSlot :=
      allSlots ⟨P.panelSize + 1 + l.val, by unfold StockParams.totalCutCount; omega⟩
    (runFin P.panelSize (fun p => B.evalSlotOnFinset (origSlot p) Finset.univ)).bind fun origVal =>
      (B.evalSlotOnFinset Wc Finset.univ).bind fun wcVal =>
        (runFin (2 * P.k) (fun l => B.evalSlotOnFinset (localSlot l) (P.locAud l))).bind fun locVal =>
          if hFailOrig : ∃ (p : Fin P.panelSize) (i : Buyer), P.δ_raw < |origVal p i - P.F| then
            let p := Classical.choose hFailOrig
            let i := Classical.choose (Classical.choose_spec hFailOrig)
            .pure (Sum.inl ⟨origSlot p, origVal p, i⟩)
          else if hFailWc : ∃ i : Buyer, P.δ_raw < |wcVal i - P.F| then
            let i := Classical.choose hFailWc
            .pure (Sum.inl ⟨Wc, wcVal, i⟩)
          else if hFailLoc : ∃ (l : Fin (2 * P.k)), ∃ i ∈ P.locAud l, P.δ_raw < |locVal l i - P.F| then
            let l := Classical.choose hFailLoc
            let i := Classical.choose (Classical.choose_spec hFailLoc)
            (B.evalSlotOnFinset (localSlot l) Finset.univ).map fun pubLoc =>
              Sum.inl ⟨localSlot l, pubLoc, i⟩
          else
            let wMed (i : Buyer) : ℝ :=
              evenMedian (RawStockTranscript.panelHalf_pos P) (fun p => origVal p i)
            (runFin (2 * P.k) (fun l =>
              B.markSlotOnFinset Wc wcVal
                (fun i => |locVal l i - wMed i| / (4 * P.q)) (P.locAud l))).bind fun marks4q =>
              (runFin (2 * P.k) (fun l =>
                B.markSlotOnFinset Wc wcVal
                  (fun i => |locVal l i - wMed i| / (4 * P.η)) (P.locAud l))).bind fun marks4eta =>
                let max4q (l : Fin (2 * P.k)) : ℝ :=
                  if h : (P.locAud l).Nonempty then (P.locAud l).sup' h (marks4q l) else Wc.leftEnd
                let max4eta (l : Fin (2 * P.k)) : ℝ :=
                  if h : (P.locAud l).Nonempty then (P.locAud l).sup' h (marks4eta l) else Wc.leftEnd
                let promSet : Finset (Fin (2 * P.k)) :=
                  topKLatest (100 * P.m) max4q ∪ topKLatest (100 * P.m) max4eta
                let promCount := promSet.card
                let promIso := promSet.orderIsoOfFin rfl
                let promIdx (r : Fin promCount) : Fin (2 * P.k) := (promIso r).1
                (runFin promCount (fun r =>
                  B.evalSlotOnFinset (localSlot (promIdx r)) Finset.univ)).bind fun promPubVal =>
                  if hFailProm : ∃ (r : Fin promCount) (i : Buyer),
                      P.δ_raw < |promPubVal r i - P.F| then
                    let r := Classical.choose hFailProm
                    let i := Classical.choose (Classical.choose_spec hFailProm)
                    .pure (Sum.inl ⟨localSlot (promIdx r), promPubVal r, i⟩)
                  else
                    let sVal (v : Fin (P.panelSize + promCount)) (i : Buyer) : ℝ :=
                      if h : v.val < P.panelSize then
                        origVal ⟨v.val, h⟩ i
                      else
                        promPubVal ⟨v.val - P.panelSize, by omega⟩ i
                    (runFin (P.panelSize + promCount) (fun v =>
                      B.markSlotOnFinset Wc wcVal
                        (fun i => |sVal v i - wMed i| / P.q) Finset.univ)).bind fun qMarks =>
                      let xMark (v : Fin (P.panelSize + promCount)) : ℝ :=
                        Finset.univ.sup' ⟨P.r_ref, Finset.mem_univ P.r_ref⟩ (qMarks v)
                      have hCut : 20 * P.m + 1 ≤ P.panelSize + promCount := by
                        have := P.hm1; have := P.panelSize_eq; omega
                      let cutoff := cutoffOrderStat hCut xMark
                      let C0 := Wc.prefixAt cutoff
                      (B.evalSlotOnFinset C0 Finset.univ).map fun bVal =>
                        Sum.inr {
                          allSlots := allSlots
                          baseRemainder := baseRemainder
                          origVal := origVal
                          wcVal := wcVal
                          locVal := locVal
                          marks4q := marks4q
                          marks4eta := marks4eta
                          promCount := promCount
                          promIdx := promIdx
                          promPubVal := promPubVal
                          qMarks := qMarks
                          bVal := bVal
                        }

lemma spec_queryStockDataTree {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer) {V : Fin n → CakeValuation} (hV : B.ValidFor V)
    (P : StockParams Buyer Title) :
    RWTree.Spec V
      (fun out => match out with
        | Sum.inl W => DiscrepantSlotValid B V P W
        | Sum.inr raw => RawStockValid B V P raw)
      P.queryBound (queryStockDataTree B P) := by
  unfold queryStockDataTree
  have hBank1 : (1 : ℝ) = B.normVal V P.r_ref B.bank.toSet := (B.normVal_bank hV P.r_ref).symm
  have hCutSpec := B.spec_cutConsecutiveSlots V P.r_ref P.hF_pos.le
    P.totalCutCount B.bank 1 hBank1 P.hTotalMass_lt_one.le
  have hCardUniv : (Finset.univ : Finset Buyer).card = P.k := by
    rw [Finset.card_univ, P.hCardBuyer]
  let qRem1 : ℕ := P.panelSize * P.k + P.k + (∑ l : Fin (2 * P.k), (P.locAud l).card) +
    (2 * (∑ l : Fin (2 * P.k), (P.locAud l).card) + 200 * P.m * P.k +
      (P.panelSize + 200 * P.m) * P.k + P.k)
  have hBudgetTotal : P.totalCutCount + qRem1 ≤ P.queryBound := by
    have hLoc := P.sum_locAud_card_le
    have hm1 := P.hm1
    have hmk := P.hmk
    have hk1 := P.hk1
    have hkm : P.k ≤ P.k * P.m := Nat.le_mul_of_pos_right P.k hm1
    have hmk2 : P.m ≤ P.k * P.m := Nat.le_mul_of_pos_left P.m hk1
    unfold qRem1 StockParams.queryBound
    rw [P.totalCutCount_eq, P.panelSize_eq]
    nlinarith
  refine (hCutSpec.bind (q₂ := qRem1) fun ⟨allSlots, baseRemainder⟩ hSlots => ?_).mono_budget
    hBudgetTotal
  let origSlot (p : Fin P.panelSize) : CakeSlot :=
    allSlots ⟨p.val, by unfold StockParams.totalCutCount; omega⟩
  let Wc : CakeSlot :=
    allSlots ⟨P.panelSize, by unfold StockParams.totalCutCount; omega⟩
  let localSlot (l : Fin (2 * P.k)) : CakeSlot :=
    allSlots ⟨P.panelSize + 1 + l.val, by unfold StockParams.totalCutCount; omega⟩
  have hOrigEval : RWTree.Spec V
      (fun origVal => ∀ (p : Fin P.panelSize) (i : Buyer),
        origVal p i = B.normVal V i (origSlot p).toSet)
      (P.panelSize * P.k)
      (runFin P.panelSize (fun p => B.evalSlotOnFinset (origSlot p) Finset.univ)) := by
    have h1 := spec_runFin (V := V) P.panelSize
      (fun p fn => ∀ j ∈ (Finset.univ : Finset Buyer), fn j = B.normVal V j (origSlot p).toSet)
      (fun _ => (Finset.univ : Finset Buyer).card)
      (fun p => B.evalSlotOnFinset (origSlot p) Finset.univ)
      (fun p => B.spec_evalSlotOnFinset V (origSlot p) Finset.univ)
    simp only [hCardUniv, Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1
    exact h1.mono_post fun fn hfn p i => hfn p i (Finset.mem_univ i)
  let qAfterOrig : ℕ := P.k + (∑ l : Fin (2 * P.k), (P.locAud l).card) +
    (2 * (∑ l : Fin (2 * P.k), (P.locAud l).card) + 200 * P.m * P.k +
      (P.panelSize + 200 * P.m) * P.k + P.k)
  have hEq1 : P.panelSize * P.k + qAfterOrig = qRem1 := by unfold qAfterOrig qRem1; omega
  rw [← hEq1]
  refine hOrigEval.bind fun origVal hOrigVal => ?_
  have hWcEval : RWTree.Spec V (fun wcVal => ∀ i : Buyer, wcVal i = B.normVal V i Wc.toSet)
      P.k (B.evalSlotOnFinset Wc Finset.univ) := by
    have h1 := B.spec_evalSlotOnFinset V Wc Finset.univ
    rw [hCardUniv] at h1
    exact h1.mono_post fun fn hfn i => hfn i (Finset.mem_univ i)
  let qAfterWc : ℕ := (∑ l : Fin (2 * P.k), (P.locAud l).card) +
    (2 * (∑ l : Fin (2 * P.k), (P.locAud l).card) + 200 * P.m * P.k +
      (P.panelSize + 200 * P.m) * P.k + P.k)
  have hEq2 : P.k + qAfterWc = qAfterOrig := by unfold qAfterWc qAfterOrig; omega
  rw [← hEq2]
  refine hWcEval.bind fun wcVal hWcVal => ?_
  have hLocEval := spec_runFin (V := V) (2 * P.k)
    (fun l fn => ∀ j ∈ P.locAud l, fn j = B.normVal V j (localSlot l).toSet)
    (fun l => (P.locAud l).card)
    (fun l => B.evalSlotOnFinset (localSlot l) (P.locAud l))
    (fun l => B.spec_evalSlotOnFinset V (localSlot l) (P.locAud l))
  let qPhase2 : ℕ := 2 * (∑ l : Fin (2 * P.k), (P.locAud l).card) + 200 * P.m * P.k +
    (P.panelSize + 200 * P.m) * P.k + P.k
  refine hLocEval.bind (q₂ := qPhase2) fun locVal hLocVal => ?_
  split_ifs with hFailOrig hFailWc hFailLoc
  · let p := Classical.choose hFailOrig
    let i := Classical.choose (Classical.choose_spec hFailOrig)
    have hgt : P.δ_raw < |origVal p i - P.F| := Classical.choose_spec (Classical.choose_spec hFailOrig)
    refine .pure ?_
    have hsub : (origSlot p).toSet ⊆ B.bank.toSet := hSlots.2.2.2.2.2.2.1 ⟨p.val, _⟩
    have href : B.normVal V P.r_ref (origSlot p).toSet = P.F := hSlots.2.2.2.2.2.2.2.2.1 ⟨p.val, _⟩
    rw [hOrigVal p i] at hgt
    exact ⟨hsub, href, fun j => hOrigVal p j, hgt, by rwa [href]⟩
  · let i := Classical.choose hFailWc
    have hgt : P.δ_raw < |wcVal i - P.F| := Classical.choose_spec hFailWc
    refine .pure ?_
    have hsub : Wc.toSet ⊆ B.bank.toSet := hSlots.2.2.2.2.2.2.1 ⟨P.panelSize, _⟩
    have href : B.normVal V P.r_ref Wc.toSet = P.F := hSlots.2.2.2.2.2.2.2.2.1 ⟨P.panelSize, _⟩
    rw [hWcVal i] at hgt
    exact ⟨hsub, href, fun j => hWcVal j, hgt, by rwa [href]⟩
  · let l := Classical.choose hFailLoc
    let i := Classical.choose (Classical.choose_spec hFailLoc)
    obtain ⟨hi_mem, hgt⟩ := Classical.choose_spec (Classical.choose_spec hFailLoc)
    have hPub := B.spec_evalSlotOnFinset V (localSlot l) Finset.univ
    rw [hCardUniv] at hPub
    have hk_le : P.k ≤ qPhase2 := by unfold qPhase2; omega
    refine (hPub.map fun pubLoc hpub => ?_).mono_budget hk_le
    have hsub : (localSlot l).toSet ⊆ B.bank.toSet := hSlots.2.2.2.2.2.2.1 ⟨P.panelSize + 1 + l.val, _⟩
    have href : B.normVal V P.r_ref (localSlot l).toSet = P.F :=
      hSlots.2.2.2.2.2.2.2.2.1 ⟨P.panelSize + 1 + l.val, _⟩
    rw [hLocVal l i hi_mem] at hgt
    exact ⟨hsub, href, fun j => hpub j (Finset.mem_univ j), hgt, by rwa [href]⟩
  · have hOrigPass : ∀ (p : Fin P.panelSize) (i : Buyer), |origVal p i - P.F| ≤ P.δ_raw := by
      intro p i; by_contra h; exact hFailOrig ⟨p, i, not_le.mp h⟩
    have hWcPass : ∀ i : Buyer, |wcVal i - P.F| ≤ P.δ_raw := by
      intro i; by_contra h; exact hFailWc ⟨i, not_le.mp h⟩
    have hLocPass : ∀ (l : Fin (2 * P.k)), ∀ i ∈ P.locAud l, |locVal l i - P.F| ≤ P.δ_raw := by
      intro l i hi; by_contra h; exact hFailLoc ⟨l, i, hi, not_le.mp h⟩
    let wMed (i : Buyer) : ℝ :=
      evenMedian (RawStockTranscript.panelHalf_pos P) (fun p => origVal p i)
    have hwMedPass : ∀ i : Buyer, |wMed i - P.F| ≤ P.δ_raw := fun i =>
      abs_evenMedian_sub_le (RawStockTranscript.panelHalf_pos P) (fun p => origVal p i)
        (fun p => hOrigPass p i)
    have hWcLower : ∀ i : Buyer, P.F - P.δ_raw ≤ wcVal i := by
      intro i
      have h := (abs_le.mp (hWcPass i)).1
      linarith
    have hLocDev : ∀ (l : Fin (2 * P.k)), ∀ i ∈ P.locAud l, |locVal l i - wMed i| ≤ 2 * P.δ_raw := by
      intro l i hi
      have h1 := abs_le.mp (hLocPass l i hi)
      have h2 := abs_le.mp (hwMedPass i)
      rw [abs_le]; constructor <;> linarith
    have hMark4qSpec := spec_runFin (V := V) (2 * P.k)
      (fun l fn => ∀ j ∈ P.locAud l,
        B.MarkPost V j Wc (|locVal l j - wMed j| / (4 * P.q)) (fn j))
      (fun l => (P.locAud l).card)
      (fun l => B.markSlotOnFinset Wc wcVal
        (fun i => |locVal l i - wMed i| / (4 * P.q)) (P.locAud l))
      (fun l => B.spec_markSlotOnFinset V Wc wcVal _ (P.locAud l) fun i hi => by
        refine ⟨hWcVal i, div_nonneg (abs_nonneg _) (by linarith [P.hq_pos]), ?_⟩
        have hdev := hLocDev l i hi
        have hdiv : |locVal l i - wMed i| / (4 * P.q) ≤ 2 * P.δ_raw / (4 * P.q) :=
          div_le_div_of_nonneg_right hdev (by linarith [P.hq_pos])
        exact hdiv.trans (P.hMarkFit_4q.le.trans (hWcLower i)))
    have hMark4etaSpec := spec_runFin (V := V) (2 * P.k)
      (fun l fn => ∀ j ∈ P.locAud l,
        B.MarkPost V j Wc (|locVal l j - wMed j| / (4 * P.η)) (fn j))
      (fun l => (P.locAud l).card)
      (fun l => B.markSlotOnFinset Wc wcVal
        (fun i => |locVal l i - wMed i| / (4 * P.η)) (P.locAud l))
      (fun l => B.spec_markSlotOnFinset V Wc wcVal _ (P.locAud l) fun i hi => by
        refine ⟨hWcVal i, div_nonneg (abs_nonneg _) (by linarith [P.hη_pos]), ?_⟩
        have hdev := hLocDev l i hi
        have hdiv : |locVal l i - wMed i| / (4 * P.η) ≤ 2 * P.δ_raw / (4 * P.η) :=
          div_le_div_of_nonneg_right hdev (by linarith [P.hη_pos])
        exact hdiv.trans (P.hMarkFit_4η.le.trans (hWcLower i)))
    let qAfter4q : ℕ := (∑ l : Fin (2 * P.k), (P.locAud l).card) +
      (200 * P.m * P.k + (P.panelSize + 200 * P.m) * P.k + P.k)
    have hEq3 : (∑ l : Fin (2 * P.k), (P.locAud l).card) + qAfter4q = qPhase2 := by
      unfold qAfter4q qPhase2; omega
    rw [← hEq3]
    refine hMark4qSpec.bind fun marks4q hMarks4q => ?_
    let qAfter4eta : ℕ := 200 * P.m * P.k + (P.panelSize + 200 * P.m) * P.k + P.k
    refine hMark4etaSpec.bind (q₂ := qAfter4eta) fun marks4eta hMarks4eta => ?_
    let max4q (l : Fin (2 * P.k)) : ℝ :=
      if h : (P.locAud l).Nonempty then (P.locAud l).sup' h (marks4q l) else Wc.leftEnd
    let max4eta (l : Fin (2 * P.k)) : ℝ :=
      if h : (P.locAud l).Nonempty then (P.locAud l).sup' h (marks4eta l) else Wc.leftEnd
    let promSet : Finset (Fin (2 * P.k)) :=
      topKLatest (100 * P.m) max4q ∪ topKLatest (100 * P.m) max4eta
    let promCount := promSet.card
    have hPromLe : promCount ≤ 200 * P.m := by
      calc promSet.card
          ≤ (topKLatest (100 * P.m) max4q).card + (topKLatest (100 * P.m) max4eta).card :=
            Finset.card_union_le _ _
        _ ≤ 100 * P.m + 100 * P.m :=
            Nat.add_le_add (card_topKLatest_le _ _) (card_topKLatest_le _ _)
        _ = 200 * P.m := by omega
    let promIso := promSet.orderIsoOfFin rfl
    let promIdx (r : Fin promCount) : Fin (2 * P.k) := (promIso r).1
    have hPromEval : RWTree.Spec V
        (fun promPubVal => ∀ (r : Fin promCount) (i : Buyer),
          promPubVal r i = B.normVal V i (localSlot (promIdx r)).toSet)
        (promCount * P.k)
        (runFin promCount (fun r => B.evalSlotOnFinset (localSlot (promIdx r)) Finset.univ)) := by
      have h1 := spec_runFin (V := V) promCount
        (fun r fn => ∀ j ∈ (Finset.univ : Finset Buyer),
          fn j = B.normVal V j (localSlot (promIdx r)).toSet)
        (fun _ => (Finset.univ : Finset Buyer).card)
        (fun r => B.evalSlotOnFinset (localSlot (promIdx r)) Finset.univ)
        (fun r => B.spec_evalSlotOnFinset V (localSlot (promIdx r)) Finset.univ)
      simp only [hCardUniv, Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1
      exact h1.mono_post fun fn hfn r i => hfn r i (Finset.mem_univ i)
    let qAfterProm : ℕ := (P.panelSize + promCount) * P.k + P.k
    have hPromBudget : promCount * P.k + qAfterProm ≤ qAfter4eta := by
      unfold qAfterProm qAfter4eta
      nlinarith
    refine (hPromEval.bind (q₂ := qAfterProm) fun promPubVal hPromPubVal => ?_).mono_budget
      hPromBudget
    split_ifs with hFailProm
    · let r := Classical.choose hFailProm
      let i := Classical.choose (Classical.choose_spec hFailProm)
      have hgt : P.δ_raw < |promPubVal r i - P.F| :=
        Classical.choose_spec (Classical.choose_spec hFailProm)
      refine .pure ?_
      have hsub : (localSlot (promIdx r)).toSet ⊆ B.bank.toSet :=
        hSlots.2.2.2.2.2.2.1 ⟨P.panelSize + 1 + (promIdx r).val, _⟩
      have href : B.normVal V P.r_ref (localSlot (promIdx r)).toSet = P.F :=
        hSlots.2.2.2.2.2.2.2.2.1 ⟨P.panelSize + 1 + (promIdx r).val, _⟩
      rw [hPromPubVal r i] at hgt
      exact ⟨hsub, href, fun j => hPromPubVal r j, hgt, by rwa [href]⟩
    · have hPromPass : ∀ (r : Fin promCount) (i : Buyer), |promPubVal r i - P.F| ≤ P.δ_raw := by
        intro r i; by_contra h; exact hFailProm ⟨r, i, not_le.mp h⟩
      let sVal (v : Fin (P.panelSize + promCount)) (i : Buyer) : ℝ :=
        if h : v.val < P.panelSize then
          origVal ⟨v.val, h⟩ i
        else
          promPubVal ⟨v.val - P.panelSize, by omega⟩ i
      have hsValPass : ∀ (v : Fin (P.panelSize + promCount)) (i : Buyer),
          |sVal v i - P.F| ≤ P.δ_raw := by
        intro v i
        dsimp [sVal]
        split_ifs with hv
        · exact hOrigPass ⟨v.val, hv⟩ i
        · exact hPromPass ⟨v.val - P.panelSize, by omega⟩ i
      have hsValDev : ∀ (v : Fin (P.panelSize + promCount)) (i : Buyer),
          |sVal v i - wMed i| ≤ 2 * P.δ_raw := by
        intro v i
        have h1 := abs_le.mp (hsValPass v i)
        have h2 := abs_le.mp (hwMedPass i)
        rw [abs_le]; constructor <;> linarith
      have hqMarkSpec : RWTree.Spec V
          (fun qMarks => ∀ (v : Fin (P.panelSize + promCount)) (i : Buyer),
            B.MarkPost V i Wc (|sVal v i - wMed i| / P.q) (qMarks v i))
          ((P.panelSize + promCount) * P.k)
          (runFin (P.panelSize + promCount) (fun v =>
            B.markSlotOnFinset Wc wcVal (fun i => |sVal v i - wMed i| / P.q) Finset.univ)) := by
        have h1 := spec_runFin (V := V) (P.panelSize + promCount)
          (fun v fn => ∀ j ∈ (Finset.univ : Finset Buyer),
            B.MarkPost V j Wc (|sVal v j - wMed j| / P.q) (fn j))
          (fun _ => (Finset.univ : Finset Buyer).card)
          (fun v => B.markSlotOnFinset Wc wcVal (fun i => |sVal v i - wMed i| / P.q) Finset.univ)
          (fun v => B.spec_markSlotOnFinset V Wc wcVal _ Finset.univ fun i _ => by
            refine ⟨hWcVal i, div_nonneg (abs_nonneg _) P.hq_pos.le, ?_⟩
            have hdev := hsValDev v i
            have hdiv : |sVal v i - wMed i| / P.q ≤ 2 * P.δ_raw / P.q :=
              div_le_div_of_nonneg_right hdev P.hq_pos.le
            exact hdiv.trans (P.hMarkFit_q.le.trans (hWcLower i)))
        simp only [hCardUniv, Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1
        exact h1.mono_post fun fn hfn v i => hfn v i (Finset.mem_univ i)
      refine hqMarkSpec.bind (q₂ := P.k) fun qMarks hqMarks => ?_
      let xMark (v : Fin (P.panelSize + promCount)) : ℝ :=
        Finset.univ.sup' ⟨P.r_ref, Finset.mem_univ P.r_ref⟩ (qMarks v)
      have hCut : 20 * P.m + 1 ≤ P.panelSize + promCount := by
        have := P.hm1; have := P.panelSize_eq; omega
      let cutoff := cutoffOrderStat hCut xMark
      let C0 := Wc.prefixAt cutoff
      have hC0Eval := B.spec_evalSlotOnFinset V C0 Finset.univ
      rw [hCardUniv] at hC0Eval
      refine hC0Eval.map fun bVal hbVal => ?_
      refine {
        hSlots := hSlots
        hOrigVal := hOrigVal
        hWcVal := hWcVal
        hLocVal := hLocVal
        hOrigTest := hOrigPass
        hWcTest := hWcPass
        hLocTest := hLocPass
        hMarks4q := hMarks4q
        hMarks4eta := hMarks4eta
        hPromCount := rfl
        hPromInj := fun r₁ r₂ heq => promIso.injective (Subtype.ext heq)
        hPromMem := fun r => (promIso r).2
        hPromSurj := fun l hl => ⟨promIso.symm ⟨l, hl⟩, by
          change ((promIso (promIso.symm ⟨l, hl⟩)).1) = l
          rw [promIso.apply_symm_apply]⟩
        hPromPubVal := hPromPubVal
        hPromTest := hPromPass
        hqMarks := hqMarks
        hbVal := fun i => hbVal i (Finset.mem_univ i)
      }

end StockQueryPhase

/-! ### Phase B of Section C.2: Classification, Backup Bounds, Replacements, and Special Slots -/

namespace RawStockTranscript

variable {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
  [Fintype Title] [DecidableEq Title] {P : StockParams Buyer Title}

/-- Embedding of `𝒮` (`Fin (P.panelSize + raw.promCount)`) into `Fin P.totalCutCount`. -/
def sToAllIdx (raw : RawStockTranscript P)
    (v : Fin (P.panelSize + raw.promCount)) : Fin P.totalCutCount :=
  if h : v.val < P.panelSize then
    ⟨v.val, by unfold StockParams.totalCutCount; omega⟩
  else
    ⟨P.panelSize + 1 + (raw.promIdx ⟨v.val - P.panelSize, by omega⟩).val,
      by unfold StockParams.totalCutCount; omega⟩

lemma sSlot_eq_allSlots (raw : RawStockTranscript P)
    (v : Fin (P.panelSize + raw.promCount)) :
    raw.sSlot v = raw.allSlots (raw.sToAllIdx v) := by
  unfold sSlot sToAllIdx origSlot localSlot
  split_ifs <;> rfl

/-- Injection of the original panel `Fin P.panelSize` into `𝒮`. -/
def origToS (raw : RawStockTranscript P) (p : Fin P.panelSize) :
    Fin (P.panelSize + raw.promCount) :=
  ⟨p.val, by omega⟩

lemma origToS_injective (raw : RawStockTranscript P) :
    Function.Injective raw.origToS := by
  intro p₁ p₂ h
  exact Fin.ext (Fin.mk.inj h)

@[simp]
lemma sSlot_origToS (raw : RawStockTranscript P) (p : Fin P.panelSize) :
    raw.sSlot (raw.origToS p) = raw.origSlot p := by
  unfold sSlot origToS
  simp [p.isLt]

@[simp]
lemma sVal_origToS (raw : RawStockTranscript P) (p : Fin P.panelSize) (i : Buyer) :
    raw.sVal (raw.origToS p) i = raw.origVal p i := by
  unfold sVal origToS
  simp [p.isLt]

/-- Injection of promoted indices `Fin raw.promCount` into `𝒮`. -/
def promToS (raw : RawStockTranscript P) (r : Fin raw.promCount) :
    Fin (P.panelSize + raw.promCount) :=
  ⟨P.panelSize + r.val, by omega⟩

lemma promToS_injective (raw : RawStockTranscript P) :
    Function.Injective raw.promToS := by
  intro r₁ r₂ h
  have h1 := Fin.mk.inj h
  exact Fin.ext (by omega)

@[simp]
lemma sSlot_promToS (raw : RawStockTranscript P) (r : Fin raw.promCount) :
    raw.sSlot (raw.promToS r) = raw.localSlot (raw.promIdx r) := by
  unfold sSlot promToS
  have hnot : ¬ (P.panelSize + r.val < P.panelSize) := by omega
  simp only [hnot, ↓reduceDIte]
  have hr : (⟨P.panelSize + r.val - P.panelSize, by omega⟩ : Fin raw.promCount) = r :=
    Fin.ext (by dsimp; omega)
  rw [hr]

@[simp]
lemma sVal_promToS (raw : RawStockTranscript P) (r : Fin raw.promCount) (i : Buyer) :
    raw.sVal (raw.promToS r) i = raw.promPubVal r i := by
  unfold sVal promToS
  have hnot : ¬ (P.panelSize + r.val < P.panelSize) := by omega
  simp only [hnot, ↓reduceDIte]
  have hr : (⟨P.panelSize + r.val - P.panelSize, by omega⟩ : Fin raw.promCount) = r :=
    Fin.ext (by dsimp; omega)
  rw [hr]

/-- Set of near slots `{V ∈ 𝒮 | x_V ≤ cutoff}` (Section C.2, line 2002). -/
noncomputable def nearSet (raw : RawStockTranscript P) :
    Finset (Fin (P.panelSize + raw.promCount)) :=
  Finset.univ.filter (fun v => raw.xMark v ≤ raw.cutoff)

/-- Set of strictly-late slots `{V ∈ 𝒮 | cutoff < x_V}` (at most `20 * m`; line 2009). -/
noncomputable def lateSet (raw : RawStockTranscript P) :
    Finset (Fin (P.panelSize + raw.promCount)) :=
  Finset.univ.filter (fun v => raw.cutoff < raw.xMark v)

lemma card_lateSet_le (raw : RawStockTranscript P) :
    raw.lateSet.card ≤ 20 * P.m :=
  card_gt_cutoffOrderStat_le raw.hCutoffBound raw.xMark

lemma mem_nearSet_iff_not_mem_lateSet (raw : RawStockTranscript P)
    (v : Fin (P.panelSize + raw.promCount)) :
    v ∈ raw.nearSet ↔ v ∉ raw.lateSet := by
  simp only [nearSet, lateSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]

/-- Symmetric `η`-difference relation on `𝒮` maximized in Section C.2, line 2008:
positive difference at least `η * b_i` in some row `i`. -/
def adjEta (raw : RawStockTranscript P)
    (u v : Fin (P.panelSize + raw.promCount)) : Prop :=
  ∃ i : Buyer, P.η * raw.bVal i ≤ |raw.sVal u i - raw.sVal v i| ∧
    0 < |raw.sVal u i - raw.sVal v i|

lemma adjEta_symm (raw : RawStockTranscript P) :
    ∀ u v, raw.adjEta u v → raw.adjEta v u := by
  rintro u v ⟨i, hge, hpos⟩
  rw [abs_sub_comm] at hge hpos
  exact ⟨i, hge, hpos⟩

/-- Maximum disjoint pair matching on `𝒮` for `adjEta` (line 2008). -/
noncomputable def etaMatching (raw : RawStockTranscript P) :
    Finset (Fin (P.panelSize + raw.promCount) × Fin (P.panelSize + raw.promCount)) :=
  maxDisjointPairMatching raw.adjEta

/-- Near pairs remaining in `etaMatching` after discarding pairs incident to `lateSet`
(lines 2009–2010). -/
noncomputable def nearEtaPairs (raw : RawStockTranscript P) :
    Finset (Fin (P.panelSize + raw.promCount) × Fin (P.panelSize + raw.promCount)) :=
  raw.etaMatching.filter (fun e => e.1 ∉ raw.lateSet ∧ e.2 ∉ raw.lateSet)

lemma comparable_nearEtaPairs_card_ge (raw : RawStockTranscript P)
    (h60 : 60 * P.m ≤ raw.etaMatching.card) :
    40 * P.m ≤ raw.nearEtaPairs.card := by
  unfold nearEtaPairs etaMatching at *
  have hvalid := (maxDisjointPairMatching_spec raw.adjEta).1
  have hflt := card_filter_disjoint_bad hvalid raw.lateSet
  have hlate := raw.card_lateSet_le
  omega

/-- The `m` chosen outliers `P_s` (`s : Fin m`) at or past the cutoff (lines 2005–2006). -/
noncomputable def outlierPIdx (raw : RawStockTranscript P) :
    Fin P.m → Fin (P.panelSize + raw.promCount) :=
  pickAtOrPastCutoff raw.hCutoffBound (by omega) raw.xMark

lemma outlierPIdx_injective (raw : RawStockTranscript P) :
    Function.Injective raw.outlierPIdx :=
  pickAtOrPastCutoff_injective raw.hCutoffBound (by omega) raw.xMark

end RawStockTranscript

namespace RawStockValid

variable {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
  [Fintype Title] [DecidableEq Title]
  {B : EntranceBank n Buyer} {V : Fin n → CakeValuation}
  {P : StockParams Buyer Title} {raw : RawStockTranscript P}

lemma sToAllIdx_injective (hRaw : RawStockValid B V P raw) :
    Function.Injective raw.sToAllIdx := by
  intro u v huv
  unfold RawStockTranscript.sToAllIdx at huv
  split_ifs at huv with hu hv hv
  · exact Fin.ext (Fin.mk.inj huv)
  · have h1 := Fin.mk.inj huv; omega
  · have h1 := Fin.mk.inj huv; omega
  · have h1 := Fin.mk.inj huv
    have h2 : (raw.promIdx ⟨u.val - P.panelSize, by omega⟩).val =
        (raw.promIdx ⟨v.val - P.panelSize, by omega⟩).val := by omega
    have h3 := hRaw.hPromInj (Fin.ext h2)
    have h4 := Fin.mk.inj h3
    exact Fin.ext (by omega)

lemma sVal_eq_normVal (hRaw : RawStockValid B V P raw)
    (v : Fin (P.panelSize + raw.promCount)) (i : Buyer) :
    raw.sVal v i = B.normVal V i (raw.sSlot v).toSet := by
  unfold RawStockTranscript.sVal RawStockTranscript.sSlot
  split_ifs with hv
  · exact hRaw.hOrigVal ⟨v.val, hv⟩ i
  · exact hRaw.hPromPubVal ⟨v.val - P.panelSize, by omega⟩ i

lemma sSlot_ref_val (hRaw : RawStockValid B V P raw)
    (v : Fin (P.panelSize + raw.promCount)) :
    B.normVal V P.r_ref (raw.sSlot v).toSet = P.F := by
  rw [raw.sSlot_eq_allSlots]
  exact hRaw.hSlots.2.2.2.2.2.2.2.2.1 (raw.sToAllIdx v)

lemma sVal_sub_F_le (hRaw : RawStockValid B V P raw)
    (v : Fin (P.panelSize + raw.promCount)) (i : Buyer) :
    |raw.sVal v i - P.F| ≤ P.δ_raw := by
  unfold RawStockTranscript.sVal
  split_ifs with hv
  · exact hRaw.hOrigTest ⟨v.val, hv⟩ i
  · exact hRaw.hPromTest ⟨v.val - P.panelSize, by omega⟩ i

lemma wMedian_sub_F_le (hRaw : RawStockValid B V P raw) (i : Buyer) :
    |raw.wMedian i - P.F| ≤ P.δ_raw :=
  abs_evenMedian_sub_le (RawStockTranscript.panelHalf_pos P) (fun p => raw.origVal p i)
    (fun p => hRaw.hOrigTest p i)

lemma sVal_sub_wMedian_le (hRaw : RawStockValid B V P raw)
    (v : Fin (P.panelSize + raw.promCount)) (i : Buyer) :
    |raw.sVal v i - raw.wMedian i| ≤ 2 * P.δ_raw := by
  have h1 := abs_le.mp (hRaw.sVal_sub_F_le v i)
  have h2 := abs_le.mp (hRaw.wMedian_sub_F_le i)
  rw [abs_le]; constructor <;> linarith

lemma promCount_le (hRaw : RawStockValid B V P raw) :
    raw.promCount ≤ 200 * P.m := by
  rw [hRaw.hPromCount]
  calc raw.promotedSet.card
      ≤ raw.prom4qSet.card + raw.prom4etaSet.card := Finset.card_union_le _ _
    _ ≤ 100 * P.m + 100 * P.m :=
        Nat.add_le_add (card_topKLatest_le _ _) (card_topKLatest_le _ _)
    _ = 200 * P.m := by omega

lemma xMark_bounds (hRaw : RawStockValid B V P raw)
    (v : Fin (P.panelSize + raw.promCount)) :
    raw.Wc.leftEnd ≤ raw.xMark v ∧ raw.xMark v ≤ raw.Wc.rightEnd := by
  unfold RawStockTranscript.xMark
  constructor
  · exact (hRaw.hqMarks v P.r_ref).1.trans
      (Finset.le_sup' (raw.qMarks v) (Finset.mem_univ P.r_ref))
  · exact Finset.sup'_le _ _ (fun i _ => (hRaw.hqMarks v i).2.1)

lemma cutoff_bounds (hRaw : RawStockValid B V P raw) :
    raw.Wc.leftEnd ≤ raw.cutoff ∧ raw.cutoff ≤ raw.Wc.rightEnd := by
  obtain ⟨v, hv⟩ := exists_eq_cutoffOrderStat raw.hCutoffBound raw.xMark
  rw [← RawStockTranscript.cutoff] at hv
  rw [← hv]
  exact hRaw.xMark_bounds v

lemma C0_empty_iff (hRaw : RawStockValid B V P raw) :
    raw.C0.toSet = ∅ ↔ raw.cutoff = raw.Wc.leftEnd := by
  obtain ⟨hc1, hc2⟩ := hRaw.cutoff_bounds
  rw [RawStockTranscript.C0, CakeSlot.toSet_eq_empty_iff]
  dsimp [CakeSlot.prefixAt]
  rw [raw.Wc.clamp_eq_of_mem hc1 hc2, eq_comm]

lemma C0_nonempty_iff (hRaw : RawStockValid B V P raw) :
    raw.C0.toSet.Nonempty ↔ raw.Wc.leftEnd < raw.cutoff := by
  obtain ⟨hc1, hc2⟩ := hRaw.cutoff_bounds
  rw [RawStockTranscript.C0, CakeSlot.toSet_nonempty_iff]
  dsimp [CakeSlot.prefixAt]
  rw [raw.Wc.clamp_eq_of_mem hc1 hc2]

lemma bVal_nonneg (hRaw : RawStockValid B V P raw) (i : Buyer) :
    0 ≤ raw.bVal i := by
  rw [hRaw.hbVal i]
  exact B.normVal_nonneg V i _

/-- Every near slot (`x_V ≤ cutoff`) satisfies `|v_i(V) - w_i| ≤ q * b_i` in every row `i`
(Section C.2, line 2002). -/
lemma near_slot_deviation_le (hRaw : RawStockValid B V P raw)
    {v : Fin (P.panelSize + raw.promCount)} (hv : v ∈ raw.nearSet) (i : Buyer) :
    |B.normVal V i (raw.sSlot v).toSet - raw.wMedian i| ≤ P.q * raw.bVal i := by
  have hx_le : raw.xMark v ≤ raw.cutoff := (Finset.mem_filter.mp hv).2
  have hq_le_x : raw.qMarks v i ≤ raw.xMark v :=
    Finset.le_sup' (raw.qMarks v) (Finset.mem_univ i)
  have hq_le_cut : raw.qMarks v i ≤ raw.cutoff := hq_le_x.trans hx_le
  have hmono : B.normVal V i (raw.Wc.prefixAt (raw.qMarks v i)).toSet ≤
      B.normVal V i raw.C0.toSet :=
    B.normVal_mono V i (raw.Wc.prefixAt_mono hq_le_cut)
  rw [(hRaw.hqMarks v i).2.2.1, ← hRaw.hbVal i] at hmono
  rw [← hRaw.sVal_eq_normVal v i, mul_comm]
  exact (div_le_iff₀ P.hq_pos).mp hmono

/-- When `B = C_0` is empty (`cutoff = W_c.leftEnd`), every near slot has identical value vector `w_i`
in every row `i` (Section C.2, lines 2002–2003). -/
lemma equal_stock_near_val_eq (hRaw : RawStockValid B V P raw)
    (hemp : raw.C0.toSet = ∅)
    {v : Fin (P.panelSize + raw.promCount)} (hv : v ∈ raw.nearSet) (i : Buyer) :
    B.normVal V i (raw.sSlot v).toSet = raw.wMedian i := by
  have hb0 : raw.bVal i = 0 := by
    rw [hRaw.hbVal i, hemp, B.normVal_empty]
  have hle := hRaw.near_slot_deviation_le hv i
  rw [hb0, mul_zero, abs_nonpos_iff, sub_eq_zero] at hle
  exact hle

/-- When `B = C_0` is nonempty (`W_c.leftEnd < cutoff`), some cutoff attainer has
`0 < b_i ≤ 2 * δ_raw / q` (Section C.2, line 2004). -/
lemma nonempty_cutoff_attainer (hRaw : RawStockValid B V P raw)
    (hne : raw.C0.toSet.Nonempty) :
    ∃ i : Buyer, 0 < raw.bVal i ∧ raw.bVal i ≤ 2 * P.δ_raw / P.q := by
  have hcut_gt : raw.Wc.leftEnd < raw.cutoff := hRaw.C0_nonempty_iff.mp hne
  obtain ⟨v₀, hv₀⟩ := exists_eq_cutoffOrderStat raw.hCutoffBound raw.xMark
  rw [← RawStockTranscript.cutoff] at hv₀
  obtain ⟨i₀, _, hi₀_eq⟩ :=
    Finset.exists_mem_eq_sup' ⟨P.r_ref, Finset.mem_univ P.r_ref⟩ (raw.qMarks v₀)
  change raw.xMark v₀ = raw.qMarks v₀ i₀ at hi₀_eq
  have hmark_eq : raw.qMarks v₀ i₀ = raw.cutoff := hi₀_eq.symm.trans hv₀
  rcases hRaw.hqMarks v₀ i₀ with ⟨_, _, hpref_val, hzero_start, _⟩
  have hbi_eq : raw.bVal i₀ = |raw.sVal v₀ i₀ - raw.wMedian i₀| / P.q := by
    rw [hRaw.hbVal i₀, RawStockTranscript.C0, ← hmark_eq, hpref_val]
  have ht_pos : 0 < |raw.sVal v₀ i₀ - raw.wMedian i₀| / P.q := by
    have ht_nonneg : 0 ≤ |raw.sVal v₀ i₀ - raw.wMedian i₀| / P.q :=
      div_nonneg (abs_nonneg _) P.hq_pos.le
    refine lt_of_le_of_ne ht_nonneg fun h0 => ?_
    have hstart := hzero_start h0.symm
    linarith
  refine ⟨i₀, ?_, ?_⟩
  · linarith
  · rw [hbi_eq]
    exact div_le_div_of_nonneg_right (hRaw.sVal_sub_wMedian_le v₀ i₀) P.hq_pos.le

/-- When `B = C_0` is nonempty, every slot `v ∈ 𝒮` at or past the cutoff (`cutoff ≤ x_v`, of which
there are at least `20 * m + 1`) has `|v_i(V) - w_i| ≥ q * b_i` and `|v_i(V) - w_i| > 0` in some
witnessing row `i` (Section C.2, lines 2004–2006). -/
lemma atOrPastCutoff_witness (hRaw : RawStockValid B V P raw)
    (hne : raw.C0.toSet.Nonempty)
    {v : Fin (P.panelSize + raw.promCount)} (hv : raw.cutoff ≤ raw.xMark v) :
    ∃ i : Buyer,
      P.q * raw.bVal i ≤ |B.normVal V i (raw.sSlot v).toSet - raw.wMedian i| ∧
      0 < |B.normVal V i (raw.sSlot v).toSet - raw.wMedian i| := by
  have hcut_gt : raw.Wc.leftEnd < raw.cutoff := hRaw.C0_nonempty_iff.mp hne
  obtain ⟨i, _, hi_eq⟩ :=
    Finset.exists_mem_eq_sup' ⟨P.r_ref, Finset.mem_univ P.r_ref⟩ (raw.qMarks v)
  change raw.xMark v = raw.qMarks v i at hi_eq
  have hcut_le_mark : raw.cutoff ≤ raw.qMarks v i := hv.trans hi_eq.le
  have hmark_gt : raw.Wc.leftEnd < raw.qMarks v i := hcut_gt.trans_le hcut_le_mark
  rcases hRaw.hqMarks v i with ⟨_, _, hpref_val, hzero_start, _⟩
  have hmono : raw.bVal i ≤ |raw.sVal v i - raw.wMedian i| / P.q := by
    rw [hRaw.hbVal i, ← hpref_val]
    exact B.normVal_mono V i (raw.Wc.prefixAt_mono hcut_le_mark)
  have hpos : 0 < |raw.sVal v i - raw.wMedian i| := by
    by_contra hnot
    have h0 : |raw.sVal v i - raw.wMedian i| = 0 :=
      le_antisymm (not_lt.mp hnot) (abs_nonneg _)
    have hdiv0 : |raw.sVal v i - raw.wMedian i| / P.q = 0 := by rw [h0, zero_div]
    have hstart := hzero_start hdiv0
    linarith
  refine ⟨i, ?_, ?_⟩
  · rw [← hRaw.sVal_eq_normVal v i, mul_comm]
    exact (le_div_iff₀ P.hq_pos).mp hmono
  · rwa [← hRaw.sVal_eq_normVal v i]

/-- Unpromoted local backup `4 * q` bound (Section C.2, lines 2023–2026):
every local backup `l` not promoted at scale `4 * q` satisfies `|v_i(V) - w_i| ≤ 4 * q * b_i`
in every row `i ∈ P.locAud l`. -/
lemma unpromoted_local_le_4q (hRaw : RawStockValid B V P raw)
    {l : Fin (2 * P.k)} (hl : l ∉ raw.prom4qSet)
    {i₀ : Buyer} (hi₀ : i₀ ∈ P.locAud l) :
    |B.normVal V i₀ (raw.localSlot l).toSet - raw.wMedian i₀| ≤ 4 * P.q * raw.bVal i₀ := by
  rw [← hRaw.hLocVal l i₀ hi₀]
  by_contra hnot
  have hgt : 4 * P.q * raw.bVal i₀ < |raw.locVal l i₀ - raw.wMedian i₀| := not_le.mp hnot
  have h4q_pos : 0 < 4 * P.q := by linarith [P.hq_pos]
  have hdiv_gt : raw.bVal i₀ < |raw.locVal l i₀ - raw.wMedian i₀| / (4 * P.q) := by
    rw [lt_div_iff₀ h4q_pos]; linarith
  have hcut_lt_mark : raw.cutoff < raw.marks4q l i₀ := by
    by_contra hle
    have hle' : raw.marks4q l i₀ ≤ raw.cutoff := not_lt.mp hle
    have hmono : B.normVal V i₀ (raw.Wc.prefixAt (raw.marks4q l i₀)).toSet ≤
        B.normVal V i₀ raw.C0.toSet :=
      B.normVal_mono V i₀ (raw.Wc.prefixAt_mono hle')
    rw [(hRaw.hMarks4q l i₀ hi₀).2.2.1, ← hRaw.hbVal i₀] at hmono
    linarith
  have hne_l : (P.locAud l).Nonempty := ⟨i₀, hi₀⟩
  have hcut_lt_maxl : raw.cutoff < raw.maxMark4q l := by
    unfold RawStockTranscript.maxMark4q
    simp only [hne_l, ↓reduceDIte]
    exact hcut_lt_mark.trans_le (Finset.le_sup' (raw.marks4q l) hi₀)
  obtain ⟨hcard4q, hge4q⟩ := unpromoted_le_topKLatest hl
  change raw.prom4qSet.card = 100 * P.m at hcard4q
  -- Map each u ∈ prom4qSet to its promoted index in 𝒮 and prove its xMark > cutoff
  have hex_late : ∀ u ∈ raw.prom4qSet, ∃ r : Fin raw.promCount,
      raw.promIdx r = u ∧ raw.cutoff < raw.xMark (raw.promToS r) := by
    intro u hu
    have hcut_lt_maxu : raw.cutoff < raw.maxMark4q u := hcut_lt_maxl.trans_le (hge4q u hu)
    have hne_u : (P.locAud u).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hmax_eq : raw.maxMark4q u = raw.Wc.leftEnd := by
        unfold RawStockTranscript.maxMark4q; simp [hemp]
      linarith [hRaw.cutoff_bounds.1]
    obtain ⟨iu, hiu_mem, hiu_eq⟩ := Finset.exists_mem_eq_sup' hne_u (raw.marks4q u)
    have hmaxu_eq : raw.maxMark4q u = raw.marks4q u iu := by
      unfold RawStockTranscript.maxMark4q; simp [hne_u, hiu_eq]
    have hcut_lt_marku : raw.cutoff < raw.marks4q u iu := by rwa [← hmaxu_eq]
    have hleft_lt_marku : raw.Wc.leftEnd < raw.marks4q u iu :=
      hRaw.cutoff_bounds.1.trans_lt hcut_lt_marku
    rcases hRaw.hMarks4q u iu hiu_mem with ⟨_, _, hpref4q, hzero4q, _⟩
    have ht4q_pos : 0 < |raw.locVal u iu - raw.wMedian iu| / (4 * P.q) := by
      have hnn : 0 ≤ |raw.locVal u iu - raw.wMedian iu| / (4 * P.q) :=
        div_nonneg (abs_nonneg _) h4q_pos.le
      refine lt_of_le_of_ne hnn fun h0 => ?_
      have hs := hzero4q h0.symm
      linarith
    have hb_le_t4q : raw.bVal iu ≤ |raw.locVal u iu - raw.wMedian iu| / (4 * P.q) := by
      rw [hRaw.hbVal iu, ← hpref4q]
      exact B.normVal_mono V iu (raw.Wc.prefixAt_mono hcut_lt_marku.le)
    obtain ⟨ru, hru⟩ := hRaw.hPromSurj u (Finset.mem_union_left _ hu)
    refine ⟨ru, hru, ?_⟩
    have hsval_eq : raw.sVal (raw.promToS ru) iu = raw.locVal u iu := by
      rw [raw.sVal_promToS, hRaw.hPromPubVal ru iu, hru, hRaw.hLocVal u iu hiu_mem]
    have htq_gt_b : raw.bVal iu < |raw.sVal (raw.promToS ru) iu - raw.wMedian iu| / P.q := by
      rw [hsval_eq]
      have h4 : |raw.locVal u iu - raw.wMedian iu| / P.q =
          4 * (|raw.locVal u iu - raw.wMedian iu| / (4 * P.q)) := by
        field_simp [P.hq_pos.ne']
      linarith
    have hcut_lt_qmark : raw.cutoff < raw.qMarks (raw.promToS ru) iu := by
      by_contra hle
      have hle' : raw.qMarks (raw.promToS ru) iu ≤ raw.cutoff := not_lt.mp hle
      have hmono : B.normVal V iu (raw.Wc.prefixAt (raw.qMarks (raw.promToS ru) iu)).toSet ≤
          B.normVal V iu raw.C0.toSet :=
        B.normVal_mono V iu (raw.Wc.prefixAt_mono hle')
      rw [(hRaw.hqMarks (raw.promToS ru) iu).2.2.1, ← hRaw.hbVal iu] at hmono
      linarith
    exact hcut_lt_qmark.trans_le
      (Finset.le_sup' (raw.qMarks (raw.promToS ru)) (Finset.mem_univ iu))
  let toLate : {u // u ∈ raw.prom4qSet} → {v // v ∈ raw.lateSet} := fun ⟨u, hu⟩ =>
    let r := Classical.choose (hex_late u hu)
    ⟨raw.promToS r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (hex_late u hu)).2⟩⟩
  have hInj : Function.Injective toLate := by
    rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
    have h1 := raw.promToS_injective (congrArg Subtype.val heq)
    have hr1 := (Classical.choose_spec (hex_late u₁ hu₁)).1
    have hr2 := (Classical.choose_spec (hex_late u₂ hu₂)).1
    exact Subtype.ext (hr1.symm.trans ((congrArg raw.promIdx h1).trans hr2))
  have hcard_le : raw.prom4qSet.card ≤ raw.lateSet.card := by
    simpa using Fintype.card_le_of_injective toLate hInj
  have hlate := raw.card_lateSet_le
  have hm1 := P.hm1
  omega

/-- Unpromoted local backup `4 * η` bound in Fine Stock (`etaMatching.card < 60 * m`,
Section C.2, lines 2026–2029): pairing `100 * m` promoted `4 * η` witnesses across their respective
medians in the original panel would create `100 * m` disjoint `η`-pairs in `𝒮`. -/
lemma unpromoted_local_le_4eta (hRaw : RawStockValid B V P raw)
    (hFine : raw.etaMatching.card < 60 * P.m)
    {l : Fin (2 * P.k)} (hl : l ∉ raw.prom4etaSet)
    {i₀ : Buyer} (hi₀ : i₀ ∈ P.locAud l) :
    |B.normVal V i₀ (raw.localSlot l).toSet - raw.wMedian i₀| ≤ 4 * P.η * raw.bVal i₀ := by
  rw [← hRaw.hLocVal l i₀ hi₀]
  by_contra hnot
  have hgt : 4 * P.η * raw.bVal i₀ < |raw.locVal l i₀ - raw.wMedian i₀| := not_le.mp hnot
  have h4eta_pos : 0 < 4 * P.η := by linarith [P.hη_pos]
  have hdiv_gt : raw.bVal i₀ < |raw.locVal l i₀ - raw.wMedian i₀| / (4 * P.η) := by
    rw [lt_div_iff₀ h4eta_pos]; linarith
  have hcut_lt_mark : raw.cutoff < raw.marks4eta l i₀ := by
    by_contra hle
    have hle' : raw.marks4eta l i₀ ≤ raw.cutoff := not_lt.mp hle
    have hmono : B.normVal V i₀ (raw.Wc.prefixAt (raw.marks4eta l i₀)).toSet ≤
        B.normVal V i₀ raw.C0.toSet :=
      B.normVal_mono V i₀ (raw.Wc.prefixAt_mono hle')
    rw [(hRaw.hMarks4eta l i₀ hi₀).2.2.1, ← hRaw.hbVal i₀] at hmono
    linarith
  have hne_l : (P.locAud l).Nonempty := ⟨i₀, hi₀⟩
  have hcut_lt_maxl : raw.cutoff < raw.maxMark4eta l := by
    unfold RawStockTranscript.maxMark4eta
    simp only [hne_l, ↓reduceDIte]
    exact hcut_lt_mark.trans_le (Finset.le_sup' (raw.marks4eta l) hi₀)
  obtain ⟨hcard4eta, hge4eta⟩ := unpromoted_le_topKLatest hl
  change raw.prom4etaSet.card = 100 * P.m at hcard4eta
  let iso := raw.prom4etaSet.orderIsoOfFin hcard4eta
  have hex_wit : ∀ t : Fin (100 * P.m), ∃ (rt : Fin raw.promCount) (it : Buyer),
      raw.promIdx rt = (iso t).1 ∧
      P.η * raw.bVal it ≤ |raw.sVal (raw.promToS rt) it - raw.wMedian it| ∧
      0 < |raw.sVal (raw.promToS rt) it - raw.wMedian it| := by
    intro t
    let u := (iso t).1
    have hu : u ∈ raw.prom4etaSet := (iso t).2
    have hcut_lt_maxu : raw.cutoff < raw.maxMark4eta u := hcut_lt_maxl.trans_le (hge4eta u hu)
    have hne_u : (P.locAud u).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hmax_eq : raw.maxMark4eta u = raw.Wc.leftEnd := by
        unfold RawStockTranscript.maxMark4eta; simp [hemp]
      linarith [hRaw.cutoff_bounds.1]
    obtain ⟨iu, hiu_mem, hiu_eq⟩ := Finset.exists_mem_eq_sup' hne_u (raw.marks4eta u)
    have hmaxu_eq : raw.maxMark4eta u = raw.marks4eta u iu := by
      unfold RawStockTranscript.maxMark4eta; simp [hne_u, hiu_eq]
    have hcut_lt_marku : raw.cutoff < raw.marks4eta u iu := by rwa [← hmaxu_eq]
    have hleft_lt_marku : raw.Wc.leftEnd < raw.marks4eta u iu :=
      hRaw.cutoff_bounds.1.trans_lt hcut_lt_marku
    rcases hRaw.hMarks4eta u iu hiu_mem with ⟨_, _, hpref4e, hzero4e, _⟩
    have ht4e_pos : 0 < |raw.locVal u iu - raw.wMedian iu| / (4 * P.η) := by
      have hnn : 0 ≤ |raw.locVal u iu - raw.wMedian iu| / (4 * P.η) :=
        div_nonneg (abs_nonneg _) h4eta_pos.le
      refine lt_of_le_of_ne hnn fun h0 => ?_
      have hs := hzero4e h0.symm
      linarith
    have hb_le_t4e : raw.bVal iu ≤ |raw.locVal u iu - raw.wMedian iu| / (4 * P.η) := by
      rw [hRaw.hbVal iu, ← hpref4e]
      exact B.normVal_mono V iu (raw.Wc.prefixAt_mono hcut_lt_marku.le)
    obtain ⟨ru, hru⟩ := hRaw.hPromSurj u (Finset.mem_union_right _ hu)
    have hsval_eq : raw.sVal (raw.promToS ru) iu = raw.locVal u iu := by
      rw [raw.sVal_promToS, hRaw.hPromPubVal ru iu, hru, hRaw.hLocVal u iu hiu_mem]
    refine ⟨ru, iu, hru, ?_, ?_⟩
    · rw [hsval_eq]
      have h1 : 4 * P.η * raw.bVal iu ≤ |raw.locVal u iu - raw.wMedian iu| := by
        rw [mul_comm]
        exact (le_div_iff₀ h4eta_pos).mp hb_le_t4e
      have hb_nn : 0 ≤ raw.bVal iu := hRaw.bVal_nonneg iu
      nlinarith [P.hη_pos]
    · rw [hsval_eq]
      exact (div_pos_iff_of_pos_right h4eta_pos).mp ht4e_pos
  let rFn (t : Fin (100 * P.m)) : Fin raw.promCount := Classical.choose (hex_wit t)
  let iFn (t : Fin (100 * P.m)) : Buyer := Classical.choose (Classical.choose_spec (hex_wit t))
  have hrFn_inj : Function.Injective rFn := by
    intro t₁ t₂ heq
    have h1 := (Classical.choose_spec (Classical.choose_spec (hex_wit t₁))).1
    have h2 := (Classical.choose_spec (Classical.choose_spec (hex_wit t₂))).1
    have h3 : (iso t₁).1 = (iso t₂).1 := h1.symm.trans ((congrArg raw.promIdx heq).trans h2)
    exact iso.injective (Subtype.ext h3)
  let cand (t : Fin (100 * P.m)) : Finset (Fin P.panelSize) :=
    Finset.univ.filter (fun p : Fin P.panelSize =>
      P.η * raw.bVal (iFn t) ≤ |raw.sVal (raw.promToS (rFn t)) (iFn t) - raw.origVal p (iFn t)| ∧
      0 < |raw.sVal (raw.promToS (rFn t)) (iFn t) - raw.origVal p (iFn t)|)
  have hcand_card : ∀ t : Fin (100 * P.m), 100 * P.m ≤ (cand t).card := by
    intro t
    obtain ⟨_, hge, hpos⟩ := Classical.choose_spec (Classical.choose_spec (hex_wit t))
    have hopp := card_opposite_weak_side (RawStockTranscript.panelHalf_pos P)
      (fun p => raw.origVal p (iFn t)) hge hpos
    have hhalf : 100 * P.m ≤ P.panelHalf := by unfold StockParams.panelHalf; omega
    exact hhalf.trans hopp
  obtain ⟨mate, hmate_inj, hmate_mem⟩ := greedyPick (100 * P.m) cand hcand_card
  let pairFn (t : Fin (100 * P.m)) :
      Fin (P.panelSize + raw.promCount) × Fin (P.panelSize + raw.promCount) :=
    (raw.origToS (mate t), raw.promToS (rFn t))
  have hpair_inj : Function.Injective pairFn := by
    intro t₁ t₂ heq
    exact hmate_inj (raw.origToS_injective (congrArg Prod.fst heq))
  let M' := Finset.univ.image pairFn
  have hM'_valid : IsDisjointPairMatching raw.adjEta M' := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
      have hlt : raw.origToS (mate t) < raw.promToS (rFn t) := by
        rw [Fin.lt_def]
        change (mate t).val < P.panelSize + (rFn t).val
        have := (mate t).isLt
        omega
      have hmem := (Finset.mem_filter.mp (hmate_mem t)).2
      refine ⟨hlt, iFn t, ?_⟩
      rw [raw.sVal_origToS, abs_sub_comm]
      exact hmem
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp he₁ with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨t₂, _, rfl⟩
      have ht_ne : t₁ ≠ t₂ := fun h => hne (congrArg pairFn h)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [pairFn, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact ht_ne (hmate_inj (raw.origToS_injective h))
      · have hv : (mate t₁).val = P.panelSize + (rFn t₂).val := Fin.mk.inj h
        have := (mate t₁).isLt; omega
      · have hv : P.panelSize + (rFn t₁).val = (mate t₂).val := Fin.mk.inj h
        have := (mate t₂).isLt; omega
      · exact ht_ne (hrFn_inj (raw.promToS_injective h))
  have hM'_card : M'.card = 100 * P.m := by
    unfold M'
    rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_fin]
  have hle_max := (maxDisjointPairMatching_spec raw.adjEta).2 M' hM'_valid
  change M'.card ≤ raw.etaMatching.card at hle_max
  have hm1 := P.hm1
  omega

/-- In Fine Stock (`C_0` nonempty and `etaMatching.card < 60 * m`), removing `lateSet`,
`pairEndpoints etaMatching`, the `m` outliers `P_s`, and any `usedMates` of cardinality `< m`
leaves strictly more than `350 * m` opposite-weak-side mate choices in the original panel
for every `P_s` (Section C.2, lines 2015–2018). -/
lemma fine_opposite_mate_choices_gt (hRaw : RawStockValid B V P raw)
    (hne : raw.C0.toSet.Nonempty) (hFine : raw.etaMatching.card < 60 * P.m)
    (s : Fin P.m) (usedMates : Finset (Fin P.panelSize)) (hUsed : usedMates.card < P.m) :
    ∃ i_wit : Buyer,
      P.q * raw.bVal i_wit ≤ |B.normVal V i_wit (raw.sSlot (raw.outlierPIdx s)).toSet - raw.wMedian i_wit| ∧
      0 < |B.normVal V i_wit (raw.sSlot (raw.outlierPIdx s)).toSet - raw.wMedian i_wit| ∧
      350 * P.m < (Finset.univ.filter (fun p : Fin P.panelSize =>
        raw.origToS p ∈ raw.nearSet ∧
        raw.origToS p ∉ pairEndpoints raw.etaMatching ∧
        raw.origToS p ∉ Finset.univ.image raw.outlierPIdx ∧
        p ∉ usedMates ∧
        P.q * raw.bVal i_wit ≤ |B.normVal V i_wit (raw.sSlot (raw.outlierPIdx s)).toSet - raw.origVal p i_wit| ∧
        0 < |B.normVal V i_wit (raw.sSlot (raw.outlierPIdx s)).toSet - raw.origVal p i_wit|)).card := by
  have hge_cut : raw.cutoff ≤ raw.xMark (raw.outlierPIdx s) :=
    cutoffOrderStat_le_pickAtOrPastCutoff raw.hCutoffBound (by omega) raw.xMark s
  obtain ⟨i_wit, hdev_ge, hdev_pos⟩ := hRaw.atOrPastCutoff_witness hne hge_cut
  refine ⟨i_wit, hdev_ge, hdev_pos, ?_⟩
  let Side := Finset.univ.filter (fun p : Fin P.panelSize =>
    P.q * raw.bVal i_wit ≤ |B.normVal V i_wit (raw.sSlot (raw.outlierPIdx s)).toSet - raw.origVal p i_wit| ∧
    0 < |B.normVal V i_wit (raw.sSlot (raw.outlierPIdx s)).toSet - raw.origVal p i_wit|)
  have hSide : P.panelHalf ≤ Side.card :=
    card_opposite_weak_side (RawStockTranscript.panelHalf_pos P) (fun p => raw.origVal p i_wit)
      hdev_ge hdev_pos
  let BadS : Finset (Fin (P.panelSize + raw.promCount)) :=
    raw.lateSet ∪ pairEndpoints raw.etaMatching ∪ Finset.univ.image raw.outlierPIdx
  have hEndCard : (pairEndpoints raw.etaMatching).card = 2 * raw.etaMatching.card :=
    card_pairEndpoints (maxDisjointPairMatching_spec raw.adjEta).1
  have hBadS_card : BadS.card ≤ 20 * P.m + 120 * P.m + P.m := by
    have h1 : BadS.card ≤ (raw.lateSet ∪ pairEndpoints raw.etaMatching).card +
        (Finset.univ.image raw.outlierPIdx).card := Finset.card_union_le _ _
    have h2 : (raw.lateSet ∪ pairEndpoints raw.etaMatching).card ≤
        raw.lateSet.card + (pairEndpoints raw.etaMatching).card := Finset.card_union_le _ _
    have h3 : (Finset.univ.image raw.outlierPIdx).card ≤ P.m := by
      calc (Finset.univ.image raw.outlierPIdx).card ≤ (Finset.univ : Finset (Fin P.m)).card :=
            Finset.card_image_le
        _ = P.m := Finset.card_fin P.m
    have h4 := raw.card_lateSet_le
    omega
  let BadOrig : Finset (Fin P.panelSize) :=
    (Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∈ BadS)) ∪ usedMates
  have hBadOrig_card : BadOrig.card < 142 * P.m := by
    have hmap : (Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∈ BadS)).card ≤
        BadS.card := by
      have hsub : (Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∈ BadS)).image
          raw.origToS ⊆ BadS := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp hp).2
      rw [← Finset.card_image_of_injective _ raw.origToS_injective]
      exact Finset.card_le_card hsub
    have hu : BadOrig.card ≤
        (Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∈ BadS)).card +
          usedMates.card :=
      Finset.card_union_le _ _
    omega
  have hsub : Side \ BadOrig ⊆ Finset.univ.filter (fun p : Fin P.panelSize =>
      raw.origToS p ∈ raw.nearSet ∧
      raw.origToS p ∉ pairEndpoints raw.etaMatching ∧
      raw.origToS p ∉ Finset.univ.image raw.outlierPIdx ∧
      p ∉ usedMates ∧
      P.q * raw.bVal i_wit ≤ |B.normVal V i_wit (raw.sSlot (raw.outlierPIdx s)).toSet - raw.origVal p i_wit| ∧
      0 < |B.normVal V i_wit (raw.sSlot (raw.outlierPIdx s)).toSet - raw.origVal p i_wit|) := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpSide, hpNotBad⟩
    have hside_prop := (Finset.mem_filter.mp hpSide).2
    simp only [BadOrig, BadS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hpNotBad
    rcases hpNotBad with ⟨⟨⟨hnotLate, hnotMatch⟩, hnotP⟩, hnotUsed⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (raw.mem_nearSet_iff_not_mem_lateSet _).mpr hnotLate, hnotMatch, hnotP, hnotUsed,
      hside_prop.1, hside_prop.2⟩
  have hsdiff := Finset.le_card_sdiff BadOrig Side
  have hcard_ge := Finset.card_le_card hsub
  have hm1 := P.hm1
  unfold StockParams.panelHalf at hSide
  omega

end RawStockValid

/-- Special slots drawn from the remaining eligible public stock after promoted-backup replacement,
as required by Section F.2 (line 2596): working slots `W_1, W_2`, comparison spares `spare_1, spare_2`,
payment shells `T_1, T_2`, common anchor host `anchorHost`, and calibration host `calHostZ`. -/
structure SpecialStockSlots where
  W1 : CakeSlot
  W2 : CakeSlot
  spare1 : CakeSlot
  spare2 : CakeSlot
  T1 : CakeSlot
  T2 : CakeSlot
  anchorHost : CakeSlot
  calHostZ : CakeSlot

namespace SpecialStockSlots

/-- Indexed view of the `8` special slots (`0..7`). -/
def slotAt (sp : SpecialStockSlots) : Fin 8 → CakeSlot
  | ⟨0, _⟩ => sp.W1
  | ⟨1, _⟩ => sp.W2
  | ⟨2, _⟩ => sp.spare1
  | ⟨3, _⟩ => sp.spare2
  | ⟨4, _⟩ => sp.T1
  | ⟨5, _⟩ => sp.T2
  | ⟨6, _⟩ => sp.anchorHost
  | ⟨7, _⟩ => sp.calHostZ

end SpecialStockSlots

/-- Complete classified and assembled stock output of Section C.2 (lines 1968–2036 & 2589–2597). -/
structure PreparedStock {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] (P : StockParams Buyer Title) where
  kind : StockKind
  Wc : CakeSlot
  cutoff : ℝ
  C0 : CakeSlot
  bVal : Buyer → ℝ
  wMedian : Buyer → ℝ
  baseRemainder : CakeSlot
  numForeground : ℕ
  fgLeft : Fin numForeground → CakeSlot
  fgRight : Fin numForeground → CakeSlot
  fgWitness : Fin numForeground → Buyer
  unpromotedLocal : Finset (Title × Fin 2)
  rawLocalBackup : Title × Fin 2 → CakeSlot
  homeBackup : Title × Fin 2 → CakeSlot
  publicStockCount : ℕ
  publicStock : Fin publicStockCount → CakeSlot
  origInPublicStockCount : ℕ
  specialSlots : SpecialStockSlots

/-- Full specification of `PreparedStock P` on profile `V`, capturing every invariant proved in
Section C.2 (lines 1967–2036). -/
structure PreparedStockValid {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (P : StockParams Buyer Title) (S : PreparedStock P) : Prop where
  -- Cutoff prefix B = C_0 on W_c
  hCutoffBounds : S.Wc.leftEnd ≤ S.cutoff ∧ S.cutoff ≤ S.Wc.rightEnd
  hC0Def : S.C0 = S.Wc.prefixAt S.cutoff
  hbVal : ∀ i : Buyer, S.bVal i = B.normVal V i S.C0.toSet
  -- Reference buyer values (= F on every full slot, positive remainder for base grants)
  hWcRef : B.normVal V P.r_ref S.Wc.toSet = P.F
  hBaseRemRef : B.normVal V P.r_ref S.baseRemainder.toSet = 1 - (P.totalCutCount : ℝ) * P.F
  hBaseRemPos : 0 < B.normVal V P.r_ref S.baseRemainder.toSet
  hFgRef : ∀ s : Fin S.numForeground,
    B.normVal V P.r_ref (S.fgLeft s).toSet = P.F ∧
    B.normVal V P.r_ref (S.fgRight s).toSet = P.F
  hHomeRef : ∀ jb : Title × Fin 2, B.normVal V P.r_ref (S.homeBackup jb).toSet = P.F
  hRawLocalRef : ∀ jb : Title × Fin 2, B.normVal V P.r_ref (S.rawLocalBackup jb).toSet = P.F
  hPubRef : ∀ r : Fin S.publicStockCount, B.normVal V P.r_ref (S.publicStock r).toSet = P.F
  -- All active pieces lie inside the entrance bank and pass the F-test to tolerance δ_raw
  hWcSub : S.Wc.toSet ⊆ B.bank.toSet
  hBaseRemSub : S.baseRemainder.toSet ⊆ B.bank.toSet
  hFgSub : ∀ s : Fin S.numForeground,
    (S.fgLeft s).toSet ⊆ B.bank.toSet ∧ (S.fgRight s).toSet ⊆ B.bank.toSet
  hHomeSub : ∀ jb : Title × Fin 2, (S.homeBackup jb).toSet ⊆ B.bank.toSet
  hPubSub : ∀ r : Fin S.publicStockCount, (S.publicStock r).toSet ⊆ B.bank.toSet
  hPubFTest : ∀ (r : Fin S.publicStockCount) (i : Buyer),
    |B.normVal V i (S.publicStock r).toSet - P.F| ≤ P.δ_raw
  hHomeFTest : ∀ (jb : Title × Fin 2), ∀ i ∈ P.G.readers jb.1 ∪ P.G.readers P.d_dep,
    |B.normVal V i (S.homeBackup jb).toSet - P.F| ≤ P.δ_raw
  -- Complete pairwise physical disjointness of W_c, baseRemainder, foreground arms, homeBackups, and publicStock
  hDisjPub : Pairwise (fun r₁ r₂ : Fin S.publicStockCount =>
    Disjoint (S.publicStock r₁).toSet (S.publicStock r₂).toSet)
  hDisjHome : Pairwise (fun jb₁ jb₂ : Title × Fin 2 =>
    Disjoint (S.homeBackup jb₁).toSet (S.homeBackup jb₂).toSet)
  hDisjFgL : Pairwise (fun s₁ s₂ : Fin S.numForeground =>
    Disjoint (S.fgLeft s₁).toSet (S.fgLeft s₂).toSet)
  hDisjFgR : Pairwise (fun s₁ s₂ : Fin S.numForeground =>
    Disjoint (S.fgRight s₁).toSet (S.fgRight s₂).toSet)
  hDisjFgLR : ∀ s₁ s₂ : Fin S.numForeground,
    Disjoint (S.fgLeft s₁).toSet (S.fgRight s₂).toSet
  hDisjPubHome : ∀ (r : Fin S.publicStockCount) (jb : Title × Fin 2),
    Disjoint (S.publicStock r).toSet (S.homeBackup jb).toSet
  hDisjPubFg : ∀ (r : Fin S.publicStockCount) (s : Fin S.numForeground),
    Disjoint (S.publicStock r).toSet (S.fgLeft s).toSet ∧
    Disjoint (S.publicStock r).toSet (S.fgRight s).toSet
  hDisjHomeFg : ∀ (jb : Title × Fin 2) (s : Fin S.numForeground),
    Disjoint (S.homeBackup jb).toSet (S.fgLeft s).toSet ∧
    Disjoint (S.homeBackup jb).toSet (S.fgRight s).toSet
  hDisjWcAll : Disjoint S.Wc.toSet S.baseRemainder.toSet ∧
    (∀ r : Fin S.publicStockCount, Disjoint S.Wc.toSet (S.publicStock r).toSet) ∧
    (∀ jb : Title × Fin 2, Disjoint S.Wc.toSet (S.homeBackup jb).toSet) ∧
    (∀ s : Fin S.numForeground,
      Disjoint S.Wc.toSet (S.fgLeft s).toSet ∧ Disjoint S.Wc.toSet (S.fgRight s).toSet)
  hDisjBaseAll :
    (∀ r : Fin S.publicStockCount, Disjoint S.baseRemainder.toSet (S.publicStock r).toSet) ∧
    (∀ jb : Title × Fin 2, Disjoint S.baseRemainder.toSet (S.homeBackup jb).toSet) ∧
    (∀ s : Fin S.numForeground,
      Disjoint S.baseRemainder.toSet (S.fgLeft s).toSet ∧
      Disjoint S.baseRemainder.toSet (S.fgRight s).toSet)
  -- Remaining stock counts (even AFTER replacing all ≤ 200 * m promoted backups!)
  hOrigRemainingGe : 500 * P.m + 50 ≤ S.origInPublicStockCount
  hOrigLePubCount : S.origInPublicStockCount ≤ S.publicStockCount
  -- Special slots W_1, W_2, spare_1, spare_2, T_1, T_2, anchorHost, calHostZ drawn as first 8 slots of publicStock
  hSpecialFromPublic : ∃ h8 : 8 ≤ S.publicStockCount,
    ∀ a : Fin 8, S.specialSlots.slotAt a = S.publicStock ⟨a.val, Nat.lt_of_lt_of_le a.isLt h8⟩
  -- Unified eligible public stock & local backup bounds (e_0 = 0, q, η)
  hPubNear : ∀ (r : Fin S.publicStockCount) (i : Buyer),
    |B.normVal V i (S.publicStock r).toSet - S.wMedian i| ≤ P.e0 S.kind * S.bVal i
  hUnpromotedEq : ∀ jb ∈ S.unpromotedLocal, S.homeBackup jb = S.rawLocalBackup jb
  hPromotedReplacedLe : (Finset.univ \ S.unpromotedLocal).card ≤ 200 * P.m
  hUnpromotedBound : ∀ jb ∈ S.unpromotedLocal, ∀ i ∈ P.G.readers jb.1 ∪ P.G.readers P.d_dep,
    |B.normVal V i (S.rawLocalBackup jb).toSet - S.wMedian i| ≤ 4 * P.e0 S.kind * S.bVal i ∧
    ∀ r : Fin S.publicStockCount,
      |B.normVal V i (S.rawLocalBackup jb).toSet - B.normVal V i (S.publicStock r).toSet| ≤
        5 * P.e0 S.kind * S.bVal i
  hHomeBackupBound : ∀ (jb : Title × Fin 2), ∀ i ∈ P.G.readers jb.1 ∪ P.G.readers P.d_dep,
    |B.normVal V i (S.homeBackup jb).toSet - S.wMedian i| ≤ 4 * P.e0 S.kind * S.bVal i ∧
    ∀ r : Fin S.publicStockCount,
      |B.normVal V i (S.homeBackup jb).toSet - B.normVal V i (S.publicStock r).toSet| ≤
        5 * P.e0 S.kind * S.bVal i
  -- Equal stock guarantees (e_0 = 0)
  hEqual : S.kind = .equal →
    S.cutoff = S.Wc.leftEnd ∧
    S.C0.toSet = ∅ ∧
    S.numForeground = 0 ∧
    (∀ (r : Fin S.publicStockCount) (i : Buyer),
      B.normVal V i (S.publicStock r).toSet = S.wMedian i)
  -- Nonempty cutoff guarantees (Comparable or Fine stock)
  hNonemptyCutoff : S.kind ≠ .equal →
    S.Wc.leftEnd < S.cutoff ∧
    S.C0.toSet.Nonempty ∧
    S.numForeground = P.m ∧
    (∃ i_att : Buyer, 0 < S.bVal i_att ∧ S.bVal i_att ≤ 2 * P.δ_raw / P.q)
  -- Comparable stock guarantees (e_0 = q)
  hComparable : S.kind = .comparable →
    (∀ (r₁ r₂ : Fin S.publicStockCount) (i : Buyer),
      |B.normVal V i (S.publicStock r₁).toSet - B.normVal V i (S.publicStock r₂).toSet| ≤
        2 * P.q * S.bVal i) ∧
    (∀ s : Fin S.numForeground,
      (∀ i : Buyer,
        |B.normVal V i (S.fgLeft s).toSet - S.wMedian i| ≤ P.q * S.bVal i ∧
        |B.normVal V i (S.fgRight s).toSet - S.wMedian i| ≤ P.q * S.bVal i) ∧
      P.η * S.bVal (S.fgWitness s) ≤
        |B.normVal V (S.fgWitness s) (S.fgLeft s).toSet -
          B.normVal V (S.fgWitness s) (S.fgRight s).toSet| ∧
      0 < |B.normVal V (S.fgWitness s) (S.fgLeft s).toSet -
          B.normVal V (S.fgWitness s) (S.fgRight s).toSet|)
  -- Fine stock guarantees (e_0 = η)
  hFine : S.kind = .fine →
    (∀ (r₁ r₂ : Fin S.publicStockCount) (i : Buyer),
      |B.normVal V i (S.publicStock r₁).toSet - B.normVal V i (S.publicStock r₂).toSet| ≤
        P.η * S.bVal i) ∧
    (∀ s : Fin S.numForeground,
      P.q * S.bVal (S.fgWitness s) ≤
        |B.normVal V (S.fgWitness s) (S.fgLeft s).toSet -
          B.normVal V (S.fgWitness s) (S.fgRight s).toSet| ∧
      0 < |B.normVal V (S.fgWitness s) (S.fgLeft s).toSet -
          B.normVal V (S.fgWitness s) (S.fgRight s).toSet| ∧
      ∀ (r : Fin S.publicStockCount) (i : Buyer),
        |B.normVal V i (S.publicStock r).toSet - B.normVal V i (S.fgRight s).toSet| ≤
          P.η * S.bVal i)

section StockClassificationAssembly

open Classical

/-- Pre-replacement classification record inside `𝒮 = Fin (P.panelSize + raw.promCount)`. -/
private structure PreReplResult {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {P : StockParams Buyer Title}
    (raw : RawStockTranscript P) where
  kind : StockKind
  numFg : ℕ
  fgLIdx : Fin numFg → Fin (P.panelSize + raw.promCount)
  fgRIdx : Fin numFg → Fin (P.panelSize + raw.promCount)
  fgWit : Fin numFg → Buyer
  prePool : Finset (Fin (P.panelSize + raw.promCount))

private noncomputable def mkEqualPreRepl {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {P : StockParams Buyer Title}
    (raw : RawStockTranscript P) : PreReplResult raw where
  kind := .equal
  numFg := 0
  fgLIdx := Fin.elim0
  fgRIdx := Fin.elim0
  fgWit := Fin.elim0
  prePool := raw.nearSet

private lemma comparable_flatNear_card {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {P : StockParams Buyer Title}
    (raw : RawStockTranscript P) (hComp : 60 * P.m ≤ raw.etaMatching.card) :
    P.m ≤ (raw.nearEtaPairs.map finProdFinEquiv.toEmbedding).card := by
  have h40 := raw.comparable_nearEtaPairs_card_ge hComp
  rw [Finset.card_map]
  omega

private noncomputable def mkComparablePreRepl {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {P : StockParams Buyer Title}
    (raw : RawStockTranscript P) (hComp : 60 * P.m ≤ raw.etaMatching.card) :
    PreReplResult raw :=
  let flatNear := raw.nearEtaPairs.map finProdFinEquiv.toEmbedding
  let iso := flatNear.orderIsoOfFin rfl
  let pickPair (s : Fin P.m) :=
    finProdFinEquiv.symm (iso ⟨s.val, Nat.lt_of_lt_of_le s.isLt (comparable_flatNear_card raw hComp)⟩).1
  let fgL (s : Fin P.m) := (pickPair s).1
  let fgR (s : Fin P.m) := (pickPair s).2
  let fgW (s : Fin P.m) : Buyer :=
    if h : raw.adjEta (fgL s) (fgR s) then Classical.choose h else P.r_ref
  let usedFg : Finset (Fin (P.panelSize + raw.promCount)) :=
    Finset.univ.image fgL ∪ Finset.univ.image fgR
  {
    kind := .comparable
    numFg := P.m
    fgLIdx := fgL
    fgRIdx := fgR
    fgWit := fgW
    prePool := raw.nearSet \ usedFg
  }

private noncomputable def mkFinePreRepl {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {P : StockParams Buyer Title} (raw : RawStockTranscript P) : PreReplResult raw :=
  let pIdx := raw.outlierPIdx
  let pSet := Finset.univ.image pIdx
  let nearTrimmed := (raw.nearSet \ pairEndpoints raw.etaMatching) \ pSet
  let fgW (s : Fin P.m) : Buyer :=
    if h : ∃ i : Buyer,
        P.q * raw.bVal i ≤ |raw.sVal (pIdx s) i - raw.wMedian i| ∧
        0 < |raw.sVal (pIdx s) i - raw.wMedian i| then
      Classical.choose h
    else
      P.r_ref
  let candOrig (s : Fin P.m) : Finset (Fin P.panelSize) :=
    Finset.univ.filter (fun p : Fin P.panelSize =>
      raw.origToS p ∈ nearTrimmed ∧
      P.q * raw.bVal (fgW s) ≤ |raw.sVal (pIdx s) (fgW s) - raw.origVal p (fgW s)| ∧
      0 < |raw.sVal (pIdx s) (fgW s) - raw.origVal p (fgW s)|)
  let qOrig : Fin P.m → Fin P.panelSize :=
    if hcard : ∀ s : Fin P.m, P.m ≤ (candOrig s).card then
      (greedyPick P.m candOrig hcard).1
    else
      fun s => ⟨s.val, by have := P.panelSize_eq; omega⟩
  let fgR (s : Fin P.m) := raw.origToS (qOrig s)
  let qSet := Finset.univ.image fgR
  {
    kind := .fine
    numFg := P.m
    fgLIdx := pIdx
    fgRIdx := fgR
    fgWit := fgW
    prePool := nearTrimmed \ qSet
  }

/-- Pure combinatorial pre-replacement classification of `raw : RawStockTranscript P`. -/
private noncomputable def classifyPreRepl {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {P : StockParams Buyer Title}
    (raw : RawStockTranscript P) : PreReplResult raw :=
  if _ : raw.cutoff ≤ raw.Wc.leftEnd then
    mkEqualPreRepl raw
  else if hComp : 60 * P.m ≤ raw.etaMatching.card then
    mkComparablePreRepl raw hComp
  else
    mkFinePreRepl raw

/-- Assemble `PreparedStock P` from a `PreReplResult raw`, replacing the `promCount ≤ 200 * m`
promoted local backups from `res.prePool` and selecting the `8` special slots. -/
private noncomputable def assembleFromPreRepl {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {P : StockParams Buyer Title}
    (raw : RawStockTranscript P) (res : PreReplResult raw) : PreparedStock P :=
  let preIso := res.prePool.orderIsoOfFin rfl
  let pubCount := res.prePool.card - raw.promCount
  let pubIdx (r : Fin pubCount) : Fin (P.panelSize + raw.promCount) :=
    (preIso ⟨r.val, by omega⟩).1
  let publicStock (r : Fin pubCount) : CakeSlot := raw.sSlot (pubIdx r)
  let postPoolSet : Finset (Fin (P.panelSize + raw.promCount)) := Finset.univ.image pubIdx
  let origInPub : Finset (Fin P.panelSize) :=
    Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∈ postPoolSet)
  let rawLocalBackup (jb : Title × Fin 2) : CakeSlot :=
    raw.localSlot (P.localIdxEquiv.symm jb)
  let unpromotedLocal : Finset (Title × Fin 2) :=
    Finset.univ.filter (fun jb => P.localIdxEquiv.symm jb ∉ raw.promotedSet)
  let homeBackup (jb : Title × Fin 2) : CakeSlot :=
    let l := P.localIdxEquiv.symm jb
    if h : ∃ r : Fin raw.promCount, raw.promIdx r = l then
      let r := Classical.choose h
      if hfit : pubCount + r.val < res.prePool.card then
        raw.sSlot (preIso ⟨pubCount + r.val, hfit⟩).1
      else
        raw.localSlot l
    else
      raw.localSlot l
  let getSpecial (a : ℕ) : CakeSlot :=
    if ha : a < pubCount then publicStock ⟨a, ha⟩ else raw.Wc
  {
    kind := res.kind
    Wc := raw.Wc
    cutoff := raw.cutoff
    C0 := raw.C0
    bVal := raw.bVal
    wMedian := raw.wMedian
    baseRemainder := raw.baseRemainder
    numForeground := res.numFg
    fgLeft := fun s => raw.sSlot (res.fgLIdx s)
    fgRight := fun s => raw.sSlot (res.fgRIdx s)
    fgWitness := res.fgWit
    unpromotedLocal := unpromotedLocal
    rawLocalBackup := rawLocalBackup
    homeBackup := homeBackup
    publicStockCount := pubCount
    publicStock := publicStock
    origInPublicStockCount := origInPub.card
    specialSlots := {
      W1 := getSpecial 0
      W2 := getSpecial 1
      spare1 := getSpecial 2
      spare2 := getSpecial 3
      T1 := getSpecial 4
      T2 := getSpecial 5
      anchorHost := getSpecial 6
      calHostZ := getSpecial 7
    }
  }

/-- Assemble the complete `PreparedStock P` from a `RawStockTranscript P`. -/
noncomputable def assemblePreparedStock {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {P : StockParams Buyer Title}
    (raw : RawStockTranscript P) : PreparedStock P :=
  assembleFromPreRepl raw (classifyPreRepl raw)

/-- Pre-replacement invariants established by `classifyPreRepl raw` under `RawStockValid`. -/
private structure PreReplSpec {n : ℕ} {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (P : StockParams Buyer Title) (raw : RawStockTranscript P)
    (res : PreReplResult raw) : Prop where
  hInjL : Function.Injective res.fgLIdx
  hInjR : Function.Injective res.fgRIdx
  hDisjLR : ∀ s₁ s₂ : Fin res.numFg, res.fgLIdx s₁ ≠ res.fgRIdx s₂
  hNotInPool : ∀ s : Fin res.numFg, res.fgLIdx s ∉ res.prePool ∧ res.fgRIdx s ∉ res.prePool
  hOrigInPre : 858 * P.m + 100 ≤
    (Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∈ res.prePool)).card
  hPoolNearE0 : ∀ u ∈ res.prePool, ∀ i : Buyer,
    |B.normVal V i (raw.sSlot u).toSet - raw.wMedian i| ≤ P.e0 res.kind * raw.bVal i
  hUnprom4E0 : ∀ (l : Fin (2 * P.k)), l ∉ raw.promotedSet → ∀ i ∈ P.locAud l,
    |B.normVal V i (raw.localSlot l).toSet - raw.wMedian i| ≤ 4 * P.e0 res.kind * raw.bVal i
  hEqual : res.kind = .equal →
    raw.cutoff = raw.Wc.leftEnd ∧ raw.C0.toSet = ∅ ∧ res.numFg = 0 ∧
    (∀ u ∈ res.prePool, ∀ i : Buyer, B.normVal V i (raw.sSlot u).toSet = raw.wMedian i)
  hNonempty : res.kind ≠ .equal →
    raw.Wc.leftEnd < raw.cutoff ∧ raw.C0.toSet.Nonempty ∧ res.numFg = P.m ∧
    (∃ i_att : Buyer, 0 < raw.bVal i_att ∧ raw.bVal i_att ≤ 2 * P.δ_raw / P.q)
  hComp : res.kind = .comparable →
    ∀ s : Fin res.numFg,
      (∀ i : Buyer,
        |B.normVal V i (raw.sSlot (res.fgLIdx s)).toSet - raw.wMedian i| ≤ P.q * raw.bVal i ∧
        |B.normVal V i (raw.sSlot (res.fgRIdx s)).toSet - raw.wMedian i| ≤ P.q * raw.bVal i) ∧
      P.η * raw.bVal (res.fgWit s) ≤
        |B.normVal V (res.fgWit s) (raw.sSlot (res.fgLIdx s)).toSet -
          B.normVal V (res.fgWit s) (raw.sSlot (res.fgRIdx s)).toSet| ∧
      0 < |B.normVal V (res.fgWit s) (raw.sSlot (res.fgLIdx s)).toSet -
          B.normVal V (res.fgWit s) (raw.sSlot (res.fgRIdx s)).toSet|
  hFine : res.kind = .fine →
    (∀ u₁ ∈ res.prePool, ∀ u₂ ∈ res.prePool, ∀ i : Buyer,
      |B.normVal V i (raw.sSlot u₁).toSet - B.normVal V i (raw.sSlot u₂).toSet| ≤
        P.η * raw.bVal i) ∧
    (∀ s : Fin res.numFg,
      P.q * raw.bVal (res.fgWit s) ≤
        |B.normVal V (res.fgWit s) (raw.sSlot (res.fgLIdx s)).toSet -
          B.normVal V (res.fgWit s) (raw.sSlot (res.fgRIdx s)).toSet| ∧
      0 < |B.normVal V (res.fgWit s) (raw.sSlot (res.fgLIdx s)).toSet -
          B.normVal V (res.fgWit s) (raw.sSlot (res.fgRIdx s)).toSet| ∧
      ∀ u ∈ res.prePool, ∀ i : Buyer,
        |B.normVal V i (raw.sSlot u).toSet - B.normVal V i (raw.sSlot (res.fgRIdx s)).toSet| ≤
          P.η * raw.bVal i)

/-- Helper bounding the remaining original-panel slots in `𝒮 \ Bad`. -/
private lemma card_orig_outside_bad {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype Title] [DecidableEq Title] {P : StockParams Buyer Title}
    (raw : RawStockTranscript P)
    (Bad : Finset (Fin (P.panelSize + raw.promCount))) :
    P.panelSize - Bad.card ≤
      (Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∉ Bad)).card := by
  let hit := Finset.univ.filter (fun p : Fin P.panelSize => ¬ (raw.origToS p ∉ Bad))
  have hpart : (Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∉ Bad)).card +
      hit.card = P.panelSize := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_fin]
  have hhit : hit.card ≤ Bad.card := by
    have hsub : hit.image raw.origToS ⊆ Bad := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
      have h1 := (Finset.mem_filter.mp hp).2
      simpa using h1
    rw [← Finset.card_image_of_injective _ raw.origToS_injective]
    exact Finset.card_le_card hsub
  omega

private lemma classifyPreRepl_spec {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {B : EntranceBank n Buyer} {V : Fin n → CakeValuation}
    {P : StockParams Buyer Title} {raw : RawStockTranscript P}
    (hRaw : RawStockValid B V P raw) :
    PreReplSpec B V P raw (classifyPreRepl raw) := by
  unfold classifyPreRepl
  split_ifs with hEmpty hComp
  · -- Case 1: Equal stock (`cutoff = Wc.leftEnd`)
    dsimp [mkEqualPreRepl]
    have hcut_eq : raw.cutoff = raw.Wc.leftEnd :=
      le_antisymm hEmpty hRaw.cutoff_bounds.1
    have hC0_emp : raw.C0.toSet = ∅ := hRaw.C0_empty_iff.mpr hcut_eq
    have hb0 : ∀ i : Buyer, raw.bVal i = 0 := by
      intro i; rw [hRaw.hbVal i, hC0_emp, B.normVal_empty]
    have horig_ge : 858 * P.m + 100 ≤
        (Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∈ raw.nearSet)).card := by
      have h1 := card_orig_outside_bad raw raw.lateSet
      have heq : (Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∉ raw.lateSet)) =
          (Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∈ raw.nearSet)) := by
        ext p; simp [raw.mem_nearSet_iff_not_mem_lateSet]
      rw [heq] at h1
      have hlate := raw.card_lateSet_le
      have hp := P.panelSize_eq
      omega
    refine {
      hInjL := fun a => Fin.elim0 a
      hInjR := fun a => Fin.elim0 a
      hDisjLR := fun a => Fin.elim0 a
      hNotInPool := fun a => Fin.elim0 a
      hOrigInPre := horig_ge
      hPoolNearE0 := fun u hu i => by
        have heq := hRaw.equal_stock_near_val_eq hC0_emp hu i
        simp [StockParams.e0, heq]
      hUnprom4E0 := fun l hl i hi => by
        have hl4q : l ∉ raw.prom4qSet := fun h => hl (Finset.mem_union_left _ h)
        have hle := hRaw.unpromoted_local_le_4q hl4q hi
        rw [hb0 i, mul_zero] at hle
        simp only [StockParams.e0, mul_zero, zero_mul]
        exact hle
      hEqual := fun _ => ⟨hcut_eq, hC0_emp, rfl,
        fun u hu i => hRaw.equal_stock_near_val_eq hC0_emp hu i⟩
      hNonempty := fun hne => absurd rfl hne
      hComp := fun h => nomatch h
      hFine := fun h => nomatch h
    }
  · -- Case 2: Comparable stock
    unfold mkComparablePreRepl
    dsimp only
    have hcut_gt : raw.Wc.leftEnd < raw.cutoff := not_le.mp hEmpty
    have hC0_ne : raw.C0.toSet.Nonempty := hRaw.C0_nonempty_iff.mpr hcut_gt
    let flatNear := raw.nearEtaPairs.map finProdFinEquiv.toEmbedding
    let iso := flatNear.orderIsoOfFin rfl
    let pickPair (s : Fin P.m) :=
      finProdFinEquiv.symm (iso ⟨s.val, Nat.lt_of_lt_of_le s.isLt (comparable_flatNear_card raw hComp)⟩).1
    have hpick_inj : Function.Injective pickPair := by
      intro s₁ s₂ heq
      have h1 := finProdFinEquiv.symm.injective heq
      have h2 := iso.injective (Subtype.ext h1)
      exact Fin.ext (Fin.mk.inj h2)
    have hpick_mem : ∀ s : Fin P.m, pickPair s ∈ raw.nearEtaPairs := by
      intro s
      have hmem := (iso ⟨s.val, Nat.lt_of_lt_of_le s.isLt (comparable_flatNear_card raw hComp)⟩).2
      rcases Finset.mem_map.mp hmem with ⟨e, he, heq⟩
      have hs : pickPair s = e := by
        dsimp [pickPair]
        rw [← heq]
        exact finProdFinEquiv.symm_apply_apply e
      rwa [hs]
    have hvalid_eta := (maxDisjointPairMatching_spec raw.adjEta).1
    have hpick_in_eta : ∀ s : Fin P.m, pickPair s ∈ raw.etaMatching :=
      fun s => (Finset.mem_filter.mp (hpick_mem s)).1
    let fgL (s : Fin P.m) := (pickPair s).1
    let fgR (s : Fin P.m) := (pickPair s).2
    let fgW (s : Fin P.m) : Buyer :=
      if h : raw.adjEta (fgL s) (fgR s) then Classical.choose h else P.r_ref
    let usedFg : Finset (Fin (P.panelSize + raw.promCount)) :=
      Finset.univ.image fgL ∪ Finset.univ.image fgR
    have hInjL : Function.Injective fgL := by
      intro s₁ s₂ heq
      by_contra hne
      have hp_ne : pickPair s₁ ≠ pickPair s₂ := fun h => hne (hpick_inj h)
      have hdisj := hvalid_eta.2 _ (hpick_in_eta s₁) _ (hpick_in_eta s₂) hp_ne
      have hm1 : fgL s₁ ∈ ({(pickPair s₁).1, (pickPair s₁).2} : Finset _) := by simp [fgL]
      have hm2 : fgL s₁ ∈ ({(pickPair s₂).1, (pickPair s₂).2} : Finset _) := by
        rw [heq]; simp [fgL]
      exact Finset.disjoint_left.mp hdisj hm1 hm2
    have hInjR : Function.Injective fgR := by
      intro s₁ s₂ heq
      by_contra hne
      have hp_ne : pickPair s₁ ≠ pickPair s₂ := fun h => hne (hpick_inj h)
      have hdisj := hvalid_eta.2 _ (hpick_in_eta s₁) _ (hpick_in_eta s₂) hp_ne
      have hm1 : fgR s₁ ∈ ({(pickPair s₁).1, (pickPair s₁).2} : Finset _) := by simp [fgR]
      have hm2 : fgR s₁ ∈ ({(pickPair s₂).1, (pickPair s₂).2} : Finset _) := by
        rw [heq]; simp [fgR]
      exact Finset.disjoint_left.mp hdisj hm1 hm2
    have hDisjLR : ∀ s₁ s₂ : Fin P.m, fgL s₁ ≠ fgR s₂ := by
      intro s₁ s₂ heq
      by_cases hs : s₁ = s₂
      · subst hs
        exact (hvalid_eta.1 _ (hpick_in_eta s₁)).1.ne heq
      · have hp_ne : pickPair s₁ ≠ pickPair s₂ := fun h => hs (hpick_inj h)
        have hdisj := hvalid_eta.2 _ (hpick_in_eta s₁) _ (hpick_in_eta s₂) hp_ne
        have hm1 : fgL s₁ ∈ ({(pickPair s₁).1, (pickPair s₁).2} : Finset _) := by simp [fgL]
        have hm2 : fgL s₁ ∈ ({(pickPair s₂).1, (pickPair s₂).2} : Finset _) := by
          rw [heq]; simp [fgR]
        exact Finset.disjoint_left.mp hdisj hm1 hm2
    have horig_ge : 858 * P.m + 100 ≤
        (Finset.univ.filter (fun p : Fin P.panelSize =>
          raw.origToS p ∈ raw.nearSet \ usedFg)).card := by
      let Bad := raw.lateSet ∪ usedFg
      have h1 := card_orig_outside_bad raw Bad
      have heq : (Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∉ Bad)) =
          (Finset.univ.filter (fun p : Fin P.panelSize =>
            raw.origToS p ∈ raw.nearSet \ usedFg)) := by
        ext p
        simp [Bad, Finset.mem_sdiff, raw.mem_nearSet_iff_not_mem_lateSet, not_or]
      rw [heq] at h1
      have hused_le : usedFg.card ≤ 2 * P.m := by
        calc usedFg.card ≤ (Finset.univ.image fgL).card + (Finset.univ.image fgR).card :=
              Finset.card_union_le _ _
          _ ≤ P.m + P.m := Nat.add_le_add
              (Finset.card_image_le.trans (by simp))
              (Finset.card_image_le.trans (by simp))
          _ = 2 * P.m := by omega
      have hBad_le : Bad.card ≤ 22 * P.m := by
        have hu : Bad.card ≤ raw.lateSet.card + usedFg.card := Finset.card_union_le _ _
        have hlate := raw.card_lateSet_le
        omega
      have hp := P.panelSize_eq
      omega
    refine {
      hInjL := hInjL
      hInjR := hInjR
      hDisjLR := hDisjLR
      hNotInPool := fun s => by
        constructor
        · intro hm
          exact (Finset.mem_sdiff.mp hm).2
            (Finset.mem_union_left _ (Finset.mem_image_of_mem fgL (Finset.mem_univ s)))
        · intro hm
          exact (Finset.mem_sdiff.mp hm).2
            (Finset.mem_union_right _ (Finset.mem_image_of_mem fgR (Finset.mem_univ s)))
      hOrigInPre := horig_ge
      hPoolNearE0 := fun u hu i => by
        simp only [StockParams.e0]
        exact hRaw.near_slot_deviation_le (Finset.mem_sdiff.mp hu).1 i
      hUnprom4E0 := fun l hl i hi => by
        simp only [StockParams.e0]
        exact hRaw.unpromoted_local_le_4q (fun h => hl (Finset.mem_union_left _ h)) hi
      hEqual := fun h => nomatch h
      hNonempty := fun _ => ⟨hcut_gt, hC0_ne, rfl, hRaw.nonempty_cutoff_attainer hC0_ne⟩
      hComp := fun _ s => by
        have hmem_near := (Finset.mem_filter.mp (hpick_mem s)).2
        have hL_near : fgL s ∈ raw.nearSet :=
          (raw.mem_nearSet_iff_not_mem_lateSet _).mpr hmem_near.1
        have hR_near : fgR s ∈ raw.nearSet :=
          (raw.mem_nearSet_iff_not_mem_lateSet _).mpr hmem_near.2
        have hadj : raw.adjEta (fgL s) (fgR s) := (hvalid_eta.1 _ (hpick_in_eta s)).2
        have hw_eq : fgW s = Classical.choose hadj := by
          dsimp only [fgW]; split_ifs
          rfl
        obtain ⟨hge, hpos⟩ := Classical.choose_spec hadj
        rw [hRaw.sVal_eq_normVal (fgL s), hRaw.sVal_eq_normVal (fgR s)] at hge hpos
        refine ⟨fun i => ⟨hRaw.near_slot_deviation_le hL_near i,
          hRaw.near_slot_deviation_le hR_near i⟩, ?_, ?_⟩
        · change P.η * raw.bVal (fgW s) ≤
            |B.normVal V (fgW s) (raw.sSlot (fgL s)).toSet -
              B.normVal V (fgW s) (raw.sSlot (fgR s)).toSet|
          rwa [hw_eq]
        · change 0 < |B.normVal V (fgW s) (raw.sSlot (fgL s)).toSet -
            B.normVal V (fgW s) (raw.sSlot (fgR s)).toSet|
          rwa [hw_eq]
      hFine := fun h => nomatch h
    }
  · -- Case 3: Fine stock
    unfold mkFinePreRepl
    dsimp only
    have hcut_gt : raw.Wc.leftEnd < raw.cutoff := not_le.mp hEmpty
    have hC0_ne : raw.C0.toSet.Nonempty := hRaw.C0_nonempty_iff.mpr hcut_gt
    have hFineLt : raw.etaMatching.card < 60 * P.m := not_le.mp hComp
    let pIdx := raw.outlierPIdx
    let pSet := Finset.univ.image pIdx
    let nearTrimmed := (raw.nearSet \ pairEndpoints raw.etaMatching) \ pSet
    let fgW (s : Fin P.m) : Buyer :=
      if h : ∃ i : Buyer,
          P.q * raw.bVal i ≤ |raw.sVal (pIdx s) i - raw.wMedian i| ∧
          0 < |raw.sVal (pIdx s) i - raw.wMedian i| then
        Classical.choose h
      else
        P.r_ref
    have hfgW_spec : ∀ s : Fin P.m,
        P.q * raw.bVal (fgW s) ≤ |raw.sVal (pIdx s) (fgW s) - raw.wMedian (fgW s)| ∧
        0 < |raw.sVal (pIdx s) (fgW s) - raw.wMedian (fgW s)| := by
      intro s
      have hge_cut : raw.cutoff ≤ raw.xMark (pIdx s) :=
        cutoffOrderStat_le_pickAtOrPastCutoff raw.hCutoffBound (by omega) raw.xMark s
      obtain ⟨i₀, h1, h2⟩ := hRaw.atOrPastCutoff_witness hC0_ne hge_cut
      rw [← hRaw.sVal_eq_normVal (pIdx s) i₀] at h1 h2
      have hex : ∃ i : Buyer,
          P.q * raw.bVal i ≤ |raw.sVal (pIdx s) i - raw.wMedian i| ∧
          0 < |raw.sVal (pIdx s) i - raw.wMedian i| := ⟨i₀, h1, h2⟩
      have hw_eq : fgW s = Classical.choose hex := by
        dsimp only [fgW]; simp only [hex, ↓reduceDIte]
      rw [hw_eq]
      exact Classical.choose_spec hex
    let candOrig (s : Fin P.m) : Finset (Fin P.panelSize) :=
      Finset.univ.filter (fun p : Fin P.panelSize =>
        raw.origToS p ∈ nearTrimmed ∧
        P.q * raw.bVal (fgW s) ≤ |raw.sVal (pIdx s) (fgW s) - raw.origVal p (fgW s)| ∧
        0 < |raw.sVal (pIdx s) (fgW s) - raw.origVal p (fgW s)|)
    have hEndCard : (pairEndpoints raw.etaMatching).card = 2 * raw.etaMatching.card :=
      card_pairEndpoints (maxDisjointPairMatching_spec raw.adjEta).1
    have hcand_ge : ∀ s : Fin P.m, P.m ≤ (candOrig s).card := by
      intro s
      obtain ⟨hdev1, hdev2⟩ := hfgW_spec s
      let Side := Finset.univ.filter (fun p : Fin P.panelSize =>
        P.q * raw.bVal (fgW s) ≤ |raw.sVal (pIdx s) (fgW s) - raw.origVal p (fgW s)| ∧
        0 < |raw.sVal (pIdx s) (fgW s) - raw.origVal p (fgW s)|)
      have hSide : P.panelHalf ≤ Side.card :=
        card_opposite_weak_side (RawStockTranscript.panelHalf_pos P)
          (fun p => raw.origVal p (fgW s)) hdev1 hdev2
      let BadS := raw.lateSet ∪ pairEndpoints raw.etaMatching ∪ pSet
      have hBadS_le : BadS.card ≤ 141 * P.m := by
        have hu1 : BadS.card ≤ (raw.lateSet ∪ pairEndpoints raw.etaMatching).card + pSet.card :=
          Finset.card_union_le _ _
        have hu2 : (raw.lateSet ∪ pairEndpoints raw.etaMatching).card ≤
            raw.lateSet.card + (pairEndpoints raw.etaMatching).card :=
          Finset.card_union_le _ _
        have hp_le : pSet.card ≤ P.m := Finset.card_image_le.trans (by simp)
        have hlate := raw.card_lateSet_le
        omega
      let BadOrig := Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∈ BadS)
      have hBadOrig_le : BadOrig.card ≤ BadS.card := by
        have hsub : BadOrig.image raw.origToS ⊆ BadS := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
          exact (Finset.mem_filter.mp hp).2
        rw [← Finset.card_image_of_injective _ raw.origToS_injective]
        exact Finset.card_le_card hsub
      have hsub : Side \ BadOrig ⊆ candOrig s := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpSide, hpNotBad⟩
        have hs_prop := (Finset.mem_filter.mp hpSide).2
        simp only [BadOrig, BadS, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, not_or] at hpNotBad
        rcases hpNotBad with ⟨⟨hnotLate, hnotMatch⟩, hnotP⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hs_prop.1, hs_prop.2⟩
        simp only [nearTrimmed, Finset.mem_sdiff]
        exact ⟨⟨(raw.mem_nearSet_iff_not_mem_lateSet _).mpr hnotLate, hnotMatch⟩, hnotP⟩
      have hsdiff := Finset.le_card_sdiff BadOrig Side
      have hc := Finset.card_le_card hsub
      unfold StockParams.panelHalf at hSide
      omega
    let qOrig : Fin P.m → Fin P.panelSize :=
      if hcard : ∀ s : Fin P.m, P.m ≤ (candOrig s).card then
        (greedyPick P.m candOrig hcard).1
      else
        fun s => ⟨s.val, by have := P.panelSize_eq; omega⟩
    have hqOrig_eq : qOrig = (greedyPick P.m candOrig hcand_ge).1 := by
      dsimp only [qOrig]
      split_ifs
      rfl
    have hqOrig_inj : Function.Injective qOrig := by
      rw [hqOrig_eq]; exact (greedyPick P.m candOrig hcand_ge).2.1
    have hqOrig_mem : ∀ s : Fin P.m, qOrig s ∈ candOrig s := by
      rw [hqOrig_eq]; exact (greedyPick P.m candOrig hcand_ge).2.2
    let fgR (s : Fin P.m) := raw.origToS (qOrig s)
    let qSet := Finset.univ.image fgR
    have hInjR : Function.Injective fgR :=
      raw.origToS_injective.comp hqOrig_inj
    have hfgR_trimmed : ∀ s : Fin P.m, fgR s ∈ nearTrimmed :=
      fun s => (Finset.mem_filter.mp (hqOrig_mem s)).2.1
    have hDisjLR : ∀ s₁ s₂ : Fin P.m, pIdx s₁ ≠ fgR s₂ := by
      intro s₁ s₂ heq
      have htrimmed := hfgR_trimmed s₂
      rw [← heq] at htrimmed
      exact (Finset.mem_sdiff.mp htrimmed).2
        (Finset.mem_image_of_mem pIdx (Finset.mem_univ s₁))
    have hTrimmedDiam : ∀ u₁ ∈ nearTrimmed, ∀ u₂ ∈ nearTrimmed, ∀ i : Buyer,
        |B.normVal V i (raw.sSlot u₁).toSet - B.normVal V i (raw.sSlot u₂).toSet| ≤
          P.η * raw.bVal i := by
      intro u₁ hu₁ u₂ hu₂ i
      by_cases huv : u₁ = u₂
      · subst huv
        rw [sub_self, abs_zero]
        exact mul_nonneg P.hη_pos.le (hRaw.bVal_nonneg i)
      · have hnot1 : u₁ ∉ pairEndpoints raw.etaMatching :=
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₁).1).2
        have hnot2 : u₂ ∉ pairEndpoints raw.etaMatching :=
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₂).1).2
        have hnot_adj := not_adj_outside_maxDisjointPairMatching raw.adjEta_symm huv hnot1 hnot2
        by_contra hgt
        have hgt' : P.η * raw.bVal i <
            |B.normVal V i (raw.sSlot u₁).toSet - B.normVal V i (raw.sSlot u₂).toSet| :=
          not_le.mp hgt
        rw [← hRaw.sVal_eq_normVal u₁ i, ← hRaw.sVal_eq_normVal u₂ i] at hgt'
        have hnn : 0 ≤ P.η * raw.bVal i := mul_nonneg P.hη_pos.le (hRaw.bVal_nonneg i)
        exact hnot_adj ⟨i, hgt'.le, hnn.trans_lt hgt'⟩
    have horig_ge : 858 * P.m + 100 ≤
        (Finset.univ.filter (fun p : Fin P.panelSize =>
          raw.origToS p ∈ nearTrimmed \ qSet)).card := by
      let Bad := raw.lateSet ∪ pairEndpoints raw.etaMatching ∪ pSet ∪ qSet
      have h1 := card_orig_outside_bad raw Bad
      have heq : (Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∉ Bad)) =
          (Finset.univ.filter (fun p : Fin P.panelSize =>
            raw.origToS p ∈ nearTrimmed \ qSet)) := by
        ext p
        simp only [Bad, nearTrimmed, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_sdiff, raw.mem_nearSet_iff_not_mem_lateSet, not_or]
      rw [heq] at h1
      have hp_le : pSet.card ≤ P.m := Finset.card_image_le.trans (by simp)
      have hq_le : qSet.card ≤ P.m := Finset.card_image_le.trans (by simp)
      have hBad_le : Bad.card ≤ 142 * P.m := by
        have hu1 : Bad.card ≤
            (raw.lateSet ∪ pairEndpoints raw.etaMatching ∪ pSet).card + qSet.card :=
          Finset.card_union_le _ _
        have hu2 : (raw.lateSet ∪ pairEndpoints raw.etaMatching ∪ pSet).card ≤
            (raw.lateSet ∪ pairEndpoints raw.etaMatching).card + pSet.card :=
          Finset.card_union_le _ _
        have hu3 : (raw.lateSet ∪ pairEndpoints raw.etaMatching).card ≤
            raw.lateSet.card + (pairEndpoints raw.etaMatching).card :=
          Finset.card_union_le _ _
        have hlate := raw.card_lateSet_le
        omega
      have hp := P.panelSize_eq
      omega
    have hPoolEta : ∀ u ∈ nearTrimmed \ qSet, ∀ i : Buyer,
        |B.normVal V i (raw.sSlot u).toSet - raw.wMedian i| ≤ P.η * raw.bVal i := by
      intro u hu i
      let Eorig : Finset (Fin P.panelSize) := Finset.univ.filter (fun p : Fin P.panelSize =>
        raw.origToS p ∈ nearTrimmed \ qSet)
      have hEorig_ge : 858 * P.m + 100 ≤ Eorig.card := horig_ge
      have hEgt : P.panelHalf < Eorig.card := by
        have hm1 := P.hm1
        unfold StockParams.panelHalf
        omega
      obtain ⟨⟨p₁, hp₁E, hp₁_le⟩, ⟨p₂, hp₂E, hp₂_ge⟩⟩ :=
        exists_le_and_ge_evenMedian_of_card_gt (RawStockTranscript.panelHalf_pos P)
          (fun p => raw.origVal p i) Eorig hEgt
      let q₁ : Fin P.panelSize := p₁
      let q₂ : Fin P.panelSize := p₂
      have hq₁E : q₁ ∈ Eorig := hp₁E
      have hq₂E : q₂ ∈ Eorig := hp₂E
      dsimp only [Eorig] at hq₁E hq₂E
      rw [Finset.mem_filter] at hq₁E hq₂E
      have hp₁_tr : raw.origToS q₁ ∈ nearTrimmed := (Finset.mem_sdiff.mp hq₁E.2).1
      have hp₂_tr : raw.origToS q₂ ∈ nearTrimmed := (Finset.mem_sdiff.mp hq₂E.2).1
      have hu_tr : u ∈ nearTrimmed := (Finset.mem_sdiff.mp hu).1
      have hd1 := hTrimmedDiam u hu_tr (raw.origToS q₁) hp₁_tr i
      have hd2 := hTrimmedDiam u hu_tr (raw.origToS q₂) hp₂_tr i
      rw [raw.sSlot_origToS q₁, ← hRaw.hOrigVal q₁ i] at hd1
      rw [raw.sSlot_origToS q₂, ← hRaw.hOrigVal q₂ i] at hd2
      have habs1 := abs_le.mp hd1
      have habs2 := abs_le.mp hd2
      change raw.origVal p₁ i ≤ raw.wMedian i at hp₁_le
      change raw.wMedian i ≤ raw.origVal p₂ i at hp₂_ge
      rw [abs_le]
      constructor <;> linarith
    refine {
      hInjL := raw.outlierPIdx_injective
      hInjR := hInjR
      hDisjLR := hDisjLR
      hNotInPool := fun s => by
        constructor
        · intro hm
          have htr := (Finset.mem_sdiff.mp hm).1
          exact (Finset.mem_sdiff.mp htr).2
            (Finset.mem_image_of_mem pIdx (Finset.mem_univ s))
        · intro hm
          exact (Finset.mem_sdiff.mp hm).2
            (Finset.mem_image_of_mem fgR (Finset.mem_univ s))
      hOrigInPre := horig_ge
      hPoolNearE0 := fun u hu i => by
        simp only [StockParams.e0]
        exact hPoolEta u hu i
      hUnprom4E0 := fun l hl i hi => by
        simp only [StockParams.e0]
        exact hRaw.unpromoted_local_le_4eta hFineLt (fun h => hl (Finset.mem_union_right _ h)) hi
      hEqual := fun h => nomatch h
      hNonempty := fun _ => ⟨hcut_gt, hC0_ne, rfl, hRaw.nonempty_cutoff_attainer hC0_ne⟩
      hComp := fun h => nomatch h
      hFine := fun _ => by
        refine ⟨fun u₁ hu₁ u₂ hu₂ i =>
          hTrimmedDiam u₁ (Finset.mem_sdiff.mp hu₁).1 u₂ (Finset.mem_sdiff.mp hu₂).1 i, ?_⟩
        intro s
        have hmem_cand := (Finset.mem_filter.mp (hqOrig_mem s)).2
        have hge := hmem_cand.2.1
        have hpos := hmem_cand.2.2
        rw [hRaw.sVal_eq_normVal (pIdx s) (fgW s), hRaw.hOrigVal (qOrig s) (fgW s),
          ← raw.sSlot_origToS (qOrig s)] at hge hpos
        refine ⟨hge, hpos, fun u hu i =>
          hTrimmedDiam u (Finset.mem_sdiff.mp hu).1 (fgR s) (hfgR_trimmed s) i⟩
    }

private lemma assembleFromPreRepl_valid {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {B : EntranceBank n Buyer} {V : Fin n → CakeValuation}
    {P : StockParams Buyer Title} {raw : RawStockTranscript P}
    (hRaw : RawStockValid B V P raw) (res : PreReplResult raw)
    (hPre : PreReplSpec B V P raw res) :
    PreparedStockValid B V P (assembleFromPreRepl raw res) := by
  unfold assembleFromPreRepl
  dsimp only
  let preIso := res.prePool.orderIsoOfFin rfl
  let pubCount := res.prePool.card - raw.promCount
  let pubIdx (r : Fin pubCount) : Fin (P.panelSize + raw.promCount) :=
    (preIso ⟨r.val, by omega⟩).1
  let postPoolSet : Finset (Fin (P.panelSize + raw.promCount)) := Finset.univ.image pubIdx
  let origInPub : Finset (Fin P.panelSize) :=
    Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∈ postPoolSet)
  let rawLocalBackup (jb : Title × Fin 2) : CakeSlot :=
    raw.localSlot (P.localIdxEquiv.symm jb)
  let unpromotedLocal : Finset (Title × Fin 2) :=
    Finset.univ.filter (fun jb => P.localIdxEquiv.symm jb ∉ raw.promotedSet)
  let homeBackup (jb : Title × Fin 2) : CakeSlot :=
    let l := P.localIdxEquiv.symm jb
    if h : ∃ r : Fin raw.promCount, raw.promIdx r = l then
      let r := Classical.choose h
      if hfit : pubCount + r.val < res.prePool.card then
        raw.sSlot (preIso ⟨pubCount + r.val, hfit⟩).1
      else
        raw.localSlot l
    else
      raw.localSlot l
  let origInPre := Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∈ res.prePool)
  have horigPre_le_pre : origInPre.card ≤ res.prePool.card := by
    have hsub : origInPre.image raw.origToS ⊆ res.prePool := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2
    rw [← Finset.card_image_of_injective _ raw.origToS_injective]
    exact Finset.card_le_card hsub
  have hprom_le : raw.promCount ≤ 200 * P.m := hRaw.promCount_le
  have hpre_card_ge : 858 * P.m + 100 ≤ res.prePool.card :=
    hPre.hOrigInPre.trans horigPre_le_pre
  have hpubCount_ge : 658 * P.m + 100 ≤ pubCount := by
    dsimp [pubCount]; omega
  have h8_le : 8 ≤ pubCount := by
    have := P.hm1; omega
  have hpubIdx_inj : Function.Injective pubIdx := by
    intro r₁ r₂ heq
    have h1 := preIso.injective (Subtype.ext heq)
    exact Fin.ext (Fin.mk.inj h1)
  have hpubIdx_mem : ∀ r : Fin pubCount, pubIdx r ∈ res.prePool :=
    fun r => (preIso ⟨r.val, by omega⟩).2
  have hpost_sub : postPoolSet ⊆ res.prePool := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact hpubIdx_mem r
  have hpost_card : postPoolSet.card = pubCount := by
    unfold postPoolSet
    rw [Finset.card_image_of_injective _ hpubIdx_inj, Finset.card_fin]
  have hrepl_sdiff_card : (res.prePool \ postPoolSet).card = raw.promCount := by
    rw [Finset.card_sdiff_of_subset hpost_sub, hpost_card]
    dsimp [pubCount]; omega
  have horigInPub_ge : 500 * P.m + 50 ≤ origInPub.card := by
    have hsub : origInPre \ origInPub ⊆
        Finset.univ.filter (fun p : Fin P.panelSize => raw.origToS p ∈ res.prePool \ postPoolSet) := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
      simp only [origInPre, origInPub, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hp1, hp2⟩⟩
    have hlost_le : (Finset.univ.filter (fun p : Fin P.panelSize =>
        raw.origToS p ∈ res.prePool \ postPoolSet)).card ≤ (res.prePool \ postPoolSet).card := by
      have hsub2 : (Finset.univ.filter (fun p : Fin P.panelSize =>
          raw.origToS p ∈ res.prePool \ postPoolSet)).image raw.origToS ⊆
            res.prePool \ postPoolSet := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp hp).2
      rw [← Finset.card_image_of_injective _ raw.origToS_injective]
      exact Finset.card_le_card hsub2
    have hlost_orig : (origInPre \ origInPub).card ≤ raw.promCount :=
      (Finset.card_le_card hsub).trans (hlost_le.trans hrepl_sdiff_card.le)
    have hsdiff := Finset.le_card_sdiff origInPub origInPre
    have hpre_orig : 858 * P.m + 100 ≤ origInPre.card := hPre.hOrigInPre
    have hm1 := P.hm1
    omega
  have horigLePub : origInPub.card ≤ pubCount := by
    have hsub : origInPub.image raw.origToS ⊆ postPoolSet := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2
    rw [← hpost_card, ← Finset.card_image_of_injective _ raw.origToS_injective]
    exact Finset.card_le_card hsub
  let homeAllIdx (jb : Title × Fin 2) : Fin P.totalCutCount :=
    let l := P.localIdxEquiv.symm jb
    if h : ∃ r : Fin raw.promCount, raw.promIdx r = l then
      let r := Classical.choose h
      raw.sToAllIdx (preIso ⟨pubCount + r.val, by dsimp [pubCount]; omega⟩).1
    else
      ⟨P.panelSize + 1 + l.val, by unfold StockParams.totalCutCount; omega⟩
  have hHomeSlot_eq : ∀ jb : Title × Fin 2, homeBackup jb = raw.allSlots (homeAllIdx jb) := by
    intro jb
    dsimp only [homeBackup, homeAllIdx]
    split_ifs with h hfit
    · exact raw.sSlot_eq_allSlots _
    · exfalso
      let r := Classical.choose h
      have : pubCount + r.val < res.prePool.card := by dsimp [pubCount]; omega
      exact hfit this
    · rfl
  have hUnprom_iff : ∀ jb : Title × Fin 2,
      jb ∈ unpromotedLocal ↔ ¬ ∃ r : Fin raw.promCount, raw.promIdx r = P.localIdxEquiv.symm jb := by
    intro jb
    simp only [unpromotedLocal, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro hnot ⟨r, hr⟩
      exact hnot (hr ▸ hRaw.hPromMem r)
    · intro hno hmem
      exact hno (hRaw.hPromSurj _ hmem)
  have hsToAll_ne_Wc : ∀ v : Fin (P.panelSize + raw.promCount),
      raw.sToAllIdx v ≠ ⟨P.panelSize, by unfold StockParams.totalCutCount; omega⟩ := by
    intro v heq
    unfold RawStockTranscript.sToAllIdx at heq
    split_ifs at heq with hv
    · have h1 := Fin.mk.inj heq; omega
    · have h1 := Fin.mk.inj heq; omega
  have hsToAll_ne_unprom : ∀ (v : Fin (P.panelSize + raw.promCount)) (l : Fin (2 * P.k)),
      (¬ ∃ r : Fin raw.promCount, raw.promIdx r = l) →
      raw.sToAllIdx v ≠ ⟨P.panelSize + 1 + l.val, by unfold StockParams.totalCutCount; omega⟩ := by
    intro v l hno heq
    unfold RawStockTranscript.sToAllIdx at heq
    split_ifs at heq with hv
    · have h1 := Fin.mk.inj heq; omega
    · have h1 := Fin.mk.inj heq
      have hl_eq : raw.promIdx ⟨v.val - P.panelSize, by omega⟩ = l := Fin.ext (by omega)
      exact hno ⟨⟨v.val - P.panelSize, by omega⟩, hl_eq⟩
  have hhomeAllIdx_ne_Wc : ∀ jb : Title × Fin 2,
      homeAllIdx jb ≠ ⟨P.panelSize, by unfold StockParams.totalCutCount; omega⟩ := by
    intro jb
    dsimp only [homeAllIdx]
    split_ifs with h
    · exact hsToAll_ne_Wc _
    · intro heq; have h1 := Fin.mk.inj heq; omega
  have hhomeAllIdx_inj : Function.Injective homeAllIdx := by
    intro jb₁ jb₂ heq
    dsimp only [homeAllIdx] at heq
    split_ifs at heq with h1 h2 h2
    · have hs := hRaw.sToAllIdx_injective heq
      have hi := Fin.mk.inj (preIso.injective (Subtype.ext hs))
      let r₁ := Classical.choose h1
      let r₂ := Classical.choose h2
      have hr : r₁ = r₂ := Fin.ext (by change pubCount + r₁.val = pubCount + r₂.val at hi; omega)
      have hl1 := Classical.choose_spec h1
      have hl2 := Classical.choose_spec h2
      exact P.localIdxEquiv.symm.injective (hl1.symm.trans ((congrArg raw.promIdx hr).trans hl2))
    · exfalso
      exact hsToAll_ne_unprom _ _ h2 heq
    · exfalso
      exact hsToAll_ne_unprom _ _ h1 heq.symm
    · have h1' := Fin.mk.inj heq
      exact P.localIdxEquiv.symm.injective (Fin.ext (by omega))
  have hpub_ne_home : ∀ (r : Fin pubCount) (jb : Title × Fin 2),
      raw.sToAllIdx (pubIdx r) ≠ homeAllIdx jb := by
    intro r jb
    dsimp only [homeAllIdx]
    split_ifs with h
    · intro heq
      have hs := hRaw.sToAllIdx_injective heq
      have hi := Fin.mk.inj (preIso.injective (Subtype.ext hs))
      let r' := Classical.choose h
      change r.val = pubCount + r'.val at hi
      omega
    · exact hsToAll_ne_unprom _ _ h
  have hhome_ne_fg : ∀ (jb : Title × Fin 2) (s : Fin res.numFg),
      homeAllIdx jb ≠ raw.sToAllIdx (res.fgLIdx s) ∧
      homeAllIdx jb ≠ raw.sToAllIdx (res.fgRIdx s) := by
    intro jb s
    dsimp only [homeAllIdx]
    split_ifs with h
    · let r' := Classical.choose h
      have hmem : (preIso ⟨pubCount + r'.val, by dsimp [pubCount]; omega⟩).1 ∈ res.prePool :=
        (preIso _).2
      constructor
      · intro heq
        have hs := hRaw.sToAllIdx_injective heq
        rw [hs] at hmem
        exact (hPre.hNotInPool s).1 hmem
      · intro heq
        have hs := hRaw.sToAllIdx_injective heq
        rw [hs] at hmem
        exact (hPre.hNotInPool s).2 hmem
    · exact ⟨fun heq => hsToAll_ne_unprom _ _ h heq.symm,
        fun heq => hsToAll_ne_unprom _ _ h heq.symm⟩
  have hall_disj : ∀ {i j : Fin P.totalCutCount}, i ≠ j →
      Disjoint (raw.allSlots i).toSet (raw.allSlots j).toSet :=
    fun hij => hRaw.hSlots.2.2.2.2.1 hij
  have hall_disj_base : ∀ i : Fin P.totalCutCount,
      Disjoint (raw.allSlots i).toSet raw.baseRemainder.toSet :=
    hRaw.hSlots.2.2.2.2.2.1
  have hall_sub : ∀ i : Fin P.totalCutCount, (raw.allSlots i).toSet ⊆ B.bank.toSet :=
    hRaw.hSlots.2.2.2.2.2.2.1
  have hall_ref : ∀ i : Fin P.totalCutCount, B.normVal V P.r_ref (raw.allSlots i).toSet = P.F :=
    hRaw.hSlots.2.2.2.2.2.2.2.2.1
  refine {
    hCutoffBounds := hRaw.cutoff_bounds
    hC0Def := rfl
    hbVal := hRaw.hbVal
    hWcRef := hall_ref _
    hBaseRemRef := hRaw.hSlots.2.2.2.2.2.2.2.2.2
    hBaseRemPos := by
      rw [hRaw.hSlots.2.2.2.2.2.2.2.2.2]
      linarith [P.hTotalMass_lt_one]
    hFgRef := fun s => ⟨hRaw.sSlot_ref_val _, hRaw.sSlot_ref_val _⟩
    hHomeRef := fun jb => by
      change B.normVal V P.r_ref (homeBackup jb).toSet = P.F
      rw [hHomeSlot_eq jb]; exact hall_ref _
    hRawLocalRef := fun jb => hall_ref _
    hPubRef := fun r => hRaw.sSlot_ref_val _
    hWcSub := hall_sub _
    hBaseRemSub := hRaw.hSlots.2.2.2.2.2.2.2.1
    hFgSub := fun s => by
      change (raw.sSlot (res.fgLIdx s)).toSet ⊆ _ ∧ (raw.sSlot (res.fgRIdx s)).toSet ⊆ _
      rw [raw.sSlot_eq_allSlots, raw.sSlot_eq_allSlots]
      exact ⟨hall_sub _, hall_sub _⟩
    hHomeSub := fun jb => by
      change (homeBackup jb).toSet ⊆ B.bank.toSet
      rw [hHomeSlot_eq jb]; exact hall_sub _
    hPubSub := fun r => by
      change (raw.sSlot (pubIdx r)).toSet ⊆ B.bank.toSet
      rw [raw.sSlot_eq_allSlots]; exact hall_sub _
    hPubFTest := fun r i => by
      change |B.normVal V i (raw.sSlot (pubIdx r)).toSet - P.F| ≤ P.δ_raw
      rw [← hRaw.sVal_eq_normVal]
      exact hRaw.sVal_sub_F_le _ i
    hHomeFTest := fun jb i hi => by
      change |B.normVal V i (homeBackup jb).toSet - P.F| ≤ P.δ_raw
      dsimp only [homeBackup]
      have hl_aud : i ∈ P.locAud (P.localIdxEquiv.symm jb) := by
        unfold StockParams.locAud
        rwa [P.localIdxEquiv.apply_symm_apply]
      split_ifs with h hfit
      · rw [← hRaw.sVal_eq_normVal]
        exact hRaw.sVal_sub_F_le _ i
      · rw [← hRaw.hLocVal _ i hl_aud]
        exact hRaw.hLocTest _ i hl_aud
      · rw [← hRaw.hLocVal _ i hl_aud]
        exact hRaw.hLocTest _ i hl_aud
    hDisjPub := fun r₁ r₂ hne => by
      change Disjoint (raw.sSlot (pubIdx r₁)).toSet (raw.sSlot (pubIdx r₂)).toSet
      rw [raw.sSlot_eq_allSlots, raw.sSlot_eq_allSlots]
      exact hall_disj (fun h => hne (hpubIdx_inj (hRaw.sToAllIdx_injective h)))
    hDisjHome := fun jb₁ jb₂ hne => by
      change Disjoint (homeBackup jb₁).toSet (homeBackup jb₂).toSet
      rw [hHomeSlot_eq jb₁, hHomeSlot_eq jb₂]
      exact hall_disj (fun h => hne (hhomeAllIdx_inj h))
    hDisjFgL := fun s₁ s₂ hne => by
      change Disjoint (raw.sSlot (res.fgLIdx s₁)).toSet (raw.sSlot (res.fgLIdx s₂)).toSet
      rw [raw.sSlot_eq_allSlots, raw.sSlot_eq_allSlots]
      exact hall_disj (fun h => hne (hPre.hInjL (hRaw.sToAllIdx_injective h)))
    hDisjFgR := fun s₁ s₂ hne => by
      change Disjoint (raw.sSlot (res.fgRIdx s₁)).toSet (raw.sSlot (res.fgRIdx s₂)).toSet
      rw [raw.sSlot_eq_allSlots, raw.sSlot_eq_allSlots]
      exact hall_disj (fun h => hne (hPre.hInjR (hRaw.sToAllIdx_injective h)))
    hDisjFgLR := fun s₁ s₂ => by
      change Disjoint (raw.sSlot (res.fgLIdx s₁)).toSet (raw.sSlot (res.fgRIdx s₂)).toSet
      rw [raw.sSlot_eq_allSlots, raw.sSlot_eq_allSlots]
      exact hall_disj (fun h => hPre.hDisjLR s₁ s₂ (hRaw.sToAllIdx_injective h))
    hDisjPubHome := fun r jb => by
      change Disjoint (raw.sSlot (pubIdx r)).toSet (homeBackup jb).toSet
      rw [raw.sSlot_eq_allSlots, hHomeSlot_eq jb]
      exact hall_disj (hpub_ne_home r jb)
    hDisjPubFg := fun r s => by
      change Disjoint (raw.sSlot (pubIdx r)).toSet (raw.sSlot (res.fgLIdx s)).toSet ∧
        Disjoint (raw.sSlot (pubIdx r)).toSet (raw.sSlot (res.fgRIdx s)).toSet
      rw [raw.sSlot_eq_allSlots, raw.sSlot_eq_allSlots, raw.sSlot_eq_allSlots]
      constructor
      · refine hall_disj (fun h => ?_)
        have heq := hRaw.sToAllIdx_injective h
        exact (hPre.hNotInPool s).1 (heq ▸ hpubIdx_mem r)
      · refine hall_disj (fun h => ?_)
        have heq := hRaw.sToAllIdx_injective h
        exact (hPre.hNotInPool s).2 (heq ▸ hpubIdx_mem r)
    hDisjHomeFg := fun jb s => by
      change Disjoint (homeBackup jb).toSet (raw.sSlot (res.fgLIdx s)).toSet ∧
        Disjoint (homeBackup jb).toSet (raw.sSlot (res.fgRIdx s)).toSet
      rw [hHomeSlot_eq jb, raw.sSlot_eq_allSlots, raw.sSlot_eq_allSlots]
      exact ⟨hall_disj (hhome_ne_fg jb s).1, hall_disj (hhome_ne_fg jb s).2⟩
    hDisjWcAll := ⟨hall_disj_base _,
      fun r => by
        change Disjoint raw.Wc.toSet (raw.sSlot (pubIdx r)).toSet
        rw [raw.sSlot_eq_allSlots]; exact hall_disj (hsToAll_ne_Wc _).symm,
      fun jb => by
        change Disjoint raw.Wc.toSet (homeBackup jb).toSet
        rw [hHomeSlot_eq jb]; exact hall_disj (hhomeAllIdx_ne_Wc jb).symm,
      fun s => by
        change Disjoint raw.Wc.toSet (raw.sSlot (res.fgLIdx s)).toSet ∧
          Disjoint raw.Wc.toSet (raw.sSlot (res.fgRIdx s)).toSet
        rw [raw.sSlot_eq_allSlots, raw.sSlot_eq_allSlots]
        exact ⟨hall_disj (hsToAll_ne_Wc _).symm, hall_disj (hsToAll_ne_Wc _).symm⟩⟩
    hDisjBaseAll := ⟨fun r => by
        change Disjoint raw.baseRemainder.toSet (raw.sSlot (pubIdx r)).toSet
        rw [raw.sSlot_eq_allSlots]; exact (hall_disj_base _).symm,
      fun jb => by
        change Disjoint raw.baseRemainder.toSet (homeBackup jb).toSet
        rw [hHomeSlot_eq jb]; exact (hall_disj_base _).symm,
      fun s => by
        change Disjoint raw.baseRemainder.toSet (raw.sSlot (res.fgLIdx s)).toSet ∧
          Disjoint raw.baseRemainder.toSet (raw.sSlot (res.fgRIdx s)).toSet
        rw [raw.sSlot_eq_allSlots, raw.sSlot_eq_allSlots]
        exact ⟨(hall_disj_base _).symm, (hall_disj_base _).symm⟩⟩
    hOrigRemainingGe := horigInPub_ge
    hOrigLePubCount := horigLePub
    hSpecialFromPublic := ⟨h8_le, fun a => by
      have h8_raw : 8 ≤ res.prePool.card - raw.promCount := h8_le
      rcases a with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, ha⟩
      · dsimp [SpecialStockSlots.slotAt]; split_ifs <;> first | rfl | omega
      · dsimp [SpecialStockSlots.slotAt]; split_ifs <;> first | rfl | omega
      · dsimp [SpecialStockSlots.slotAt]; split_ifs <;> first | rfl | omega
      · dsimp [SpecialStockSlots.slotAt]; split_ifs <;> first | rfl | omega
      · dsimp [SpecialStockSlots.slotAt]; split_ifs <;> first | rfl | omega
      · dsimp [SpecialStockSlots.slotAt]; split_ifs <;> first | rfl | omega
      · dsimp [SpecialStockSlots.slotAt]; split_ifs <;> first | rfl | omega
      · dsimp [SpecialStockSlots.slotAt]; split_ifs <;> first | rfl | omega
      · omega⟩
    hPubNear := fun r i => hPre.hPoolNearE0 (pubIdx r) (hpubIdx_mem r) i
    hUnpromotedEq := fun jb hjb => by
      have hno := (hUnprom_iff jb).mp hjb
      change homeBackup jb = rawLocalBackup jb
      dsimp only [homeBackup, rawLocalBackup]
      simp only [hno, ↓reduceDIte]
    hPromotedReplacedLe := by
      change (Finset.univ \ unpromotedLocal).card ≤ 200 * P.m
      have hbij : (Finset.univ \ unpromotedLocal).card = raw.promotedSet.card := by
        have heq : Finset.univ \ unpromotedLocal =
            raw.promotedSet.map P.localIdxEquiv.toEmbedding := by
          ext jb
          simp only [unpromotedLocal, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_filter, not_not, Finset.mem_map, Equiv.toEmbedding_apply]
          exact ⟨fun h => ⟨P.localIdxEquiv.symm jb, h, P.localIdxEquiv.apply_symm_apply jb⟩,
            fun ⟨l, hl, hEq⟩ => by subst hEq; simpa using hl⟩
        rw [heq, Finset.card_map]
      rw [hbij, ← hRaw.hPromCount]
      exact hprom_le
    hUnpromotedBound := fun jb hjb i hi => by
      have hl_not : P.localIdxEquiv.symm jb ∉ raw.promotedSet :=
        (Finset.mem_filter.mp hjb).2
      have hl_aud : i ∈ P.locAud (P.localIdxEquiv.symm jb) := by
        unfold StockParams.locAud
        rwa [P.localIdxEquiv.apply_symm_apply]
      have h4 := hPre.hUnprom4E0 _ hl_not i hl_aud
      refine ⟨h4, fun r => ?_⟩
      have h1 := hPre.hPoolNearE0 (pubIdx r) (hpubIdx_mem r) i
      have ha := abs_le.mp h4
      have hb := abs_le.mp h1
      rw [abs_le]
      constructor <;> linarith
    hHomeBackupBound := fun jb i hi => by
      change |B.normVal V i (homeBackup jb).toSet - raw.wMedian i| ≤ 4 * P.e0 res.kind * raw.bVal i ∧
        ∀ r : Fin pubCount,
          |B.normVal V i (homeBackup jb).toSet - B.normVal V i (raw.sSlot (pubIdx r)).toSet| ≤
            5 * P.e0 res.kind * raw.bVal i
      have hl_aud : i ∈ P.locAud (P.localIdxEquiv.symm jb) := by
        unfold StockParams.locAud
        rwa [P.localIdxEquiv.apply_symm_apply]
      by_cases hjb : jb ∈ unpromotedLocal
      · have hno := (hUnprom_iff jb).mp hjb
        have heq_slot : homeBackup jb = rawLocalBackup jb := by
          dsimp only [homeBackup, rawLocalBackup]
          simp only [hno, ↓reduceDIte]
        rw [heq_slot]
        have hl_not : P.localIdxEquiv.symm jb ∉ raw.promotedSet :=
          (Finset.mem_filter.mp hjb).2
        have h4 := hPre.hUnprom4E0 _ hl_not i hl_aud
        refine ⟨h4, fun r => ?_⟩
        have h1 := hPre.hPoolNearE0 (pubIdx r) (hpubIdx_mem r) i
        have ha := abs_le.mp h4
        have hb := abs_le.mp h1
        rw [abs_le]
        constructor <;> linarith
      · have hex : ∃ r : Fin raw.promCount, raw.promIdx r = P.localIdxEquiv.symm jb := by
          by_contra hno; exact hjb ((hUnprom_iff jb).mpr hno)
        let r' := Classical.choose hex
        have hfit : pubCount + r'.val < res.prePool.card := by dsimp [pubCount]; omega
        have heq_slot : homeBackup jb = raw.sSlot (preIso ⟨pubCount + r'.val, hfit⟩).1 := by
          dsimp only [homeBackup]
          split_ifs
          rfl
        rw [heq_slot]
        have h1_rep := hPre.hPoolNearE0 _ (preIso ⟨pubCount + r'.val, hfit⟩).2 i
        have he0_nn : 0 ≤ P.e0 res.kind * raw.bVal i :=
          mul_nonneg (P.e0_nonneg res.kind) (hRaw.bVal_nonneg i)
        refine ⟨by linarith, fun r => ?_⟩
        have h1_pub := hPre.hPoolNearE0 (pubIdx r) (hpubIdx_mem r) i
        have ha := abs_le.mp h1_rep
        have hb := abs_le.mp h1_pub
        rw [abs_le]
        constructor <;> linarith
    hEqual := fun hEqKind => by
      change res.kind = .equal at hEqKind
      obtain ⟨h1, h2, h3, h4⟩ := hPre.hEqual hEqKind
      exact ⟨h1, h2, h3, fun r i => h4 (pubIdx r) (hpubIdx_mem r) i⟩
    hNonemptyCutoff := hPre.hNonempty
    hComparable := fun hCompKind => by
      change res.kind = .comparable at hCompKind
      refine ⟨fun r₁ r₂ i => ?_, hPre.hComp hCompKind⟩
      change |B.normVal V i (raw.sSlot (pubIdx r₁)).toSet -
        B.normVal V i (raw.sSlot (pubIdx r₂)).toSet| ≤ 2 * P.q * raw.bVal i
      have h1 := hPre.hPoolNearE0 (pubIdx r₁) (hpubIdx_mem r₁) i
      have h2 := hPre.hPoolNearE0 (pubIdx r₂) (hpubIdx_mem r₂) i
      rw [hCompKind] at h1 h2
      simp only [StockParams.e0] at h1 h2
      have ha := abs_le.mp h1
      have hb := abs_le.mp h2
      rw [abs_le]
      constructor <;> linarith
    hFine := fun hFineKind => by
      change res.kind = .fine at hFineKind
      obtain ⟨hDiam, hFgFine⟩ := hPre.hFine hFineKind
      refine ⟨fun r₁ r₂ i => hDiam (pubIdx r₁) (hpubIdx_mem r₁) (pubIdx r₂) (hpubIdx_mem r₂) i,
        fun s => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hFgFine s
      exact ⟨h1, h2, fun r i => h3 (pubIdx r) (hpubIdx_mem r) i⟩
  }

/-- Theorem: `assemblePreparedStock raw` satisfies all invariants of `PreparedStockValid`. -/
lemma assemblePreparedStock_valid {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {B : EntranceBank n Buyer} {V : Fin n → CakeValuation}
    {P : StockParams Buyer Title} {raw : RawStockTranscript P}
    (hRaw : RawStockValid B V P raw) :
    PreparedStockValid B V P (assemblePreparedStock raw) :=
  assembleFromPreRepl_valid hRaw (classifyPreRepl raw) (classifyPreRepl_spec hRaw)

/-- Complete Robertson–Webb subroutine for Section C.2 ("Cutting stock with interchangeable backups",
lines 1967–2036). -/
noncomputable def prepareStockTree {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer) (P : StockParams Buyer Title) :
    RWTree n (DiscrepantSlotWitness Buyer ⊕ PreparedStock P) :=
  (queryStockDataTree B P).map (Sum.map id assemblePreparedStock)

/-- Master `RWTree.Spec` theorem for Section C.2 (`prepareStockTree`), valid for *every* legal
sequence of Robertson–Webb replies (including zero-measure plateaus) within
`P.queryBound = 4000 * k * m + 6 * G.numEdges + 6 * k * G.titleDeg d_dep` queries. -/
theorem spec_prepareStockTree {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer) {V : Fin n → CakeValuation} (hV : B.ValidFor V)
    (P : StockParams Buyer Title) :
    RWTree.Spec V
      (fun out => match out with
        | Sum.inl W => DiscrepantSlotValid B V P W
        | Sum.inr S => PreparedStockValid B V P S)
      P.queryBound (prepareStockTree B P) := by
  unfold prepareStockTree
  refine (spec_queryStockDataTree B hV P).map fun out hout => ?_
  cases out with
  | inl W => exact hout
  | inr raw => exact assemblePreparedStock_valid hout

end StockClassificationAssembly

/-! ## Section 4: Reserve Funding Estimate & Lemma C.3 (`res:C.3`, One calibration prefix) -/

section ReserveFundingAndLemmaC3

/-- Reserve funding algebraic estimate (Section C.2, lines 2038–2050), strict version:
when `B'_i = E_i + c_i + R_i`, `R_i ≥ K_tax * p_i` (`K_tax > 0`), `E_i / B'_i ≤ 2 * e_*` on positive
rows, `C`-shares differ across positive rows by at most `ω`, and `p_w > α * c_w` (`α > 0`), then
`B'_w > 0`, `c_w / B'_w < (α * K_tax)⁻¹`, and for every positive row `B'_i > 0`:
`c_i / B'_i < (α * K_tax)⁻¹ + ω` and `R_i / B'_i > 1 - 2 * e_* - (α * K_tax)⁻¹ - ω`. -/
theorem reserve_funding_estimate_strict {Buyer : Type*}
    {B' E c R p : Buyer → ℝ} {K_tax e_star ω α : ℝ} {w : Buyer}
    (hDecomp : ∀ i : Buyer, B' i = E i + c i + R i)
    (hEnn : ∀ i : Buyer, 0 ≤ E i)
    (hcnn : ∀ i : Buyer, 0 ≤ c i)
    (hK_pos : 0 < K_tax)
    (hCover : ∀ i : Buyer, K_tax * p i ≤ R i)
    (hTail : ∀ i : Buyer, 0 < B' i → E i / B' i ≤ 2 * e_star)
    (hShareRange : ∀ i j : Buyer, 0 < B' i → 0 < B' j → |c i / B' i - c j / B' j| ≤ ω)
    (hα_pos : 0 < α)
    (hTrigger : α * c w < p w) :
    0 < B' w ∧
    c w / B' w < (α * K_tax)⁻¹ ∧
    ∀ i : Buyer, 0 < B' i →
      c i / B' i < (α * K_tax)⁻¹ + ω ∧
      1 - 2 * e_star - (α * K_tax)⁻¹ - ω < R i / B' i := by
  have hαK_pos : 0 < α * K_tax := mul_pos hα_pos hK_pos
  have hcw_nn : 0 ≤ c w := hcnn w
  have hpw_pos : 0 < p w := by nlinarith
  have hRw_gt : α * K_tax * c w < R w := by
    calc α * K_tax * c w = K_tax * (α * c w) := by ring
      _ < K_tax * p w := mul_lt_mul_of_pos_left hTrigger hK_pos
      _ ≤ R w := hCover w
  have hBw_gt_R : R w ≤ B' w := by
    rw [hDecomp w]
    linarith [hEnn w, hcnn w]
  have hBw_pos : 0 < B' w := by
    have : 0 ≤ α * K_tax * c w := mul_nonneg hαK_pos.le hcw_nn
    linarith
  have hcw_share : c w / B' w < (α * K_tax)⁻¹ := by
    rw [div_lt_iff₀ hBw_pos, inv_mul_eq_div, lt_div_iff₀ hαK_pos]
    have : c w * (α * K_tax) = α * K_tax * c w := by ring
    linarith
  refine ⟨hBw_pos, hcw_share, fun i hBi_pos => ?_⟩
  have hrange := (abs_le.mp (hShareRange i w hBi_pos hBw_pos)).2
  have hci_lt : c i / B' i < (α * K_tax)⁻¹ + ω := by linarith
  have hsum1 : E i / B' i + c i / B' i + R i / B' i = 1 := by
    rw [← add_div, ← add_div, ← hDecomp i, div_self hBi_pos.ne']
  have hEi_le : E i / B' i ≤ 2 * e_star := hTail i hBi_pos
  exact ⟨hci_lt, by linarith⟩

/-- Reserve funding algebraic estimate (Section C.2, eq. on lines 2046–2049), weak inequality form:
`c_i / B'_i ≤ (α * K_tax)⁻¹ + ω` and `R_i / B'_i ≥ 1 - 2 * e_* - (α * K_tax)⁻¹ - ω` for every `B'_i > 0`. -/
theorem reserve_funding_estimate {Buyer : Type*}
    {B' E c R p : Buyer → ℝ} {K_tax e_star ω α : ℝ} {w : Buyer}
    (hDecomp : ∀ i : Buyer, B' i = E i + c i + R i)
    (hEnn : ∀ i : Buyer, 0 ≤ E i)
    (hcnn : ∀ i : Buyer, 0 ≤ c i)
    (hK_pos : 0 < K_tax)
    (hCover : ∀ i : Buyer, K_tax * p i ≤ R i)
    (hTail : ∀ i : Buyer, 0 < B' i → E i / B' i ≤ 2 * e_star)
    (hShareRange : ∀ i j : Buyer, 0 < B' i → 0 < B' j → |c i / B' i - c j / B' j| ≤ ω)
    (hα_pos : 0 < α)
    (hTrigger : α * c w < p w) :
    ∀ i : Buyer, 0 < B' i →
      c i / B' i ≤ (α * K_tax)⁻¹ + ω ∧
      1 - 2 * e_star - (α * K_tax)⁻¹ - ω ≤ R i / B' i := by
  intro i hBi
  obtain ⟨_, _, h⟩ := reserve_funding_estimate_strict hDecomp hEnn hcnn hK_pos hCover hTail
    hShareRange hα_pos hTrigger
  exact ⟨(h i hBi).1.le, (h i hBi).2.le⟩

/-- Auxiliary-attainer funding threshold (Section C.2, lines 2053–2055 & 2077–2078):
when `2 * e_* + (α * K_tax)⁻¹ + ω ≤ 1 / 2`, every positive row satisfies `R_i / B'_i > 1 / 2`, and
if `p_u` attained the anchor mark (`R_u = K_tax * p_u`, `B'_u > 0`), then `p_u / B'_u > 1 / (2 * K_tax)`. -/
theorem auxiliary_attainer_funding {Buyer : Type*}
    {B' E c R p : Buyer → ℝ} {K_tax e_star ω α : ℝ} {w u : Buyer}
    (hDecomp : ∀ i : Buyer, B' i = E i + c i + R i)
    (hEnn : ∀ i : Buyer, 0 ≤ E i)
    (hcnn : ∀ i : Buyer, 0 ≤ c i)
    (hK_pos : 0 < K_tax)
    (hCover : ∀ i : Buyer, K_tax * p i ≤ R i)
    (hTail : ∀ i : Buyer, 0 < B' i → E i / B' i ≤ 2 * e_star)
    (hShareRange : ∀ i j : Buyer, 0 < B' i → 0 < B' j → |c i / B' i - c j / B' j| ≤ ω)
    (hα_pos : 0 < α)
    (hTrigger : α * c w < p w)
    (hSmallParams : 2 * e_star + (α * K_tax)⁻¹ + ω ≤ 1 / 2)
    (hBu_pos : 0 < B' u)
    (hAttain : R u = K_tax * p u) :
    (∀ i : Buyer, 0 < B' i → 1 / 2 < R i / B' i) ∧
    1 / (2 * K_tax) < p u / B' u := by
  obtain ⟨_, _, hall⟩ := reserve_funding_estimate_strict hDecomp hEnn hcnn hK_pos hCover hTail
    hShareRange hα_pos hTrigger
  have hR_half : ∀ i : Buyer, 0 < B' i → 1 / 2 < R i / B' i := by
    intro i hBi
    have hgt := (hall i hBi).2
    linarith
  refine ⟨hR_half, ?_⟩
  have hRu := hR_half u hBu_pos
  rw [hAttain, mul_div_assoc] at hRu
  have h1 : (1 / 2 : ℝ) / K_tax < (K_tax * (p u / B' u)) / K_tax :=
    div_lt_div_of_pos_right hRu hK_pos
  rw [mul_div_cancel_left₀ _ hK_pos.ne'] at h1
  have h2 : (1 / 2 : ℝ) / K_tax = 1 / (2 * K_tax) := by ring
  linarith

/-- Calibration-test statistic `Q = (1 + 1_Z - 1_C) / 2` of Lemma C.3 (line 2073). -/
noncomputable def calPrefixStatistic (Z_set C_set : Set ℝ) (x : ℝ) : ℝ :=
  (1 + Set.indicator Z_set (fun _ : ℝ => (1 : ℝ)) x -
    Set.indicator C_set (fun _ : ℝ => (1 : ℝ)) x) / 2

/-- Because `Z` and `C` lie in distinct slots (`Disjoint Z_set C_set`), `Q(x) ∈ [0, 1]` everywhere. -/
lemma calPrefixStatistic_mem_Icc {Z_set C_set : Set ℝ} (hDisj : Disjoint Z_set C_set) (x : ℝ) :
    0 ≤ calPrefixStatistic Z_set C_set x ∧ calPrefixStatistic Z_set C_set x ≤ 1 := by
  unfold calPrefixStatistic
  by_cases hxZ : x ∈ Z_set
  · have hxC : x ∉ C_set := Set.disjoint_left.mp hDisj hxZ
    simp [hxZ, hxC]
  · by_cases hxC : x ∈ C_set
    · simp [hxZ, hxC]
    · simp [hxZ, hxC]; norm_num

/-- Physical mean `(∫_S Q dv) / v(S)` of a recorded statistic `Q` on a bank `S`. -/
noncomputable def statisticMean (v : CakeValuation) (Q : ℝ → ℝ) (S : Set ℝ) : ℝ :=
  (∫ x in S, Q x ∂v.measure) / v.val S

/-- Exact formula for the physical mean of `Q = (1 + 1_Z - 1_C) / 2` on any measurable bank `S`
containing `Z_set` and `C_set` with `B.normVal V i S > 0`:
`mean_S(Q, i) = 1 / 2 + (v_i(Z) - v_i(C)) / (2 * v_i(S))`. -/
lemma statisticMean_calPrefixStatistic {n : ℕ} {Buyer : Type}
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation) (i : Buyer)
    {Z_set C_set S : Set ℝ}
    (hZ_meas : MeasurableSet Z_set) (hC_meas : MeasurableSet C_set) (_hS_meas : MeasurableSet S)
    (hZS : Z_set ⊆ S) (hCS : C_set ⊆ S)
    (hS_pos : 0 < B.normVal V i S) :
    statisticMean (V (B.buyerIdx i)) (calPrefixStatistic Z_set C_set) S =
      1 / 2 + (B.normVal V i Z_set - B.normVal V i C_set) / (2 * B.normVal V i S) := by
  let v := V (B.buyerIdx i)
  let ν := v.measure.restrict S
  have hraw_pos : 0 < B.rawBankVal i := B.hRawPos i
  have hvS_pos : 0 < v.val S := by
    have h1 : 0 < v.val S / B.rawBankVal i := hS_pos
    exact (div_pos_iff_of_pos_right hraw_pos).mp h1
  have hint1 : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrable_const 1
  have hintZ : Integrable (Set.indicator Z_set (fun _ : ℝ => (1 : ℝ))) ν :=
    (integrable_const 1).indicator hZ_meas
  have hintC : Integrable (Set.indicator C_set (fun _ : ℝ => (1 : ℝ))) ν :=
    (integrable_const 1).indicator hC_meas
  have hI1 : (∫ _ : ℝ, (1 : ℝ) ∂ν) = v.val S := by
    rw [integral_const, smul_eq_mul, mul_one]
    change (v.measure.restrict S).real Set.univ = v.measure.real S
    rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hIZ : (∫ x : ℝ, Set.indicator Z_set (fun _ : ℝ => (1 : ℝ)) x ∂ν) = v.val Z_set := by
    rw [integral_indicator hZ_meas, setIntegral_const, smul_eq_mul, mul_one]
    change (v.measure.restrict S).real Z_set = v.measure.real Z_set
    rw [measureReal_restrict_apply hZ_meas, Set.inter_eq_self_of_subset_left hZS]
  have hIC : (∫ x : ℝ, Set.indicator C_set (fun _ : ℝ => (1 : ℝ)) x ∂ν) = v.val C_set := by
    rw [integral_indicator hC_meas, setIntegral_const, smul_eq_mul, mul_one]
    change (v.measure.restrict S).real C_set = v.measure.real C_set
    rw [measureReal_restrict_apply hC_meas, Set.inter_eq_self_of_subset_left hCS]
  have hIntQ : (∫ x in S, calPrefixStatistic Z_set C_set x ∂v.measure) =
      (v.val S + v.val Z_set - v.val C_set) / 2 := by
    change (∫ x : ℝ, ((1 : ℝ) + Set.indicator Z_set (fun _ => (1 : ℝ)) x -
      Set.indicator C_set (fun _ => (1 : ℝ)) x) / 2 ∂ν) = _
    have hint1Z : Integrable (fun x : ℝ => (1 : ℝ) + Set.indicator Z_set (fun _ => (1 : ℝ)) x) ν :=
      hint1.add hintZ
    rw [integral_div 2, integral_sub hint1Z hintC, integral_add hint1 hintZ,
      hI1, hIZ, hIC]
  unfold statisticMean
  change (∫ x in S, calPrefixStatistic Z_set C_set x ∂v.measure) / v.val S = _
  rw [hIntQ]
  simp only [EntranceBank.normVal]
  change (v.val S + v.val Z_set - v.val C_set) / 2 / v.val S =
    1 / 2 + (v.val Z_set / B.rawBankVal i - v.val C_set / B.rawBankVal i) /
      (2 * (v.val S / B.rawBankVal i))
  field_simp [hvS_pos.ne', hraw_pos.ne']
  ring

/-- Output of the calibration-prefix protocol in Lemma C.3 (`res:C.3`, lines 2057–2074). -/
structure CalibrationPrefixResult (Buyer : Type) where
  Z : CakeSlot
  zVal : Buyer → ℝ
  attainer : Buyer
  passed : Bool

section CalibrationPrefixProtocol

open Classical

/-- Robertson–Webb subroutine for Lemma C.3 (`res:C.3`, lines 2065–2070):
marks `c_i` on the dedicated depot slot `slotZ` for every `i ∈ participating`, takes the prefix `Z`
ending at the latest participating mark (recording an `attainer` `a`), reads `Z` in every incoming
row `i : Buyer`, and tests whether `v_i(Z) ≤ 2 * c_i` for all `i ∈ participating` (`≤ 2 * k` queries). -/
noncomputable def cutCalibrationPrefixTree {n : ℕ} {Buyer : Type}
    [Fintype Buyer] [DecidableEq Buyer]
    (B : EntranceBank n Buyer) (participating : Finset Buyer) (r_ref : Buyer)
    (hr_ref : r_ref ∈ participating)
    (slotZ : CakeSlot) (valSlotZ c : Buyer → ℝ) :
    RWTree n (CalibrationPrefixResult Buyer) :=
  (B.markSlotOnFinset slotZ valSlotZ c participating).bind fun marks =>
    let hne : participating.Nonempty := ⟨r_ref, hr_ref⟩
    let zEnd : ℝ := participating.sup' hne marks
    let hex_att : ∃ a ∈ participating, zEnd = marks a :=
      Finset.exists_mem_eq_sup' hne marks
    let attainer : Buyer := Classical.choose hex_att
    let Z : CakeSlot := slotZ.prefixAt zEnd
    (B.evalSlotOnFinset Z Finset.univ).map fun zVal =>
      let passed : Bool := decide (∀ i ∈ participating, zVal i ≤ 2 * c i)
      {
        Z := Z
        zVal := zVal
        attainer := attainer
        passed := passed
      }

/-- Specification of `cutCalibrationPrefixTree` (`RWTree.Spec` within `2 * k` queries). -/
theorem spec_cutCalibrationPrefixTree {n k : ℕ} {Buyer : Type}
    [Fintype Buyer] [DecidableEq Buyer]
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (hCardBuyer : Fintype.card Buyer = k)
    (participating : Finset Buyer) (r_ref : Buyer) (hr_ref : r_ref ∈ participating)
    (slotZ : CakeSlot) (valSlotZ c : Buyer → ℝ)
    (hc_pos : ∀ i ∈ participating, 0 < c i)
    (hc_fit : ∀ i ∈ participating, valSlotZ i = B.normVal V i slotZ.toSet ∧ c i ≤ valSlotZ i) :
    RWTree.Spec V
      (fun res =>
        res.Z.toSet ⊆ slotZ.toSet ∧
        (∀ i : Buyer, res.zVal i = B.normVal V i res.Z.toSet) ∧
        res.attainer ∈ participating ∧
        B.normVal V res.attainer res.Z.toSet = c res.attainer ∧
        (∀ i ∈ participating, c i ≤ B.normVal V i res.Z.toSet) ∧
        0 < B.normVal V r_ref res.Z.toSet ∧
        (res.passed = true →
          ∀ i ∈ participating,
            c i ≤ B.normVal V i res.Z.toSet ∧ B.normVal V i res.Z.toSet ≤ 2 * c i) ∧
        (res.passed = false →
          ∃ w ∈ participating, 2 * c w < B.normVal V w res.Z.toSet))
      (2 * k) (cutCalibrationPrefixTree B participating r_ref hr_ref slotZ valSlotZ c) := by
  unfold cutCalibrationPrefixTree
  have hMarkOk : ∀ i ∈ participating,
      valSlotZ i = B.normVal V i slotZ.toSet ∧ 0 ≤ c i ∧ c i ≤ valSlotZ i := by
    intro i hi
    exact ⟨(hc_fit i hi).1, (hc_pos i hi).le, (hc_fit i hi).2⟩
  have hMarkSpec := B.spec_markSlotOnFinset V slotZ valSlotZ c participating hMarkOk
  have hBudget : participating.card + (Finset.univ : Finset Buyer).card ≤ 2 * k := by
    have h1 : participating.card ≤ (Finset.univ : Finset Buyer).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, hCardBuyer] at h1 ⊢
    omega
  refine (hMarkSpec.bind fun marks hMarks => ?_).mono_budget hBudget
  let hne : participating.Nonempty := ⟨r_ref, hr_ref⟩
  let zEnd : ℝ := participating.sup' hne marks
  let hex_att : ∃ a ∈ participating, zEnd = marks a :=
    Finset.exists_mem_eq_sup' hne marks
  let attainer : Buyer := Classical.choose hex_att
  obtain ⟨hatt_mem, hatt_eq⟩ := Classical.choose_spec hex_att
  let Z : CakeSlot := slotZ.prefixAt zEnd
  refine (B.spec_evalSlotOnFinset V Z Finset.univ).map fun zVal hzVal => ?_
  have hzValAll : ∀ i : Buyer, zVal i = B.normVal V i Z.toSet :=
    fun i => hzVal i (Finset.mem_univ i)
  have hatt_val : B.normVal V attainer Z.toSet = c attainer := by
    change B.normVal V attainer (slotZ.prefixAt zEnd).toSet = c attainer
    rw [hatt_eq]
    exact (hMarks attainer hatt_mem).2.2.1
  have hpart_ge : ∀ i ∈ participating, c i ≤ B.normVal V i Z.toSet := by
    intro i hi
    have hle : marks i ≤ zEnd := Finset.le_sup' marks hi
    have hmono := B.normVal_mono V i (slotZ.prefixAt_mono hle)
    rw [(hMarks i hi).2.2.1] at hmono
    exact hmono
  have href_pos : 0 < B.normVal V r_ref Z.toSet :=
    (hc_pos r_ref hr_ref).trans_le (hpart_ge r_ref hr_ref)
  refine ⟨slotZ.prefixAt_subset zEnd, hzValAll, hatt_mem, hatt_val, hpart_ge, href_pos, ?_, ?_⟩
  · intro hpass i hi
    have hall : ∀ j ∈ participating, zVal j ≤ 2 * c j := of_decide_eq_true hpass
    have h2 := hall i hi
    rw [hzValAll i] at h2
    exact ⟨hpart_ge i hi, h2⟩
  · intro hfail
    have hnot : ¬ (∀ j ∈ participating, zVal j ≤ 2 * c j) := of_decide_eq_false hfail
    by_contra hno
    apply hnot
    intro j hj
    rw [hzValAll j]
    by_contra hgt
    exact hno ⟨j, hj, not_le.mp hgt⟩

end CalibrationPrefixProtocol

/-- Lemma C.3 (`res:C.3`, p. 39, lines 2072–2074) — immediate entrance-bank separation branch:
for `p_i = |v_i(Z) - c_i|` and `Q = (1 + 1_Z - 1_C) / 2`, `Q` takes values in `[0, 1]`, has
entrance-bank mean `1 / 2` at the attainer `a` (`v_a(Z) = c_a`), and differs at buyer `i` by
`p_i / 2`; thus whenever `p_i > F / (100 * k * K_tax)`, the entrance-bank means at `i` and `a`
are separated by strictly more than `F / (200 * k * K_tax)`. -/
theorem lemma_C3_entrance_separation {n : ℕ} {Buyer : Type}
    (B : EntranceBank n Buyer) {V : Fin n → CakeValuation} (hV : B.ValidFor V)
    {Z : CakeSlot} {C_set : Set ℝ} {c : Buyer → ℝ} {a : Buyer}
    (hZ_sub : Z.toSet ⊆ B.bank.toSet)
    (hC_sub : C_set ⊆ B.bank.toSet)
    (hC_meas : MeasurableSet C_set)
    (hDisjZC : Disjoint Z.toSet C_set)
    (hc_eq : ∀ i : Buyer, c i = B.normVal V i C_set)
    (ha_att : B.normVal V a Z.toSet = c a) :
    let Q := calPrefixStatistic Z.toSet C_set
    let p := fun i : Buyer => |B.normVal V i Z.toSet - c i|
    (∀ x : ℝ, 0 ≤ Q x ∧ Q x ≤ 1) ∧
    statisticMean (V (B.buyerIdx a)) Q B.bank.toSet = 1 / 2 ∧
    (∀ i : Buyer,
      |statisticMean (V (B.buyerIdx i)) Q B.bank.toSet -
        statisticMean (V (B.buyerIdx a)) Q B.bank.toSet| = p i / 2) ∧
    (∀ (i : Buyer) {F_val K_tax : ℝ} {k : ℕ},
      F_val / (100 * (k : ℝ) * K_tax) < p i →
      F_val / (200 * (k : ℝ) * K_tax) <
        |statisticMean (V (B.buyerIdx i)) Q B.bank.toSet -
          statisticMean (V (B.buyerIdx a)) Q B.bank.toSet|) := by
  intro Q p
  have hBankPos : ∀ j : Buyer, 0 < B.normVal V j B.bank.toSet := by
    intro j; rw [B.normVal_bank hV j]; exact zero_lt_one
  have hMean : ∀ j : Buyer,
      statisticMean (V (B.buyerIdx j)) Q B.bank.toSet =
        1 / 2 + (B.normVal V j Z.toSet - c j) / 2 := by
    intro j
    have hm := statisticMean_calPrefixStatistic B V j Z.measurableSet hC_meas B.bank.measurableSet
      hZ_sub hC_sub (hBankPos j)
    rw [B.normVal_bank hV j, ← hc_eq j, mul_one] at hm
    exact hm
  have hMean_a : statisticMean (V (B.buyerIdx a)) Q B.bank.toSet = 1 / 2 := by
    rw [hMean a, ha_att, sub_self, zero_div, add_zero]
  have hDiff : ∀ i : Buyer,
      |statisticMean (V (B.buyerIdx i)) Q B.bank.toSet -
        statisticMean (V (B.buyerIdx a)) Q B.bank.toSet| = p i / 2 := by
    intro i
    rw [hMean i, hMean_a, add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨calPrefixStatistic_mem_Icc hDisjZC, hMean_a, hDiff, ?_⟩
  intro i F_val K_tax k hgt
  rw [hDiff i]
  have hhalf : F_val / (200 * (k : ℝ) * K_tax) = (F_val / (100 * (k : ℝ) * K_tax)) / 2 := by
    ring
  rw [hhalf]
  linarith

/-- Score table after physically withdrawing `Z` from the depot `d_dep` (Lemma C.3, lines 2080–2082). -/
noncomputable def tableAfterDepotWithdrawal {n : ℕ} {Buyer Title : Type} [DecidableEq Title]
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (A : Buyer → Title → ℝ) (d_dep : Title) (Z_set : Set ℝ) : Buyer → Title → ℝ :=
  fun i l => if l = d_dep then A i l - B.normVal V i Z_set else A i l

/-- Lemma C.3 (`res:C.3`, p. 39, lines 2077–2090) — small-tail audit outcome when `p_u` attains:
on failure (`2 * c_w < v_w(Z)` for some `w ∈ participating`), when the audit reaches the small-tail
branch (`B'_i = E_i + c_i + R_i`, `R_i ≥ K_tax * p_i`, `E_i / B'_i ≤ 2 * e_*`, `C`-share range `≤ ω`,
`2 * e_* + K_tax⁻¹ + ω ≤ 1 / 2`, `2 / K_tax + ω ≤ 1 / 4`, and `p_u` attains `R_u = K_tax * p_u` with
`0 < B'_u`), withdrawing `Z` from its intact depot host guarantees:
1. Null rows remain null (`B'_i = 0 → v_i(Z) = 0` and `v_i(B' ⊔ Z) = 0`),
2. `v_i(Z) / B'_i ≤ 2 / K_tax + ω` on every positive row `B'_i > 0`, non-depot holders suffer no
   shortfall increase, and depot holders lose at most `v_i(Z)` (`≤ (2 / K_tax + ω) * B'_i`),
3. On `B' ⊔ Z`, the physical means of `Q = (1 + 1_Z - 1_C) / 2` between `a` and `u` differ by at
   least `1 / (5 * K_tax)` (in fact strictly `> 1 / (5 * K_tax)`). -/
theorem lemma_C3_audit_withdrawal_separation {n : ℕ} {Buyer Title : Type}
    [Fintype Title] [DecidableEq Buyer] [DecidableEq Title]
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (G : BipOpenGraph Buyer Title) (d_dep : Title)
    {Z : CakeSlot} {B'_set C_set : Set ℝ}
    {B' E c R : Buyer → ℝ} {K_tax e_star ω : ℝ}
    {a w u : Buyer}
    (hB'_meas : MeasurableSet B'_set)
    (hC_meas : MeasurableSet C_set)
    (hC_sub_B' : C_set ⊆ B'_set)
    (hDisjB'Z : Disjoint B'_set Z.toSet)
    (hB'_val : ∀ i : Buyer, B' i = B.normVal V i B'_set)
    (hc_val : ∀ i : Buyer, c i = B.normVal V i C_set)
    (hDecomp : ∀ i : Buyer, B' i = E i + c i + R i)
    (hEnn : ∀ i : Buyer, 0 ≤ E i)
    (hRnn : ∀ i : Buyer, 0 ≤ R i)
    (hca_pos : 0 < c a)
    (hcw_pos : 0 < c w)
    (ha_att : B.normVal V a Z.toSet = c a)
    (hw_fail : 2 * c w < B.normVal V w Z.toSet)
    (hK_pos : 0 < K_tax)
    (hCover : ∀ i : Buyer, K_tax * |B.normVal V i Z.toSet - c i| ≤ R i)
    (hTail : ∀ i : Buyer, 0 < B' i → E i / B' i ≤ 2 * e_star)
    (hShareRange : ∀ i j : Buyer, 0 < B' i → 0 < B' j → |c i / B' i - c j / B' j| ≤ ω)
    (hSmallTail : 2 * e_star + K_tax⁻¹ + ω ≤ 1 / 2)
    (hQuarter : 2 / K_tax + ω ≤ 1 / 4)
    (hBu_pos : 0 < B' u)
    (hAttain_u : R u = K_tax * |B.normVal V u Z.toSet - c u|) :
    let Q := calPrefixStatistic Z.toSet C_set
    -- (1) Null rows remain null
    (∀ i : Buyer, B' i = 0 →
      B.normVal V i Z.toSet = 0 ∧ B.normVal V i (B'_set ∪ Z.toSet) = 0) ∧
    -- (2) Depot-only shortfall increase ≤ 2 / K_tax + ω in B'_i-units
    (∀ i : Buyer, 0 < B' i → B.normVal V i Z.toSet / B' i ≤ 2 / K_tax + ω) ∧
    (∀ (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) (i : Buyer),
      let A' := tableAfterDepotWithdrawal B V A d_dep Z.toSet
      (M i ≠ d_dep → G.rowShortfall A' M i ≤ G.rowShortfall A M i) ∧
      (M i = d_dep → G.rowShortfall A' M i ≤ G.rowShortfall A M i + B.normVal V i Z.toSet) ∧
      (0 < B' i → (G.rowShortfall A' M i - G.rowShortfall A M i) / B' i ≤ 2 / K_tax + ω)) ∧
    -- (3) Mean separation of Q on B' ⊔ Z between a and u is ≥ 1 / (5 * K_tax)
    0 < B.normVal V a (B'_set ∪ Z.toSet) ∧
    0 < B.normVal V u (B'_set ∪ Z.toSet) ∧
    statisticMean (V (B.buyerIdx a)) Q (B'_set ∪ Z.toSet) = 1 / 2 ∧
    1 / (5 * K_tax) ≤
      |statisticMean (V (B.buyerIdx u)) Q (B'_set ∪ Z.toSet) -
        statisticMean (V (B.buyerIdx a)) Q (B'_set ∪ Z.toSet)| := by
  intro Q
  let p : Buyer → ℝ := fun i => |B.normVal V i Z.toSet - c i|
  have hcnn : ∀ i : Buyer, 0 ≤ c i := by
    intro i; rw [hc_val i]; exact B.normVal_nonneg V i C_set
  have hZ_nn : ∀ i : Buyer, 0 ≤ B.normVal V i Z.toSet :=
    fun i => B.normVal_nonneg V i Z.toSet
  -- Bound v_i(Z) ≤ c_i + R_i / K_tax in every row
  have hZ_le_cR : ∀ i : Buyer, B.normVal V i Z.toSet ≤ c i + R i / K_tax := by
    intro i
    have hp_le : p i ≤ R i / K_tax := (le_div_iff₀ hK_pos).mpr (by rw [mul_comm]; exact hCover i)
    have hz_le : B.normVal V i Z.toSet ≤ c i + p i := by
      have habs := le_abs_self (B.normVal V i Z.toSet - c i)
      dsimp [p]; linarith
    linarith
  -- (1) Null rows remain null
  have hNull : ∀ i : Buyer, B' i = 0 →
      B.normVal V i Z.toSet = 0 ∧ B.normVal V i (B'_set ∪ Z.toSet) = 0 := by
    intro i hBi0
    have hd := hDecomp i
    have hci0 : c i = 0 := by linarith [hEnn i, hcnn i, hRnn i]
    have hRi0 : R i = 0 := by linarith [hEnn i, hcnn i, hRnn i]
    have hZi_le := hZ_le_cR i
    rw [hci0, hRi0, zero_div, add_zero] at hZi_le
    have hZi0 : B.normVal V i Z.toSet = 0 := le_antisymm hZi_le (hZ_nn i)
    refine ⟨hZi0, ?_⟩
    rw [B.normVal_union_disjoint V i hDisjB'Z Z.measurableSet, ← hB'_val i, hBi0, hZi0, add_zero]
  -- Apply reserve funding estimate with α = 1 and failing row w
  have hTrigger1 : (1 : ℝ) * c w < p w := by
    dsimp [p]
    have hpos_sub : 0 < B.normVal V w Z.toSet - c w := by linarith
    rw [abs_of_pos hpos_sub]
    linarith
  have hSmall1 : 2 * e_star + ((1 : ℝ) * K_tax)⁻¹ + ω ≤ 1 / 2 := by
    simpa using hSmallTail
  obtain ⟨hFundingStrict_Bw, _, hFundingAll⟩ :=
    reserve_funding_estimate_strict (p := p) (α := 1) hDecomp hEnn hcnn hK_pos hCover hTail
      hShareRange zero_lt_one hTrigger1
  obtain ⟨_, hpu_gt⟩ :=
    auxiliary_attainer_funding (p := p) (α := 1) hDecomp hEnn hcnn hK_pos hCover hTail
      hShareRange zero_lt_one hTrigger1 hSmall1 hBu_pos hAttain_u
  -- (2a) v_i(Z) / B'_i ≤ 2 / K_tax + ω on every positive row
  have hZ_share : ∀ i : Buyer, 0 < B' i → B.normVal V i Z.toSet / B' i ≤ 2 / K_tax + ω := by
    intro i hBi
    have hci_lt : c i / B' i < K_tax⁻¹ + ω := by
      simpa using (hFundingAll i hBi).1
    have hRi_le_B : R i ≤ B' i := by
      rw [hDecomp i]; linarith [hEnn i, hcnn i]
    have hRK_share : (R i / K_tax) / B' i ≤ 1 / K_tax := by
      rw [div_div, mul_comm K_tax (B' i), ← div_div]
      have hRB1 : R i / B' i ≤ 1 := (div_le_one hBi).mpr hRi_le_B
      exact div_le_div_of_nonneg_right hRB1 hK_pos.le
    calc B.normVal V i Z.toSet / B' i
        ≤ (c i + R i / K_tax) / B' i :=
          div_le_div_of_nonneg_right (hZ_le_cR i) hBi.le
      _ = c i / B' i + (R i / K_tax) / B' i := add_div _ _ _
      _ ≤ (1 / K_tax + ω) + 1 / K_tax := by
          rw [← inv_eq_one_div]
          rw [← inv_eq_one_div] at hRK_share
          linarith
      _ = 2 / K_tax + ω := by ring
  -- (2b) Depot-only shortfall bound
  have hShortfall : ∀ (A : Buyer → Title → ℝ) (M : Buyer ≃ Title) (i : Buyer),
      let A' := tableAfterDepotWithdrawal B V A d_dep Z.toSet
      (M i ≠ d_dep → G.rowShortfall A' M i ≤ G.rowShortfall A M i) ∧
      (M i = d_dep → G.rowShortfall A' M i ≤ G.rowShortfall A M i + B.normVal V i Z.toSet) ∧
      (0 < B' i → (G.rowShortfall A' M i - G.rowShortfall A M i) / B' i ≤ 2 / K_tax + ω) := by
    intro A M i A'
    have hA'_le : ∀ l : Title, A' i l ≤ A i l := by
      intro l
      dsimp [A', tableAfterDepotWithdrawal]
      split_ifs
      · linarith [hZ_nn i]
      · exact le_rfl
    have hNonDep : M i ≠ d_dep → G.rowShortfall A' M i ≤ G.rowShortfall A M i := by
      intro hne
      have hMi : A' i (M i) = A i (M i) := by
        dsimp [A', tableAfterDepotWithdrawal]; simp [hne]
      unfold BipOpenGraph.rowShortfall
      split_ifs with hneN
      · refine Finset.sup'_le hneN _ fun l hl => ?_
        calc A' i l - A' i (M i) ≤ A i l - A i (M i) := by rw [hMi]; linarith [hA'_le l]
          _ ≤ (G.neighbors i).sup' hneN (fun l' => A i l' - A i (M i)) :=
            Finset.le_sup' (fun l' => A i l' - A i (M i)) hl
      · exact le_rfl
    have hDep : M i = d_dep →
        G.rowShortfall A' M i ≤ G.rowShortfall A M i + B.normVal V i Z.toSet := by
      intro heq
      have hMi : A' i (M i) = A i (M i) - B.normVal V i Z.toSet := by
        dsimp [A', tableAfterDepotWithdrawal]; simp [heq]
      unfold BipOpenGraph.rowShortfall
      split_ifs with hneN
      · refine Finset.sup'_le hneN _ fun l hl => ?_
        calc A' i l - A' i (M i)
            ≤ A i l - (A i (M i) - B.normVal V i Z.toSet) := by rw [hMi]; linarith [hA'_le l]
          _ = (A i l - A i (M i)) + B.normVal V i Z.toSet := by ring
          _ ≤ (G.neighbors i).sup' hneN (fun l' => A i l' - A i (M i)) + B.normVal V i Z.toSet := by
            linarith [Finset.le_sup' (fun l' => A i l' - A i (M i)) hl]
      · simp [hZ_nn i]
    refine ⟨hNonDep, hDep, fun hBi => ?_⟩
    have hdiff_le : G.rowShortfall A' M i - G.rowShortfall A M i ≤ B.normVal V i Z.toSet := by
      by_cases hM : M i = d_dep
      · linarith [hDep hM]
      · linarith [hNonDep hM, hZ_nn i]
    calc (G.rowShortfall A' M i - G.rowShortfall A M i) / B' i
        ≤ B.normVal V i Z.toSet / B' i := div_le_div_of_nonneg_right hdiff_le hBi.le
      _ ≤ 2 / K_tax + ω := hZ_share i hBi
  -- (3) Mean separation on B'_set ∪ Z.toSet
  have hBa_pos : 0 < B' a := by
    rw [hDecomp a]; linarith [hEnn a, hca_pos, hRnn a]
  have hUnionVal : ∀ j : Buyer, B.normVal V j (B'_set ∪ Z.toSet) = B' j + B.normVal V j Z.toSet := by
    intro j
    rw [B.normVal_union_disjoint V j hDisjB'Z Z.measurableSet, ← hB'_val j]
  have hUnionPos_a : 0 < B.normVal V a (B'_set ∪ Z.toSet) := by
    rw [hUnionVal a]; linarith [hZ_nn a]
  have hUnionPos_u : 0 < B.normVal V u (B'_set ∪ Z.toSet) := by
    rw [hUnionVal u]; linarith [hZ_nn u]
  have hUnionMeas : MeasurableSet (B'_set ∪ Z.toSet) := hB'_meas.union Z.measurableSet
  have hZ_sub_U : Z.toSet ⊆ B'_set ∪ Z.toSet := Set.subset_union_right
  have hC_sub_U : C_set ⊆ B'_set ∪ Z.toSet := hC_sub_B'.trans Set.subset_union_left
  have hMeanU_a : statisticMean (V (B.buyerIdx a)) Q (B'_set ∪ Z.toSet) = 1 / 2 := by
    rw [statisticMean_calPrefixStatistic B V a Z.measurableSet hC_meas hUnionMeas hZ_sub_U
      hC_sub_U hUnionPos_a, ← hc_val a, ha_att, sub_self, zero_div, add_zero]
  have hMeanU_diff :
      |statisticMean (V (B.buyerIdx u)) Q (B'_set ∪ Z.toSet) -
        statisticMean (V (B.buyerIdx a)) Q (B'_set ∪ Z.toSet)| =
        p u / (2 * (B' u + B.normVal V u Z.toSet)) := by
    rw [statisticMean_calPrefixStatistic B V u Z.measurableSet hC_meas hUnionMeas hZ_sub_U
      hC_sub_U hUnionPos_u, hMeanU_a, add_sub_cancel_left, ← hc_val u, hUnionVal u, abs_div]
    have hdenom_pos : 0 < 2 * (B' u + B.normVal V u Z.toSet) := by linarith [hZ_nn u]
    rw [abs_of_pos hdenom_pos]
  have hSep : 1 / (5 * K_tax) ≤
      |statisticMean (V (B.buyerIdx u)) Q (B'_set ∪ Z.toSet) -
        statisticMean (V (B.buyerIdx a)) Q (B'_set ∪ Z.toSet)| := by
    rw [hMeanU_diff]
    have hZu_quarter : B.normVal V u Z.toSet ≤ (1 / 4 : ℝ) * B' u := by
      have h1 : B.normVal V u Z.toSet / B' u ≤ 1 / 4 := (hZ_share u hBu_pos).trans hQuarter
      exact (div_le_iff₀ hBu_pos).mp h1
    have hDenom_le : 2 * (B' u + B.normVal V u Z.toSet) ≤ (5 / 2 : ℝ) * B' u := by
      linarith
    have hDenom_pos : 0 < 2 * (B' u + B.normVal V u Z.toSet) := by linarith [hZ_nn u]
    have hpu_lower : B' u / (2 * K_tax) < p u := by
      have h1 := (lt_div_iff₀ hBu_pos).mp hpu_gt
      have h2 : 1 / (2 * K_tax) * B' u = B' u / (2 * K_tax) := by ring
      linarith
    calc 1 / (5 * K_tax)
        = (B' u / (2 * K_tax)) / ((5 / 2 : ℝ) * B' u) := by
          field_simp [hBu_pos.ne', hK_pos.ne']
      _ ≤ (B' u / (2 * K_tax)) / (2 * (B' u + B.normVal V u Z.toSet)) := by
          apply div_le_div_of_nonneg_left (by positivity) hDenom_pos hDenom_le
      _ ≤ p u / (2 * (B' u + B.normVal V u Z.toSet)) :=
          div_le_div_of_nonneg_right hpu_lower.le hDenom_pos.le
  exact ⟨hNull, hZ_share, hShortfall, hUnionPos_a, hUnionPos_u, hMeanU_a, hSep⟩

end ReserveFundingAndLemmaC3

/-! ## Section 5: Two-Arm Whole-Slot Delivery & Lemma C.4 (`res:C.4`, Shell Boundary Shifts) -/

section TwoArmDelivery

/-! ### Two-Arm Whole-Slot Swaps (Section C.3, lines 2092–2102) -/

/-- First depot host after exchanging arms `X ⊆ H₁` and `Y ⊆ H₂`: `(H₁ \ X) ∪ Y`. -/
def armSwappedHost1 (H₁ X Y : Set ℝ) : Set ℝ :=
  (H₁ \ X) ∪ Y

/-- Second depot host after exchanging arms `X ⊆ H₁` and `Y ⊆ H₂`: `(H₂ \ Y) ∪ X`. -/
def armSwappedHost2 (H₂ X Y : Set ℝ) : Set ℝ :=
  (H₂ \ Y) ∪ X

/-- Signed arm difference `z_i = v_i(X) - v_i(Y)` in row `i` (Section C.3, line 2094). -/
noncomputable def armDiff {n : ℕ} {Buyer : Type}
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (X Y : Set ℝ) (i : Buyer) : ℝ :=
  B.normVal V i X - B.normVal V i Y

/-- Exchanging equal-reference arms `X ⊆ H₁` and `Y ⊆ H₂` between two disjoint depot hosts
`H₁, H₂` keeps the hosts disjoint, preserves both reference buyer values, changes the first host
by `-z_i` in row `i`, and changes the second host by `+z_i` in row `i` (lines 2093–2095). -/
theorem armSwappedHosts_spec {n : ℕ} {Buyer : Type}
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation) (r_ref : Buyer)
    {H₁ H₂ X Y : Set ℝ}
    (hDisjH : Disjoint H₁ H₂)
    (hXH₁ : X ⊆ H₁) (hYH₂ : Y ⊆ H₂)
    (hX_meas : MeasurableSet X) (hY_meas : MeasurableSet Y)
    (hEqRef : B.normVal V r_ref X = B.normVal V r_ref Y) :
    Disjoint (armSwappedHost1 H₁ X Y) (armSwappedHost2 H₂ X Y) ∧
    (∀ i : Buyer,
      B.normVal V i (armSwappedHost1 H₁ X Y) = B.normVal V i H₁ - armDiff B V X Y i ∧
      B.normVal V i (armSwappedHost2 H₂ X Y) = B.normVal V i H₂ + armDiff B V X Y i) ∧
    B.normVal V r_ref (armSwappedHost1 H₁ X Y) = B.normVal V r_ref H₁ ∧
    B.normVal V r_ref (armSwappedHost2 H₂ X Y) = B.normVal V r_ref H₂ := by
  have hDisjSwap : Disjoint (armSwappedHost1 H₁ X Y) (armSwappedHost2 H₂ X Y) := by
    unfold armSwappedHost1 armSwappedHost2
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1 with ⟨hxH₁, hxNotX⟩ | hxY <;> rcases hx2 with ⟨hxH₂, hxNotY⟩ | hxX
    · exact Set.disjoint_left.mp hDisjH hxH₁ hxH₂
    · exact hxNotX hxX
    · exact hxNotY hxY
    · exact Set.disjoint_left.mp hDisjH (hXH₁ hxX) (hYH₂ hxY)
  have hVals : ∀ i : Buyer,
      B.normVal V i (armSwappedHost1 H₁ X Y) = B.normVal V i H₁ - armDiff B V X Y i ∧
      B.normVal V i (armSwappedHost2 H₂ X Y) = B.normVal V i H₂ + armDiff B V X Y i := by
    intro i
    have hDiff1 : B.normVal V i (H₁ \ X) + B.normVal V i X = B.normVal V i H₁ := by
      rw [← B.normVal_union_disjoint V i disjoint_sdiff_self_left hX_meas,
        Set.sdiff_union_of_subset hXH₁]
    have hDiff2 : B.normVal V i (H₂ \ Y) + B.normVal V i Y = B.normVal V i H₂ := by
      rw [← B.normVal_union_disjoint V i disjoint_sdiff_self_left hY_meas,
        Set.sdiff_union_of_subset hYH₂]
    have hd1 : Disjoint (H₁ \ X) Y :=
      (hDisjH.mono_left Set.sdiff_subset).mono_right hYH₂
    have hd2 : Disjoint (H₂ \ Y) X :=
      (hDisjH.symm.mono_left Set.sdiff_subset).mono_right hXH₁
    constructor
    · unfold armSwappedHost1 armDiff
      rw [B.normVal_union_disjoint V i hd1 hY_meas]
      linarith
    · unfold armSwappedHost2 armDiff
      rw [B.normVal_union_disjoint V i hd2 hX_meas]
      linarith
  refine ⟨hDisjSwap, hVals, ?_, ?_⟩
  · rw [(hVals r_ref).1]; unfold armDiff; linarith
  · rw [(hVals r_ref).2]; unfold armDiff; linarith

/-- Updated score table after delivering two depot hosts `(U_j, U_h)` (replacing `(H₁, H₂)` at
depot `d_dep`) to distinct targets `(j, h)` via home backups / public replacements `(B_j, B_h)`,
omitting a move whenever the target equals `d_dep` (Section C.3, lines 2095–2097). -/
noncomputable def deliverTwoHostsTable {n : ℕ} {Buyer Title : Type} [DecidableEq Title]
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (A : Buyer → Title → ℝ) (d_dep j h : Title)
    (H₁ H₂ B_j B_h U_j U_h : Set ℝ) (i : Buyer) (l : Title) : ℝ :=
  A i l
    + (if l = j then
        B.normVal V i U_j - (if j = d_dep then B.normVal V i H₁ else B.normVal V i B_j)
      else 0)
    + (if l = h then
        B.normVal V i U_h - (if h = d_dep then B.normVal V i H₂ else B.normVal V i B_h)
      else 0)
    + (if l = d_dep then
        (if j = d_dep then 0 else B.normVal V i B_j - B.normVal V i H₁) +
        (if h = d_dep then 0 else B.normVal V i B_h - B.normVal V i H₂)
      else 0)

private lemma sum_matching_ite_col {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [DecidableEq Title]
    (M : Buyer ≃ Title) (l₀ : Title) (f : Buyer → ℝ) :
    (∑ i : Buyer, if M i = l₀ then f i else 0) = f (M.symm l₀) := by
  have heq : (fun i : Buyer => if M i = l₀ then f i else 0) =
      (fun i : Buyer => if i = M.symm l₀ then f i else 0) := by
    funext i
    by_cases h : i = M.symm l₀
    · subst h; simp
    · have h2 : M i ≠ l₀ := fun hm => h (by rw [← hm]; simp)
      simp only [h, h2, ↓reduceIte]
  rw [heq]
  simp

/-- Two-arm whole-slot delivery theorem (Section C.3, lines 2092–2102):
given two intact eligible public slots `H₁, H₂` at depot `d_dep` (`|v_i(H₁) - v_i(H₂)| ≤ 2 * e_0 * b_i`)
containing equal-reference arms `X ⊆ H₁, Y ⊆ H₂` (`z_i = v_i(X) - v_i(Y)`), distinct target titles
`j ≠ h`, and home backups / public replacements `B_j` at `j` (differing from `H₁, H₂` by
`≤ 5 * e_0 * b_i` on `G.readers j ∪ G.readers d_dep` when `j ≠ d_dep`) and `B_h` at `h` (differing
from `H₁, H₂` by `≤ 5 * e_0 * b_i` on `G.readers h ∪ G.readers d_dep` when `h ≠ d_dep`):
1. Every column `l ∉ {j, h, d_dep}` is completely unchanged under both delivery orders (`A_pos`, `A_neg`).
2. Before the arm exchange, whole-slot swaps change every open entry `(i, l) ∈ G.edges` by at most
   `10 * e_0 * b_i` (`≤ 5 * e_0 * b_i` at non-depot targets).
3. Delivering the arm-exchanged hosts `(H₂', H₁')` vs `(H₁', H₂')` to `(j, h)` realizes
   `+(z_{M⁻¹(j)} - z_{M⁻¹(h)})` and `-(z_{M⁻¹(j)} - z_{M⁻¹(h)})` in matching weights `matchingScore`
   for every perfect matching `M ∈ G.perfectMatchings`, up to error at most
   `5 * e_0 * b_{M⁻¹(j)} + 5 * e_0 * b_{M⁻¹(h)} + 10 * e_0 * b_{M⁻¹(d_dep)}`. -/
theorem two_arm_whole_slot_delivery {n : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (G : BipOpenGraph Buyer Title) (A : Buyer → Title → ℝ)
    (r_ref : Buyer) (d_dep j h : Title) (hjh : j ≠ h)
    {H₁ H₂ X Y B_j B_h : Set ℝ} {e0 : ℝ} {b : Buyer → ℝ}
    (hDisjH : Disjoint H₁ H₂)
    (hXH₁ : X ⊆ H₁) (hYH₂ : Y ⊆ H₂)
    (hX_meas : MeasurableSet X) (hY_meas : MeasurableSet Y)
    (hEqRef : B.normVal V r_ref X = B.normVal V r_ref Y)
    (he0_nn : 0 ≤ e0)
    (hb_nn : ∀ i : Buyer, 0 ≤ b i)
    (hPubDiam : ∀ i : Buyer, |B.normVal V i H₁ - B.normVal V i H₂| ≤ 2 * e0 * b i)
    (hBj_err : j ≠ d_dep → ∀ i ∈ G.readers j ∪ G.readers d_dep,
      |B.normVal V i B_j - B.normVal V i H₁| ≤ 5 * e0 * b i ∧
      |B.normVal V i B_j - B.normVal V i H₂| ≤ 5 * e0 * b i)
    (hBh_err : h ≠ d_dep → ∀ i ∈ G.readers h ∪ G.readers d_dep,
      |B.normVal V i B_h - B.normVal V i H₁| ≤ 5 * e0 * b i ∧
      |B.normVal V i B_h - B.normVal V i H₂| ≤ 5 * e0 * b i) :
    let H₁' := armSwappedHost1 H₁ X Y
    let H₂' := armSwappedHost2 H₂ X Y
    let z := armDiff B V X Y
    let A_base := deliverTwoHostsTable B V A d_dep j h H₁ H₂ B_j B_h H₂ H₁
    let A_pos := deliverTwoHostsTable B V A d_dep j h H₁ H₂ B_j B_h H₂' H₁'
    let A_neg := deliverTwoHostsTable B V A d_dep j h H₁ H₂ B_j B_h H₁' H₂'
    -- (1) Outside `{j, h, d_dep}`, no score entry changes
    (∀ (i : Buyer) (l : Title), l ≠ j → l ≠ h → l ≠ d_dep →
      A_base i l = A i l ∧ A_pos i l = A i l ∧ A_neg i l = A i l) ∧
    -- (2) Before arm exchange, every open entry changes by at most `10 * e_0 * b_i`
    (∀ (i : Buyer) (l : Title), (i, l) ∈ G.edges →
      |A_base i l - A i l| ≤ 10 * e0 * b i) ∧
    -- (3) Two delivery orders realize `+(z_{M⁻¹(j)} - z_{M⁻¹(h)})` and `-(z_{M⁻¹(j)} - z_{M⁻¹(h)})`
    (∀ M ∈ G.perfectMatchings,
      let errBound := 5 * e0 * b (M.symm j) + 5 * e0 * b (M.symm h) + 10 * e0 * b (M.symm d_dep)
      |(BipOpenGraph.matchingScore A_pos M - BipOpenGraph.matchingScore A M) -
        (z (M.symm j) - z (M.symm h))| ≤ errBound ∧
      |(BipOpenGraph.matchingScore A_neg M - BipOpenGraph.matchingScore A M) -
        (-(z (M.symm j) - z (M.symm h)))| ≤ errBound) := by
  intro H₁' H₂' z A_base A_pos A_neg
  obtain ⟨_, hSwapVals, _, _⟩ :=
    armSwappedHosts_spec B V r_ref hDisjH hXH₁ hYH₂ hX_meas hY_meas hEqRef
  have hUnchanged : ∀ (i : Buyer) (l : Title), l ≠ j → l ≠ h → l ≠ d_dep →
      A_base i l = A i l ∧ A_pos i l = A i l ∧ A_neg i l = A i l := by
    intro i l hlj hlh hld
    simp [A_base, A_pos, A_neg, deliverTwoHostsTable, hlj, hlh, hld]
  -- Helper bounds on the 3 column-swap error terms
  have hTermJ_H2 : ∀ i ∈ G.readers j,
      |B.normVal V i H₂ - (if j = d_dep then B.normVal V i H₁ else B.normVal V i B_j)| ≤
        5 * e0 * b i := by
    intro i hi
    split_ifs with hjd
    · rw [abs_sub_comm]
      have h2 := hPubDiam i
      have hnn : 0 ≤ e0 * b i := mul_nonneg he0_nn (hb_nn i)
      linarith
    · rw [abs_sub_comm]
      exact (hBj_err hjd i (Finset.mem_union_left _ hi)).2
  have hTermJ_H1 : ∀ i ∈ G.readers j,
      |B.normVal V i H₁ - (if j = d_dep then B.normVal V i H₁ else B.normVal V i B_j)| ≤
        5 * e0 * b i := by
    intro i hi
    split_ifs with hjd
    · rw [sub_self, abs_zero]; exact mul_nonneg (by positivity) (hb_nn i)
    · rw [abs_sub_comm]
      exact (hBj_err hjd i (Finset.mem_union_left _ hi)).1
  have hTermH_H1 : ∀ i ∈ G.readers h,
      |B.normVal V i H₁ - (if h = d_dep then B.normVal V i H₂ else B.normVal V i B_h)| ≤
        5 * e0 * b i := by
    intro i hi
    split_ifs with hhd
    · have h2 := hPubDiam i
      have hnn : 0 ≤ e0 * b i := mul_nonneg he0_nn (hb_nn i)
      linarith
    · rw [abs_sub_comm]
      exact (hBh_err hhd i (Finset.mem_union_left _ hi)).1
  have hTermH_H2 : ∀ i ∈ G.readers h,
      |B.normVal V i H₂ - (if h = d_dep then B.normVal V i H₂ else B.normVal V i B_h)| ≤
        5 * e0 * b i := by
    intro i hi
    split_ifs with hhd
    · rw [sub_self, abs_zero]; exact mul_nonneg (by positivity) (hb_nn i)
    · rw [abs_sub_comm]
      exact (hBh_err hhd i (Finset.mem_union_left _ hi)).2
  have hTermD : ∀ i ∈ G.readers d_dep,
      |(if j = d_dep then 0 else B.normVal V i B_j - B.normVal V i H₁) +
       (if h = d_dep then 0 else B.normVal V i B_h - B.normVal V i H₂)| ≤ 10 * e0 * b i := by
    intro i hi
    have h1 : |(if j = d_dep then (0 : ℝ) else B.normVal V i B_j - B.normVal V i H₁)| ≤
        5 * e0 * b i := by
      split_ifs with hjd
      · rw [abs_zero]; exact mul_nonneg (by positivity) (hb_nn i)
      · exact (hBj_err hjd i (Finset.mem_union_right _ hi)).1
    have h2 : |(if h = d_dep then (0 : ℝ) else B.normVal V i B_h - B.normVal V i H₂)| ≤
        5 * e0 * b i := by
      split_ifs with hhd
      · rw [abs_zero]; exact mul_nonneg (by positivity) (hb_nn i)
      · exact (hBh_err hhd i (Finset.mem_union_right _ hi)).2
    have htri := abs_add_le
      (if j = d_dep then (0 : ℝ) else B.normVal V i B_j - B.normVal V i H₁)
      (if h = d_dep then (0 : ℝ) else B.normVal V i B_h - B.normVal V i H₂)
    linarith
  -- (2) Baseline whole-slot entry bound before arm exchange
  have hBaseEntry : ∀ (i : Buyer) (l : Title), (i, l) ∈ G.edges →
      |A_base i l - A i l| ≤ 10 * e0 * b i := by
    intro i l hil
    have hl_read : i ∈ G.readers l := G.mem_readers.mpr hil
    have hnn : 0 ≤ e0 * b i := mul_nonneg he0_nn (hb_nn i)
    dsimp [A_base, deliverTwoHostsTable]
    by_cases hlj : l = j
    · subst hlj
      have hnot_lh : l ≠ h := hjh
      by_cases hld : l = d_dep
      · subst hld
        have hhd : h ≠ l := hjh.symm
        simp only [↓reduceIte, hnot_lh, hhd, zero_add, add_zero]
        have heq_diff : (A i l + (B.normVal V i H₂ - B.normVal V i H₁) +
            (B.normVal V i B_h - B.normVal V i H₂)) - A i l =
            B.normVal V i B_h - B.normVal V i H₁ := by ring
        rw [heq_diff]
        have hb1 := (hBh_err hhd i (Finset.mem_union_right _ hl_read)).1
        linarith
      · simp only [↓reduceIte, hnot_lh, hld, add_zero]
        have heq_diff : (A i l + (B.normVal V i H₂ - B.normVal V i B_j)) - A i l =
            B.normVal V i H₂ - B.normVal V i B_j := by ring
        rw [heq_diff, abs_sub_comm]
        have hb2 := (hBj_err hld i (Finset.mem_union_left _ hl_read)).2
        linarith
    · by_cases hlh : l = h
      · subst hlh
        by_cases hld : l = d_dep
        · subst hld
          have hj_ne_l : j ≠ l := Ne.symm hlj
          simp only [hlj, hj_ne_l, ↓reduceIte, add_zero]
          have heq_diff : (A i l + (B.normVal V i H₁ - B.normVal V i H₂) +
              (B.normVal V i B_j - B.normVal V i H₁)) - A i l =
              B.normVal V i B_j - B.normVal V i H₂ := by ring
          rw [heq_diff]
          have hb2 := (hBj_err hj_ne_l i (Finset.mem_union_right _ hl_read)).2
          linarith
        · simp only [hlj, ↓reduceIte, hld, add_zero]
          have heq_diff : (A i l + (B.normVal V i H₁ - B.normVal V i B_h)) - A i l =
              B.normVal V i H₁ - B.normVal V i B_h := by ring
          rw [heq_diff, abs_sub_comm]
          have hb1 := (hBh_err hld i (Finset.mem_union_left _ hl_read)).1
          linarith
      · by_cases hld : l = d_dep
        · subst hld
          simp only [hlj, hlh, ↓reduceIte, add_zero]
          have heq_diff : (A i l + ((if j = l then 0 else B.normVal V i B_j - B.normVal V i H₁) +
              (if h = l then 0 else B.normVal V i B_h - B.normVal V i H₂))) - A i l =
              (if j = l then 0 else B.normVal V i B_j - B.normVal V i H₁) +
              (if h = l then 0 else B.normVal V i B_h - B.normVal V i H₂) := by ring
          rw [heq_diff]
          exact hTermD i hl_read
        · simp only [hlj, hlh, hld, ↓reduceIte, add_zero, sub_self, abs_zero]
          linarith
  -- Helper evaluating `matchingScore (deliverTwoHostsTable ... U_j U_h) M - matchingScore A M`
  have hMatchDiff : ∀ (U_j U_h : Set ℝ) (M : Buyer ≃ Title),
      BipOpenGraph.matchingScore (deliverTwoHostsTable B V A d_dep j h H₁ H₂ B_j B_h U_j U_h) M -
        BipOpenGraph.matchingScore A M =
      (B.normVal V (M.symm j) U_j -
        (if j = d_dep then B.normVal V (M.symm j) H₁ else B.normVal V (M.symm j) B_j)) +
      (B.normVal V (M.symm h) U_h -
        (if h = d_dep then B.normVal V (M.symm h) H₂ else B.normVal V (M.symm h) B_h)) +
      ((if j = d_dep then 0 else B.normVal V (M.symm d_dep) B_j - B.normVal V (M.symm d_dep) H₁) +
       (if h = d_dep then 0 else B.normVal V (M.symm d_dep) B_h - B.normVal V (M.symm d_dep) H₂)) := by
    intro U_j U_h M
    unfold BipOpenGraph.matchingScore deliverTwoHostsTable
    rw [← Finset.sum_sub_distrib]
    have hsimp : ∀ i : Buyer,
        (A i (M i) +
          (if M i = j then
            B.normVal V i U_j - (if j = d_dep then B.normVal V i H₁ else B.normVal V i B_j) else 0) +
          (if M i = h then
            B.normVal V i U_h - (if h = d_dep then B.normVal V i H₂ else B.normVal V i B_h) else 0) +
          (if M i = d_dep then
            (if j = d_dep then 0 else B.normVal V i B_j - B.normVal V i H₁) +
            (if h = d_dep then 0 else B.normVal V i B_h - B.normVal V i H₂) else 0)) - A i (M i) =
        (if M i = j then
          B.normVal V i U_j - (if j = d_dep then B.normVal V i H₁ else B.normVal V i B_j) else 0) +
        (if M i = h then
          B.normVal V i U_h - (if h = d_dep then B.normVal V i H₂ else B.normVal V i B_h) else 0) +
        (if M i = d_dep then
          (if j = d_dep then 0 else B.normVal V i B_j - B.normVal V i H₁) +
          (if h = d_dep then 0 else B.normVal V i B_h - B.normVal V i H₂) else 0) := fun _ => by ring
    simp_rw [hsimp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_matching_ite_col M j, sum_matching_ite_col M h, sum_matching_ite_col M d_dep]
  refine ⟨hUnchanged, hBaseEntry, fun M hM => ?_⟩
  have hPM : G.IsPerfectMatching M := G.mem_perfectMatchings.mp hM
  have hij_mem : M.symm j ∈ G.readers j := by
    rw [G.mem_readers]; simpa using hPM (M.symm j)
  have hih_mem : M.symm h ∈ G.readers h := by
    rw [G.mem_readers]; simpa using hPM (M.symm h)
  have hid_mem : M.symm d_dep ∈ G.readers d_dep := by
    rw [G.mem_readers]; simpa using hPM (M.symm d_dep)
  constructor
  · -- Positive delivery order: `H₂'` (+z) to `j`, `H₁'` (-z) to `h`
    rw [hMatchDiff H₂' H₁' M, (hSwapVals (M.symm j)).2, (hSwapVals (M.symm h)).1]
    have halg :
        ((B.normVal V (M.symm j) H₂ + z (M.symm j) -
          (if j = d_dep then B.normVal V (M.symm j) H₁ else B.normVal V (M.symm j) B_j)) +
         (B.normVal V (M.symm h) H₁ - z (M.symm h) -
          (if h = d_dep then B.normVal V (M.symm h) H₂ else B.normVal V (M.symm h) B_h)) +
         ((if j = d_dep then 0 else B.normVal V (M.symm d_dep) B_j - B.normVal V (M.symm d_dep) H₁) +
          (if h = d_dep then 0 else B.normVal V (M.symm d_dep) B_h - B.normVal V (M.symm d_dep) H₂))) -
        (z (M.symm j) - z (M.symm h)) =
        (B.normVal V (M.symm j) H₂ -
          (if j = d_dep then B.normVal V (M.symm j) H₁ else B.normVal V (M.symm j) B_j)) +
        (B.normVal V (M.symm h) H₁ -
          (if h = d_dep then B.normVal V (M.symm h) H₂ else B.normVal V (M.symm h) B_h)) +
        ((if j = d_dep then 0 else B.normVal V (M.symm d_dep) B_j - B.normVal V (M.symm d_dep) H₁) +
         (if h = d_dep then 0 else B.normVal V (M.symm d_dep) B_h - B.normVal V (M.symm d_dep) H₂)) := by
      ring
    rw [halg]
    have he1 := hTermJ_H2 (M.symm j) hij_mem
    have he2 := hTermH_H1 (M.symm h) hih_mem
    have he3 := hTermD (M.symm d_dep) hid_mem
    have ha1 := abs_le.mp he1
    have ha2 := abs_le.mp he2
    have ha3 := abs_le.mp he3
    rw [abs_le]; constructor <;> linarith
  · -- Negative delivery order: `H₁'` (-z) to `j`, `H₂'` (+z) to `h`
    rw [hMatchDiff H₁' H₂' M, (hSwapVals (M.symm j)).1, (hSwapVals (M.symm h)).2]
    have halg :
        ((B.normVal V (M.symm j) H₁ - z (M.symm j) -
          (if j = d_dep then B.normVal V (M.symm j) H₁ else B.normVal V (M.symm j) B_j)) +
         (B.normVal V (M.symm h) H₂ + z (M.symm h) -
          (if h = d_dep then B.normVal V (M.symm h) H₂ else B.normVal V (M.symm h) B_h)) +
         ((if j = d_dep then 0 else B.normVal V (M.symm d_dep) B_j - B.normVal V (M.symm d_dep) H₁) +
          (if h = d_dep then 0 else B.normVal V (M.symm d_dep) B_h - B.normVal V (M.symm d_dep) H₂))) -
        (-(z (M.symm j) - z (M.symm h))) =
        (B.normVal V (M.symm j) H₁ -
          (if j = d_dep then B.normVal V (M.symm j) H₁ else B.normVal V (M.symm j) B_j)) +
        (B.normVal V (M.symm h) H₂ -
          (if h = d_dep then B.normVal V (M.symm h) H₂ else B.normVal V (M.symm h) B_h)) +
        ((if j = d_dep then 0 else B.normVal V (M.symm d_dep) B_j - B.normVal V (M.symm d_dep) H₁) +
         (if h = d_dep then 0 else B.normVal V (M.symm d_dep) B_h - B.normVal V (M.symm d_dep) H₂)) := by
      ring
    rw [halg]
    have he1 := hTermJ_H1 (M.symm j) hij_mem
    have he2 := hTermH_H2 (M.symm h) hih_mem
    have he3 := hTermD (M.symm d_dep) hid_mem
    have ha1 := abs_le.mp he1
    have ha2 := abs_le.mp he2
    have ha3 := abs_le.mp he3
    rw [abs_le]; constructor <;> linarith

end TwoArmDelivery

/-! ### Lemma C.4 (`res:C.4`, Withdrawing an anchor by shifting shell boundaries, lines 2108–2132) -/

section ShellBoundaryShifts

/-- `G_shell : Fin k → CakeSlot` forms `k` consecutive shell grants partitioning payment shell `shell`
(`k ≥ 1`, depot `0` first). -/
structure IsConsecutiveShellPartition {k : ℕ} (hk : 1 ≤ k)
    (shell : CakeSlot) (G_shell : Fin k → CakeSlot) : Prop where
  hFirstLeft : (G_shell ⟨0, hk⟩).leftEnd = shell.leftEnd
  hAdj : ∀ (a : ℕ) (ha : a + 1 < k),
    (G_shell ⟨a, Nat.lt_of_succ_lt ha⟩).rightEnd = (G_shell ⟨a + 1, ha⟩).leftEnd
  hLastRight : (G_shell ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).rightEnd = shell.rightEnd

namespace IsConsecutiveShellPartition

lemma rightEnd_le_leftEnd_of_lt {k : ℕ} {hk : 1 ≤ k} {shell : CakeSlot}
    {G_shell : Fin k → CakeSlot} (hP : IsConsecutiveShellPartition hk shell G_shell) :
    ∀ {a b : ℕ} (hb : b < k) (hab : a < b),
      (G_shell ⟨a, Nat.lt_trans hab hb⟩).rightEnd ≤ (G_shell ⟨b, hb⟩).leftEnd
  | _, 0, _, hab => absurd hab (Nat.not_lt_zero _)
  | a, b + 1, hb1, hab => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact (hP.hAdj a hb1).le
      · have ih := hP.rightEnd_le_leftEnd_of_lt (Nat.lt_of_succ_lt hb1) hlt
        exact ih.trans ((G_shell ⟨b, Nat.lt_of_succ_lt hb1⟩).hLe.trans (hP.hAdj b hb1).le)

lemma pairwise_disjoint {k : ℕ} {hk : 1 ≤ k} {shell : CakeSlot}
    {G_shell : Fin k → CakeSlot} (hP : IsConsecutiveShellPartition hk shell G_shell) :
    Pairwise (fun t₁ t₂ : Fin k => Disjoint (G_shell t₁).toSet (G_shell t₂).toSet) := by
  intro t₁ t₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact CakeSlot.disjoint_of_right_le_left
      (hP.rightEnd_le_leftEnd_of_lt t₂.isLt (Fin.lt_def.mp hlt))
  · exact (CakeSlot.disjoint_of_right_le_left
      (hP.rightEnd_le_leftEnd_of_lt t₁.isLt (Fin.lt_def.mp hgt))).symm

lemma subset_shell {k : ℕ} {hk : 1 ≤ k} {shell : CakeSlot}
    {G_shell : Fin k → CakeSlot} (hP : IsConsecutiveShellPartition hk shell G_shell)
    (t : Fin k) :
    (G_shell t).toSet ⊆ shell.toSet := by
  have hL : shell.leftEnd ≤ (G_shell t).leftEnd := by
    rw [← hP.hFirstLeft]
    rcases Nat.eq_zero_or_pos t.val with h0 | hpos
    · have ht0 : t = ⟨0, hk⟩ := Fin.ext h0
      rw [ht0]
    · exact (G_shell ⟨0, hk⟩).hLe.trans (hP.rightEnd_le_leftEnd_of_lt t.isLt hpos)
  have hR : (G_shell t).rightEnd ≤ shell.rightEnd := by
    rw [← hP.hLastRight]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt t.isLt) with heq | hlt
    · have htk : t = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := Fin.ext heq
      rw [htk]
    · exact (hP.rightEnd_le_leftEnd_of_lt (Nat.sub_lt hk Nat.zero_lt_one) hlt).trans
        (G_shell ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).hLe
  exact Set.Ioc_subset_Ioc hL hR

end IsConsecutiveShellPartition

/-- Shell-shift weight `w_idx = (k - idx) / k` for `0`-indexed `idx ∈ {0, ..., k}`
(`w_0 = 1` for depot anchor withdrawal, `w_idx = (k - t + 1) / k` for `1`-indexed `t = idx + 1 ≥ 2`,
and `w_k = 0`; Lemma C.4, lines 2122 & 2126–2127). -/
noncomputable def shellShiftWeight (k idx : ℕ) : ℝ :=
  ((k - idx : ℕ) : ℝ) / (k : ℝ)

lemma shellShiftWeight_zero {k : ℕ} (hk : 1 ≤ k) :
    shellShiftWeight k 0 = 1 := by
  unfold shellShiftWeight
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  simp [hk0]

lemma shellShiftWeight_self (k : ℕ) :
    shellShiftWeight k k = 0 := by
  unfold shellShiftWeight
  simp

lemma shellShiftWeight_bounds {k idx : ℕ} (h1 : 1 ≤ idx) (hlt : idx < k) :
    0 < shellShiftWeight k idx ∧ shellShiftWeight k idx < 1 := by
  unfold shellShiftWeight
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hnum_pos : (0 : ℝ) < ((k - idx : ℕ) : ℝ) := by
    have : 0 < k - idx := by omega
    exact_mod_cast this
  have hnum_lt : ((k - idx : ℕ) : ℝ) < (k : ℝ) := by
    have : k - idx < k := by omega
    exact_mod_cast this
  exact ⟨div_pos hnum_pos hk_pos, (div_lt_one hk_pos).mpr hnum_lt⟩

lemma shellShiftWeight_sub_succ {k idx : ℕ} (hlt : idx < k) :
    shellShiftWeight k idx - shellShiftWeight k (idx + 1) = 1 / (k : ℝ) := by
  unfold shellShiftWeight
  have hsub1 : ((k - idx : ℕ) : ℝ) = (k : ℝ) - (idx : ℝ) := Nat.cast_sub hlt.le
  have hsub2 : ((k - (idx + 1) : ℕ) : ℝ) = (k : ℝ) - ((idx : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hlt)]
    push_cast; rfl
  rw [hsub1, hsub2]
  ring

/-- Single-boundary passing error lemma (Lemma C.4, lines 2125–2126):
when `0 < θ ≤ 1 / 3`, `0 ≤ w ≤ 1`, `c0 ≥ 0`, `r ≥ 0`, `q ≥ 0`, and
`|q - w * r| ≤ θ * (c0 + r + q)`, we have `q ≤ 2 * (c0 + r)` and `|q - w * r| ≤ 3 * θ * (c0 + r)`. -/
lemma shell_shift_pass_error_le {θ w c0 r q : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 3)
    (_hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hc0 : 0 ≤ c0) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hCheck : |q - w * r| ≤ θ * (c0 + r + q)) :
    q ≤ 2 * (c0 + r) ∧ |q - w * r| ≤ 3 * θ * (c0 + r) := by
  have hupper := (abs_le.mp hCheck).2
  have hq_le : q ≤ 2 * (c0 + r) := by nlinarith
  have herr : |q - w * r| ≤ 3 * θ * (c0 + r) := by
    calc |q - w * r| ≤ θ * (c0 + r + q) := hCheck
      _ ≤ θ * (c0 + r + 2 * (c0 + r)) := by nlinarith
      _ = 3 * θ * (c0 + r) := by ring
  exact ⟨hq_le, herr⟩

/-- Construct the `k` consecutive shifted shell grants from original grants `G_shell` and prefix
cut points `x : Fin (k - 1) → ℝ` (`x s` clamped inside `G_shell (s + 1)`). -/
def buildShiftedShellGrants {k : ℕ} (hk : 1 ≤ k) (shell : CakeSlot)
    (G_shell : Fin k → CakeSlot) (hPart : IsConsecutiveShellPartition hk shell G_shell)
    (x : Fin (k - 1) → ℝ) (t : Fin k) : CakeSlot :=
  let leftPt : ℝ :=
    if ht0 : t.val = 0 then
      shell.leftEnd
    else
      (G_shell t).clamp (x ⟨t.val - 1, by omega⟩)
  let rightPt : ℝ :=
    if htn : t.val + 1 < k then
      (G_shell ⟨t.val + 1, htn⟩).clamp (x ⟨t.val, by omega⟩)
    else
      shell.rightEnd
  have hL0 : 0 ≤ leftPt := by
    dsimp [leftPt]
    split_ifs with ht0
    · exact shell.hLeft
    · exact (G_shell t).hLeft.trans ((G_shell t).leftEnd_le_clamp _)
  have hLR : leftPt ≤ rightPt := by
    dsimp [leftPt, rightPt]
    split_ifs with ht0 htn htn
    · rw [← hPart.hFirstLeft]
      have ht_eq : (⟨0, hk⟩ : Fin k) = t := Fin.ext ht0.symm
      rw [ht_eq]
      exact (G_shell t).hLe.trans
        ((hPart.hAdj t.val htn).le.trans ((G_shell ⟨t.val + 1, htn⟩).leftEnd_le_clamp _))
    · exact shell.hLe
    · exact ((G_shell t).clamp_le_rightEnd _).trans
        ((hPart.hAdj t.val htn).le.trans ((G_shell ⟨t.val + 1, htn⟩).leftEnd_le_clamp _))
    · have htk : t = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      calc (G_shell t).clamp (x ⟨t.val - 1, by omega⟩)
          ≤ (G_shell t).rightEnd := (G_shell t).clamp_le_rightEnd _
        _ = shell.rightEnd := by rw [htk, hPart.hLastRight]
  have hR1 : rightPt ≤ 1 := by
    dsimp [rightPt]
    split_ifs with htn
    · exact ((G_shell ⟨t.val + 1, htn⟩).clamp_le_rightEnd _).trans (G_shell ⟨t.val + 1, htn⟩).hRight
    · exact shell.hRight
  {
    leftEnd := leftPt
    rightEnd := rightPt
    hLeft := hL0
    hLe := hLR
    hRight := hR1
  }

lemma buildShiftedShellGrants_partition {k : ℕ} (hk : 1 ≤ k) (shell : CakeSlot)
    (G_shell : Fin k → CakeSlot) (hPart : IsConsecutiveShellPartition hk shell G_shell)
    (x : Fin (k - 1) → ℝ) :
    IsConsecutiveShellPartition hk shell (buildShiftedShellGrants hk shell G_shell hPart x) := by
  refine {
    hFirstLeft := by simp [buildShiftedShellGrants]
    hAdj := fun a ha => by
      dsimp [buildShiftedShellGrants]
      simp [ha]
    hLastRight := by
      dsimp [buildShiftedShellGrants]
      have hnot : ¬ (k - 1 + 1 < k) := by omega
      simp [hnot]
  }

/-- Outcome of Lemma C.4 (`res:C.4`, lines 2108–2119). -/
inductive ShellShiftOutcome (Buyer : Type) (k : ℕ) where
  | passed (shiftedGrants : Fin k → CakeSlot)
  | failed (stepIdx : Fin k) (cropQ : CakeSlot) (weight : ℝ) (badReader : Buyer)

/-- Net loss incurred by buyer `i` at title `l` when anchor `R` is withdrawn from depot `d_dep`
and shell grants `G_shell` are replaced by shifted shell grants `G'_shell` (lines 2113, 2126–2128). -/
noncomputable def anchorShiftNetLoss {n k : ℕ} {Buyer Title : Type} [DecidableEq Title]
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (titleOrder : Fin k ≃ Title) (hk : 1 ≤ k)
    (R : Set ℝ) (G_shell G'_shell : Fin k → CakeSlot)
    (i : Buyer) (l : Title) : ℝ :=
  (if l = titleOrder ⟨0, hk⟩ then B.normVal V i R else 0) +
  (B.normVal V i (G_shell (titleOrder.symm l)).toSet -
    B.normVal V i (G'_shell (titleOrder.symm l)).toSet)

section ShellShiftProtocol

open Classical

/-- Robertson–Webb subroutine for Lemma C.4 (`res:C.4`, p. 40, lines 2108–2132):
for each grant `t ∈ {1, ..., k - 1}` (`0`-indexed, i.e., `2, ..., k` in `1`-indexed), shifts prefix
`Q_t` of `G_shell t` of `u`-value `w_t * v_u(R)` to `G_shell (t - 1)` and reads `Q_t` at all
entrance readers of titles `t - 1` and `t` (`≤ 2 * G_ent.numEdges + 2 * k` queries). -/
noncomputable def withdrawAnchorShiftShellTree {n k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (hk : 1 ≤ k)
    (B : EntranceBank n Buyer)
    (G_ent : BipOpenGraph Buyer Title)
    (titleOrder : Fin k ≃ Title)
    (shell : CakeSlot)
    (G_shell : Fin k → CakeSlot)
    (hPart : IsConsecutiveShellPartition hk shell G_shell)
    (u : Buyer) (valR c0 : Buyer → ℝ) (θ : ℝ) :
    RWTree n (ShellShiftOutcome Buyer k) :=
  let stepFn (s : Fin (k - 1)) : RWTree n (ℝ × (Buyer → ℝ)) :=
    let t : Fin k := ⟨s.val + 1, by omega⟩
    let t_prev : Fin k := ⟨s.val, by omega⟩
    let w_s : ℝ := shellShiftWeight k (s.val + 1)
    let aud_s : Finset Buyer :=
      G_ent.readers (titleOrder t_prev) ∪ G_ent.readers (titleOrder t)
    (B.evalNormSlot u (G_shell t)).bind fun valGt =>
      (B.markNormTarget u (G_shell t) valGt (w_s * valR u)).bind fun x_s =>
        let Q_s := (G_shell t).prefixAt x_s
        (B.evalSlotOnFinset Q_s aud_s).map fun qVals => (x_s, qVals)
  (runFin (k - 1) stepFn).map fun stepOut =>
    let xPt (s : Fin (k - 1)) : ℝ := (stepOut s).1
    let qVals (s : Fin (k - 1)) : Buyer → ℝ := (stepOut s).2
    let aud (s : Fin (k - 1)) : Finset Buyer :=
      G_ent.readers (titleOrder ⟨s.val, by omega⟩) ∪
      G_ent.readers (titleOrder ⟨s.val + 1, by omega⟩)
    if hFail : ∃ (s : Fin (k - 1)), ∃ i ∈ aud s,
        θ * (c0 i + valR i + qVals s i) <
          |qVals s i - shellShiftWeight k (s.val + 1) * valR i| then
      let s := Classical.choose hFail
      let i := Classical.choose (Classical.choose_spec hFail)
      let t : Fin k := ⟨s.val + 1, by omega⟩
      .failed t ((G_shell t).prefixAt (xPt s)) (shellShiftWeight k (s.val + 1)) i
    else
      .passed (buildShiftedShellGrants hk shell G_shell hPart xPt)

/-- Query-count bound for Lemma C.4: `∑_{s < k - 1} (2 + |readers(s) ∪ readers(s + 1)|) ≤
2 * G_ent.numEdges + 2 * k`. -/
lemma shellShift_query_bound {k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (G_ent : BipOpenGraph Buyer Title) (titleOrder : Fin k ≃ Title) :
    (∑ s : Fin (k - 1),
      (2 + (G_ent.readers (titleOrder ⟨s.val, by omega⟩) ∪
        G_ent.readers (titleOrder ⟨s.val + 1, by omega⟩)).card)) ≤
      2 * G_ent.numEdges + 2 * k := by
  have hsum_deg : (∑ t : Fin k, G_ent.titleDeg (titleOrder t)) = G_ent.numEdges := by
    rw [Equiv.sum_comp titleOrder G_ent.titleDeg, G_ent.sum_titleDeg]
  let embL : Fin (k - 1) ↪ Fin k :=
    ⟨fun s => ⟨s.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
  let embR : Fin (k - 1) ↪ Fin k :=
    ⟨fun s => ⟨s.val + 1, by omega⟩, fun a b h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have hL : (∑ s : Fin (k - 1), G_ent.titleDeg (titleOrder (embL s))) ≤ G_ent.numEdges := by
    rw [← Finset.sum_map Finset.univ embL (fun t => G_ent.titleDeg (titleOrder t)), ← hsum_deg]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hR : (∑ s : Fin (k - 1), G_ent.titleDeg (titleOrder (embR s))) ≤ G_ent.numEdges := by
    rw [← Finset.sum_map Finset.univ embR (fun t => G_ent.titleDeg (titleOrder t)), ← hsum_deg]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  calc (∑ s : Fin (k - 1),
        (2 + (G_ent.readers (titleOrder ⟨s.val, by omega⟩) ∪
          G_ent.readers (titleOrder ⟨s.val + 1, by omega⟩)).card))
      ≤ ∑ s : Fin (k - 1),
          (2 + (G_ent.titleDeg (titleOrder (embL s)) + G_ent.titleDeg (titleOrder (embR s)))) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have hu : (G_ent.readers (titleOrder ⟨s.val, by omega⟩) ∪
            G_ent.readers (titleOrder ⟨s.val + 1, by omega⟩)).card ≤
            G_ent.titleDeg (titleOrder (embL s)) + G_ent.titleDeg (titleOrder (embR s)) :=
          Finset.card_union_le _ _
        exact Nat.add_le_add_left hu 2
    _ = 2 * (k - 1) +
        (∑ s : Fin (k - 1), G_ent.titleDeg (titleOrder (embL s))) +
        (∑ s : Fin (k - 1), G_ent.titleDeg (titleOrder (embR s))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
        omega
    _ ≤ 2 * G_ent.numEdges + 2 * k := by omega

/-- **Lemma C.4 (`res:C.4`, p. 40: Withdrawing an anchor by shifting shell boundaries, lines 2108–2132)**:
given nonempty anchor `R` disjoint from payment shell `shell` (`v_u(R) > 0`, `v_u(R) ≤ F / (100 * k)`),
`k` consecutive shell grants `G_shell` in `shell` (depot `titleOrder 0` first, with
`v_u(G_shell t) ≥ F / (4 * k)` for `t ≥ 1`), `0 < θ ≤ 1 / 3`, and reserve baseline `c0 i ≥ 0`,
`withdrawAnchorShiftShellTree` runs in at most `2 * G_ent.numEdges + 2 * k` Robertson–Webb queries
and for *every* legal sequence of replies EITHER:
* **`.passed G'_shell`**: leaves `k` consecutive shifted shell grants `G'_shell` in `shell` such that
  every open entrance incidence `(i, l) ∈ G_ent.edges` loses `(1 / (k : ℝ)) * v_i(R)` up to error
  at most `6 * θ * (c_i^0 + v_i(R))` (so the common `(1 / k) * v_i(R)` cancels in every between-title
  comparison up to `12 * θ * (c_i^0 + v_i(R))`!), OR
* **`.failed t Q w i`**: finds `t` (`1 ≤ t.val < k`), crop `Q` inside `G_shell t` (hence disjoint from
  `R`), weight `w = (k - t.val) / k ∈ (0, 1]`, and affected entrance reader `i` of title `t - 1` or `t`
  with `v_u(Q) = w * v_u(R) > 0` and `|v_i(Q) - w * v_i(R)| > θ * (c_i^0 + v_i(R) + v_i(Q))`
  (satisfying all hypotheses of Lemma A.2 for any actual reserve `C_actual` with `v_i(C_actual) ≤ c_i^0`). -/
theorem lemma_C4_withdraw_anchor_shift_shell {n k : ℕ} {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    (hk : 1 ≤ k)
    (B : EntranceBank n Buyer) (V : Fin n → CakeValuation)
    (G_ent : BipOpenGraph Buyer Title)
    (titleOrder : Fin k ≃ Title)
    (shell : CakeSlot)
    (G_shell : Fin k → CakeSlot)
    (hPart : IsConsecutiveShellPartition hk shell G_shell)
    {R : Set ℝ} (hDisjRShell : Disjoint R shell.toSet)
    {u : Buyer} {F θ : ℝ} {valR c0 : Buyer → ℝ}
    (hF_pos : 0 < F)
    (hvalR : ∀ i : Buyer, valR i = B.normVal V i R)
    (hRu_pos : 0 < B.normVal V u R)
    (hRu_le : B.normVal V u R ≤ F / (100 * (k : ℝ)))
    (hShell_ge : ∀ t : Fin k, 0 < t.val → F / (4 * (k : ℝ)) ≤ B.normVal V u (G_shell t).toSet)
    (hc0_nn : ∀ i : Buyer, 0 ≤ c0 i)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 3) :
    RWTree.Spec V
      (fun out => match out with
        | .passed G'_shell =>
            IsConsecutiveShellPartition hk shell G'_shell ∧
            (∀ (i : Buyer) (l : Title), (i, l) ∈ G_ent.edges →
              |anchorShiftNetLoss B V titleOrder hk R G_shell G'_shell i l -
                (1 / (k : ℝ)) * B.normVal V i R| ≤
                6 * θ * (c0 i + B.normVal V i R)) ∧
            (∀ (A : Buyer → Title → ℝ) (i : Buyer) (l₁ l₂ : Title),
              (i, l₁) ∈ G_ent.edges → (i, l₂) ∈ G_ent.edges →
              let A' := fun i' l' =>
                A i' l' - anchorShiftNetLoss B V titleOrder hk R G_shell G'_shell i' l'
              |(A' i l₁ - A' i l₂) - (A i l₁ - A i l₂)| ≤
                12 * θ * (c0 i + B.normVal V i R))
        | .failed t Q w i =>
            ∃ hpos : 1 ≤ t.val,
              Q.toSet ⊆ (G_shell t).toSet ∧
              Disjoint R Q.toSet ∧
              w = shellShiftWeight k t.val ∧
              0 < w ∧ w ≤ 1 ∧
              i ∈ G_ent.readers (titleOrder ⟨t.val - 1, by omega⟩) ∪
                G_ent.readers (titleOrder t) ∧
              B.normVal V u Q.toSet = w * B.normVal V u R ∧
              0 < B.normVal V u Q.toSet ∧
              θ * (c0 i + B.normVal V i R + B.normVal V i Q.toSet) <
                |B.normVal V i Q.toSet - w * B.normVal V i R| ∧
              (∀ C_actual : Set ℝ, B.normVal V i C_actual ≤ c0 i →
                0 < θ ∧ θ ≤ 1 ∧ 0 < w ∧ w ≤ 1 ∧ Disjoint R Q.toSet ∧
                B.normVal V u Q.toSet = w * B.normVal V u R ∧
                0 < B.normVal V u Q.toSet ∧
                θ * (B.normVal V i C_actual + B.normVal V i R + B.normVal V i Q.toSet) <
                  |B.normVal V i Q.toSet - w * B.normVal V i R|))
      (2 * G_ent.numEdges + 2 * k)
      (withdrawAnchorShiftShellTree hk B G_ent titleOrder shell G_shell hPart u valR c0 θ) := by
  unfold withdrawAnchorShiftShellTree
  let aud (s : Fin (k - 1)) : Finset Buyer :=
    G_ent.readers (titleOrder ⟨s.val, by omega⟩) ∪
    G_ent.readers (titleOrder ⟨s.val + 1, by omega⟩)
  let stepPost (s : Fin (k - 1)) (res : ℝ × (Buyer → ℝ)) : Prop :=
    let t : Fin k := ⟨s.val + 1, by omega⟩
    let w_s := shellShiftWeight k (s.val + 1)
    B.MarkPost V u (G_shell t) (w_s * B.normVal V u R) res.1 ∧
    ∀ j ∈ aud s, res.2 j = B.normVal V j ((G_shell t).prefixAt res.1).toSet
  have hStepSpec : ∀ s : Fin (k - 1),
      RWTree.Spec V (stepPost s) (2 + (aud s).card)
        (let t : Fin k := ⟨s.val + 1, by omega⟩
         let w_s : ℝ := shellShiftWeight k (s.val + 1)
         (B.evalNormSlot u (G_shell t)).bind fun valGt =>
           (B.markNormTarget u (G_shell t) valGt (w_s * valR u)).bind fun x_s =>
             (B.evalSlotOnFinset ((G_shell t).prefixAt x_s) (aud s)).map fun qVals =>
               (x_s, qVals)) := by
    intro s
    let t : Fin k := ⟨s.val + 1, by omega⟩
    let w_s : ℝ := shellShiftWeight k (s.val + 1)
    obtain ⟨hw_pos, hw_lt1⟩ := shellShiftWeight_bounds (Nat.le_add_left 1 s.val) t.isLt
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hTarget_nn : 0 ≤ w_s * valR u := by
      rw [hvalR u]; exact mul_nonneg hw_pos.le hRu_pos.le
    have hTarget_fit : w_s * valR u ≤ B.normVal V u (G_shell t).toSet := by
      rw [hvalR u]
      have h1 : w_s * B.normVal V u R < 1 * (F / (100 * (k : ℝ))) := by
        calc w_s * B.normVal V u R < 1 * B.normVal V u R :=
              mul_lt_mul_of_pos_right hw_lt1 hRu_pos
          _ ≤ 1 * (F / (100 * (k : ℝ))) := by linarith
      have h2 : F / (100 * (k : ℝ)) < F / (4 * (k : ℝ)) := by
        apply div_lt_div_of_pos_left hF_pos (by positivity) (by linarith)
      have h3 := hShell_ge t (Nat.succ_pos s.val)
      linarith
    have hEqQ : 1 + (1 + (aud s).card) = 2 + (aud s).card := by omega
    rw [← hEqQ]
    refine (B.spec_evalNormSlot V u (G_shell t)).bind fun valGt hvalGt => ?_
    refine (B.spec_markNormTarget V u (G_shell t) hvalGt hTarget_nn
      (hTarget_fit.trans_eq hvalGt.symm)).bind fun x_s hx_s => ?_
    refine (B.spec_evalSlotOnFinset V ((G_shell t).prefixAt x_s) (aud s)).map fun qVals hqVals => ?_
    rw [hvalR u] at hx_s
    exact ⟨hx_s, hqVals⟩
  have hRunSpec := spec_runFin (V := V) (k - 1) stepPost (fun s => 2 + (aud s).card) _ hStepSpec
  refine (hRunSpec.map fun stepOut hAll => ?_).mono_budget
    (shellShift_query_bound G_ent titleOrder)
  dsimp only
  let xPt (s : Fin (k - 1)) : ℝ := (stepOut s).1
  let qVals (s : Fin (k - 1)) : Buyer → ℝ := (stepOut s).2
  split_ifs with hFail
  · -- Failure branch: extract `s`, `i`, `t = s + 1`, `Q_s`, `w_s`, and verify Lemma A.2 hypotheses
    let s := Classical.choose hFail
    let i := Classical.choose (Classical.choose_spec hFail)
    obtain ⟨hi_aud, hStrict⟩ := Classical.choose_spec (Classical.choose_spec hFail)
    let t : Fin k := ⟨s.val + 1, by omega⟩
    let Q := (G_shell t).prefixAt (xPt s)
    let w := shellShiftWeight k (s.val + 1)
    obtain ⟨hw_pos, hw_lt1⟩ := shellShiftWeight_bounds (Nat.le_add_left 1 s.val) t.isLt
    obtain ⟨hMark_u, hEval_Q⟩ := hAll s
    have hQu : B.normVal V u Q.toSet = w * B.normVal V u R := hMark_u.2.2.1
    have hQu_pos : 0 < B.normVal V u Q.toSet := by
      rw [hQu]; exact mul_pos hw_pos hRu_pos
    have hQi_eq : (stepOut s).2 i = B.normVal V i Q.toSet := hEval_Q i hi_aud
    rw [hQi_eq, hvalR i] at hStrict
    have hQ_sub : Q.toSet ⊆ (G_shell t).toSet := (G_shell t).prefixAt_subset (xPt s)
    have hDisjRQ : Disjoint R Q.toSet :=
      hDisjRShell.mono_right (hQ_sub.trans (hPart.subset_shell t))
    dsimp only
    refine ⟨Nat.le_add_left 1 s.val, hQ_sub, hDisjRQ, rfl, hw_pos, hw_lt1.le, ?_,
      hQu, hQu_pos, hStrict, ?_⟩
    · have hprev : (⟨t.val - 1, by omega⟩ : Fin k) = ⟨s.val, by omega⟩ := by
        apply Fin.ext
        change (s.val + 1) - 1 = s.val
        omega
      rwa [hprev]
    · intro C_actual hC_le
      have hθ1 : θ ≤ 1 := by linarith
      have hStrictC : θ * (B.normVal V i C_actual + B.normVal V i R + B.normVal V i Q.toSet) <
          |B.normVal V i Q.toSet - w * B.normVal V i R| := by
        calc θ * (B.normVal V i C_actual + B.normVal V i R + B.normVal V i Q.toSet)
            ≤ θ * (c0 i + B.normVal V i R + B.normVal V i Q.toSet) := by nlinarith
          _ < |B.normVal V i Q.toSet - w * B.normVal V i R| := hStrict
      exact ⟨hθ_pos, hθ1, hw_pos, hw_lt1.le, hDisjRQ, hQu, hQu_pos, hStrictC⟩
  · -- Pass branch: all boundary checks passed!
    let G'_shell := buildShiftedShellGrants hk shell G_shell hPart xPt
    have hPart' : IsConsecutiveShellPartition hk shell G'_shell :=
      buildShiftedShellGrants_partition hk shell G_shell hPart xPt
    -- Single-step error bound `|v_i(Q_s) - w_{s+1} * v_i(R)| ≤ 3 * θ * (c0 i + v_i(R))` for `i ∈ aud s`
    have hPassStep : ∀ (s : Fin (k - 1)), ∀ i ∈ aud s,
        |B.normVal V i ((G_shell ⟨s.val + 1, by omega⟩).prefixAt (xPt s)).toSet -
          shellShiftWeight k (s.val + 1) * B.normVal V i R| ≤
          3 * θ * (c0 i + B.normVal V i R) := by
      intro s i hi
      have hs_lt : s.val + 1 < k := by omega
      have hcheck : |(stepOut s).2 i - shellShiftWeight k (s.val + 1) * valR i| ≤
          θ * (c0 i + valR i + (stepOut s).2 i) := by
        by_contra hgt
        exact hFail ⟨s, i, hi, not_le.mp hgt⟩
      obtain ⟨_, hEval_Q⟩ := hAll s
      rw [hEval_Q i hi, hvalR i] at hcheck
      obtain ⟨hw_pos, hw_lt1⟩ :=
        shellShiftWeight_bounds (k := k) (idx := s.val + 1) (Nat.le_add_left 1 s.val) hs_lt
      exact (shell_shift_pass_error_le hθ_pos hθ_le hw_pos.le hw_lt1.le
        (hc0_nn i) (B.normVal_nonneg V i R)
        (B.normVal_nonneg V i ((G_shell ⟨s.val + 1, hs_lt⟩).prefixAt (xPt s)).toSet) hcheck).2
    -- Prove exact value relation `v_i(G_t) - v_i(G'_t) = v_i(Q_{t-1}) - v_i(Q_t)` (with 0 at boundaries)
    have hGrantDiff : ∀ (i : Buyer) (t : Fin k),
        B.normVal V i (G_shell t).toSet - B.normVal V i (G'_shell t).toSet =
          (if ht0 : t.val = 0 then 0
           else B.normVal V i ((G_shell t).prefixAt (xPt ⟨t.val - 1, by omega⟩)).toSet) -
          (if htn : t.val + 1 < k then
             B.normVal V i ((G_shell ⟨t.val + 1, htn⟩).prefixAt (xPt ⟨t.val, by omega⟩)).toSet
           else 0) := by
      intro i t
      by_cases ht0 : t.val = 0
      · have ht_eq : t = ⟨0, hk⟩ := Fin.ext ht0
        subst ht_eq
        by_cases htn : (⟨0, hk⟩ : Fin k).val + 1 < k
        · -- `G'_shell 0 = G_shell 0 ∪ Q_0`
          have h1k : 1 < k := htn
          have hUnion : (G'_shell ⟨0, hk⟩).toSet =
              (G_shell ⟨0, hk⟩).toSet ∪ ((G_shell ⟨1, h1k⟩).prefixAt (xPt ⟨0, by omega⟩)).toSet := by
            dsimp [G'_shell, buildShiftedShellGrants, CakeSlot.toSet, CakeSlot.prefixAt]
            simp only [h1k, ↓reduceDIte]
            rw [← hPart.hFirstLeft]
            have hadj0 : (G_shell ⟨0, hk⟩).rightEnd = (G_shell ⟨1, h1k⟩).leftEnd :=
              hPart.hAdj 0 h1k
            have hleR : (G_shell ⟨0, hk⟩).rightEnd ≤
                (G_shell ⟨1, h1k⟩).clamp (xPt ⟨0, by omega⟩) :=
              hadj0.le.trans ((G_shell ⟨1, h1k⟩).leftEnd_le_clamp _)
            rw [← hadj0]
            exact (Set.Ioc_union_Ioc_eq_Ioc (G_shell ⟨0, hk⟩).hLe hleR).symm
          have hDisj : Disjoint (G_shell ⟨0, hk⟩).toSet
              ((G_shell ⟨1, h1k⟩).prefixAt (xPt ⟨0, by omega⟩)).toSet :=
            CakeSlot.disjoint_of_right_le_left (hPart.hAdj 0 h1k).le
          rw [hUnion, B.normVal_union_disjoint V i hDisj (CakeSlot.measurableSet _)]
          dsimp
          simp only [h1k, ↓reduceDIte]
          ring
        · -- `k = 1`, `t = 0`: `G'_shell 0 = G_shell 0`
          have hnot1k : ¬ (1 < k) := htn
          have hSame : (G'_shell ⟨0, hk⟩).toSet = (G_shell ⟨0, hk⟩).toSet := by
            have hk1_eq : k - 1 = 0 := by omega
            dsimp [G'_shell, buildShiftedShellGrants, CakeSlot.toSet]
            simp only [hnot1k, ↓reduceDIte]
            rw [hPart.hFirstLeft]
            have hlast := hPart.hLastRight
            have hidx : (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k) = ⟨0, hk⟩ :=
              Fin.ext hk1_eq
            rw [hidx] at hlast
            rw [hlast]
          rw [hSame]
          dsimp
          simp only [hnot1k, ↓reduceDIte, sub_self]
      · -- `0 < t.val`
        let s_prev : Fin (k - 1) := ⟨t.val - 1, by omega⟩
        have hSplitGt : B.normVal V i (G_shell t).toSet =
            B.normVal V i ((G_shell t).prefixAt (xPt s_prev)).toSet +
            B.normVal V i ((G_shell t).suffixAt (xPt s_prev)).toSet := by
          rw [← B.normVal_union_disjoint V i ((G_shell t).disjoint_prefixAt_suffixAt (xPt s_prev))
            (CakeSlot.measurableSet _), (G_shell t).prefixAt_union_suffixAt (xPt s_prev)]
        by_cases htn : t.val + 1 < k
        · -- Interior title: `G'_t = suffixAt(G_t) ∪ Q_t`
          have hUnion : (G'_shell t).toSet =
              ((G_shell t).suffixAt (xPt s_prev)).toSet ∪
              ((G_shell ⟨t.val + 1, htn⟩).prefixAt (xPt ⟨t.val, by omega⟩)).toSet := by
            dsimp [G'_shell, buildShiftedShellGrants, CakeSlot.toSet,
              CakeSlot.suffixAt, CakeSlot.prefixAt, s_prev]
            simp only [ht0, ↓reduceDIte, htn]
            have hadj_t : (G_shell t).rightEnd = (G_shell ⟨t.val + 1, htn⟩).leftEnd :=
              hPart.hAdj t.val htn
            have hleR : (G_shell t).rightEnd ≤
                (G_shell ⟨t.val + 1, htn⟩).clamp (xPt ⟨t.val, by omega⟩) :=
              hadj_t.le.trans ((G_shell ⟨t.val + 1, htn⟩).leftEnd_le_clamp _)
            rw [← hadj_t]
            exact (Set.Ioc_union_Ioc_eq_Ioc ((G_shell t).clamp_le_rightEnd _) hleR).symm
          have hDisj : Disjoint ((G_shell t).suffixAt (xPt s_prev)).toSet
              ((G_shell ⟨t.val + 1, htn⟩).prefixAt (xPt ⟨t.val, by omega⟩)).toSet :=
            CakeSlot.disjoint_of_right_le_left (hPart.hAdj t.val htn).le
          rw [hSplitGt, hUnion, B.normVal_union_disjoint V i hDisj (CakeSlot.measurableSet _)]
          simp only [ht0, ↓reduceDIte, htn, s_prev]
          ring
        · -- Last title (`t.val = k - 1`, `t.val > 0`): `G'_t = suffixAt(G_t)`
          have htk : t = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
            apply Fin.ext
            change t.val = k - 1
            omega
          have hEqSuf : (G'_shell t).toSet = ((G_shell t).suffixAt (xPt s_prev)).toSet := by
            dsimp [G'_shell, buildShiftedShellGrants, CakeSlot.toSet, CakeSlot.suffixAt, s_prev]
            simp only [ht0, ↓reduceDIte, htn]
            have hR : (G_shell t).rightEnd = shell.rightEnd := by
              rw [htk, hPart.hLastRight]
            rw [hR]
          rw [hSplitGt, hEqSuf]
          simp only [ht0, ↓reduceDIte, htn, s_prev]
          ring
    -- Main incidence loss bound: `|netLoss i l - (1 / k) * v_i(R)| ≤ 6 * θ * (c0 i + v_i(R))`
    have hNetLossBound : ∀ (i : Buyer) (l : Title), (i, l) ∈ G_ent.edges →
        |anchorShiftNetLoss B V titleOrder hk R G_shell G'_shell i l -
          (1 / (k : ℝ)) * B.normVal V i R| ≤
          6 * θ * (c0 i + B.normVal V i R) := by
      intro i l hil
      let t := titleOrder.symm l
      have hl_eq : l = titleOrder t := (titleOrder.apply_symm_apply l).symm
      have hi_read : i ∈ G_ent.readers (titleOrder t) := by
        rw [← hl_eq]; exact G_ent.mem_readers.mpr hil
      have hErr3_nn : 0 ≤ 3 * θ * (c0 i + B.normVal V i R) :=
        mul_nonneg (by positivity) (add_nonneg (hc0_nn i) (B.normVal_nonneg V i R))
      unfold anchorShiftNetLoss
      change |((if l = titleOrder ⟨0, hk⟩ then B.normVal V i R else 0) +
        (B.normVal V i (G_shell t).toSet - B.normVal V i (G'_shell t).toSet)) -
        (1 / (k : ℝ)) * B.normVal V i R| ≤ _
      rw [hGrantDiff i t]
      have hw_diff := shellShiftWeight_sub_succ t.isLt
      have hl_dep_iff : (l = titleOrder ⟨0, hk⟩) ↔ (t.val = 0) := by
        rw [hl_eq]
        exact ⟨fun h => congrArg Fin.val (titleOrder.injective h),
          fun h => congrArg titleOrder (Fin.ext h)⟩
      -- Bound the incoming shift error at `t` (comparing with `shellShiftWeight k t.val * v_i(R)`)
      have hInErr :
          |((if l = titleOrder ⟨0, hk⟩ then B.normVal V i R else 0) +
            (if ht0 : t.val = 0 then 0
             else B.normVal V i ((G_shell t).prefixAt (xPt ⟨t.val - 1, by omega⟩)).toSet)) -
           shellShiftWeight k t.val * B.normVal V i R| ≤
          3 * θ * (c0 i + B.normVal V i R) := by
        by_cases ht0 : t.val = 0
        · have hld : l = titleOrder ⟨0, hk⟩ := hl_dep_iff.mpr ht0
          simp only [hld, ↓reduceIte, ht0, ↓reduceDIte, add_zero, shellShiftWeight_zero hk,
            one_mul, sub_self, abs_zero]
          exact hErr3_nn
        · have hnld : l ≠ titleOrder ⟨0, hk⟩ := fun h => ht0 (hl_dep_iff.mp h)
          simp only [hnld, ↓reduceIte, ht0, ↓reduceDIte, zero_add]
          let s_prev : Fin (k - 1) := ⟨t.val - 1, by omega⟩
          have ht_succ : (⟨s_prev.val + 1, by omega⟩ : Fin k) = t :=
            Fin.ext (by dsimp [s_prev]; omega)
          have hi_aud : i ∈ aud s_prev := by
            dsimp [aud]
            rw [ht_succ]
            exact Finset.mem_union_right _ hi_read
          have hp := hPassStep s_prev i hi_aud
          have hidx_eq : s_prev.val + 1 = t.val := by dsimp [s_prev]; omega
          simpa [ht_succ, hidx_eq] using hp
      -- Bound the outgoing shift error at `t + 1` (comparing with `shellShiftWeight k (t.val + 1) * v_i(R)`)
      have hOutErr :
          |(if htn : t.val + 1 < k then
             B.normVal V i ((G_shell ⟨t.val + 1, htn⟩).prefixAt (xPt ⟨t.val, by omega⟩)).toSet
            else 0) -
           shellShiftWeight k (t.val + 1) * B.normVal V i R| ≤
          3 * θ * (c0 i + B.normVal V i R) := by
        by_cases htn : t.val + 1 < k
        · simp only [htn, ↓reduceDIte]
          let s_cur : Fin (k - 1) := ⟨t.val, by omega⟩
          have hi_aud : i ∈ aud s_cur := Finset.mem_union_left _ hi_read
          exact hPassStep s_cur i hi_aud
        · have htk : t.val + 1 = k := by omega
          simp only [htn, ↓reduceDIte]
          rw [htk, shellShiftWeight_self k, zero_mul, sub_zero, abs_zero]
          exact hErr3_nn
      -- Combine incoming and outgoing errors using `w_t - w_{t+1} = 1 / k`
      have hDecompAlg :
          ((if l = titleOrder ⟨0, hk⟩ then B.normVal V i R else 0) +
           ((if ht0 : t.val = 0 then 0
             else B.normVal V i ((G_shell t).prefixAt (xPt ⟨t.val - 1, by omega⟩)).toSet) -
            (if htn : t.val + 1 < k then
              B.normVal V i ((G_shell ⟨t.val + 1, htn⟩).prefixAt (xPt ⟨t.val, by omega⟩)).toSet
             else 0))) -
          (1 / (k : ℝ)) * B.normVal V i R =
          (((if l = titleOrder ⟨0, hk⟩ then B.normVal V i R else 0) +
            (if ht0 : t.val = 0 then 0
             else B.normVal V i ((G_shell t).prefixAt (xPt ⟨t.val - 1, by omega⟩)).toSet)) -
           shellShiftWeight k t.val * B.normVal V i R) -
          ((if htn : t.val + 1 < k then
             B.normVal V i ((G_shell ⟨t.val + 1, htn⟩).prefixAt (xPt ⟨t.val, by omega⟩)).toSet
            else 0) -
           shellShiftWeight k (t.val + 1) * B.normVal V i R) := by
        rw [← hw_diff]
        ring
      rw [hDecompAlg]
      have ha := abs_le.mp hInErr
      have hb := abs_le.mp hOutErr
      rw [abs_le]; constructor <;> linarith
    dsimp only
    refine ⟨hPart', hNetLossBound, ?_⟩
    intro A i l₁ l₂ hl₁ hl₂
    have he1 := abs_le.mp (hNetLossBound i l₁ hl₁)
    have he2 := abs_le.mp (hNetLossBound i l₂ hl₂)
    change |((A i l₁ - anchorShiftNetLoss B V titleOrder hk R G_shell G'_shell i l₁) -
      (A i l₂ - anchorShiftNetLoss B V titleOrder hk R G_shell G'_shell i l₂)) -
      (A i l₁ - A i l₂)| ≤ 12 * θ * (c0 i + B.normVal V i R)
    rw [abs_le]; constructor <;> linarith

end ShellShiftProtocol

end ShellBoundaryShifts

end LeanCubic.UpperBound
