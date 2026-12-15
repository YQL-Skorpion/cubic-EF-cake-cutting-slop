import LeanCubic.UpperBound.OracleDenseLoop
import LeanCubic.UpperBound.OracleDensePrelim
import LeanCubic.UpperBound.OracleDensePrelimFull
import LeanCubic.UpperBound.OracleDenseStockPrelim
import LeanCubic.UpperBound.OracleDenseAuditG3
import LeanCubic.UpperBound.OracleDenseAuditF5
import LeanCubic.UpperBound.OracleDenseAuditGlue
import LeanCubic.UpperBound.OracleDensePayPlan
import LeanCubic.UpperBound.DensePlacements
import LeanCubic.UpperBound.PathCertificates
import LeanCubic.UpperBound.CyclePacking

/-!
# The preliminary stage of a dense level-`j` call with the stock of Section C.2

`runDenseC2Prelim` is the preliminary stage of a dense call at level `1 ≤ j ≤ H` (Sections C.2,
F.2 and G.1, Appendix D). It extends `OracleDenseStockPrelim` by actually preparing the stock of
Section C.2: the two layouts are built from the stock's special slots, its home backups, its
foreground pairs and its cutoff reserve `C_0`, and the hand-off carries a `PreparedStockValid`
stock. The stage either returns an outcome that it has verified, or hands the loop and the audit
a `C2PrelimReady` whose `C2PrelimReady.Valid` bundles `DensePrelimState.Valid`,
`DenseAuditExtValid` and `PreparedStockValid`.

## The protocol

1. *Appendix D first.* Every row reads `W`. If some class misses the cap of the private fit, we
   pay a heavy private batch at once (`OracleDenseStockPrelim.payTree`, Lemma D.1).
2. *The stock.* We run `TK.prepareStockMemo` on the working slot, read by the rows' incoming
   readers, with stock size `m = stockM K j` (`stockM_bounds` shows `1 ≤ m ≤ k`), precision
   `x = N^{-83}` (`q = x^6`, `η = x^17`, `δ_raw = x^100`), the call's reference buyer, and the depot
   `depot₀`. A failed `F`-test is a discrepancy on the intact slot, since `δ_raw ≥ N^{-c_disc}`.
3. *The reserve.* A reserve reading above `τ = N^{-7000}` of the slot is a discrepancy with the
   cutoff attainer, whose reading is at most `2 δ_raw / q` (Section F.2).
4. *Arms and calibration.* Every incoming class reads both arms of every foreground pair. For fine
   stock every row reads the calibration host, and the retained component's buyers with a positive
   reserve cut the prefix of Lemma C.3 (`cutCalibrationPrefixTree`). The reserve check guarantees
   that their marks fit on the host.
5. *The layouts* (Section F.2). The stock's special slots give `W_1, W_2`, the spares, `T_1, T_2`,
   the anchor host and the calibration host. In layout `a`, every title holds its two home
   backups, a grant of `T_a` and a base grant, and the depot also holds `W_{1-a}`, `T_{1-a}`, the
   anchor host, the spares, the calibration host, the arms and the leftover stock. The working slot
   `W_a` and, unless the stock is equal, the reserve `C_0` are held unspent. The reference buyer
   cuts each shell into `k` equal consecutive grants, the depot's first, and cuts the base
   remainder into base grants whose targets give every title the same reference value plus its
   subsidy. The audience of every title tests every piece placed there, and a failed test is a
   discrepancy on the intact slot.
6. *Pruning and debits.* As in `OracleDenseStockPrelim`, a non-elementary surviving graph whose
   account can be read again is returned as a graph division, and otherwise the children's tables
   are converted through at most five debit intervals on `W_a` (Section D.1).

The main results are `runDenseC2Prelim_spec`, with at most `(30/64) levelWorkBudget C_w K j`
queries for `C_w ≥ C_w_c2`, and the callback `c2PrelimRunner` of `OracleDenseLoop`.

## Choices that differ from a literal reading of the sources

* *Reference buyer and depot of the stock.* We use the call's reference buyer `inp.r_ref`, which
  cuts every other piece, and the depot `depot₀`: the incoming private depot of an enclosed call,
  and otherwise a title with the fewest incoming reader classes, as Section F.2 prescribes for an
  enclosed and a direct entrance. The local backups are read by the readers of the depot, which
  costs `6 k` times its number of reader classes. At the root of a level `j₀ ≥ 2`, the heavy title
  `childDepot` of the retained component can have about `k` reader classes, and `6 k^2` queries
  exceed the level budget. A retained heavy component always exists at a dense level
  (`OracleDensePrelim.exists_heavyBuyer`), and the child still uses its buyer `childRef` and its
  heavy title `childDepot`, as in `OracleDensePrelim`.
* *The leftover.* `PreparedStockValid` records the stock's pieces but not that they exhaust the
  bank: unused panel slots, discarded slots and the rest of `W_c` are not recorded. We subtract the
  recorded pieces from `W` (`subtractAll`, at most `2k + 2m + 11` slots), park the leftover at the
  depot ("park the unused slots at the depot"), and let the reference buyer read it.
* *Balancing the depot.* The depot's base target is lowered by the reference value of what it
  parks, instead of cutting extra slots for the other titles.
* *The reserve check* compares with the threshold `τ`. It covers the check `zHost i < bVal i` of
  Lemma C.3, since a calibration host is worth at least `F - δ_raw > τ`.
* *Foreground arms* are parked at the depot with a fixed orientation. Appendix E's choice of sites
  (Lemmas C.1 and C.2, `CyclePacking`) is not made here. `DensePlacementMeta` records its inputs,
  and the audit extension records the pairs as faces.
* *Tolerances.* Every placed piece is tested at `δ = N^{-c_disc}` rather than `δ_raw`, so that a
  failed test is a discrepancy. Since the depot holds up to `6k + 21` pieces, every open score is
  transferred within `20 k δ` rather than `5 δ`.
-/

namespace LeanCubic.UpperBound.OracleDenseC2Prelim

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDensePrelim
open LeanCubic.UpperBound.OracleDensePrelimFull
open LeanCubic.UpperBound.OracleDenseStockPrelim
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Removing sub-slots from a slot -/

section Subtract

/-- Pairwise disjoint slots. -/
def PW (L : List CakeSlot) : Prop := L.Pairwise fun S T => Disjoint S.toSet T.toSet

open Classical in
/-- The nonempty parts of `p` to the left and to the right of `X`. -/
noncomputable def cutAround (p X : CakeSlot) : List CakeSlot :=
  [p.prefixAt X.leftEnd, p.suffixAt X.rightEnd].filter fun S => S.leftEnd < S.rightEnd

lemma toSet_eq_empty {S : CakeSlot} (h : ¬ S.leftEnd < S.rightEnd) : S.toSet = ∅ := by
  ext x
  simp only [CakeSlot.toSet, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and, not_le]
  intro hx
  linarith [le_of_not_gt h]

lemma slotListSet_filter_nonempty (L : List CakeSlot) :
    TK.slotListSet (L.filter fun S => decide (S.leftEnd < S.rightEnd)) = TK.slotListSet L := by
  induction L with
  | nil => rfl
  | cons S L ih =>
      rw [List.filter_cons, TK.slotListSet_cons]
      by_cases h : S.leftEnd < S.rightEnd
      · simp only [h, decide_true, ite_true, TK.slotListSet_cons, ih]
      · simp only [h, decide_false, Bool.false_eq_true, ite_false, ih, toSet_eq_empty h,
          Set.empty_union]

lemma cutAround_set (p X : CakeSlot) :
    TK.slotListSet (cutAround p X) = p.toSet \ X.toSet := by
  classical
  unfold cutAround
  rw [slotListSet_filter_nonempty, TK.slotListSet_cons, TK.slotListSet_singleton]
  ext x
  simp only [CakeSlot.toSet, CakeSlot.prefixAt, CakeSlot.suffixAt, CakeSlot.clamp,
    Set.mem_union, Set.mem_Ioc, Set.mem_sdiff, not_and, not_le]
  have hX := X.hLe
  have hp := p.hLe
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨⟨h1, h2.trans (max_le hp (min_le_right _ _))⟩, fun h3 => ?_⟩
      exfalso
      have : x ≤ min X.leftEnd p.rightEnd := by
        rcases le_max_iff.mp h2 with h | h
        · linarith
        · exact h
      linarith [min_le_left X.leftEnd p.rightEnd]
    · refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) h1, h2⟩, fun h3 => ?_⟩
      have : min X.rightEnd p.rightEnd < x := lt_of_le_of_lt (le_max_right _ _) h1
      rcases min_lt_iff.mp this with h | h
      · exact h
      · linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases hxl : x ≤ X.leftEnd
    · exact Or.inl ⟨h1, le_max_of_le_right (le_min hxl h2)⟩
    · have hxr : X.rightEnd < x := h3 (lt_of_not_ge hxl)
      exact Or.inr ⟨max_lt h1 (min_lt_iff.mpr (Or.inl hxr)), h2⟩

lemma mem_slotListSet {L : List CakeSlot} {S : CakeSlot} (h : S ∈ L) :
    S.toSet ⊆ TK.slotListSet L := by
  intro x hx
  simp only [TK.slotListSet, Set.mem_iUnion]
  exact ⟨S, h, hx⟩

lemma cutAround_sub {p X S : CakeSlot} (hS : S ∈ cutAround p X) :
    S.toSet ⊆ p.toSet \ X.toSet := by
  rw [← cutAround_set]; exact mem_slotListSet hS

lemma cutAround_pw (p X : CakeSlot) : PW (cutAround p X) := by
  classical
  unfold cutAround PW
  refine List.Pairwise.filter _ (List.pairwise_pair.mpr ?_)
  rw [Set.disjoint_left]
  intro x h1 h2
  simp only [CakeSlot.toSet, CakeSlot.prefixAt, CakeSlot.suffixAt, CakeSlot.clamp,
    Set.mem_Ioc] at h1 h2
  have hX := X.hLe
  have b1 : x ≤ min X.leftEnd p.rightEnd := by
    rcases le_max_iff.mp h1.2 with h | h
    · linarith [h1.1]
    · exact h
  have b2 : min X.rightEnd p.rightEnd < x := lt_of_le_of_lt (le_max_right _ _) h2.1
  rcases min_lt_iff.mp b2 with h | h
  · linarith [min_le_left X.leftEnd p.rightEnd]
  · linarith [h2.2]

/-- `X` lies strictly inside `p`, so that removing it leaves two parts. -/
def Inside (X p : CakeSlot) : Prop := p.leftEnd < X.leftEnd ∧ X.rightEnd < p.rightEnd

lemma cutAround_length_le (p X : CakeSlot) : (cutAround p X).length ≤ 2 := by
  classical
  unfold cutAround
  exact (List.length_filter_le _ _).trans (by simp)

lemma cutAround_length_le_one {p X : CakeSlot} (h : ¬ Inside X p) :
    (cutAround p X).length ≤ 1 := by
  classical
  unfold cutAround Inside at *
  simp only [List.filter_cons, List.filter_nil]
  have hX := X.hLe
  by_cases h1 : (p.prefixAt X.leftEnd).leftEnd < (p.prefixAt X.leftEnd).rightEnd
  · by_cases h2 : (p.suffixAt X.rightEnd).leftEnd < (p.suffixAt X.rightEnd).rightEnd
    · exfalso
      apply h
      simp only [CakeSlot.prefixAt, CakeSlot.suffixAt, CakeSlot.clamp] at h1 h2
      have a1 : p.leftEnd < min X.leftEnd p.rightEnd := by
        rcases lt_max_iff.mp h1 with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      have a2 : min X.rightEnd p.rightEnd < p.rightEnd := lt_of_le_of_lt (le_max_right _ _) h2
      refine ⟨lt_of_lt_of_le a1 (min_le_left _ _), ?_⟩
      rcases min_lt_iff.mp a2 with h | h
      · exact h
      · exact absurd h (lt_irrefl _)
    · simp [h1, h2]
  · by_cases h2 : (p.suffixAt X.rightEnd).leftEnd < (p.suffixAt X.rightEnd).rightEnd <;>
      simp [h1, h2]

/-- At most one slot of a disjoint list strictly contains `X`. -/
lemma Inside.not_disjoint {X p q : CakeSlot} (hp : Inside X p) (hq : Inside X q) :
    ¬ Disjoint p.toSet q.toSet := by
  intro hd
  have hX := X.hLe
  have h1 : X.rightEnd ∈ p.toSet := ⟨by linarith [hp.1], hp.2.le⟩
  have h2 : X.rightEnd ∈ q.toSet := ⟨by linarith [hq.1], hq.2.le⟩
  exact Set.disjoint_left.mp hd h1 h2

/-- Remove `X` from every slot of a list. -/
noncomputable def subtractList (L : List CakeSlot) (X : CakeSlot) : List CakeSlot :=
  L.flatMap fun p => cutAround p X

lemma subtractList_set (L : List CakeSlot) (X : CakeSlot) :
    TK.slotListSet (subtractList L X) = TK.slotListSet L \ X.toSet := by
  induction L with
  | nil => simp [subtractList]
  | cons p L ih =>
      unfold subtractList at *
      rw [List.flatMap_cons, TK.slotListSet_append, ih, cutAround_set, TK.slotListSet_cons,
        Set.union_sdiff_distrib]

lemma subtractList_pw {L : List CakeSlot} (hL : PW L) (X : CakeSlot) : PW (subtractList L X) := by
  unfold subtractList PW
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => cutAround_pw p X, ?_⟩
  refine hL.imp_of_mem fun {p q} _ _ hpq => ?_
  intro S hS T hT
  exact hpq.mono ((cutAround_sub hS).trans Set.sdiff_subset)
    ((cutAround_sub hT).trans Set.sdiff_subset)

lemma subtractList_length_of_not {L : List CakeSlot} {X : CakeSlot}
    (h : ∀ p ∈ L, ¬ Inside X p) : (subtractList L X).length ≤ L.length := by
  induction L with
  | nil => simp [subtractList]
  | cons p L ih =>
      unfold subtractList at *
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := cutAround_length_le_one (h p List.mem_cons_self)
      have h2 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      omega

lemma subtractList_length {L : List CakeSlot} (hL : PW L) (X : CakeSlot) :
    (subtractList L X).length ≤ L.length + 1 := by
  induction L with
  | nil => simp [subtractList]
  | cons p L ih =>
      obtain ⟨hp, hL'⟩ := List.pairwise_cons.mp hL
      unfold subtractList at *
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      by_cases hin : Inside X p
      · have h0 : ∀ q ∈ L, ¬ Inside X q := fun q hq hq' => hin.not_disjoint hq' (hp q hq)
        have h1 := cutAround_length_le p X
        have h2 := subtractList_length_of_not h0
        unfold subtractList at h2
        omega
      · have h1 := cutAround_length_le_one hin
        have h2 := ih hL'
        omega

lemma mem_subtractList {L : List CakeSlot} {X S : CakeSlot} (hS : S ∈ subtractList L X) :
    S.toSet ⊆ TK.slotListSet L \ X.toSet := by
  rw [← subtractList_set]; exact mem_slotListSet hS

/-- Remove every slot of `Xs` in turn. -/
noncomputable def subtractAll (L : List CakeSlot) (Xs : List CakeSlot) : List CakeSlot :=
  Xs.foldl subtractList L

lemma subtractAll_set (L Xs : List CakeSlot) :
    TK.slotListSet (subtractAll L Xs) = TK.slotListSet L \ TK.slotListSet Xs := by
  induction Xs generalizing L with
  | nil => simp [subtractAll]
  | cons X Xs ih =>
      unfold subtractAll at *
      rw [List.foldl_cons, ih, subtractList_set, TK.slotListSet_cons, Set.sdiff_sdiff]

lemma subtractAll_pw {L : List CakeSlot} (hL : PW L) (Xs : List CakeSlot) :
    PW (subtractAll L Xs) := by
  induction Xs generalizing L with
  | nil => simpa [subtractAll] using hL
  | cons X Xs ih =>
      unfold subtractAll at *
      rw [List.foldl_cons]
      exact ih (subtractList_pw hL X)

lemma subtractAll_length {L : List CakeSlot} (hL : PW L) (Xs : List CakeSlot) :
    (subtractAll L Xs).length ≤ L.length + Xs.length := by
  induction Xs generalizing L with
  | nil => simp [subtractAll]
  | cons X Xs ih =>
      unfold subtractAll at *
      rw [List.foldl_cons, List.length_cons]
      have h1 := ih (subtractList_pw hL X)
      have h2 := subtractList_length hL X
      omega

lemma subtractAll_sub {L Xs : List CakeSlot} {S : CakeSlot} (hS : S ∈ subtractAll L Xs) :
    S.toSet ⊆ TK.slotListSet L \ TK.slotListSet Xs := by
  rw [← subtractAll_set]; exact mem_slotListSet hS

end Subtract

/-! ## Part 2: Precision constants -/

section Precision

variable {k : ℕ}

/-- `N^{-a}` with `N = 1000 k`. Large exponents stay behind this definition, so that neither the
elaborator nor the kernel expands the power. -/
noncomputable irreducible_def yp (k a : ℕ) : ℝ := (N_prec k)⁻¹ ^ a

lemma yp_pos (hk : 1 ≤ k) (a : ℕ) : 0 < yp k a := by
  rw [yp_def]; exact inv_N_pow_pos hk a

lemma yp_add (k a b : ℕ) : yp k (a + b) = yp k a * yp k b := by
  rw [yp_def, yp_def, yp_def, pow_add]

lemma yp_anti (hk : 1 ≤ k) {a b : ℕ} (h : a ≤ b) : yp k b ≤ yp k a := by
  rw [yp_def, yp_def]
  exact pow_le_pow_of_le_one (inv_N_pos hk).le (le_trans (inv_N_le hk) (by norm_num)) h

lemma yp_one_le (hk : 1 ≤ k) : yp k 1 ≤ 1 / 1000 := by
  rw [yp_def, pow_one]; exact inv_N_le hk

lemma yp_le_one (hk : 1 ≤ k) (a : ℕ) : yp k a ≤ 1 := by
  rw [yp_def]
  exact pow_le_one₀ (inv_N_pos hk).le (le_trans (inv_N_le hk) (by norm_num))

/-- `c N^{-b} ≤ N^{-a}` when `a < b` and `c ≤ 1000`. -/
lemma c_yp_le (hk : 1 ≤ k) {a b : ℕ} (hab : a < b) {c : ℝ} (hc : c ≤ 1000) :
    c * yp k b ≤ yp k a := by
  have e : yp k b = yp k a * yp k 1 * yp k (b - a - 1) := by
    rw [← yp_add, ← yp_add]; congr 1; omega
  have h1 := yp_one_le hk
  have h2 := yp_le_one hk (b - a - 1)
  have h3 := yp_pos hk (b - a - 1)
  have h4 := yp_pos hk a
  have h5 := yp_pos hk 1
  rw [e]
  rcases le_or_gt c 0 with hc0 | hc0
  · nlinarith [mul_pos (mul_pos h4 h5) h3]
  · have : c * (yp k 1 * yp k (b - a - 1)) ≤ 1 := by
      calc c * (yp k 1 * yp k (b - a - 1)) ≤ 1000 * (1 / 1000 * 1) := by
            apply mul_le_mul hc (mul_le_mul h1 h2 h3.le (by norm_num)) (by positivity)
              (by norm_num)
        _ = 1 := by norm_num
    nlinarith

lemma Fm_eq_yp (k : ℕ) : Fm k = yp k 3 := by rw [yp_def]; rfl

lemma δt_eq_yp (k : ℕ) : δt k = yp k 18000 := by
  rw [δt_eq, yp_def]; rfl

lemma stockF_eq (k : ℕ) : stockSlotValF k = Fm k := by
  rw [stockSlotValF_eq_inv_cube]
  unfold Fm N_prec
  rw [inv_pow]

/-- Coarse stock limit `q = x^6` with `x = N^{-83}` (Section G.4). -/
noncomputable def qS (k : ℕ) : ℝ := yp k 498
/-- Fine stock limit `η = x^17`. -/
noncomputable def ηS (k : ℕ) : ℝ := yp k 1411
/-- Raw test tolerance `δ_raw = x^100` of full stock slots. -/
noncomputable def δS (k : ℕ) : ℝ := yp k 8300
/-- Largest allowed reserve share. A larger reserve reading is a discrepancy with the cutoff
attainer (Section F.2). -/
noncomputable def τR (k : ℕ) : ℝ := yp k 7000

lemma ηS_pos (hk : 1 ≤ k) : 0 < ηS k := yp_pos hk _
lemma qS_pos (hk : 1 ≤ k) : 0 < qS k := yp_pos hk _
lemma δS_pos (hk : 1 ≤ k) : 0 < δS k := yp_pos hk _
lemma τR_pos (hk : 1 ≤ k) : 0 < τR k := yp_pos hk _

lemma ηS_le_qS (hk : 1 ≤ k) : ηS k ≤ qS k := yp_anti hk (by norm_num)

lemma markFit (hk : 1 ≤ k) : 2 * δS k / ηS k < stockSlotValF k - δS k := by
  rw [stockF_eq, Fm_eq_yp]
  have hη := ηS_pos hk
  have e : δS k = ηS k * yp k 6889 := by unfold δS ηS; rw [← yp_add]
  rw [e, mul_div_assoc, mul_comm (ηS k), mul_div_assoc, div_self hη.ne', mul_one]
  have h1 : 3 * yp k 6889 ≤ yp k 4 := c_yp_le hk (by norm_num) (by norm_num)
  have h2 : 1000 * yp k 4 ≤ yp k 3 := c_yp_le hk (by norm_num) (by norm_num)
  have h3 : ηS k ≤ 1 := yp_le_one hk _
  have h4 := yp_pos hk 6889
  have h5 := yp_pos hk 4
  nlinarith

lemma δt_le_δS (hk : 1 ≤ k) : δt k ≤ δS k := by
  rw [δt_eq_yp]; exact yp_anti hk (by norm_num)

/-- The cutoff attainer's reserve share `2 δ_raw / q` is far below the reserve threshold. -/
lemma attainer_gap (hk : 1 ≤ k) : δt k + 2 * δS k / qS k ≤ τR k := by
  have hq := qS_pos hk
  have e : δS k = qS k * yp k 7802 := by unfold δS qS; rw [← yp_add]
  rw [e, mul_div_assoc, mul_comm (qS k), mul_div_assoc, div_self hq.ne', mul_one, δt_eq_yp]
  have h1 : 2 * yp k 7802 ≤ yp k 7001 := c_yp_le hk (by norm_num) (by norm_num)
  have h2 : 2 * yp k 18000 ≤ yp k 7001 := c_yp_le hk (by norm_num) (by norm_num)
  have h3 : 4 * yp k 7001 ≤ yp k 7000 := c_yp_le hk (by norm_num) (by norm_num)
  have h4 := yp_pos hk 7000
  unfold τR
  linarith

/-- A full stock slot is worth more than the reserve threshold. -/
lemma τR_le_F (hk : 1 ≤ k) : τR k + δS k ≤ Fm k / 2 := by
  rw [Fm_eq_yp]
  have h1 : 4 * τR k ≤ yp k 3 := c_yp_le hk (by norm_num) (by norm_num)
  have h2 : 4 * δS k ≤ yp k 3 := c_yp_le hk (by norm_num) (by norm_num)
  linarith

end Precision

/-! ## Part 3: The stock parameters and the depot -/

section StockSetup

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- Stock size `m = stockM K j`, clamped to `[1, k]` so that the parameters are defined for any
entrance. On a valid dense entrance the clamp does nothing (`mS_eq`). -/
def mS : ℕ := min k (max 1 (GlobalComplexity.stockM K inp.j))

open Classical in
/-- A title with the fewest incoming reader classes. -/
noncomputable def minClsTitle : Fin k :=
  if h : ∃ d : Fin k, ∀ l, (readerReps inp d).card ≤ (readerReps inp l).card then
    Classical.choose h
  else inp.depot

open Classical in
/-- **The depot of the stock** (Section F.2): the incoming private depot of an enclosed call, and
otherwise a title with the fewest incoming reader classes. Local backups are read by the readers
of their title and of this depot, and the unused stock is parked here. -/
noncomputable def depot₀ : Fin k :=
  if inp.IsPrivateTitle inp.depot then inp.depot else minClsTitle inp

/-- The stock parameters of Section C.2 at a dense level, with precision `x = N^{-83}`:
`q = x^6`, `η = x^17` and `δ_raw = x^100`. -/
noncomputable def stockP (hk : 1 ≤ k) : StockParams (Fin k) (Fin k) where
  k := k
  m := mS inp
  hm1 := le_min hk (le_max_left _ _)
  hmk := min_le_left _ _
  hCardBuyer := Fintype.card_fin k
  hCardTitle := Fintype.card_fin k
  q := qS k
  η := ηS k
  δ_raw := δS k
  hη_pos := ηS_pos hk
  hη_le_q := ηS_le_qS hk
  hδ_pos := δS_pos hk
  hMarkFit := markFit hk
  G := inp.G
  r_ref := inp.r_ref
  d_dep := depot₀ inp

/-- The entrance bank of the stock: the working slot, read by each row's incoming reader. -/
noncomputable def c2Bank (sv : Fin k → ℝ) : EntranceBank n (Fin k) where
  bank := inp.W_slot
  buyerIdx := inp.reader
  rawBankVal a := if 0 < sv a then sv a else 1
  hRawPos a := by
    split_ifs with h
    · exact h
    · exact one_pos

variable {inp}

lemma c2Bank_raw {sv : Fin k → ℝ} (hpos : ∀ a, 0 < sv a) (a : Fin k) :
    (c2Bank inp sv).rawBankVal a = sv a := by
  simp [c2Bank, hpos a]

lemma c2Bank_valid {V : Fin n → CakeValuation} {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hpos : ∀ a, 0 < sv a) :
    (c2Bank inp sv).ValidFor V := by
  intro a
  rw [c2Bank_raw hpos, hsv]
  rfl

lemma c2Bank_normVal {V : Fin n → CakeValuation} {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hpos : ∀ a, 0 < sv a) (a : Fin k)
    (S : Set ℝ) :
    (c2Bank inp sv).normVal V a S = inp.mval V a S / inp.mval V a inp.W_slot.toSet := by
  unfold EntranceBank.normVal
  rw [c2Bank_raw hpos, hsv]
  rfl

lemma stockP_m (hk : 1 ≤ k) : (stockP inp hk).m = mS inp := rfl
lemma stockP_k (hk : 1 ≤ k) : (stockP inp hk).k = k := rfl
lemma stockP_F (hk : 1 ≤ k) : (stockP inp hk).F = Fm k := stockF_eq k

lemma card_readerReps_le_one {t : Fin k} (ht : inp.IsPrivateTitle t) :
    (readerReps inp t).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  rw [ht a b (BipOpenGraph.mem_readers.mp ha) (BipOpenGraph.mem_readers.mp hb)]

/-- `k` times the reader classes of the depot is at most `2k + |activeEdges|`. -/
lemma k_mul_card_depot₀ (hk : 1 ≤ k) :
    k * (readerReps inp (depot₀ inp)).card ≤ 2 * k + inp.activeEdges.card := by
  classical
  have hsum := sum_readerReps_le (inp := inp)
  unfold depot₀
  split_ifs with hd
  · have := card_readerReps_le_one hd
    nlinarith
  · have hex : ∃ d : Fin k, ∀ l, (readerReps inp d).card ≤ (readerReps inp l).card := by
      obtain ⟨d, -, hd⟩ := Finset.exists_min_image Finset.univ
        (fun l => (readerReps inp l).card) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      exact ⟨d, fun l => hd l (Finset.mem_univ l)⟩
    have hmin := Classical.choose_spec hex
    unfold minClsTitle
    rw [dite_eq_left hex]
    have : k * (readerReps inp (Classical.choose hex)).card ≤ ∑ l, (readerReps inp l).card := by
      calc k * (readerReps inp (Classical.choose hex)).card
          = ∑ _l : Fin k, (readerReps inp (Classical.choose hex)).card := by simp
        _ ≤ _ := Finset.sum_le_sum fun l _ => hmin l
    omega

/-- The incoming readers of a title are as many as its reader classes. -/
lemma card_image_reader (t : Fin k) :
    ((inp.G.readers t).image inp.reader).card = (readerReps inp t).card := by
  classical
  have h : (inp.G.readers t).image inp.reader =
      (readerReps inp t).image inp.buyers := by
    unfold readerReps EnclosedLevelInput.reader
    rw [Finset.image_image]
    rfl
  rw [h, Finset.card_image_of_injective _ inp.buyers.injective]

/-- **Query count of the stock preparation**: `4000 k m` plus `12 k + 12 |activeEdges|` local
readings. -/
lemma stock_cost_le (hk : 1 ≤ k) (sv : Fin k → ℝ) :
    4000 * (stockP inp hk).k * (stockP inp hk).m +
      6 * (∑ j, (((stockP inp hk).G.readers j).image (c2Bank inp sv).buyerIdx).card) +
      6 * (stockP inp hk).k *
        (((stockP inp hk).G.readers (stockP inp hk).d_dep).image (c2Bank inp sv).buyerIdx).card ≤
      4000 * k * mS inp + 18 * k + 12 * inp.activeEdges.card := by
  have h1 := sum_readerReps_le (inp := inp)
  have h2 := k_mul_card_depot₀ (inp := inp) hk
  change 4000 * k * mS inp + 6 * ∑ j, ((inp.G.readers j).image inp.reader).card +
    6 * k * ((inp.G.readers (depot₀ inp)).image inp.reader).card ≤ _
  simp only [card_image_reader]
  nlinarith

end StockSetup

/-! ## Part 4: The pieces of the prepared stock -/

/-- The pieces of a prepared stock that the layouts use: the eight special slots, the home
backups, the foreground arms, the base remainder and the cutoff prefix `C_0`. -/
inductive AIdx (k nf : ℕ)
  | sp (i : Fin 8)
  | home (t : Fin k) (b : Fin 2)
  | arm (s : Fin nf) (b : Fin 2)
  | baseR
  | c0
  deriving DecidableEq

section Atoms

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The slot of a stock piece. -/
def atom (S : PreparedStock P) : AIdx k S.numForeground → CakeSlot
  | .sp i => S.specialSlots.slotAt i
  | .home t b => S.homeBackup (t, b)
  | .arm s b => if b = 0 then S.fgLeft s else S.fgRight s
  | .baseR => S.baseRemainder
  | .c0 => S.C0

/-- The home backups, two per title. -/
def homeIdx (k nf : ℕ) : List (AIdx k nf) :=
  (List.finRange k).flatMap fun t => [.home t 0, .home t 1]

/-- The foreground arms, two per pair. -/
def armIdx (k nf : ℕ) : List (AIdx k nf) :=
  (List.finRange nf).flatMap fun s => [.arm s 0, .arm s 1]

/-- All stock pieces. -/
def allIdx (k nf : ℕ) : List (AIdx k nf) :=
  (List.finRange 8).map .sp ++ homeIdx k nf ++ armIdx k nf ++ [.baseR, .c0]

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

lemma mem_homeIdx {nf : ℕ} (t : Fin k) (b : Fin 2) : AIdx.home t b ∈ homeIdx k nf := by
  unfold homeIdx
  rcases fin2_cases b with rfl | rfl <;> simp

lemma mem_armIdx {nf : ℕ} (s : Fin nf) (b : Fin 2) : AIdx.arm s b ∈ armIdx k nf := by
  unfold armIdx
  rcases fin2_cases b with rfl | rfl <;> simp

lemma mem_allIdx {nf : ℕ} (x : AIdx k nf) : x ∈ allIdx k nf := by
  unfold allIdx
  cases x with
  | sp i => simp
  | home t b => simp [mem_homeIdx t b]
  | arm s b => simp [mem_armIdx s b]
  | baseR => simp
  | c0 => simp

lemma homeIdx_cases {nf : ℕ} {x : AIdx k nf} (h : x ∈ homeIdx k nf) : ∃ t b, x = .home t b := by
  unfold homeIdx at h
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
    or_false] at h
  obtain ⟨t, rfl | rfl⟩ := h
  · exact ⟨t, 0, rfl⟩
  · exact ⟨t, 1, rfl⟩

lemma armIdx_cases {nf : ℕ} {x : AIdx k nf} (h : x ∈ armIdx k nf) : ∃ s b, x = .arm s b := by
  unfold armIdx at h
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
    or_false] at h
  obtain ⟨s, rfl | rfl⟩ := h
  · exact ⟨s, 0, rfl⟩
  · exact ⟨s, 1, rfl⟩

lemma nodup_homeIdx (k nf : ℕ) : (homeIdx k nf).Nodup := by
  unfold homeIdx
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => by simp, ?_⟩
  refine (List.nodup_finRange k).imp fun {t t'} hne => ?_
  simp only [Function.onFun]
  intro x hx hx'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all

lemma nodup_armIdx (k nf : ℕ) : (armIdx k nf).Nodup := by
  unfold armIdx
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => by simp, ?_⟩
  refine (List.nodup_finRange nf).imp fun {t t'} hne => ?_
  simp only [Function.onFun]
  intro x hx hx'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all

lemma length_allIdx (k nf : ℕ) : (allIdx k nf).length = 2 * k + 2 * nf + 10 := by
  simp [allIdx, homeIdx, armIdx, List.length_flatMap]
  ring

variable {B : EntranceBank n (Fin k)} {V : Fin n → CakeValuation} {S : PreparedStock P}

lemma C0_sub_Wc (hS : PreparedStockValid B V P S) : S.C0.toSet ⊆ S.Wc.toSet := by
  rw [hS.hC0Def]; exact CakeSlot.prefixAt_subset _ _

lemma sp_eq_pub (hS : PreparedStockValid B V P S) (i : Fin 8) :
    ∃ r : Fin S.publicStockCount, r.val = i.val ∧ S.specialSlots.slotAt i = S.publicStock r := by
  obtain ⟨h8, h⟩ := hS.hSpecialFromPublic
  exact ⟨_, rfl, h i⟩

lemma atom_sub (hS : PreparedStockValid B V P S) (x : AIdx k S.numForeground) :
    (atom S x).toSet ⊆ B.bank.toSet := by
  cases x with
  | sp i =>
      obtain ⟨r, -, hr⟩ := sp_eq_pub hS i
      show (S.specialSlots.slotAt i).toSet ⊆ _
      rw [hr]; exact hS.hPubSub r
  | home t b => exact hS.hHomeSub (t, b)
  | arm s b =>
      show (if b = 0 then S.fgLeft s else S.fgRight s).toSet ⊆ _
      split_ifs
      · exact (hS.hFgSub s).1
      · exact (hS.hFgSub s).2
  | baseR => exact hS.hBaseRemSub
  | c0 => exact (C0_sub_Wc hS).trans hS.hWcSub

lemma arm_disj_pub (hS : PreparedStockValid B V P S) (s : Fin S.numForeground) (b : Fin 2)
    (r : Fin S.publicStockCount) :
    Disjoint (atom S (.arm s b)).toSet (S.publicStock r).toSet := by
  show Disjoint (if b = 0 then S.fgLeft s else S.fgRight s).toSet _
  split_ifs
  · exact (hS.hDisjPubFg r s).1.symm
  · exact (hS.hDisjPubFg r s).2.symm

lemma arm_disj_home (hS : PreparedStockValid B V P S) (s : Fin S.numForeground) (b : Fin 2)
    (jb : Fin k × Fin 2) :
    Disjoint (atom S (.arm s b)).toSet (S.homeBackup jb).toSet := by
  show Disjoint (if b = 0 then S.fgLeft s else S.fgRight s).toSet _
  split_ifs
  · exact (hS.hDisjHomeFg jb s).1.symm
  · exact (hS.hDisjHomeFg jb s).2.symm

lemma arm_disj_base (hS : PreparedStockValid B V P S) (s : Fin S.numForeground) (b : Fin 2) :
    Disjoint (atom S (.arm s b)).toSet S.baseRemainder.toSet := by
  show Disjoint (if b = 0 then S.fgLeft s else S.fgRight s).toSet _
  split_ifs
  · exact ((hS.hDisjBaseAll.2.2 s).1).symm
  · exact ((hS.hDisjBaseAll.2.2 s).2).symm

lemma arm_disj_Wc (hS : PreparedStockValid B V P S) (s : Fin S.numForeground) (b : Fin 2) :
    Disjoint (atom S (.arm s b)).toSet S.Wc.toSet := by
  show Disjoint (if b = 0 then S.fgLeft s else S.fgRight s).toSet _
  split_ifs
  · exact ((hS.hDisjWcAll.2.2.2 s).1).symm
  · exact ((hS.hDisjWcAll.2.2.2 s).2).symm

lemma arm_disj_arm (hS : PreparedStockValid B V P S) {s s' : Fin S.numForeground} {b b' : Fin 2}
    (h : AIdx.arm (k := k) s b ≠ .arm s' b') :
    Disjoint (atom S (.arm s b)).toSet (atom S (.arm s' b')).toSet := by
  show Disjoint (if b = 0 then S.fgLeft s else S.fgRight s).toSet
    (if b' = 0 then S.fgLeft s' else S.fgRight s').toSet
  rcases fin2_cases b with rfl | rfl <;> rcases fin2_cases b' with rfl | rfl <;>
    simp only [ite_true, ite_false, one_ne_zero] at h ⊢
  · exact hS.hDisjFgL fun he => h (by rw [he])
  · exact hS.hDisjFgLR s s'
  · exact (hS.hDisjFgLR s' s).symm
  · exact hS.hDisjFgR fun he => h (by rw [he])

/-- **The stock pieces are pairwise disjoint.** -/
theorem atom_disj (hS : PreparedStockValid B V P S) {x y : AIdx k S.numForeground}
    (hxy : x ≠ y) : Disjoint (atom S x).toSet (atom S y).toSet := by
  have hC0 := C0_sub_Wc hS
  cases x with
  | sp i =>
      obtain ⟨r, hri, hr⟩ := sp_eq_pub hS i
      show Disjoint (S.specialSlots.slotAt i).toSet _
      rw [hr]
      cases y with
      | sp j =>
          obtain ⟨r', hrj, hr'⟩ := sp_eq_pub hS j
          show Disjoint _ (S.specialSlots.slotAt j).toSet
          rw [hr']
          refine hS.hDisjPub fun he => hxy ?_
          have : i.val = j.val := by rw [← hri, ← hrj, he]
          rw [Fin.ext this]
      | home t b => exact hS.hDisjPubHome r (t, b)
      | arm s b => exact (arm_disj_pub hS s b r).symm
      | baseR => exact (hS.hDisjBaseAll.1 r).symm
      | c0 => exact ((hS.hDisjWcAll.2.1 r).symm).mono_right hC0
  | home t b =>
      cases y with
      | sp j =>
          obtain ⟨r', -, hr'⟩ := sp_eq_pub hS j
          show Disjoint _ (S.specialSlots.slotAt j).toSet
          rw [hr']
          exact (hS.hDisjPubHome r' (t, b)).symm
      | home t' b' =>
          exact hS.hDisjHome fun he => hxy (by
            simp only [Prod.mk.injEq] at he
            rw [he.1, he.2])
      | arm s b' => exact (arm_disj_home hS s b' (t, b)).symm
      | baseR => exact (hS.hDisjBaseAll.2.1 (t, b)).symm
      | c0 => exact ((hS.hDisjWcAll.2.2.1 (t, b)).symm).mono_right hC0
  | arm s b =>
      cases y with
      | sp j =>
          obtain ⟨r', -, hr'⟩ := sp_eq_pub hS j
          show Disjoint _ (S.specialSlots.slotAt j).toSet
          rw [hr']
          exact arm_disj_pub hS s b r'
      | home t b' => exact arm_disj_home hS s b (t, b')
      | arm s' b' => exact arm_disj_arm hS hxy
      | baseR => exact arm_disj_base hS s b
      | c0 => exact (arm_disj_Wc hS s b).mono_right hC0
  | baseR =>
      cases y with
      | sp j =>
          obtain ⟨r', -, hr'⟩ := sp_eq_pub hS j
          show Disjoint _ (S.specialSlots.slotAt j).toSet
          rw [hr']
          exact hS.hDisjBaseAll.1 r'
      | home t b => exact hS.hDisjBaseAll.2.1 (t, b)
      | arm s b => exact (arm_disj_base hS s b).symm
      | baseR => exact absurd rfl hxy
      | c0 => exact (hS.hDisjWcAll.1.symm).mono_right hC0
  | c0 =>
      cases y with
      | sp j =>
          obtain ⟨r', -, hr'⟩ := sp_eq_pub hS j
          show Disjoint _ (S.specialSlots.slotAt j).toSet
          rw [hr']
          exact (hS.hDisjWcAll.2.1 r').mono_left hC0
      | home t b => exact (hS.hDisjWcAll.2.2.1 (t, b)).mono_left hC0
      | arm s b => exact (arm_disj_Wc hS s b).symm.mono_left hC0
      | baseR => exact hS.hDisjWcAll.1.mono_left hC0
      | c0 => exact absurd rfl hxy

/-- Distinct stock pieces form a disjoint list. -/
lemma pw_atoms (hS : PreparedStockValid B V P S) {xs : List (AIdx k S.numForeground)}
    (h : xs.Nodup) : PW (xs.map (atom S)) := by
  unfold PW
  rw [List.pairwise_map]
  exact h.imp fun hne => atom_disj hS hne

lemma slotListSet_map_atoms {xs : List (AIdx k S.numForeground)} :
    TK.slotListSet (xs.map (atom S)) = ⋃ x ∈ xs, (atom S x).toSet := by
  ext z
  simp [TK.slotListSet]

/-- Two lists of distinct stock pieces cover disjoint sets. -/
lemma disj_atoms (hS : PreparedStockValid B V P S) {xs ys : List (AIdx k S.numForeground)}
    (h : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) :
    Disjoint (TK.slotListSet (xs.map (atom S))) (TK.slotListSet (ys.map (atom S))) := by
  rw [slotListSet_map_atoms, slotListSet_map_atoms, Set.disjoint_iUnion₂_left]
  intro x hx
  rw [Set.disjoint_iUnion₂_right]
  intro y hy
  exact atom_disj hS (h x hx y hy)

/-- The stock pieces as a list. -/
def Ulist (S : PreparedStock P) : List CakeSlot := (allIdx k S.numForeground).map (atom S)

/-- **The leftover**: the cake of the working slot outside all stock pieces, which the panel
slots not drawn as special slots, the discarded slots and the rest of `W_c` make up. -/
noncomputable def lo (S : PreparedStock P) (W : CakeSlot) : List CakeSlot :=
  subtractAll [W] (Ulist S)

lemma lo_pw (S : PreparedStock P) (W : CakeSlot) : PW (lo S W) :=
  subtractAll_pw (List.pairwise_singleton _ _) _

lemma lo_length (S : PreparedStock P) (W : CakeSlot) :
    (lo S W).length ≤ 2 * k + 2 * S.numForeground + 11 := by
  have h := subtractAll_length (List.pairwise_singleton (fun S T : CakeSlot =>
    Disjoint S.toSet T.toSet) W) (Ulist S)
  unfold Ulist at h
  rw [List.length_map, length_allIdx, List.length_singleton] at h
  unfold lo Ulist
  omega

lemma lo_set (S : PreparedStock P) (W : CakeSlot) :
    TK.slotListSet (lo S W) = W.toSet \ TK.slotListSet (Ulist S) := by
  unfold lo
  rw [subtractAll_set, TK.slotListSet_singleton]

lemma lo_disj (S : PreparedStock P) (W : CakeSlot) (x : AIdx k S.numForeground) :
    Disjoint (TK.slotListSet (lo S W)) (atom S x).toSet := by
  rw [lo_set]
  refine Set.disjoint_sdiff_left.mono_right ?_
  exact mem_slotListSet (List.mem_map_of_mem (mem_allIdx x))

lemma lo_disj_list (S : PreparedStock P) (W : CakeSlot) (xs : List (AIdx k S.numForeground)) :
    Disjoint (TK.slotListSet (lo S W)) (TK.slotListSet (xs.map (atom S))) := by
  rw [slotListSet_map_atoms, Set.disjoint_iUnion₂_right]
  exact fun x _ => lo_disj S W x

lemma lo_sub (S : PreparedStock P) (W : CakeSlot) : TK.slotListSet (lo S W) ⊆ W.toSet := by
  rw [lo_set]; exact Set.sdiff_subset

lemma U_lo_cover (hS : PreparedStockValid B V P S) :
    TK.slotListSet (Ulist S) ∪ TK.slotListSet (lo S B.bank) = B.bank.toSet := by
  rw [lo_set]
  refine Set.union_sdiff_cancel ?_
  unfold Ulist
  rw [slotListSet_map_atoms]
  exact Set.iUnion₂_subset fun x _ => atom_sub hS x

end Atoms

/-! ## Part 5: The two layouts built from the stock -/

/-- Index of the working slot `W_a` among the special slots. -/
def wI (a : Fin 2) : Fin 8 := ![0, 1] a
/-- Index of the payment shell `T_a` among the special slots. -/
def tI (a : Fin 2) : Fin 8 := ![4, 5] a

/-- Index of the other layout's working slot `W_{1-a}`. -/
def wO (a : Fin 2) : Fin 8 := ![1, 0] a
/-- Index of the other layout's payment shell `T_{1-a}`. -/
def tO (a : Fin 2) : Fin 8 := ![5, 4] a

lemma wO_eq (a : Fin 2) : wO a = wI a.rev := by fin_cases a <;> rfl
lemma tO_eq (a : Fin 2) : tO a = tI a.rev := by fin_cases a <;> rfl

/-- The whole slots parked at the depot in layout `a`: the other layout's working slot and shell,
and the anchor host. -/
def extraIdx (k nf : ℕ) (a : Fin 2) : List (AIdx k nf) := [.sp (wO a), .sp (tO a), .sp 6]

/-- Further stock parked at the depot in both layouts: the two spares, the calibration host and
the foreground arms. -/
def depIdx (k nf : ℕ) : List (AIdx k nf) := [.sp 2, .sp 3, .sp 7] ++ armIdx k nf

/-- What layout `a` holds unspent: its working slot and, unless the stock is equal, the cutoff
reserve `C_0`. -/
def restIdx (k nf : ℕ) (ne : Bool) (a : Fin 2) : List (AIdx k nf) :=
  .sp (wI a) :: (if ne then [.c0] else [])

section LayoutDefs

variable {k : ℕ} {P : StockParams (Fin k) (Fin k)}

/-- The data of the two layouts: the stock, the two shell cuts, the base grants with their
reference fractions, the depot's further stock tagged with its reference fractions, the depot,
and the reference share `F` of a full slot. -/
structure Lay (k : ℕ) (P : StockParams (Fin k) (Fin k)) where
  S : PreparedStock P
  sg : Fin 2 → Fin k → CakeSlot
  base : Fin k → CakeSlot
  β : Fin k → ℝ
  depT : List (CakeSlot × ℝ)
  d : Fin k
  F : ℝ

/-- The depot's further stock: spares, calibration host, arms, and the leftover. -/
noncomputable def depSlots (S : PreparedStock P) (W : CakeSlot) : List CakeSlot :=
  (depIdx k S.numForeground).map (atom S) ++ lo S W

/-- **The pieces at title `t` in layout `a`**, each with its reference fraction: the base grant,
the shell grant of `T_a`, the two home backups, and at the depot the whole slots `W_{1-a}`,
`T_{1-a}`, the anchor host and the further stock. -/
noncomputable def placedT (L : Lay k P) (a : Fin 2) (t : Fin k) : List (CakeSlot × ℝ) :=
  [(L.base t, L.β t), (L.sg a t, L.F / k), (atom L.S (.home t 0), L.F),
    (atom L.S (.home t 1), L.F)] ++
    (if t = L.d then (extraIdx k L.S.numForeground a).map (fun x => (atom L.S x, L.F)) ++ L.depT
     else [])

/-- The pieces at title `t` in layout `a`. -/
noncomputable def placedL (L : Lay k P) (a : Fin 2) (t : Fin k) : List CakeSlot :=
  (placedT L a t).map Prod.fst

/-- The pieces held unspent in layout `a`. -/
def restL (L : Lay k P) (ne : Bool) (a : Fin 2) : List CakeSlot :=
  (restIdx k L.S.numForeground ne a).map (atom L.S)

/-- What the cuts and the stock give about a layout's data. -/
structure LayOK (L : Lay k P) (B : EntranceBank n (Fin k)) (V : Fin n → CakeValuation)
    (ne : Bool) : Prop where
  hk : 1 ≤ k
  stock : PreparedStockValid B V P L.S
  sgT : ∀ a t, (L.sg a t).toSet ⊆ (atom L.S (.sp (tI a))).toSet
  sgD : ∀ a, Pairwise fun t t' : Fin k => Disjoint (L.sg a t).toSet (L.sg a t').toSet
  sgU : ∀ a, ⋃ t, (L.sg a t).toSet = (atom L.S (.sp (tI a))).toSet
  baseP : IsConsecutiveShellPartition hk (atom L.S .baseR) L.base
  baseU : ⋃ t, (L.base t).toSet = (atom L.S .baseR).toSet
  dep : L.depT.map Prod.fst = depSlots L.S B.bank
  ne_eq : ne = false → L.S.C0.toSet = ∅

end LayoutDefs

section LayoutCover

variable {n k : ℕ} {P : StockParams (Fin k) (Fin k)} {L : Lay k P} {B : EntranceBank n (Fin k)}
  {V : Fin n → CakeValuation} {ne : Bool}

lemma placedL_eq (L : Lay k P) (a : Fin 2) (t : Fin k) :
    placedL L a t = [L.base t, L.sg a t, atom L.S (.home t 0), atom L.S (.home t 1)] ++
      (if t = L.d then (extraIdx k L.S.numForeground a).map (atom L.S) ++ L.depT.map Prod.fst
       else []) := by
  unfold placedL placedT
  split_ifs <;> simp [List.map_append, List.map_map, Function.comp_def]

/-- The depot's region in layout `a`. -/
noncomputable def depRegion (L : Lay k P) (W : CakeSlot) (a : Fin 2) : Set ℝ :=
  TK.slotListSet ((extraIdx k L.S.numForeground a ++ depIdx k L.S.numForeground).map (atom L.S)) ∪
    TK.slotListSet (lo L.S W)

lemma depot_part (h : LayOK L B V ne) (a : Fin 2) :
    (extraIdx k L.S.numForeground a).map (atom L.S) ++ L.depT.map Prod.fst =
      (extraIdx k L.S.numForeground a ++ depIdx k L.S.numForeground).map (atom L.S) ++
        lo L.S B.bank := by
  rw [h.dep, depSlots, List.map_append, List.append_assoc]

lemma slotListSet_placedL (h : LayOK L B V ne) (a : Fin 2) (t : Fin k) :
    TK.slotListSet (placedL L a t) =
      (L.base t).toSet ∪ ((L.sg a t).toSet ∪ ((atom L.S (.home t 0)).toSet ∪
        ((atom L.S (.home t 1)).toSet ∪ (if t = L.d then depRegion L B.bank a else ∅)))) := by
  rw [placedL_eq]
  split_ifs
  · rw [depot_part h, TK.slotListSet_append, TK.slotListSet_append]
    simp only [TK.slotListSet_cons, TK.slotListSet_nil, Set.union_empty, depRegion]
    simp only [Set.union_assoc]
  · simp [TK.slotListSet_cons]

lemma armIdx_ne {nf : ℕ} {x y : AIdx k nf} (hy : y ∈ armIdx k nf)
    (hx : ∀ s b, x ≠ .arm s b) : x ≠ y := by
  obtain ⟨s, b, rfl⟩ := armIdx_cases hy
  exact hx s b

/-- Close `x ≠ y` for two stock indices of distinct kinds. -/
local syntax "idx_ne" : tactic
set_option hygiene false in
local macro_rules
  | `(tactic| idx_ne) => `(tactic| first
      | (exact armIdx_ne ‹_› fun _ _ h => by cases h)
      | (exact (armIdx_ne ‹_› fun _ _ h => by cases h).symm)
      | (intro h; cases h; done)
      | (simp [wI, tI, wO, tO]; done)
      | (fin_cases a <;> simp [wI, tI, wO, tO]; done))

lemma mem_dIdx {nf : ℕ} {a : Fin 2} {y : AIdx k nf}
    (hy : y ∈ extraIdx k nf a ++ depIdx k nf) :
    y = .sp (wO a) ∨ y = .sp (tO a) ∨ y = .sp 6 ∨ y = .sp 2 ∨ y = .sp 3 ∨ y = .sp 7 ∨
      y ∈ armIdx k nf := by
  simp only [extraIdx, depIdx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  tauto

lemma mem_restIdx {nf : ℕ} {a : Fin 2} {y : AIdx k nf} (hy : y ∈ restIdx k nf ne a) :
    y = .sp (wI a) ∨ y = .c0 := by
  unfold restIdx at hy
  split_ifs at hy <;> simp at hy <;> tauto

/-- A single stock piece against a list of stock pieces. -/
lemma disj_atom_list (h : LayOK L B V ne) {x : AIdx k L.S.numForeground}
    {ys : List (AIdx k L.S.numForeground)} (hxy : ∀ y ∈ ys, x ≠ y) :
    Disjoint (atom L.S x).toSet (TK.slotListSet (ys.map (atom L.S))) := by
  have := disj_atoms h.stock (xs := [x]) (ys := ys) (by
    intro x' hx' y hy
    rw [List.mem_singleton] at hx'
    rw [hx']; exact hxy y hy)
  simpa using this

lemma atom_disj_dep (h : LayOK L B V ne) {x : AIdx k L.S.numForeground} {a : Fin 2}
    (hxy : ∀ y ∈ extraIdx k L.S.numForeground a ++ depIdx k L.S.numForeground, x ≠ y) :
    Disjoint (atom L.S x).toSet (depRegion L B.bank a) := by
  unfold depRegion
  rw [Set.disjoint_union_right]
  exact ⟨disj_atom_list h hxy, (lo_disj L.S B.bank x).symm⟩

lemma base_disj_dep (h : LayOK L B V ne) (a : Fin 2) :
    Disjoint (atom L.S .baseR).toSet (depRegion L B.bank a) :=
  atom_disj_dep h fun y hy => by
    rcases mem_dIdx hy with rfl | rfl | rfl | rfl | rfl | rfl | hy <;> idx_ne

lemma shell_disj_dep (h : LayOK L B V ne) (a : Fin 2) :
    Disjoint (atom L.S (.sp (tI a))).toSet (depRegion L B.bank a) :=
  atom_disj_dep h fun y hy => by
    rcases mem_dIdx hy with rfl | rfl | rfl | rfl | rfl | rfl | hy <;> idx_ne

lemma home_disj_dep (h : LayOK L B V ne) (a : Fin 2) (t : Fin k) (b : Fin 2) :
    Disjoint (atom L.S (.home t b)).toSet (depRegion L B.bank a) :=
  atom_disj_dep h fun y hy => by
    rcases mem_dIdx hy with rfl | rfl | rfl | rfl | rfl | rfl | hy <;> idx_ne

lemma atom_disj_rest (h : LayOK L B V ne) {x : AIdx k L.S.numForeground} {a : Fin 2}
    (hxy : ∀ y ∈ restIdx k L.S.numForeground ne a, x ≠ y) :
    Disjoint (atom L.S x).toSet (TK.slotListSet (restL L ne a)) :=
  disj_atom_list h hxy

lemma dep_disj_rest (h : LayOK L B V ne) (a : Fin 2) :
    Disjoint (depRegion L B.bank a) (TK.slotListSet (restL L ne a)) := by
  unfold depRegion restL
  rw [Set.disjoint_union_left]
  refine ⟨disj_atoms h.stock fun x hx y hy => ?_, lo_disj_list _ _ _⟩
  rcases mem_restIdx hy with rfl | rfl <;>
    rcases mem_dIdx hx with rfl | rfl | rfl | rfl | rfl | rfl | hx <;> idx_ne

lemma sg_sub (h : LayOK L B V ne) (a : Fin 2) (t : Fin k) :
    (L.sg a t).toSet ⊆ (atom L.S (.sp (tI a))).toSet := h.sgT a t

lemma base_sub (h : LayOK L B V ne) (t : Fin k) :
    (L.base t).toSet ⊆ (atom L.S .baseR).toSet := h.baseP.subset_shell t

lemma pw_cons' {S : CakeSlot} {Ls : List CakeSlot} (h1 : Disjoint S.toSet (TK.slotListSet Ls))
    (h2 : PW Ls) : PW (S :: Ls) := by
  refine List.pairwise_cons.mpr ⟨fun T hT => h1.mono_right (mem_slotListSet hT), h2⟩

lemma pw_append' {L₁ L₂ : List CakeSlot} (h1 : PW L₁) (h2 : PW L₂)
    (h12 : Disjoint (TK.slotListSet L₁) (TK.slotListSet L₂)) : PW (L₁ ++ L₂) := by
  refine List.pairwise_append.mpr ⟨h1, h2, fun S hS T hT => ?_⟩
  exact (h12.mono_left (mem_slotListSet hS)).mono_right (mem_slotListSet hT)

lemma depRegion_pw (h : LayOK L B V ne) (a : Fin 2) :
    PW ((extraIdx k L.S.numForeground a ++ depIdx k L.S.numForeground).map (atom L.S) ++
      lo L.S B.bank) := by
  refine pw_append' (pw_atoms h.stock ?_) (lo_pw _ _) (lo_disj_list _ _ _).symm
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · fin_cases a <;> simp [extraIdx, wO, tO]
  · unfold depIdx
    rw [List.nodup_append]
    refine ⟨by simp, nodup_armIdx _ _, fun x hx y hy => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> idx_ne
  · intro x hx y hy
    simp only [extraIdx, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [depIdx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with (rfl | rfl | rfl) | hy <;> idx_ne

lemma placedL_pw (h : LayOK L B V ne) (a : Fin 2) (t : Fin k) : PW (placedL L a t) := by
  have hb := base_sub h t
  have hs := sg_sub h a t
  have hbs : Disjoint (atom L.S .baseR).toSet (atom L.S (.sp (tI a))).toSet :=
    atom_disj h.stock (by idx_ne)
  have hbh : ∀ b, Disjoint (atom L.S .baseR).toSet (atom L.S (.home t b)).toSet :=
    fun b => atom_disj h.stock (by idx_ne)
  have hsh : ∀ b, Disjoint (atom L.S (.sp (tI a))).toSet (atom L.S (.home t b)).toSet :=
    fun b => atom_disj h.stock (by idx_ne)
  have hhh : Disjoint (atom L.S (.home t 0)).toSet (atom L.S (.home t 1)).toSet :=
    atom_disj h.stock (by idx_ne)
  have hD : PW (if t = L.d then (extraIdx k L.S.numForeground a).map (atom L.S) ++
      L.depT.map Prod.fst else []) := by
    split_ifs
    · rw [depot_part h]; exact depRegion_pw h a
    · exact List.Pairwise.nil
  have hDset : TK.slotListSet (if t = L.d then (extraIdx k L.S.numForeground a).map (atom L.S) ++
      L.depT.map Prod.fst else []) ⊆ depRegion L B.bank a := by
    split_ifs
    · rw [depot_part h, TK.slotListSet_append]; exact subset_rfl
    · simp
  rw [placedL_eq]
  simp only [List.cons_append, List.nil_append]
  refine pw_cons' ?_ (pw_cons' ?_ (pw_cons' ?_ (pw_cons' ?_ hD)))
  · simp only [TK.slotListSet_cons, Set.disjoint_union_right]
    exact ⟨hbs.mono hb hs, (hbh 0).mono_left hb, (hbh 1).mono_left hb,
      ((base_disj_dep h a).mono hb hDset)⟩
  · simp only [TK.slotListSet_cons, Set.disjoint_union_right]
    exact ⟨(hsh 0).mono_left hs, (hsh 1).mono_left hs, (shell_disj_dep h a).mono hs hDset⟩
  · simp only [TK.slotListSet_cons, Set.disjoint_union_right]
    exact ⟨hhh, (home_disj_dep h a t 0).mono_right hDset⟩
  · exact (home_disj_dep h a t 1).mono_right hDset

lemma disj_of5 {A₁ A₂ A₃ A₄ A₅ Y : Set ℝ} (h₁ : Disjoint A₁ Y) (h₂ : Disjoint A₂ Y)
    (h₃ : Disjoint A₃ Y) (h₄ : Disjoint A₄ Y) (h₅ : Disjoint A₅ Y) :
    Disjoint (A₁ ∪ (A₂ ∪ (A₃ ∪ (A₄ ∪ A₅)))) Y :=
  Set.disjoint_union_left.mpr ⟨h₁, Set.disjoint_union_left.mpr ⟨h₂,
    Set.disjoint_union_left.mpr ⟨h₃, Set.disjoint_union_left.mpr ⟨h₄, h₅⟩⟩⟩⟩

lemma disj_to5 {X B₁ B₂ B₃ B₄ B₅ : Set ℝ} (h₁ : Disjoint X B₁) (h₂ : Disjoint X B₂)
    (h₃ : Disjoint X B₃) (h₄ : Disjoint X B₄) (h₅ : Disjoint X B₅) :
    Disjoint X (B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅)))) :=
  Set.disjoint_union_right.mpr ⟨h₁, Set.disjoint_union_right.mpr ⟨h₂,
    Set.disjoint_union_right.mpr ⟨h₃, Set.disjoint_union_right.mpr ⟨h₄, h₅⟩⟩⟩⟩

lemma placedL_disj (h : LayOK L B V ne) (a : Fin 2) {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    Disjoint (TK.slotListSet (placedL L a t₁)) (TK.slotListSet (placedL L a t₂)) := by
  have hbs : Disjoint (atom L.S .baseR).toSet (atom L.S (.sp (tI a))).toSet :=
    atom_disj h.stock (by idx_ne)
  have hbh : ∀ t b, Disjoint (atom L.S .baseR).toSet (atom L.S (.home t b)).toSet :=
    fun _ _ => atom_disj h.stock (by idx_ne)
  have hsh : ∀ t b, Disjoint (atom L.S (.sp (tI a))).toSet (atom L.S (.home t b)).toSet :=
    fun _ _ => atom_disj h.stock (by idx_ne)
  have hhh : ∀ b b', Disjoint (atom L.S (.home t₁ b)).toSet (atom L.S (.home t₂ b')).toSet :=
    fun b b' => atom_disj h.stock fun he => by cases he; exact hne rfl
  have hbb := h.baseP.pairwise_disjoint hne
  have hss := h.sgD a hne
  have hb := base_sub h
  have hs := sg_sub h a
  set D : Fin k → Set ℝ := fun t => if t = L.d then depRegion L B.bank a else ∅ with hDdef
  have hDb : ∀ t t', Disjoint (D t) (L.base t').toSet := by
    intro t t'
    simp only [hDdef]
    split_ifs
    · exact (base_disj_dep h a).symm.mono_right (hb t')
    · exact Set.empty_disjoint _
  have hDs : ∀ t t', Disjoint (D t) (L.sg a t').toSet := by
    intro t t'
    simp only [hDdef]
    split_ifs
    · exact (shell_disj_dep h a).symm.mono_right (hs t')
    · exact Set.empty_disjoint _
  have hDh : ∀ t t' b, Disjoint (D t) (atom L.S (.home t' b)).toSet := by
    intro t t' b
    simp only [hDdef]
    split_ifs
    · exact (home_disj_dep h a t' b).symm
    · exact Set.empty_disjoint _
  have hDD : Disjoint (D t₁) (D t₂) := by
    simp only [hDdef]
    split_ifs with h₁ h₂ h₂
    · exact absurd (h₁.trans h₂.symm) hne
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.empty_disjoint _
  rw [slotListSet_placedL h, slotListSet_placedL h]
  exact disj_of5
    (disj_to5 hbb (hbs.mono (hb t₁) (hs t₂)) ((hbh t₂ 0).mono_left (hb t₁))
      ((hbh t₂ 1).mono_left (hb t₁)) (hDb t₂ t₁).symm)
    (disj_to5 (hbs.symm.mono (hs t₁) (hb t₂)) hss ((hsh t₂ 0).mono_left (hs t₁))
      ((hsh t₂ 1).mono_left (hs t₁)) (hDs t₂ t₁).symm)
    (disj_to5 ((hbh t₁ 0).symm.mono_right (hb t₂)) ((hsh t₁ 0).symm.mono_right (hs t₂))
      (hhh 0 0) (hhh 0 1) (hDh t₂ t₁ 0).symm)
    (disj_to5 ((hbh t₁ 1).symm.mono_right (hb t₂)) ((hsh t₁ 1).symm.mono_right (hs t₂))
      (hhh 1 0) (hhh 1 1) (hDh t₂ t₁ 1).symm)
    (disj_to5 (hDb t₁ t₂) (hDs t₁ t₂) (hDh t₁ t₂ 0) (hDh t₁ t₂ 1) hDD)

lemma placedL_rest_disj (h : LayOK L B V ne) (a : Fin 2) (t : Fin k) :
    Disjoint (TK.slotListSet (placedL L a t)) (TK.slotListSet (restL L ne a)) := by
  have hR : ∀ x : AIdx k L.S.numForeground, (∀ y ∈ restIdx k L.S.numForeground ne a, x ≠ y) →
      Disjoint (atom L.S x).toSet (TK.slotListSet (restL L ne a)) := fun x hx =>
    atom_disj_rest h hx
  rw [slotListSet_placedL h]
  simp only [Set.disjoint_union_left]
  refine ⟨(hR .baseR ?_).mono_left (base_sub h t), (hR (.sp (tI a)) ?_).mono_left (sg_sub h a t),
    hR _ ?_, hR _ ?_, ?_⟩
  · intro y hy; rcases mem_restIdx hy with rfl | rfl <;> idx_ne
  · intro y hy; rcases mem_restIdx hy with rfl | rfl <;> idx_ne
  · intro y hy; rcases mem_restIdx hy with rfl | rfl <;> idx_ne
  · intro y hy; rcases mem_restIdx hy with rfl | rfl <;> idx_ne
  · split_ifs
    · exact dep_disj_rest h a
    · exact Set.empty_disjoint _

lemma restL_pw (h : LayOK L B V ne) (a : Fin 2) : PW (restL L ne a) := by
  refine pw_atoms h.stock ?_
  unfold restIdx
  split_ifs <;> simp

/-- In the equal case, `C_0` is empty, so the rest still covers it. -/
lemma c0_sub_rest (h : LayOK L B V ne) (a : Fin 2) :
    (atom L.S .c0).toSet ⊆ TK.slotListSet (restL L ne a) := by
  cases ne with
  | false => show L.S.C0.toSet ⊆ _; rw [h.ne_eq rfl]; exact Set.empty_subset _
  | true =>
      refine mem_slotListSet (List.mem_map_of_mem ?_)
      simp [restIdx]

lemma placedL_cover (h : LayOK L B V ne) (a : Fin 2) :
    (⋃ t, TK.slotListSet (placedL L a t)) ∪ TK.slotListSet (restL L ne a) = B.bank.toSet := by
  have hcov := U_lo_cover h.stock
  have hsubW : ∀ x, (atom L.S x).toSet ⊆ B.bank.toSet := atom_sub h.stock
  apply Set.Subset.antisymm
  · refine Set.union_subset (Set.iUnion_subset fun t => ?_) ?_
    · rw [slotListSet_placedL h]
      refine Set.union_subset ((base_sub h t).trans (hsubW _))
        (Set.union_subset ((sg_sub h a t).trans (hsubW _))
          (Set.union_subset (hsubW _) (Set.union_subset (hsubW _) ?_)))
      split_ifs
      · refine Set.union_subset ?_ (lo_sub _ _)
        rw [slotListSet_map_atoms]
        exact Set.iUnion₂_subset fun x _ => hsubW x
      · exact Set.empty_subset _
    · unfold restL
      rw [slotListSet_map_atoms]
      exact Set.iUnion₂_subset fun x _ => hsubW x
  · intro z hz
    have hdep : ∀ y ∈ depRegion L B.bank a,
        y ∈ (⋃ t, TK.slotListSet (placedL L a t)) ∪ TK.slotListSet (restL L ne a) := by
      intro y hy
      refine Or.inl (Set.mem_iUnion.mpr ⟨L.d, ?_⟩)
      rw [slotListSet_placedL h, ite_eq_left rfl]
      exact Or.inr (Or.inr (Or.inr (Or.inr hy)))
    have hdepA : ∀ x ∈ extraIdx k L.S.numForeground a ++ depIdx k L.S.numForeground,
        (atom L.S x).toSet ⊆ depRegion L B.bank a := fun x hx =>
      (mem_slotListSet (List.mem_map_of_mem hx)).trans Set.subset_union_left
    rw [← hcov] at hz
    rcases hz with hz | hz
    · unfold Ulist at hz
      rw [slotListSet_map_atoms] at hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨x, -, hzx⟩ := hz
      cases x with
      | sp i =>
          have hi : i = wI a ∨ i = tI a ∨ i = wO a ∨ i = tO a ∨ i = 6 ∨ i = 2 ∨ i = 3 ∨
              i = 7 := by fin_cases a <;> fin_cases i <;> simp [wI, tI, wO, tO]
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (mem_slotListSet (List.mem_map_of_mem (by simp [restIdx])) hzx)
          · rw [← h.sgU a, Set.mem_iUnion] at hzx
            obtain ⟨t, ht⟩ := hzx
            refine Or.inl (Set.mem_iUnion.mpr ⟨t, ?_⟩)
            rw [slotListSet_placedL h]
            exact Or.inr (Or.inl ht)
          all_goals exact hdep z (hdepA _ (by simp [extraIdx, depIdx]) hzx)
      | home t b =>
          refine Or.inl (Set.mem_iUnion.mpr ⟨t, ?_⟩)
          rw [slotListSet_placedL h]
          rcases fin2_cases b with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl hzx))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hzx)))
      | arm s b => exact hdep z (hdepA _ (by simp [depIdx, mem_armIdx s b]) hzx)
      | baseR =>
          rw [← h.baseU, Set.mem_iUnion] at hzx
          obtain ⟨t, ht⟩ := hzx
          refine Or.inl (Set.mem_iUnion.mpr ⟨t, ?_⟩)
          rw [slotListSet_placedL h]
          exact Or.inl ht
      | c0 => exact Or.inr (c0_sub_rest h a hzx)
    · exact hdep z (Or.inr hz)

/-- **Each layout partitions the working slot.** -/
theorem layout_cover (h : LayOK L B V ne) (a : Fin 2) :
    SlotCover B.bank (placedL L a) (restL L ne a) where
  grants_pw := placedL_pw h a
  rest_pw := restL_pw h a
  grants_disj := fun _ _ hne => placedL_disj h a hne
  grants_rest_disj := placedL_rest_disj h a
  cover := placedL_cover h a

end LayoutCover

/-! ## Part 6: Base targets and entrance tests -/

section Targets

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- Reference share of the depot's further stock, from the reference buyer's readings. -/
noncomputable def φD (depT : List (CakeSlot × ℝ)) : ℝ := (depT.map Prod.snd).sum

/-- The common share of every title in either layout, in normalized entrance units: what remains
after the working slot and the reserve, spread evenly, net of the subsidies (Section F.2). -/
noncomputable def cShare (hk : 1 ≤ k) (p : Fin k → ℝ) (depT : List (CakeSlot × ℝ)) : ℝ :=
  (1 - ((stockP inp hk).totalCutCount : ℝ) * Fm k + 2 * k * Fm k + 4 * Fm k + φD depT -
    ∑ l, p l) / k

/-- **Base target** of title `t`: its share plus its subsidy, minus its shell grant, its two home
backups and, at the depot, the parked slots (Section F.2). -/
noncomputable def βF (hk : 1 ≤ k) (p : Fin k → ℝ) (depT : List (CakeSlot × ℝ)) (t : Fin k) : ℝ :=
  cShare inp hk p depT + p t - 2 * Fm k - Fm k / k -
    (if t = depot₀ inp then 3 * Fm k + φD depT else 0)

/-- The data of the two layouts. -/
noncomputable def mkLay (hk : 1 ≤ k) (S : PreparedStock (stockP inp hk))
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (p : Fin k → ℝ)
    (depT : List (CakeSlot × ℝ)) : Lay k (stockP inp hk) :=
  ⟨S, sg, base, βF inp hk p depT, depT, depot₀ inp, Fm k⟩

/-- Every audience reader of a title tests each piece that either layout places there. -/
noncomputable def layTests {P : StockParams (Fin k) (Fin k)} (L : Lay k P) : List (Test k) :=
  (List.finRange k).flatMap fun t => (readerReps inp t).toList.flatMap fun r =>
    (placedT L 0 t ++ placedT L 1 t).map fun x => (⟨r, x.1, x.2⟩ : Test k)

variable {inp}

lemma sum_βF (hk : 1 ≤ k) (p : Fin k → ℝ) (depT : List (CakeSlot × ℝ)) :
    ∑ t, βF inp hk p depT t = 1 - ((stockP inp hk).totalCutCount : ℝ) * Fm k := by
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hk)
  simp only [βF, cShare, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  field_simp
  ring

lemma placedT_snd_sum {P : StockParams (Fin k) (Fin k)} (L : Lay k P) (a : Fin 2) (t : Fin k) :
    ((placedT L a t).map Prod.snd).sum =
      L.β t + L.F / k + 2 * L.F + (if t = L.d then 3 * L.F + φD L.depT else 0) := by
  unfold placedT φD
  split_ifs
  · simp [extraIdx]
    ring
  · simp
    ring

/-- The reference fractions at every title add up to the title's share plus its subsidy. -/
lemma refSum (hk : 1 ≤ k) (S : PreparedStock (stockP inp hk)) (sg : Fin 2 → Fin k → CakeSlot)
    (base : Fin k → CakeSlot) (p : Fin k → ℝ) (depT : List (CakeSlot × ℝ)) (a : Fin 2)
    (t : Fin k) :
    ((placedT (mkLay inp hk S sg base p depT) a t).map Prod.snd).sum =
      cShare inp hk p depT + p t := by
  rw [placedT_snd_sum]
  simp only [mkLay, βF]
  by_cases ht : t = depot₀ inp
  · simp only [ht, ite_true]; ring
  · simp only [ht, ite_false]; ring

lemma length_placedT {P : StockParams (Fin k) (Fin k)} (L : Lay k P) (a : Fin 2) (t : Fin k) :
    (placedT L a t).length = 4 + (if t = L.d then 3 + L.depT.length else 0) := by
  unfold placedT
  split_ifs <;> simp [extraIdx]
  ring

lemma mem_layTests {P : StockParams (Fin k) (Fin k)} {L : Lay k P} {i t : Fin k}
    (hit : (i, t) ∈ inp.G.edges) {a : Fin 2} {x : CakeSlot × ℝ} (hx : x ∈ placedT L a t) :
    (⟨inp.clsRep (inp.cls i), x.1, x.2⟩ : Test k) ∈ layTests inp L := by
  refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t, ?_⟩
  refine List.mem_flatMap.mpr ⟨inp.clsRep (inp.cls i), ?_, ?_⟩
  · rw [Finset.mem_toList]
    exact Finset.mem_image.mpr ⟨i, BipOpenGraph.mem_readers.mpr hit, rfl⟩
  · refine List.mem_map.mpr ⟨x, ?_, rfl⟩
    fin_cases a
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx

lemma mem_layTests_iff {P : StockParams (Fin k) (Fin k)} {L : Lay k P} {τ : Test k}
    (hτ : τ ∈ layTests inp L) :
    ∃ t, ∃ a : Fin 2, τ.row ∈ readerReps inp t ∧ (τ.slot, τ.frac) ∈ placedT L a t := by
  unfold layTests at hτ
  simp only [List.mem_flatMap, List.mem_finRange, true_and, Finset.mem_toList, List.mem_map,
    List.mem_append] at hτ
  obtain ⟨t, r, hr, x, hx, rfl⟩ := hτ
  rcases hx with hx | hx
  · exact ⟨t, 0, hr, hx⟩
  · exact ⟨t, 1, hr, hx⟩

lemma length_layTests {P : StockParams (Fin k) (Fin k)} (L : Lay k P) :
    (layTests inp L).length =
      ∑ t, (readerReps inp t).card * ((placedT L 0 t).length + (placedT L 1 t).length) := by
  unfold layTests
  simp only [List.length_flatMap, List.length_map, List.length_append, List.map_const',
    List.sum_replicate, Finset.length_toList, smul_eq_mul]
  rw [← Fin.sum_univ_def]

end Targets

/-! ## Part 7: What the passed tests say about the placed pieces -/

section Transfer

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- If every piece of a disjoint list is within `δ` of its fraction, the list is within
`length * δ` of the sum of the fractions. -/
lemma transfer_sum (v : CakeValuation) {s δ : ℝ} :
    ∀ xs : List (CakeSlot × ℝ), (∀ x ∈ xs, |v.val x.1.toSet / s - x.2| ≤ δ) →
      |(xs.map fun x => v.val x.1.toSet).sum / s - (xs.map Prod.snd).sum| ≤ xs.length * δ
  | [], _ => by simp
  | x :: xs, h => by
      have h1 := h x List.mem_cons_self
      have h2 := transfer_sum v xs fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have e : (v.val x.1.toSet + (xs.map fun x => v.val x.1.toSet).sum) / s -
          (x.2 + (xs.map Prod.snd).sum) =
          (v.val x.1.toSet / s - x.2) +
            ((xs.map fun x => v.val x.1.toSet).sum / s - (xs.map Prod.snd).sum) := by ring
      rw [e]
      push_cast
      calc _ ≤ |v.val x.1.toSet / s - x.2| +
            |(xs.map fun x => v.val x.1.toSet).sum / s - (xs.map Prod.snd).sum| := abs_add_le _ _
        _ ≤ δ + xs.length * δ := add_le_add h1 h2
        _ = (xs.length + 1) * δ := by ring

lemma transfer_set (v : CakeValuation) {s δ : ℝ} (xs : List (CakeSlot × ℝ))
    (hpw : PW (xs.map Prod.fst)) (h : ∀ x ∈ xs, |v.val x.1.toSet / s - x.2| ≤ δ) :
    |v.val (TK.slotListSet (xs.map Prod.fst)) / s - (xs.map Prod.snd).sum| ≤ xs.length * δ := by
  rw [OracleDenseAuditG3.val_slotListSet_of_pw v hpw, List.map_map]
  exact transfer_sum v xs h

/-- A passed test bounds the row's normalized value of the piece. -/
lemma pass_le' (hinp : inp.Valid j₀ V) {ts : List (Test k)}
    (hpass : ∀ t ∈ ts, ¬ TestFails V inp t) {row : Fin k} {S : CakeSlot} {f : ℝ}
    (hmem : (⟨inp.clsRep (inp.cls row), S, f⟩ : Test k) ∈ ts) :
    |inp.mval V row S.toSet / inp.mval V row inp.W_slot.toSet - f| ≤ δt k :=
  pass_le hinp hpass hmem

/-- The transfer error `5 δ_s` per open score, with `δ_s = 4 k δ`. -/
noncomputable def δs (k : ℕ) : ℝ := 4 * k * δt k

lemma δs_pos (hk : 1 ≤ k) : 0 < δs k := by
  unfold δs
  have := δt_pos hk
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

/-- **Score transfer.** If the tests of the layouts pass and the placed pieces at a title are at
most `20 k` many, the row's normalized value of the title's pieces is the sum of their reference
fractions up to `5 δ_s`. -/
theorem placed_transfer' (hinp : inp.Valid j₀ V) {P : StockParams (Fin k) (Fin k)} {L : Lay k P}
    (hpass : ∀ τ ∈ layTests inp L, ¬ TestFails V inp τ) (a : Fin 2) {row t : Fin k}
    (hrt : (row, t) ∈ inp.G.edges) (hpw : PW (placedL L a t))
    (hlen : (placedT L a t).length ≤ 20 * k) :
    |inp.mval V row (TK.slotListSet (placedL L a t)) / inp.mval V row inp.W_slot.toSet -
        ((placedT L a t).map Prod.snd).sum| ≤ 5 * δs k := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have h := transfer_set (V (inp.reader row)) (s := inp.mval V row inp.W_slot.toSet)
    (δ := δt k) (placedT L a t) hpw fun x hx =>
      pass_le' hinp hpass (mem_layTests hrt hx)
  have hlenR : ((placedT L a t).length : ℝ) ≤ 20 * k := by exact_mod_cast hlen
  have hδ := (δt_pos hk1).le
  unfold δs
  calc _ ≤ ((placedT L a t).length : ℝ) * δt k := h
    _ ≤ 20 * k * δt k := mul_le_mul_of_nonneg_right hlenR hδ
    _ = 5 * (4 * k * δt k) := by ring

end Transfer

/-! ## Part 8: The accounts of a passed layout with a reserve -/

section CoreConstants

variable {k : ℕ}

lemma k_yp_one (hk : 1 ≤ k) : (k : ℝ) * yp k 1 = 1 / 1000 := by
  rw [yp_def, pow_one]
  unfold N_prec
  have : (k : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hk)
  field_simp

lemma δt_eq_split (k : ℕ) {a : ℕ} (ha : a ≤ 18000) : δt k = yp k a * yp k (18000 - a) := by
  rw [δt_eq_yp, ← yp_add]; congr 1; omega

/-- `10 δ_s ≤ F / 2`. -/
lemma ten_δs_le_F (hk : 1 ≤ k) : 10 * δs k ≤ Fm k / 2 := by
  have e := δt_eq_split k (a := 1) (by norm_num)
  have h1 := k_yp_one hk
  have h2 : 1000 * yp k 17999 ≤ yp k 3 := c_yp_le hk (by norm_num) (by norm_num)
  have h3 := yp_pos hk 17999
  unfold δs
  rw [e, Fm_eq_yp]
  have : 10 * (4 * k * (yp k 1 * yp k 17999)) = 40 * ((k : ℝ) * yp k 1) * yp k 17999 := by ring
  rw [this, h1]
  nlinarith

/-- `10 δ_s ≤ F / (400 k)`, which leaves room for the private fit's cap. -/
lemma ten_δs_le_cap (hk : 1 ≤ k) : 10 * δs k ≤ Fm k / (400 * k) := by
  have e := δt_eq_split k (a := 2) (by norm_num)
  have e2 : yp k 2 = yp k 1 * yp k 1 := by rw [← yp_add]
  have h1 := k_yp_one hk
  have h2 : 1000 * yp k 17998 ≤ yp k 3 := c_yp_le hk (by norm_num) (by norm_num)
  have h3 := yp_pos hk 17998
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold δs
  rw [e, e2, Fm_eq_yp, le_div_iff₀ (by positivity)]
  have : 10 * (4 * k * (yp k 1 * yp k 1 * yp k 17998)) * (400 * k) =
      16000 * (((k : ℝ) * yp k 1) * ((k : ℝ) * yp k 1)) * yp k 17998 := by ring
  rw [this, h1]
  nlinarith

/-- `2000 δ_s ≤ N^{-22} F`. -/
lemma two_thousand_δs_le (hk : 1 ≤ k) : 2000 * δs k ≤ (N_prec k)⁻¹ ^ 22 * Fm k := by
  have e := δt_eq_split k (a := 1) (by norm_num)
  have h1 := k_yp_one hk
  have h2 : 1000 * yp k 17999 ≤ yp k 25 := c_yp_le hk (by norm_num) (by norm_num)
  have h3 := yp_pos hk 17999
  have e25 : (N_prec k)⁻¹ ^ 22 * Fm k = yp k 25 := by
    rw [Fm_eq_yp, yp_def, yp_def, ← pow_add]
  unfold δs
  rw [e, e25]
  have : 2000 * (4 * k * (yp k 1 * yp k 17999)) = 8000 * ((k : ℝ) * yp k 1) * yp k 17999 := by
    ring
  rw [this, h1]
  nlinarith

/-- The reserve and the slack of a working slot are a hundredth of `F`. -/
lemma δS_τR_le (hk : 1 ≤ k) : δS k + τR k ≤ Fm k / 100 := by
  rw [Fm_eq_yp]
  have h1 : 200 * δS k ≤ yp k 3 := c_yp_le hk (by norm_num) (by norm_num)
  have h2 : 200 * τR k ≤ yp k 3 := c_yp_le hk (by norm_num) (by norm_num)
  linarith

end CoreConstants

section Core

variable {n K k : ℕ}

/-- The facts of a state built from the stock once its tests have passed: the incoming fit of the
entrance table, the pruning, the shares of the working slots, the anchor and the reserve, and the
transfer of every open score. -/
structure C2Core (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (fs : FullPrelimState n K k) (c : ℝ) : Prop where
  base_valid : fs.st.Valid j₀ V inp
  sv_eq : ∀ a, fs.sv a = inp.mval V a inp.W_slot.toSet
  matching : inp.G.IsPerfectMatching fs.M
  supp : inp.G.IsSupportingSubsidy (normTable inp fs.sv) fs.M fs.p
  child_M : ∀ a, (fs.st.layout a).child.M₀ = fs.M
  surv_eq : ∀ hM : inp.G.perfectMatchings.Nonempty,
    fs.G_surv = LastScale.survivingGraph inp.G hM (normTable inp fs.sv) (ζp k)
  surv_matching : fs.G_surv.IsPerfectMatching fs.M
  pruned_slack : ∀ e ∈ inp.G.edges, e ∉ fs.G_surv.edges →
    14 * Fm k ≤ BipOpenGraph.supportSlack (normTable inp fs.sv) fs.M fs.p e.1 e.2
  /-- Every row values each working slot at `F` of the slot, up to `δ_raw`. -/
  W_frac : ∀ a row, |inp.mval V row (fs.st.layout a).child.W_slot.toSet /
    inp.mval V row inp.W_slot.toSet - Fm k| ≤ δS k
  /-- Every row values the anchor host at `F` of the slot, up to `δ_raw`. -/
  anchor_frac : ∀ row, |inp.mval V row fs.st.anchorHost.toSet /
    inp.mval V row inp.W_slot.toSet - Fm k| ≤ δS k
  /-- The reserve is small in every row. -/
  reserve_small : ∀ a row, inp.mval V row (TK.slotListSet (fs.st.layout a).reserve) ≤
    τR k * inp.mval V row inp.W_slot.toSet
  /-- **Score transfer.** Every open score is the normalized entrance score plus the title's
  subsidy and the common share `c`, up to `5 δ_s`. -/
  score_transfer : ∀ a row b, (row, b) ∈ inp.G.edges →
    |inp.score V (fs.st.layout a).placed row b / inp.mval V row inp.W_slot.toSet -
      (normTable inp fs.sv row b + fs.p b + c)| ≤ 5 * δs k

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {fs : FullPrelimState n K k} {c : ℝ}

/-- A shortfall of `10 δ_s` of the slot is a hundredth of the division allowance on a held slot
worth at least `F / 2` of the slot. -/
lemma ten_δs_le (hinp : inp.Valid j₀ V) {s w : ℝ} (hs : 0 < s) (hw : Fm k / 2 * s ≤ w) :
    10 * δs k * s ≤ 1 / 100 * (a_tol TK.A_trial k inp.j / k) * w := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hX := a_tol_div_ge_of_valid hinp
  have hx22 : 0 ≤ (N_prec k)⁻¹ ^ 22 := (inv_N_pow_pos hk1 22).le
  have h2000 := two_thousand_δs_le hk1
  have hFs : 0 ≤ Fm k / 2 * s := by have := (Fm_pos hk1).le; positivity
  have hmul : (N_prec k)⁻¹ ^ 22 * (Fm k / 2 * s) ≤ a_tol TK.A_trial k inp.j / k * w :=
    mul_le_mul hX hw hFs (hx22.trans hX)
  have hmul2 : 2000 * δs k * s ≤ (N_prec k)⁻¹ ^ 22 * Fm k * s :=
    mul_le_mul_of_nonneg_right h2000 hs.le
  nlinarith

section CoreFacts

variable (hinp : inp.Valid j₀ V) (h : C2Core j₀ V inp fs c)
include hinp h

lemma c2_W_lo (a : Fin 2) (row : Fin k) :
    Fm k / 2 * inp.mval V row inp.W_slot.toSet ≤
      inp.mval V row (fs.st.layout a).child.W_slot.toSet := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hs := hinp.mval_pos row
  have h1 := (abs_le.mp (h.W_frac a row)).1
  have h2 := δS_τR_le hk1
  have h3 := (τR_pos hk1).le
  have h4 : Fm k / 2 ≤ inp.mval V row (fs.st.layout a).child.W_slot.toSet /
      inp.mval V row inp.W_slot.toSet := by
    have := Fm_pos hk1
    linarith
  rwa [le_div_iff₀ hs] at h4

lemma c2_W_hi (a : Fin 2) (row : Fin k) :
    inp.mval V row (fs.st.layout a).child.W_slot.toSet ≤
      (Fm k + δS k) * inp.mval V row inp.W_slot.toSet := by
  have hs := hinp.mval_pos row
  have h1 := (abs_le.mp (h.W_frac a row)).2
  have h4 : inp.mval V row (fs.st.layout a).child.W_slot.toSet /
      inp.mval V row inp.W_slot.toSet ≤ Fm k + δS k := by linarith
  rwa [div_le_iff₀ hs] at h4

lemma c2_W_pos (a : Fin 2) (row : Fin k) :
    0 < inp.mval V row (fs.st.layout a).child.W_slot.toSet := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hs := hinp.mval_pos row
  have := c2_W_lo hinp h a row
  have hF := Fm_pos hk1
  have : 0 < Fm k / 2 * inp.mval V row inp.W_slot.toSet := by positivity
  linarith

omit hinp h in
lemma c2_entry_E (a : Fin 2) (G_div : BipOpenGraph (Fin k) (Fin k)) :
    (fs.entryAccount a G_div).E.map TK.WeightedSlot.slot =
      (fs.st.layout a).child.W_slot :: (fs.st.layout a).reserve := by
  simp [FullPrelimState.entryAccount, List.map_map, Function.comp_def]

omit hinp h in
lemma c2_entry_zero (a : Fin 2) (G_div : BipOpenGraph (Fin k) (Fin k)) :
    ∀ e ∈ (fs.entryAccount a G_div).E, e.refund = fun _ => 0 := by
  intro e he
  simp only [FullPrelimState.entryAccount, List.mem_map] at he
  obtain ⟨S, -, rfl⟩ := he
  rfl

omit hinp h in
lemma c2_entry_set (a : Fin 2) (G_div : BipOpenGraph (Fin k) (Fin k)) :
    TK.wslotSet (fs.entryAccount a G_div).E =
      (fs.st.layout a).child.W_slot.toSet ∪ TK.slotListSet (fs.st.layout a).reserve := by
  unfold TK.wslotSet
  rw [c2_entry_E, TK.slotListSet_cons]

omit hinp in
/-- The value of the held cake is the value of `W_a` plus the reserve. -/
lemma c2_held_val (a : Fin 2) (G_div : BipOpenGraph (Fin k) (Fin k)) (row : Fin k) :
    inp.mval V row (TK.wslotSet (fs.entryAccount a G_div).E) =
      inp.mval V row (fs.st.layout a).child.W_slot.toSet +
        inp.mval V row (TK.slotListSet (fs.st.layout a).reserve) := by
  rw [c2_entry_set]
  have hpw := (h.base_valid.cover a).rest_pw
  have hd : Disjoint (fs.st.layout a).child.W_slot.toSet
      (TK.slotListSet (fs.st.layout a).reserve) := by
    have := (List.pairwise_cons.mp hpw).1
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro x ⟨hx1, hx2⟩
    simp only [TK.slotListSet, Set.mem_iUnion] at hx2
    obtain ⟨T, hT, hxT⟩ := hx2
    exact Set.disjoint_left.mp (this T hT) hx1 hxT
  exact (V (inp.reader row)).val_union_disjoint hd (TK.measurableSet_slotListSet _)

/-- **Entry accounts.** Holding `W_a` and the reserve unspent beside the placed pieces of layout
`a` is a valid account for any graph between the surviving graph and the entrance graph. -/
theorem c2_account_valid (a : Fin 2) (G_div : BipOpenGraph (Fin k) (Fin k))
    (hsub : G_div.edges ⊆ inp.G.edges) (hmatch : G_div.IsPerfectMatching fs.M)
    (hpr : ∀ e ∈ inp.G.edges, e ∉ G_div.edges →
      14 * Fm k ≤ BipOpenGraph.supportSlack (normTable inp fs.sv) fs.M fs.p e.1 e.2) :
    (fs.entryAccount a G_div).Valid V inp := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hz := c2_entry_zero (fs := fs) a G_div
  have hcover : SlotCover inp.W_slot (fs.entryAccount a G_div).grants
      ((fs.entryAccount a G_div).E.map TK.WeightedSlot.slot) := by
    rw [c2_entry_E]; exact h.base_valid.cover a
  have hT : ∀ row b, (row, b) ∈ inp.G.edges →
      |inp.score V (fs.entryAccount a G_div).grants row b / inp.mval V row inp.W_slot.toSet -
        (normTable inp fs.sv row b + fs.p b + c)| ≤ 5 * δs k := h.score_transfer a
  refine account_valid_of_zero hinp hcover hz ?_ hsub hmatch ?_ ?_
  · intro e he
    simp only [FullPrelimState.entryAccount, List.mem_map] at he
    obtain ⟨S, -, rfl⟩ := he
    norm_num
  · intro row b hrb hnot
    refine ⟨fs.M row, hmatch row, ?_⟩
    have hs := hinp.mval_pos row
    have hlead := lead_ge_of_transfer hs (hT row) h.matching hrb
    have hsl := hpr (row, b) hrb hnot
    have hwhi := c2_W_hi hinp h a row
    have hres := h.reserve_small a row
    have hγ := gamma_margin_le_13 (K := K) hinp.j_le
    have hγ0 : 0 ≤ gamma_margin K inp.j := by unfold gamma_margin; positivity
    have hsm := δS_τR_le hk1
    have h10 := ten_δs_le_F hk1
    rw [c2_held_val h]
    have hw0 : 0 ≤ inp.mval V row (fs.st.layout a).child.W_slot.toSet :=
      (V (inp.reader row)).val_nonneg _
    have hr0 : 0 ≤ inp.mval V row (TK.slotListSet (fs.st.layout a).reserve) :=
      (V (inp.reader row)).val_nonneg _
    have hsum : inp.mval V row (fs.st.layout a).child.W_slot.toSet +
        inp.mval V row (TK.slotListSet (fs.st.layout a).reserve) ≤
        (Fm k + Fm k / 100) * inp.mval V row inp.W_slot.toSet := by nlinarith
    have hγw : gamma_margin K inp.j * (inp.mval V row (fs.st.layout a).child.W_slot.toSet +
        inp.mval V row (TK.slotListSet (fs.st.layout a).reserve)) ≤
        13 * ((Fm k + Fm k / 100) * inp.mval V row inp.W_slot.toSet) :=
      mul_le_mul hγ hsum (by positivity) (by norm_num)
    have hmono : (BipOpenGraph.supportSlack (normTable inp fs.sv) fs.M fs.p row b - 10 * δs k) *
        inp.mval V row inp.W_slot.toSet ≥ (14 * Fm k - 10 * δs k) * inp.mval V row inp.W_slot.toSet :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    nlinarith
  · intro row
    have hs := hinp.mval_pos row
    refine BipOpenGraph.rowShortfall_le_of_forall ⟨fs.M row,
      BipOpenGraph.mem_neighbors.mpr (hmatch row)⟩ fun l hl => ?_
    have h1 := score_sub_le_of_transfer hs (hT row) h.supp h.matching (hsub hl)
    have h2 := ten_δs_le hinp hs (c2_W_lo hinp h a row)
    have hX : 0 ≤ a_tol TK.A_trial k inp.j / k := by
      have := a_tol_div_ge_of_valid hinp
      exact le_trans (inv_N_pow_pos hk1 22).le this
    rw [c2_held_val h]
    have hr0 : 0 ≤ inp.mval V row (TK.slotListSet (fs.st.layout a).reserve) :=
      (V (inp.reader row)).val_nonneg _
    have hw0 : 0 ≤ inp.mval V row (fs.st.layout a).child.W_slot.toSet :=
      (V (inp.reader row)).val_nonneg _
    have hMa : (fs.entryAccount a G_div).M_acct = fs.M := rfl
    rw [hMa]
    have h3 := mul_nonneg hX hr0
    have h4 := mul_nonneg hX hw0
    have e : a_tol TK.A_trial k inp.j / k * (inp.mval V row (fs.st.layout a).child.W_slot.toSet +
        inp.mval V row (TK.slotListSet (fs.st.layout a).reserve)) =
        a_tol TK.A_trial k inp.j / k * inp.mval V row (fs.st.layout a).child.W_slot.toSet +
        a_tol TK.A_trial k inp.j / k * inp.mval V row (TK.slotListSet (fs.st.layout a).reserve) := by
      ring
    rw [e]
    linarith

omit hinp in
lemma c2_surv_sub : fs.G_surv.edges ⊆ inp.G.edges := by
  intro e he
  have hMne : inp.G.perfectMatchings.Nonempty :=
    ⟨fs.M, BipOpenGraph.mem_perfectMatchings.mpr h.matching⟩
  rw [h.surv_eq hMne, LastScale.mem_survivingGraph_edges] at he
  exact he.1

theorem c2_entry_valid (a : Fin 2) : (fs.entryAccount a inp.G).Valid V inp :=
  c2_account_valid hinp h a inp.G subset_rfl h.matching fun _ he hne => absurd he hne

theorem c2_entry_surv_valid (a : Fin 2) : (fs.entryAccount a fs.G_surv).Valid V inp :=
  c2_account_valid hinp h a fs.G_surv (c2_surv_sub h) h.surv_matching h.pruned_slack

omit hinp in
lemma c2_entry_effVal (a : Fin 2) (G_div : BipOpenGraph (Fin k) (Fin k)) (row : Fin k) :
    (fs.entryAccount a G_div).effVal V inp row =
      inp.mval V row (fs.st.layout a).child.W_slot.toSet +
        inp.mval V row (TK.slotListSet (fs.st.layout a).reserve) := by
  have hpw : ((fs.entryAccount a G_div).E.map TK.WeightedSlot.slot).Pairwise
      fun S T => Disjoint S.toSet T.toSet := by
    rw [c2_entry_E]; exact (h.base_valid.cover a).rest_pw
  rw [effVal_eq_of_zero (c2_entry_zero a G_div) hpw]
  exact c2_held_val h a G_div row

/-- **Entry shortfall.** The entry account's shortfall is a hundredth of its allowance. -/
theorem c2_entry_shortfall (a : Fin 2) (row : Fin k) :
    inp.G.rowShortfall ((fs.entryAccount a inp.G).effScore V inp) fs.M row ≤
      1 / 100 * (a_tol TK.A_trial k inp.j / k) * (fs.entryAccount a inp.G).effVal V inp row := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  rw [effScore_of_zero (c2_entry_zero a inp.G), c2_entry_effVal h]
  have hs := hinp.mval_pos row
  have hX : 0 ≤ a_tol TK.A_trial k inp.j / k := by
    have := a_tol_div_ge_of_valid hinp
    exact le_trans (inv_N_pow_pos hk1 22).le this
  have hr0 : 0 ≤ inp.mval V row (TK.slotListSet (fs.st.layout a).reserve) :=
    (V (inp.reader row)).val_nonneg _
  refine BipOpenGraph.rowShortfall_le_of_forall ⟨fs.M row,
    BipOpenGraph.mem_neighbors.mpr (h.matching row)⟩ fun l hl => ?_
  have h1 := score_sub_le_of_transfer hs (h.score_transfer a row) h.supp h.matching hl
  have h2 := ten_δs_le hinp hs (c2_W_lo hinp h a row)
  have hw0 : 0 ≤ inp.mval V row (fs.st.layout a).child.W_slot.toSet :=
    (V (inp.reader row)).val_nonneg _
  have h3 := mul_nonneg hX hr0
  have e : 1 / 100 * (a_tol TK.A_trial k inp.j / k) *
      (inp.mval V row (fs.st.layout a).child.W_slot.toSet +
        inp.mval V row (TK.slotListSet (fs.st.layout a).reserve)) =
      1 / 100 * (a_tol TK.A_trial k inp.j / k) * inp.mval V row (fs.st.layout a).child.W_slot.toSet +
      1 / 100 * (a_tol TK.A_trial k inp.j / k * inp.mval V row
        (TK.slotListSet (fs.st.layout a).reserve)) := by ring
  have hg : (fs.entryAccount a inp.G).grants = (fs.st.layout a).placed := rfl
  rw [e, hg]
  linarith

end CoreFacts

end Core

/-! ## Part 9: The state and the audit extension -/

/-- The kind of stock, as the audit records it. -/
def g3Kind : StockKind → OracleDenseAuditG3.StockKind
  | .equal => .equal
  | .comparable => .comparable
  | .fine => .fine

section C2Assembly

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- **The audit extension** of the layouts built from the stock: the debit intervals, common caps
and placed readings of `OracleDenseStockPrelim`, the kind of stock with its face pairs and the
calibration prefix, and the anchor at the depot of the stock. -/
noncomputable def mkExtC2 (fs : FullPrelimState n K k) (R : Fin 2 → LayRec k)
    (kind : OracleDenseAuditG3.StockKind) (faces : List (CakeSlot × CakeSlot))
    (calib : Option CakeSlot) (d : Fin k) : OracleDenseAuditG3.DenseAuditExtData n K k where
  debits := fun a i l =>
    LayRec.debits inp fs.sv fs.M (fs.st.layout a).child.W_slot (R a) i l
  commonCap := fun a i => LayRec.cap inp (R a) i
  placedVal := fun a i l => (R a).PV (rep inp i) l
  entryMatching := fun _ => fs.M
  stockKind := kind
  faces := faces
  packets := []
  calibPrefix := calib
  shellCap := fun _ i l => if (i, l) ∈ inp.G.edges then (Fm k / k + δt k) * fs.sv i else fs.sv i
  anchorTitle := fun _ => d
  K_tax := K_taxS
  shellReader := none

variable {inp} {V : Fin n → CakeValuation} {j₀ : ℕ} {fs : FullPrelimState n K k} {c : ℝ}
  {R : Fin 2 → LayRec k}

/-- The facts of the layouts that the core does not record. -/
structure C2Extras (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (fs : FullPrelimState n K k) (d : Fin k) : Prop where
  child_reader : ∀ a i, (fs.st.layout a).child.reader i = cRd inp i
  shell : ∀ a i l, (i, l) ∈ inp.G.edges →
    inp.mval V i ((fs.st.layout a).shellGrants l).toSet ≤ (Fm k / k + δt k) * fs.sv i
  anchor : ∀ a, fs.st.anchorHost ∈ (fs.st.layout a).placed d

variable (hinp : inp.Valid j₀ V) (h : C2Core j₀ V inp fs c)
include hinp h

omit hinp in
lemma c2_placed_pw (a : Fin 2) (l : Fin k) :
    ((fs.st.layout a).placed l).Pairwise fun S T => Disjoint S.toSet T.toSet :=
  (h.base_valid.cover a).grants_pw l

/-- The matched-entry error of a layout is at most `10 δ_s` of the slot. -/
lemma c2_mErr_le (hR : LaysValid V inp fs R) (a : Fin 2) (i : Fin k) :
    LayRec.mErr inp fs.M (R a) i ≤ 10 * δs k * inp.mval V i inp.W_slot.toSet := by
  have hs := hinp.mval_pos i
  have hMi := h.matching i
  unfold LayRec.mErr LayRec.cap
  rw [LayRec.sc_eq hinp (hR a) (c2_placed_pw h a) hMi]
  have hne : (inp.G.neighbors i).Nonempty := ⟨fs.M i, BipOpenGraph.mem_neighbors.mpr hMi⟩
  have hle : inp.G.openRowMax (LayRec.sc inp (R a)) i ≤
      inp.score V (fs.st.layout a).placed i (fs.M i) +
        10 * δs k * inp.mval V i inp.W_slot.toSet := by
    refine BipOpenGraph.openRowMax_le_of_forall hne fun l hl => ?_
    rw [LayRec.sc_eq hinp (hR a) (c2_placed_pw h a) hl]
    have := score_sub_le_of_transfer hs (h.score_transfer a i) h.supp h.matching hl
    linarith
  linarith

omit hinp in
lemma c2_mErr_nonneg (R : Fin 2 → LayRec k) (a : Fin 2) (i : Fin k) :
    0 ≤ LayRec.mErr inp fs.M (R a) i := by
  unfold LayRec.mErr
  linarith [LayRec.sc_le_cap inp (R a) (h.matching i)]

lemma c2_bErrOf_nonneg (R : Fin 2 → LayRec k) (i : Fin k) : 0 ≤ bErrOf inp fs R i := by
  unfold bErrOf
  have h1 := (fitC inp fs.sv (inp.cls i)).b_nonneg
  have h2 : 0 ≤ fs.sv i := by rw [h.sv_eq]; exact (hinp.mval_pos i).le
  have h3 := c2_mErr_nonneg h R 0 i
  have h4 := le_max_left (LayRec.mErr inp fs.M (R 0) i) (LayRec.mErr inp fs.M (R 1) i)
  nlinarith

/-- **The assembled state and extension are valid.** -/
theorem c2_assembly_valid (hfit : FitOK inp fs.sv) (hR : LaysValid V inp fs R) {d : Fin k}
    (hx : C2Extras V inp fs d) {kind : OracleDenseAuditG3.StockKind}
    {faces : List (CakeSlot × CakeSlot)} {calib : Option CakeSlot}
    (hfaces : ∀ p ∈ faces, p.1.toSet ⊆ inp.W_slot.toSet ∧ p.2.toSet ⊆ inp.W_slot.toSet)
    (hcal : ∀ Z ∈ calib, Z.toSet ⊆ inp.W_slot.toSet) :
    (mkStockState inp fs R).Valid j₀ V inp ∧
      OracleDenseAuditG3.DenseAuditExtValid j₀ V inp (mkStockState inp fs R)
        (mkExtC2 inp fs R kind faces calib d) := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hbase := h.base_valid
  have hW : ∀ a i, 0 < (V (inp.reader i)).val (fs.st.layout a).child.W_slot.toSet :=
    fun a i => c2_W_pos hinp h a i
  -- The children with the debit tables are valid.
  have hchild : ∀ a, (debitChild inp fs R a).Valid j₀ V := by
    intro a
    have hcv := hbase.child_valid a
    have hG : (fs.st.layout a).child.G = inp.G := (hbase.child_frame a).2.2.2
    have hM0 : (fs.st.layout a).child.M₀ = fs.M := h.child_M a
    refine withTable_valid hcv (fun i => by
      rw [(hR a).cW_eq]; exact mul_nonneg (by norm_num) ((V _).val_nonneg _)) ?_ ?_
    · intro i b hib
      rw [hG] at hib
      rw [hM0]
      have hzero : LayRec.childA inp fs.sv fs.M (R a) i (fs.M i) = 0 := by
        unfold LayRec.childA; simp
      rw [hzero, LayRec.childA_eq hinp (hR a) (hW a) i b, zero_sub, neg_neg, (hR a).cW_eq]
      obtain ⟨hlen, hsub⟩ := LayRec.debits_facts (hR a) (hW a) i b
      have h1 := listVal_le_length_mul (V (cRd inp i)) _ hsub
      have h2 : (((LayRec.debits inp fs.sv fs.M (fs.st.layout a).child.W_slot (R a) i b).length :
          ℕ) : ℝ) ≤ 5 := by exact_mod_cast hlen
      have h3 := (V (cRd inp i)).val_nonneg (fs.st.layout a).child.W_slot.toSet
      nlinarith
    · intro i
      rw [hG, hM0]
      have hne : (inp.G.neighbors i).Nonempty :=
        ⟨fs.M i, BipOpenGraph.mem_neighbors.mpr (h.matching i)⟩
      refine BipOpenGraph.rowShortfall_le_of_forall hne fun l _ => ?_
      have hzero : LayRec.childA inp fs.sv fs.M (R a) i (fs.M i) = 0 := by
        unfold LayRec.childA; simp
      rw [hzero, sub_zero, LayRec.childA_eq hinp (hR a) (hW a) i l]
      exact neg_nonpos.mpr (listVal_nonneg _ _)
  -- The scores and the bounds of the compression error.
  have hsc : ∀ a i l, (i, l) ∈ inp.G.edges →
      inp.A_mod i l + (R a).PV (rep inp i) l = LayRec.sc inp (R a) i l := fun _ _ _ _ => rfl
  have hbmax : ∀ a i, LayRec.mErr inp fs.M (R a) i ≤
      max (LayRec.mErr inp fs.M (R 0) i) (LayRec.mErr inp fs.M (R 1) i) := by
    intro a i
    fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hb_ge_fit : ∀ i, (fitC inp fs.sv (inp.cls i)).b * fs.sv i ≤ bErrOf inp fs R i := by
    intro i
    unfold bErrOf
    linarith [le_max_left (LayRec.mErr inp fs.M (R 0) i) (LayRec.mErr inp fs.M (R 1) i),
      c2_mErr_nonneg h R 0 i]
  have hb_ge_m : ∀ a i, LayRec.mErr inp fs.M (R a) i ≤ bErrOf inp fs R i := by
    intro a i
    unfold bErrOf
    have h1 := (fitC inp fs.sv (inp.cls i)).b_nonneg
    have h2 : 0 ≤ fs.sv i := by rw [h.sv_eq]; exact (hinp.mval_pos i).le
    have := hbmax a i
    nlinarith
  refine ⟨?_, ?_⟩
  · exact
    { dense_level := hbase.dense_level
      child_j := hbase.child_j
      child_frame := hbase.child_frame
      child_valid := hchild
      child_reps := hbase.child_reps
      cover := hbase.cover
      slots_disjoint := hbase.slots_disjoint
      other_whole := hbase.other_whole
      shell_placed := hbase.shell_placed
      anchor_whole := hbase.anchor_whole
      bErr_nonneg := c2_bErrOf_nonneg hinp h R
      reserve_le_c0 := hbase.reserve_le_c0 }
  · exact
    { entry_account := fun a => c2_entry_valid hinp h a
      entry_shortfall := fun a i => by
        have h1 := c2_entry_shortfall hinp h a i
        have h2 : 0 ≤ a_tol TK.A_trial k inp.j / k *
            (fs.entryAccount a inp.G).effVal V inp i := by
          rw [c2_entry_effVal h]
          have := (a_tol_div_ge_of_valid hinp)
          have h0 := (inv_N_pow_pos hk1 22).le
          exact mul_nonneg (h0.trans this) (add_nonneg ((V (inp.reader i)).val_nonneg _)
            ((V (inp.reader i)).val_nonneg _))
        show inp.G.rowShortfall ((fs.entryAccount a inp.G).effScore V inp) fs.M i ≤
          a_tol TK.A_trial k inp.j / k / 4 * (fs.entryAccount a inp.G).effVal V inp i
        nlinarith
      debits_len := fun a i l => (LayRec.debits_facts (hR a) (hW a) i l).1
      debits_sub := fun a i l => (LayRec.debits_facts (hR a) (hW a) i l).2
      child_table := fun a i l _ => by
        show LayRec.childA inp fs.sv fs.M (R a) i l = _
        rw [LayRec.childA_eq hinp (hR a) (hW a) i l]
        show _ = -OracleDenseAuditG3.listVal (V ((fs.st.layout a).child.reader i)) _
        rw [hx.child_reader]
        rfl
      parent_table_le := fun a i l hil => by
        show inp.A_mod i l + (R a).PV (rep inp i) l ≤ LayRec.cap inp (R a) i -
          OracleDenseAuditG3.listVal (V (inp.reader i))
            (LayRec.debits inp fs.sv fs.M (fs.st.layout a).child.W_slot (R a) i l)
        rw [hsc a i l hil]
        have := (LayRec.parent_table hinp (hR a) (hW a) h.sv_eq (hb_ge_fit i) (hb_ge_m a i)
          (c2_bErrOf_nonneg hinp h R i) hil).1
        linarith
      parent_table_ge := fun a i l hil hlt => by
        show LayRec.cap inp (R a) i - OracleDenseAuditG3.listVal (V (inp.reader i))
            (LayRec.debits inp fs.sv fs.M (fs.st.layout a).child.W_slot (R a) i l) -
          bErrOf inp fs R i ≤ inp.A_mod i l + (R a).PV (rep inp i) l
        rw [hsc a i l hil]
        have := (LayRec.parent_table hinp (hR a) (hW a) h.sv_eq (hb_ge_fit i) (hb_ge_m a i)
          (c2_bErrOf_nonneg hinp h R i) hil).2 hlt
        linarith
      K_tax_ge_one := by show (1 : ℝ) ≤ K_taxS; unfold K_taxS; norm_num
      bErr_le := fun i => by
        show K_taxS * bErrOf inp fs R i ≤ F_slot k / (200 * k) * inp.mval V i inp.W_slot.toSet
        have hfi := hfit (inp.cls i)
        have hsv := h.sv_eq i
        have hs := hinp.mval_pos i
        have hm : max (LayRec.mErr inp fs.M (R 0) i) (LayRec.mErr inp fs.M (R 1) i) ≤
            10 * δs k * inp.mval V i inp.W_slot.toSet :=
          max_le (c2_mErr_le hinp h hR 0 i) (c2_mErr_le hinp h hR 1 i)
        have hten := ten_δs_le_cap hk1
        have hFs : F_slot k = Fm k := rfl
        unfold bErrOf K_taxS δcap at *
        rw [hsv, hFs, one_mul]
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
        have h400 : Fm k / (400 * k) + Fm k / (400 * k) = Fm k / (200 * k) := by
          field_simp; ring
        have hb1 : (fitC inp fs.sv (inp.cls i)).b * inp.mval V i inp.W_slot.toSet ≤
            Fm k / (400 * k) * inp.mval V i inp.W_slot.toSet :=
          mul_le_mul_of_nonneg_right hfi hs.le
        have hb2 : 10 * δs k * inp.mval V i inp.W_slot.toSet ≤
            Fm k / (400 * k) * inp.mval V i inp.W_slot.toSet :=
          mul_le_mul_of_nonneg_right hten hs.le
        nlinarith
      placedVal_eq := fun a i l hil => by
        show (R a).PV (rep inp i) l = _
        rw [(hR a).PV_eq l _ (rep_mem_readerReps inp hil), reader_rep hinp]
        show OracleDenseAuditG3.listVal (V (inp.reader i)) ((fs.st.layout a).placed l) =
          (V (inp.reader i)).val (TK.slotListSet ((fs.st.layout a).placed l))
        rw [OracleDenseAuditG3.val_slotListSet_of_pw _ (c2_placed_pw h a l)]
        rfl
      slot_share := fun a i => by
        show F_slot k / 2 * _ ≤ inp.mval V i (fs.st.layout a).child.W_slot.toSet
        exact c2_W_lo hinp h a i
      shell_le_cap := fun a i l => by
        show _ ≤ if (i, l) ∈ inp.G.edges then (Fm k / k + δt k) * fs.sv i else fs.sv i
        split_ifs with hil
        · exact hx.shell a i l hil
        · rw [h.sv_eq]
          have hsub : ((fs.st.layout a).shellGrants l).toSet ⊆ inp.W_slot.toSet :=
            ((hbase.cover a).grant_subset l).trans'
              (OracleDenseAuditG3.subset_slotListSet (hbase.shell_placed a l))
          exact (V (inp.reader i)).val_mono hsub
      anchor_placed := fun a => hx.anchor a
      anchor_value := fun i => by
        show F_slot k / 2 * _ ≤ inp.mval V i fs.st.anchorHost.toSet
        have hw := (abs_le.mp (h.anchor_frac i)).1
        have hs := hinp.mval_pos i
        have hδ := δS_τR_le hk1
        have hτ := (τR_pos hk1).le
        have hF := Fm_pos hk1
        have h1 : F_slot k / 2 ≤ inp.mval V i fs.st.anchorHost.toSet /
            inp.mval V i inp.W_slot.toSet := by
          show Fm k / 2 ≤ _; linarith
        rwa [le_div_iff₀ hs] at h1
      faces_sub := hfaces
      packets_sub := fun _ h => nomatch h
      calib_sub := hcal }

end C2Assembly

/-! ## Part 10: The query tree -/

/-- What the preliminary stage hands to the loop and the audit: the state, its audit extension
and its placement metadata, the prepared stock of Section C.2 with its parameters, the enriched
state, the two layout records, the cuts, the reference fractions of the depot's further stock,
the arm readings of every incoming class, and the calibration of Lemma C.3. -/
structure C2PrelimReady (n K k : ℕ) where
  st : DensePrelimState n K k
  ext : OracleDenseAuditG3.DenseAuditExtData n K k
  «meta» : DensePlacementMeta n K k
  P : StockParams (Fin k) (Fin k)
  stock : PreparedStock P
  full : FullPrelimState n K k
  lays : Fin 2 → LayRec k
  sg : Fin 2 → Fin k → CakeSlot
  base : Fin k → CakeSlot
  depT : List (CakeSlot × ℝ)
  /-- Row `i`'s incoming readings `(σ_i(P_s), σ_i(Q_s))` of the foreground arms. -/
  fgRead : Fin k → Fin stock.numForeground → ℝ × ℝ
  /-- Row `i`'s readings of the calibration host, in entrance-bank units (fine stock only). -/
  zHost : Fin k → ℝ
  /-- The calibration prefix of Lemma C.3 (fine stock with a positive reserve). -/
  cal : Option (CalibrationPrefixResult (Fin k))

/-- Result of the preliminary stage. -/
inductive C2Outcome (n K k : ℕ)
  | ready (r : C2PrelimReady n K k)
  | done (out : EnclosedLevelOutcome k)

section Tree

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

/-- Read the slots of a list in the measure of `b`, each tagged with its value divided by `w`. -/
noncomputable def readTagged (b : Fin n) (w : ℝ) : List CakeSlot → RWTree n (List (CakeSlot × ℝ))
  | [] => .pure []
  | S :: L => .eval b S.leftEnd S.rightEnd fun x =>
      (readTagged b w L).map fun xs => (S, x / w) :: xs

/-- Every incoming class representative reads both arms of every foreground pair. -/
noncomputable def readArms {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) :
    RWTree n (Fin inp.numCls → Fin S.numForeground → ℝ × ℝ) :=
  runFin inp.numCls fun c => runFin S.numForeground fun s =>
    .eval (inp.buyers (inp.clsRep c)) (S.fgLeft s).leftEnd (S.fgLeft s).rightEnd fun x =>
      .eval (inp.buyers (inp.clsRep c)) (S.fgRight s).leftEnd (S.fgRight s).rightEnd fun y =>
        .pure (x, y)

/-- A row whose reserve reading is least: the cutoff attainer of the stock. -/
noncomputable def attainer (hk : 1 ≤ k) {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) :
    Fin k :=
  Classical.choose (Finset.exists_min_image Finset.univ S.bVal ⟨⟨0, hk⟩, Finset.mem_univ _⟩)

/-- The reserve is held in layouts of comparable and fine stock. -/
def neOf {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) : Bool :=
  match S.kind with
  | .equal => false
  | _ => true

open Classical in
/-- **Lemma C.3.** For fine stock every row reads the calibration host, and the retained
component's buyers with a positive reserve mark it at their reserve values. -/
noncomputable def calTree (sv : Fin k → ℝ) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : RWTree n ((Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :=
  match S.kind with
  | .fine =>
      (readRows inp.reader (fun _ => S.specialSlots.calHostZ)).bind fun zRaw =>
        if h : ((mkMeta inp).compBuyers.filter fun i => 0 < S.bVal i).Nonempty then
          (cutCalibrationPrefixTree (c2Bank inp sv)
              ((mkMeta inp).compBuyers.filter fun i => 0 < S.bVal i) h.choose h.choose_spec
              S.specialSlots.calHostZ (fun i => zRaw i / sv i) S.bVal).map fun res =>
            (fun i => zRaw i / sv i, some res)
        else .pure (fun i => zRaw i / sv i, none)
  | _ => .pure (fun _ => 0, none)

/-- The child's reference buyer reads both working slots. -/
noncomputable def readVW2 (W₀ W₁ : CakeSlot) : RWTree n (Fin 2 → ℝ) :=
  runFin 2 fun a => .eval (inp.buyers (childRef inp)) (![W₀, W₁] a).leftEnd (![W₀, W₁] a).rightEnd
    .pure

/-- **The state of the two layouts** (Section F.2): placed pieces, shell grants, the reserve
`C_0` unless the stock is equal, and the child on `W_a`. -/
noncomputable def mkStateC2 {P : StockParams (Fin k) (Fin k)} (L : Lay k P) (sv : Fin k → ℝ)
    (vWs : Fin 2 → ℝ) : DensePrelimState n K k where
  layout := fun a =>
    { placed := placedL L a
      shellGrants := L.sg a
      reserve := if neOf L.S then [atom L.S .c0] else []
      child := childInput inp sv (normTable inp sv) (optMatch inp (normTable inp sv)) (subs inp sv)
        (atom L.S (.sp (wI a))) (vWs a) }
  anchorHost := atom L.S (.sp 6)
  bErr := fun _ => 0
  c0 := fun i => L.S.bVal i * sv i

/-- The enriched state of the two layouts. -/
noncomputable def mkFullC2 (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (depT : List (CakeSlot × ℝ))
    (vWs : Fin 2 → ℝ) : FullPrelimState n K k where
  st := mkStateC2 inp (mkLay inp hk S sg base (subs inp sv) depT) sv vWs
  sv := sv
  M := optMatch inp (normTable inp sv)
  p := subs inp sv
  G_surv := survG inp (normTable inp sv)

/-- The foreground pairs as faces for the audit. -/
def armPairs {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) : List (CakeSlot × CakeSlot) :=
  (List.finRange S.numForeground).map fun s => (S.fgLeft s, S.fgRight s)

/-- Constant of the query bound of the stage. -/
noncomputable def C_w_c2 : ℝ := 10 ^ 6

/-- The pruning exit is taken when the surviving graph is not elementary and its account can be
read again within the level budget. -/
def PruneExitC2 (fs : FullPrelimState n K k) : Prop :=
  ¬ fs.G_surv.IsElementary ∧
    (OracleDenseLoop.accountReadCost (fs.entryAccount 0 fs.G_surv) : ℝ) ≤
      levelWorkBudget C_w_c2 K inp.j

open Classical in
/-- After the tests pass: the pruning exit, or the layout readings and the hand-off. -/
noncomputable def afterTestsC2 (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (depT : List (CakeSlot × ℝ))
    (vWs : Fin 2 → ℝ) : RWTree n (C2Outcome n K k) :=
  let fs := mkFullC2 inp hk sv S sg base depT vWs
  if PruneExitC2 inp fs then .pure (.done (.earlyDivision (fs.entryAccount 0 fs.G_surv) .graph))
  else
    (layoutTree inp fs.sv fs.M (fs.st.layout 0).child.W_slot (fs.st.layout 0).placed).bind
      fun R0 =>
    (layoutTree inp fs.sv fs.M (fs.st.layout 1).child.W_slot (fs.st.layout 1).placed).map
      fun R1 =>
    .ready
      { st := mkStockState inp fs ![R0, R1]
        ext := mkExtC2 inp fs ![R0, R1] (g3Kind S.kind) (armPairs S) (zc.2.map (·.Z))
          (depot₀ inp)
        «meta» := mkMeta inp
        P := stockP inp hk
        stock := S
        full := fs
        lays := ![R0, R1]
        sg := sg
        base := base
        depT := depT
        fgRead := fg
        zHost := zc.1
        cal := zc.2 }

/-- The order of the shell grants: the depot's grant comes first (Lemma C.4). -/
noncomputable def shellOrd (hk : 1 ≤ k) : Equiv.Perm (Fin k) := Equiv.swap ⟨0, hk⟩ (depot₀ inp)

/-- The depot's grant is the first piece of each shell. -/
lemma shellOrd_first (hk : 1 ≤ k) : shellOrd inp hk ⟨0, hk⟩ = depot₀ inp :=
  Equiv.swap_apply_left _ _

/-- The shell grants of both layouts, indexed by title, from the two consecutive cuts. -/
noncomputable def ordSg (hk : 1 ≤ k) (sg0 sg1 : Fin k → CakeSlot) : Fin 2 → Fin k → CakeSlot :=
  fun a b => (![sg0, sg1] a) (shellOrd inp hk b)

/-- **The layouts** (Section F.2). The reference buyer cuts the two payment shells into `k` equal
consecutive grants each, the depot's first, reads the depot's further stock, and cuts the base remainder into the base grants.
Every audience tests every piece placed at its title. A failed test is a discrepancy on the
intact slot. -/
noncomputable def layoutStage (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    RWTree n (C2Outcome n K k) :=
  (TK.cutConsecutiveSubslots (refBuyer inp) k hk (atom S (.sp 4))
      (fun _ => Fm k / k * inp.vW)).bind fun sg0 =>
  (TK.cutConsecutiveSubslots (refBuyer inp) k hk (atom S (.sp 5))
      (fun _ => Fm k / k * inp.vW)).bind fun sg1 =>
  (readTagged (refBuyer inp) inp.vW (depSlots S inp.W_slot)).bind fun depT =>
  (TK.cutConsecutiveSubslots (refBuyer inp) k hk (atom S .baseR)
      (fun t => βF inp hk (subs inp sv) depT t * inp.vW)).bind fun base =>
  (runTests inp (layTests inp (mkLay inp hk S (ordSg inp hk sg0 sg1) base (subs inp sv)
      depT))).bind fun res =>
  match res with
  | some τ => .pure (.done (.discrepancy τ.slot τ.row inp.r_ref))
  | none =>
      (readVW2 inp (atom S (.sp 0)) (atom S (.sp 1))).bind fun vWs =>
        afterTestsC2 inp hk sv S fg zc (ordSg inp hk sg0 sg1) base depT vWs

open Classical in
/-- **After the stock**: a reserve reading above the threshold is a discrepancy with the cutoff
attainer (Section F.2). Otherwise every class reads the arms, the fine stock is calibrated, and
the layouts are cut. -/
noncomputable def reserveStage (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk)) :
    RWTree n (C2Outcome n K k) :=
  if hx : ∃ i, τR k < S.bVal i then
    .pure (.done (.discrepancy S.C0 (Classical.choose hx) (attainer hk S)))
  else
    (readArms inp S).bind fun fgC =>
    (calTree inp sv S).bind fun zc =>
    layoutStage inp hk sv S (fun i s => fgC (inp.cls i) s) zc

/-- **Section C.2.** Prepare the stock on the working slot. A failed `F`-test is a discrepancy on
the intact slot. -/
noncomputable def stockStage (hk : 1 ≤ k) (sv : Fin k → ℝ) : RWTree n (C2Outcome n K k) :=
  (TK.prepareStockMemo (c2Bank inp sv) (stockP inp hk)).bind fun out =>
    match out with
    | .inl Wd => .pure (.done (.discrepancy Wd.slot Wd.discrepantBuyer inp.r_ref))
    | .inr S => reserveStage inp hk sv S

open Classical in
/-- **The preliminary stage of a dense level-`j` call with the stock of Section C.2.** Every row
reads the working slot. If a class's old scores miss the cap of Appendix D, the call pays a heavy
private batch at once (Section D.2). Otherwise it prepares the stock, checks the reserve,
calibrates fine stock, cuts and tests the two layouts, checks the forcing-loss pruning, and
converts the call's table into the children's tables through debit intervals (Section D.1). -/
noncomputable def runDenseC2Prelim : RWTree n (C2Outcome n K k) :=
  if hk : 1 ≤ k then
    (readW inp).bind fun sv =>
      if FitOK inp sv then stockStage inp hk sv else (payTree inp sv).map .done
  else .pure (.done (.completed (fun _ => []) (Equiv.refl _)))

end Tree

/-! ## Part 11: What the stage guarantees -/

section ValidDefs

variable {n K k : ℕ}

open Classical in
/-- The buyers of the retained component whose reserve is positive: the participants of the
calibration of Lemma C.3. -/
noncomputable def calPart (inp : EnclosedLevelInput n K k) {P : StockParams (Fin k) (Fin k)}
    (S : PreparedStock P) : Finset (Fin k) :=
  (mkMeta inp).compBuyers.filter fun i => 0 < S.bVal i

/-- What the calibration of Lemma C.3 records for fine stock, in entrance-bank units: the host
readings, and a prefix `Z` of the host reaching every participant's reserve value, with an
attainer, that either stays within twice the reserve in every participating row or exceeds it in
one. -/
def CalOK (B : EntranceBank n (Fin k)) (V : Fin n → CakeValuation) (part : Finset (Fin k))
    (host : CakeSlot) (c : Fin k → ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) : Prop :=
  (∀ i, zc.1 i = B.normVal V i host.toSet) ∧ (part.Nonempty → zc.2.isSome) ∧
    ∀ res ∈ zc.2, res.Z.toSet ⊆ host.toSet ∧ (∀ i, res.zVal i = B.normVal V i res.Z.toSet) ∧
      res.attainer ∈ part ∧ B.normVal V res.attainer res.Z.toSet = c res.attainer ∧
      (∀ i ∈ part, c i ≤ B.normVal V i res.Z.toSet) ∧
      (res.passed = true → ∀ i ∈ part, B.normVal V i res.Z.toSet ≤ 2 * c i) ∧
      (res.passed = false → ∃ w ∈ part, 2 * c w < B.normVal V w res.Z.toSet)

/-- **Postcondition of a ready hand-off.** -/
structure C2PrelimReady.Valid (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (r : C2PrelimReady n K k) : Prop where
  st_valid : r.st.Valid j₀ V inp
  ext_valid : OracleDenseAuditG3.DenseAuditExtValid j₀ V inp r.st r.ext
  meta_valid : r.«meta».Valid inp
  /-- The stock parameters of the level (Section C.2 with precision `x = N^{-83}`). -/
  P_m : r.P.m = GlobalComplexity.stockM K inp.j
  P_m_le : 1 ≤ r.P.m ∧ r.P.m ≤ k
  P_frame : r.P.G = inp.G ∧ r.P.r_ref = inp.r_ref ∧ r.P.d_dep = depot₀ inp
  P_prec : r.P.q = qS k ∧ r.P.η = ηS k ∧ r.P.δ_raw = δS k
  sv_eq : ∀ i, r.full.sv i = inp.mval V i inp.W_slot.toSet
  /-- **The prepared stock is valid** on the working slot. -/
  stock_valid : PreparedStockValid (c2Bank inp r.full.sv) V r.P r.stock
  /-- The working slots, the payment shells and the anchor host are special stock slots. The
  shell grants of `T_a` are its consecutive cut, the depot's first (Lemma C.4). -/
  W_slot : ∀ a, (r.st.layout a).child.W_slot = r.stock.specialSlots.slotAt (wI a)
  shells : ∀ a, (r.st.layout a).shellGrants = r.sg a ∧
    ⋃ t, (r.sg a t).toSet = (r.stock.specialSlots.slotAt (tI a)).toSet ∧
    ∀ hk : 1 ≤ k, IsConsecutiveShellPartition hk (r.stock.specialSlots.slotAt (tI a))
      fun i => r.sg a (shellOrd inp hk i)
  anchor : r.st.anchorHost = r.stock.specialSlots.anchorHost
  /-- Every title holds its two home backups. -/
  homes : ∀ a t b, r.stock.homeBackup (t, b) ∈ (r.st.layout a).placed t
  /-- The depot holds the other working slot and shell, the anchor host, the spares, the
  calibration host, the arms and the leftover stock. -/
  parked : ∀ a, (∀ S ∈ depSlots r.stock inp.W_slot, S ∈ (r.st.layout a).placed (depot₀ inp)) ∧
    r.stock.specialSlots.slotAt (wI a.rev) ∈ (r.st.layout a).placed (depot₀ inp) ∧
    r.stock.specialSlots.slotAt (tI a.rev) ∈ (r.st.layout a).placed (depot₀ inp) ∧
    r.stock.specialSlots.anchorHost ∈ (r.st.layout a).placed (depot₀ inp)
  /-- The reserve is the cutoff prefix `C_0`, empty for equal stock. -/
  reserve_eq : ∀ a, (r.st.layout a).reserve = if r.stock.kind = .equal then [] else [r.stock.C0]
  reserve_small : ∀ i, r.stock.bVal i ≤ τR k
  c0_eq : ∀ i, r.st.c0 i = r.stock.bVal i * inp.mval V i inp.W_slot.toSet
  fgRead_eq : ∀ i s, r.fgRead i s =
    (inp.mval V i (r.stock.fgLeft s).toSet, inp.mval V i (r.stock.fgRight s).toSet)
  cal_fine : r.stock.kind = .fine →
    CalOK (c2Bank inp r.full.sv) V (calPart inp r.stock) r.stock.specialSlots.calHostZ
      r.stock.bVal (r.zHost, r.cal)
  cal_none : r.stock.kind ≠ .fine → r.cal = none
  ext_stock : r.ext.stockKind = g3Kind r.stock.kind ∧ r.ext.faces = armPairs r.stock ∧
    r.ext.calibPrefix = r.cal.map (·.Z) ∧ ∀ a, r.ext.anchorTitle a = depot₀ inp
  full_core : ∃ c, C2Core j₀ V inp r.full c
  fit : FitOK inp r.full.sv
  cap_eq : ∀ a i, r.ext.commonCap a i = inp.G.openRowMax (inp.score V (r.st.layout a).placed) i
  matched_free : ∀ a i, r.ext.debits a i (r.full.M i) = []
  entry_matching : ∀ a, r.ext.entryMatching a = r.full.M
  surv : r.full.G_surv.IsElementary ∨
    levelWorkBudget C_w_c2 K inp.j <
      (OracleDenseLoop.accountReadCost (r.full.entryAccount 0 r.full.G_surv) : ℝ)

def C2Outcome.Valid (C_w : ℝ) (j₀ : ℕ) (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) : C2Outcome n K k → Prop
  | .ready r => r.Valid j₀ V inp
  | .done out => out.Sem C_w V inp ∧ OracleDenseLoop.HeldBound C_w inp out

/-- The outcome seen by the interface of `OracleDenseTypes`. -/
def C2Outcome.toPrelim : C2Outcome n K k → PrelimOutcome n K k
  | .ready r => .ready r.st
  | .done out => .done out

theorem C2Outcome.Valid.toPrelim {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} {out : C2Outcome n K k} (h : out.Valid C_w j₀ V inp) :
    out.toPrelim.Valid C_w j₀ V inp ∧ OracleDenseLoop.PrelimHeldBound C_w inp out.toPrelim := by
  cases out with
  | ready r => exact ⟨h.st_valid, trivial⟩
  | done out => exact h

end ValidDefs

/-! ## Part 12: Specifications of the readings and the exits -/

section SmallSpecs

variable {n K k : ℕ} (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)

theorem readTagged_spec (b : Fin n) (w : ℝ) :
    ∀ L : List CakeSlot,
      RWTree.Spec V (fun xs => xs = L.map fun S => (S, (V b).val S.toSet / w)) L.length
        (readTagged b w L)
  | [] => .pure rfl
  | S :: L => by
      show RWTree.Spec V _ (L.length + 1) _
      refine .eval S.hLeft S.hLe S.hRight ?_
      refine (readTagged_spec b w L).map fun xs hxs => ?_
      rw [hxs, ← LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ S.hLe]
      rfl

theorem readArms_spec {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) :
    RWTree.Spec V (fun res => ∀ c s, res c s =
        ((V (inp.buyers (inp.clsRep c))).val (S.fgLeft s).toSet,
          (V (inp.buyers (inp.clsRep c))).val (S.fgRight s).toSet))
      (inp.numCls * (S.numForeground * 2)) (readArms inp S) := by
  have hin : ∀ c : Fin inp.numCls, RWTree.Spec V (fun r => ∀ s, r s =
      ((V (inp.buyers (inp.clsRep c))).val (S.fgLeft s).toSet,
        (V (inp.buyers (inp.clsRep c))).val (S.fgRight s).toSet))
      (S.numForeground * 2) (runFin S.numForeground fun s =>
        .eval (inp.buyers (inp.clsRep c)) (S.fgLeft s).leftEnd (S.fgLeft s).rightEnd fun x =>
          .eval (inp.buyers (inp.clsRep c)) (S.fgRight s).leftEnd (S.fgRight s).rightEnd fun y =>
            .pure (x, y)) := by
    intro c
    have hstep : ∀ s : Fin S.numForeground, RWTree.Spec V
        (fun xy => xy = ((V (inp.buyers (inp.clsRep c))).val (S.fgLeft s).toSet,
          (V (inp.buyers (inp.clsRep c))).val (S.fgRight s).toSet)) 2
        (.eval (inp.buyers (inp.clsRep c)) (S.fgLeft s).leftEnd (S.fgLeft s).rightEnd fun x =>
          .eval (inp.buyers (inp.clsRep c)) (S.fgRight s).leftEnd (S.fgRight s).rightEnd fun y =>
            .pure (x, y)) := by
      intro s
      refine .eval (S.fgLeft s).hLeft (S.fgLeft s).hLe (S.fgLeft s).hRight
        (.eval (S.fgRight s).hLeft (S.fgRight s).hLe (S.fgRight s).hRight (.pure ?_))
      rw [← LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ (S.fgLeft s).hLe,
        ← LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ (S.fgRight s).hLe]
      rfl
    have h := spec_runFin (V := V) S.numForeground
      (fun s xy => xy = ((V (inp.buyers (inp.clsRep c))).val (S.fgLeft s).toSet,
        (V (inp.buyers (inp.clsRep c))).val (S.fgRight s).toSet)) (fun _ => 2) _ hstep
    simpa [mul_comm] using h
  have h := spec_runFin (V := V) inp.numCls _ (fun _ => S.numForeground * 2) _ hin
  simpa [readArms] using h

theorem readVW2_spec (W₀ W₁ : CakeSlot) :
    SpecDep V (fun vWs q => (∀ a, vWs a =
      (V (inp.buyers (childRef inp))).val (![W₀, W₁] a).toSet) ∧ q ≤ 2) (readVW2 inp W₀ W₁) := by
  have h := spec_runFin (V := V) 2
    (fun a v => v = (V (inp.buyers (childRef inp))).val (![W₀, W₁] a).toSet) (fun _ => 1)
    (fun a => .eval (inp.buyers (childRef inp)) (![W₀, W₁] a).leftEnd (![W₀, W₁] a).rightEnd
      .pure)
    (fun a => .eval (![W₀, W₁] a).hLeft (![W₀, W₁] a).hLe (![W₀, W₁] a).hRight
      (.pure (LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ (![W₀, W₁] a).hLe).symm))
  refine (SpecDep.of_spec h).mono fun vWs q ⟨h1, h2⟩ => ⟨h1, ?_⟩
  simpa using h2

end SmallSpecs

section StockFacts

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma sv_pos (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (a : Fin k) :
    0 < sv a := by rw [hsv]; exact hinp.mval_pos a

/-- The reference buyer's values are its row's values. -/
lemma ref_mval (hinp : inp.Valid j₀ V) (S : Set ℝ) :
    inp.mval V inp.r_ref S = (V (refBuyer inp)).val S := by
  simp only [EnclosedLevelInput.mval, EnclosedLevelInput.reader, hinp.ref_rep, refBuyer]

/-- A reference fraction in entrance-bank units is a reference value over `vW`. -/
lemma ref_val_of_norm (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    {S : Set ℝ} {f : ℝ} (h : (c2Bank inp sv).normVal V inp.r_ref S = f) :
    (V (refBuyer inp)).val S = f * inp.vW := by
  have hvW : (V (refBuyer inp)).val inp.W_slot.toSet = inp.vW := hinp.vW_eq.symm
  rw [c2Bank_normVal hsv (sv_pos hinp hsv), ref_mval hinp, ref_mval hinp, hvW] at h
  have hv := hinp.vW_pos
  rw [← h]; field_simp

/-- **A failed stock test is a discrepancy** on the intact working slot. -/
theorem stock_disc_sem {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k)
    {Wd : DiscrepantSlotWitness (Fin k)}
    (hW : DiscrepantSlotValid (c2Bank inp sv) V (stockP inp hk) Wd) :
    (EnclosedLevelOutcome.discrepancy Wd.slot Wd.discrepantBuyer inp.r_ref).Sem C_w V inp := by
  obtain ⟨hsub, -, -, -, hgap⟩ := hW
  refine ⟨hsub, ?_⟩
  have hpos := sv_pos hinp hsv
  rw [c2Bank_normVal hsv hpos, c2Bank_normVal hsv hpos] at hgap
  have h1 : (N_prec k)⁻¹ ^ c_disc = δt k := (δt_eq k).symm
  rw [h1]
  exact (δt_le_δS hk).trans hgap.le

/-- Every row values every public stock slot at `F` of the working slot, up to `δ_raw`. -/
lemma pub_frac (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (i : Fin 8) (row : Fin k) :
    |inp.mval V row (S.specialSlots.slotAt i).toSet / inp.mval V row inp.W_slot.toSet - Fm k| ≤
      δS k := by
  obtain ⟨r, -, hr⟩ := sp_eq_pub hS i
  have h := hS.hPubFTest r row
  rw [c2Bank_normVal hsv (sv_pos hinp hsv), stockP_F] at h
  rw [hr]
  exact h

/-- The reference value of a special slot is `F vW`. -/
lemma sp_ref (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (i : Fin 8) :
    (V (refBuyer inp)).val (S.specialSlots.slotAt i).toSet = Fm k * inp.vW := by
  obtain ⟨r, -, hr⟩ := sp_eq_pub hS i
  have h := hS.hPubRef r
  rw [stockP_F] at h
  rw [hr]
  exact ref_val_of_norm hinp hsv h

lemma home_ref (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (t : Fin k) (b : Fin 2) :
    (V (refBuyer inp)).val (S.homeBackup (t, b)).toSet = Fm k * inp.vW := by
  have h := hS.hHomeRef (t, b)
  rw [stockP_F] at h
  exact ref_val_of_norm hinp hsv h

lemma bVal_eq (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (i : Fin k) :
    S.bVal i = inp.mval V i S.C0.toSet / inp.mval V i inp.W_slot.toSet := by
  rw [hS.hbVal i, c2Bank_normVal hsv (sv_pos hinp hsv)]

/-- **An excessive reserve reading is a discrepancy** with the cutoff attainer (Section F.2). -/
theorem reserve_disc_sem {C_w : ℝ} (hinp : inp.Valid j₀ V)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) {i : Fin k}
    (hi : τR k < S.bVal i) :
    (EnclosedLevelOutcome.discrepancy S.C0 i (attainer hk S)).Sem C_w V inp := by
  have hpos := sv_pos hinp hsv
  have hne : S.kind ≠ .equal := by
    intro heq
    have h0 := (hS.hEqual heq).2.1
    rw [hS.hbVal i, h0, EntranceBank.normVal_empty] at hi
    exact absurd hi (not_lt.mpr (τR_pos hk).le)
  obtain ⟨-, -, -, ⟨iat, -, hiat⟩⟩ := hS.hNonemptyCutoff hne
  have hatt : S.bVal (attainer hk S) ≤ S.bVal iat :=
    (Classical.choose_spec (Finset.exists_min_image Finset.univ S.bVal
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩)).2 iat (Finset.mem_univ _)
  have hgap := attainer_gap hk
  have hq : (stockP inp hk).q = qS k := rfl
  have hd : (stockP inp hk).δ_raw = δS k := rfl
  rw [hq, hd] at hiat
  refine ⟨(C0_sub_Wc hS).trans hS.hWcSub, ?_⟩
  rw [← bVal_eq hinp hsv hk hS, ← bVal_eq hinp hsv hk hS, ← δt_eq]
  have hδ := δt_pos hk
  rw [abs_of_pos (by linarith)]
  linarith

end StockFacts

/-! ## Part 13: The stock size and the calibration -/

section StockSize

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma two_le_scaleT {j : ℕ} (hj : 1 ≤ j) : 2 ≤ GlobalComplexity.scaleT j := by
  unfold GlobalComplexity.scaleT
  calc 2 ≤ 128 ^ 1 := by norm_num
    _ ≤ 128 ^ (5 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The stock size.** At a dense level, `1 ≤ stockM K j ≤ k`, so the clamp does nothing. -/
theorem stockM_bounds (hinp : inp.Valid j₀ V) :
    1 ≤ GlobalComplexity.stockM K inp.j ∧ GlobalComplexity.stockM K inp.j ≤ k := by
  have hk2 := hinp.two_le_k
  have hj : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hT := two_le_scaleT hj
  have hK := hinp.K_lt
  have hkK := hinp.k_le
  set T := GlobalComplexity.scaleT inp.j with hTdef
  unfold GlobalComplexity.stockM
  rw [← hTdef]
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  · apply Nat.div_le_of_le_mul
    have h1 : k * T = (k - 1) * T + T := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have h2 : 2 * (k - 1) ≤ (k - 1) * T := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hT
    have h3 : T * k = k * T := mul_comm _ _
    omega

lemma mS_eq (hinp : inp.Valid j₀ V) : mS inp = GlobalComplexity.stockM K inp.j := by
  obtain ⟨h1, h2⟩ := stockM_bounds hinp
  unfold mS
  rw [max_eq_right h1, min_eq_right h2]

/-- `k m ≤ A_{j-1} + K`, which the level budget absorbs. -/
lemma k_mul_mS_le (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    ((k * mS inp : ℕ) : ℝ) ≤ 2 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hj : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hKA := K_le_budgetA hinp hdense
  have hkK := hinp.k_le
  set T := GlobalComplexity.scaleT inp.j with hTdef
  have hTpos : 0 < T := GlobalComplexity.scaleT_pos _
  have hm : mS inp ≤ K / T + 1 := by
    rw [mS_eq hinp]
    unfold GlobalComplexity.stockM
    rw [← hTdef]
    calc (K + T - 1) / T ≤ (K + T) / T := Nat.div_le_div_right (by omega)
      _ = K / T + 1 := Nat.add_div_right K hTpos
  have h1 : k * mS inp ≤ K * (K / T) + K := by
    calc k * mS inp ≤ k * (K / T + 1) := Nat.mul_le_mul_left k hm
      _ = k * (K / T) + k := by ring
      _ ≤ K * (K / T) + K := by
        have := Nat.mul_le_mul_right (K / T) hkK
        omega
  have h2 : ((K * (K / T) : ℕ) : ℝ) ≤ GlobalComplexity.budgetA K inp.j := by
    unfold GlobalComplexity.budgetA
    rw [← hTdef]
    have hd : ((K / T : ℕ) : ℝ) ≤ (K : ℝ) / T := Nat.cast_div_le
    push_cast
    calc (K : ℝ) * ((K / T : ℕ) : ℝ) ≤ (K : ℝ) * ((K : ℝ) / T) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (K : ℝ) ^ 2 / T := by ring
  have h3 := budgetA_succ_le K (inp.j - 1)
  rw [Nat.sub_add_cancel hj] at h3
  have h1R : ((k * mS inp : ℕ) : ℝ) ≤ ((K * (K / T) : ℕ) : ℝ) + (K : ℝ) := by
    exact_mod_cast h1
  linarith

end StockSize

section CalSpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- Every row values the calibration host above its reserve. -/
lemma cal_fit (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S)
    (hno : ∀ i, S.bVal i ≤ τR k) (i : Fin k) :
    S.bVal i ≤ (c2Bank inp sv).normVal V i S.specialSlots.calHostZ.toSet := by
  have h := pub_frac hinp hsv hk hS 7 i
  rw [← c2Bank_normVal hsv (sv_pos hinp hsv)] at h
  have h1 := (abs_le.mp h).1
  have h2 := τR_le_F hk
  have hF := Fm_pos hk
  have h3 := hno i
  have hcal : S.specialSlots.slotAt 7 = S.specialSlots.calHostZ := rfl
  rw [hcal] at h1
  linarith

/-- **The calibration of Lemma C.3** asks at most `3k` queries. -/
theorem calTree_spec (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S)
    (hno : ∀ i, S.bVal i ≤ τR k) :
    SpecDep V (fun zc q => q ≤ 3 * k ∧
      (S.kind = .fine → CalOK (c2Bank inp sv) V (calPart inp S) S.specialSlots.calHostZ
        S.bVal zc) ∧ (S.kind ≠ .fine → zc.2 = none)) (calTree inp sv S) := by
  classical
  have hpos := sv_pos hinp hsv
  unfold calTree
  cases hkind : S.kind with
  | equal =>
      refine .pure ⟨Nat.zero_le _, ?_, fun _ => rfl⟩
      intro h; cases h
  | comparable =>
      refine .pure ⟨Nat.zero_le _, ?_, fun _ => rfl⟩
      intro h; cases h
  | fine =>
      refine (SpecDep.of_spec (readRows_spec V inp.reader
        (fun _ => S.specialSlots.calHostZ))).bind fun zRaw q₁ ⟨hz, hq₁⟩ => ?_
      have hzN : ∀ i, zRaw i / sv i = (c2Bank inp sv).normVal V i S.specialSlots.calHostZ.toSet := by
        intro i
        rw [hz i, c2Bank_normVal hsv hpos, ← hsv]
        rfl
      split_ifs with hne
      · refine (SpecDep.of_spec (spec_cutCalibrationPrefixTree (c2Bank inp sv) V
          (Fintype.card_fin k) (calPart inp S) hne.choose hne.choose_spec
          S.specialSlots.calHostZ (fun i => zRaw i / sv i) S.bVal ?_ ?_)).map
          fun res q₂ ⟨hres, hq₂⟩ => ⟨by omega, fun _ => ?_, fun h => absurd rfl h⟩
        · intro i hi
          exact (Finset.mem_filter.mp hi).2
        · intro i _
          exact ⟨hzN i, by rw [hzN i]; exact cal_fit hinp hsv hk hS hno i⟩
        · obtain ⟨hZ, hzV, hatt, hattV, hge, -, hpass, hfail⟩ := hres
          refine ⟨hzN, fun _ => rfl, fun res' hres' => ?_⟩
          cases Option.mem_def.mp hres'
          exact ⟨hZ, hzV, hatt, hattV, hge, fun hp i hi => (hpass hp i hi).2, hfail⟩
      · refine .pure ⟨by omega, fun _ => ⟨hzN, fun h => absurd h hne, fun res h => ?_⟩,
          fun h => absurd rfl h⟩
        exact nomatch h

end CalSpec

/-! ## Part 14: The layouts of passed tests -/

section Build

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- What the three rounds of consecutive cuts give. -/
structure CutsOK (inp : EnclosedLevelInput n K k) (V : Fin n → CakeValuation) (hk : 1 ≤ k)
    (S : PreparedStock (stockP inp hk)) (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot)
    (p : Fin k → ℝ) (depT : List (CakeSlot × ℝ)) : Prop where
  sgT : ∀ a t, (sg a t).toSet ⊆ (atom S (.sp (tI a))).toSet
  sgD : ∀ a, Pairwise fun t t' : Fin k => Disjoint (sg a t).toSet (sg a t').toSet
  sgU : ∀ a, ⋃ t, (sg a t).toSet = (atom S (.sp (tI a))).toSet
  /-- The grants are a consecutive cut of the shell, the depot's first. -/
  sgRaw : ∀ a, IsConsecutiveShellPartition hk (atom S (.sp (tI a))) fun i => sg a (shellOrd inp hk i)
  sgV : ∀ a t, (V (refBuyer inp)).val (sg a t).toSet = Fm k / k * inp.vW
  baseP : IsConsecutiveShellPartition hk (atom S .baseR) base
  baseU : ⋃ t, (base t).toSet = (atom S .baseR).toSet
  baseV : ∀ t, (V (refBuyer inp)).val (base t).toSet = βF inp hk p depT t * inp.vW

lemma restL_eq {P : StockParams (Fin k) (Fin k)} (L : Lay k P) (ne : Bool) (a : Fin 2) :
    restL L ne a = atom L.S (.sp (wI a)) :: (if ne then [atom L.S .c0] else []) := by
  cases ne <;> rfl

lemma neOf_eq_false {P : StockParams (Fin k) (Fin k)} {S : PreparedStock P} :
    neOf S = false ↔ S.kind = .equal := by
  unfold neOf
  cases S.kind <;> simp

lemma nf_le_m {B : EntranceBank n (Fin k)} {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P} (hS : PreparedStockValid B V P S) : S.numForeground ≤ P.m := by
  by_cases h : S.kind = .equal
  · rw [(hS.hEqual h).2.2.1]; exact Nat.zero_le _
  · rw [(hS.hNonemptyCutoff h).2.2.1]

lemma length_armIdx (k nf : ℕ) : (armIdx k nf).length = 2 * nf := by
  simp [armIdx, List.length_flatMap]
  ring

lemma length_depSlots {P : StockParams (Fin k) (Fin k)} (S : PreparedStock P) (W : CakeSlot) :
    (depSlots S W).length ≤ 2 * k + 4 * S.numForeground + 14 := by
  have h := lo_length S W
  simp only [depSlots, List.length_append, List.length_map, depIdx, length_armIdx,
    List.length_cons, List.length_nil]
  omega

variable (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k)
include hinp hsv

omit hinp hsv in
lemma nf_le_k {S : PreparedStock (stockP inp hk)} {B : EntranceBank n (Fin k)}
    (hS : PreparedStockValid B V (stockP inp hk) S) : S.numForeground ≤ k :=
  (nf_le_m hS).trans (stockP inp hk).hmk

omit hinp hsv in
lemma layOK_mk {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {p : Fin k → ℝ}
    {depT : List (CakeSlot × ℝ)} (hc : CutsOK inp V hk S sg base p depT)
    (hdepT : depT.map Prod.fst = depSlots S inp.W_slot) :
    LayOK (mkLay inp hk S sg base p depT) (c2Bank inp sv) V (neOf S) where
  hk := hk
  stock := hS
  sgT := hc.sgT
  sgD := hc.sgD
  sgU := hc.sgU
  baseP := hc.baseP
  baseU := hc.baseU
  dep := hdepT
  ne_eq := fun h => (hS.hEqual (neOf_eq_false.mp h)).2.1

omit hinp hsv in
lemma placedT_len_le {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hk2 : 2 ≤ k)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {p : Fin k → ℝ}
    {depT : List (CakeSlot × ℝ)} (hdepT : depT.map Prod.fst = depSlots S inp.W_slot)
    (a : Fin 2) (t : Fin k) :
    (placedT (mkLay inp hk S sg base p depT) a t).length ≤ 20 * k := by
  have hlen : depT.length = (depSlots S inp.W_slot).length := by
    rw [← hdepT, List.length_map]
  have h1 := length_depSlots S inp.W_slot
  have h2 := nf_le_k hk hS
  rw [length_placedT]
  simp only [mkLay]
  by_cases ht : t = depot₀ inp
  · simp only [ht, ite_true]; omega
  · simp only [ht, ite_false]; omega

/-- The child's reference buyer values each working slot positively. -/
lemma Wa_pos' {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (i : Fin 8) (row : Fin k) :
    0 < inp.mval V row (S.specialSlots.slotAt i).toSet := by
  have h := (abs_le.mp (pub_frac hinp hsv hk hS i row)).1
  have hs := hinp.mval_pos row
  have h2 := τR_le_F hk
  have h3 := (τR_pos hk).le
  have hF := Fm_pos hk
  have h4 : 0 < inp.mval V row (S.specialSlots.slotAt i).toSet / inp.mval V row inp.W_slot.toSet := by
    linarith
  exact (div_pos_iff_of_pos_right hs).mp h4

lemma reserve_val {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (row : Fin k) :
    inp.mval V row (TK.slotListSet (if neOf S then [atom S .c0] else [])) ≤
      S.bVal row * sv row := by
  have hb := bVal_eq hinp hsv hk hS row
  have hs := hinp.mval_pos row
  have hb0 : 0 ≤ S.bVal row := by rw [hS.hbVal]; exact EntranceBank.normVal_nonneg _ _ _ _
  split_ifs
  · rw [TK.slotListSet_singleton, hsv]
    show inp.mval V row S.C0.toSet ≤ _
    rw [hb]; field_simp; exact le_rfl
  · rw [TK.slotListSet_nil]
    simp only [EnclosedLevelInput.mval, CakeValuation.val_empty]
    rw [hsv]; exact mul_nonneg hb0 hs.le

/-- **The state of the two layouts is a valid hand-off.** -/
theorem mkStateC2_valid (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {depT : List (CakeSlot × ℝ)}
    (hc : CutsOK inp V hk S sg base (subs inp sv) depT)
    (hdepT : depT.map Prod.fst = depSlots S inp.W_slot) {vWs : Fin 2 → ℝ}
    (hvWs : ∀ a, vWs a = (V (inp.buyers (childRef inp))).val (atom S (.sp (wI a))).toSet) :
    (mkStateC2 inp (mkLay inp hk S sg base (subs inp sv) depT) sv vWs).Valid j₀ V inp := by
  obtain ⟨hM, -, hsupp, -, -, -⟩ := pruning_facts hinp hsv
  have hL := layOK_mk hk hS hc hdepT
  set L := mkLay inp hk S sg base (subs inp sv) depT
  exact
    { dense_level := hdense
      child_j := fun _ => rfl
      child_frame := fun _ => ⟨rfl, rfl, rfl, rfl⟩
      child_valid := fun a => childInput_valid hinp hdense hsv hsupp hM
        (fun r _ => Wa_pos' hinp hsv hk hS (wI a) r) (hvWs a)
      child_reps := fun _ c => rootRep_isRep hinp.rep_cls c
      cover := fun a => by
        have h := layout_cover hL a
        rw [restL_eq] at h
        exact h
      slots_disjoint := atom_disj hS (by
        intro h; injection h with h1; exact absurd h1 (by decide))
      other_whole := fun a => ⟨depot₀ inp, by
        show atom S (.sp (wI a)) ∈ placedL L a.rev (depot₀ inp)
        rw [placedL_eq]
        simp only [L, mkLay, ite_true, extraIdx, List.mem_append, List.mem_map, List.mem_cons]
        refine Or.inr (Or.inl ⟨.sp (wO a.rev), Or.inl rfl, ?_⟩)
        rw [wO_eq, Fin.rev_rev]⟩
      shell_placed := fun a b => by
        show L.sg a b ∈ placedL L a b
        rw [placedL_eq]; simp
      anchor_whole := fun a => ⟨depot₀ inp, by
        show atom S (.sp 6) ∈ placedL L a (depot₀ inp)
        rw [placedL_eq]
        simp [L, mkLay, extraIdx]⟩
      bErr_nonneg := fun _ => le_rfl
      reserve_le_c0 := fun a i => reserve_val hinp hsv hk hS i }

/-- **Score transfer from the passed tests.** -/
theorem layout_score_transfer {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {depT : List (CakeSlot × ℝ)}
    (hc : CutsOK inp V hk S sg base (subs inp sv) depT)
    (hdepT : depT.map Prod.fst = depSlots S inp.W_slot)
    (hpass : ∀ τ ∈ layTests inp (mkLay inp hk S sg base (subs inp sv) depT),
      ¬ TestFails V inp τ) (a : Fin 2) {row b : Fin k} (hrb : (row, b) ∈ inp.G.edges) :
    |inp.score V (placedL (mkLay inp hk S sg base (subs inp sv) depT) a) row b /
        inp.mval V row inp.W_slot.toSet -
      (normTable inp sv row b + subs inp sv b + cShare inp hk (subs inp sv) depT)| ≤ 5 * δs k := by
  have hL := layOK_mk hk hS hc hdepT
  have hpw := (layout_cover hL a).grants_pw b
  have ht := placed_transfer' hinp hpass a hrb hpw
    (placedT_len_le hk hS hinp.two_le_k hdepT a b)
  rw [refSum] at ht
  unfold EnclosedLevelInput.score normTable
  rw [hsv, add_div]
  have e : inp.A_mod row b / inp.mval V row inp.W_slot.toSet +
      inp.mval V row (TK.slotListSet (placedL (mkLay inp hk S sg base (subs inp sv) depT) a b)) /
        inp.mval V row inp.W_slot.toSet -
      (inp.A_mod row b / inp.mval V row inp.W_slot.toSet + subs inp sv b +
        cShare inp hk (subs inp sv) depT) =
      inp.mval V row (TK.slotListSet (placedL (mkLay inp hk S sg base (subs inp sv) depT) a b)) /
        inp.mval V row inp.W_slot.toSet -
      (cShare inp hk (subs inp sv) depT + subs inp sv b) := by ring
  rw [e]
  exact ht

/-- **The core facts of the layouts of passed tests.** -/
theorem mkFullC2_core (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hno : ∀ i, S.bVal i ≤ τR k)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {depT : List (CakeSlot × ℝ)}
    (hc : CutsOK inp V hk S sg base (subs inp sv) depT)
    (hdepT : depT.map Prod.fst = depSlots S inp.W_slot)
    (hpass : ∀ τ ∈ layTests inp (mkLay inp hk S sg base (subs inp sv) depT),
      ¬ TestFails V inp τ) {vWs : Fin 2 → ℝ}
    (hvWs : ∀ a, vWs a = (V (inp.buyers (childRef inp))).val (atom S (.sp (wI a))).toSet) :
    C2Core j₀ V inp (mkFullC2 inp hk sv S sg base depT vWs) (cShare inp hk (subs inp sv) depT) := by
  obtain ⟨hM, -, hsupp, -, hsM, hslack⟩ := pruning_facts hinp hsv
  exact
    { base_valid := mkStateC2_valid hinp hsv hk hdense hS hc hdepT hvWs
      sv_eq := hsv
      matching := hM
      supp := hsupp
      child_M := fun _ => rfl
      surv_eq := fun hM' => survG_eq _ hM'
      surv_matching := hsM
      pruned_slack := hslack
      W_frac := fun a row => pub_frac hinp hsv hk hS (wI a) row
      anchor_frac := fun row => pub_frac hinp hsv hk hS 6 row
      reserve_small := fun a row => by
        have h1 := reserve_val hinp hsv hk hS row
        have hs := hinp.mval_pos row
        show inp.mval V row (TK.slotListSet (if neOf S then [atom S .c0] else [])) ≤ _
        rw [hsv] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (hno row) hs.le)
      score_transfer := fun a row b hrb =>
        layout_score_transfer hinp hsv hk hS hc hdepT hpass a hrb }

/-- What the layout pieces' tests compare: every test reads a sub-slot of the working slot
against its exact reference fraction. -/
theorem layTests_ref {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {depT : List (CakeSlot × ℝ)}
    (hc : CutsOK inp V hk S sg base (subs inp sv) depT)
    (hdepT : depT = (depSlots S inp.W_slot).map fun T => (T, (V (refBuyer inp)).val T.toSet / inp.vW))
    {τ : Test k} (hτ : τ ∈ layTests inp (mkLay inp hk S sg base (subs inp sv) depT)) :
    τ.slot.toSet ⊆ inp.W_slot.toSet ∧ (V (refBuyer inp)).val τ.slot.toSet = τ.frac * inp.vW := by
  have hdepT' : depT.map Prod.fst = depSlots S inp.W_slot := by
    rw [hdepT, List.map_map]; simp [Function.comp_def]
  have hL := layOK_mk hk hS hc hdepT'
  obtain ⟨t, a, -, hx⟩ := mem_layTests_iff hτ
  have hmem : τ.slot ∈ placedL (mkLay inp hk S sg base (subs inp sv) depT) a t :=
    List.mem_map.mpr ⟨_, hx, rfl⟩
  refine ⟨((layout_cover hL a).grant_subset t).trans' (mem_slotListSet hmem), ?_⟩
  have hv := hinp.vW_pos
  unfold placedT at hx
  simp only [mkLay, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((hx | hx | hx | hx) | hx)
  · simp only [Prod.mk.injEq] at hx; rw [hx.1, hx.2]; exact hc.baseV t
  · simp only [Prod.mk.injEq] at hx; rw [hx.1, hx.2]; exact hc.sgV a t
  · simp only [Prod.mk.injEq] at hx; rw [hx.1, hx.2]; exact home_ref hinp hsv hk hS t 0
  · simp only [Prod.mk.injEq] at hx; rw [hx.1, hx.2]; exact home_ref hinp hsv hk hS t 1
  · by_cases ht : t = depot₀ inp
    · simp only [ht, ite_true] at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨x, hxm, hxe⟩ := List.mem_map.mp hx
        simp only [Prod.mk.injEq] at hxe
        rw [← hxe.1, ← hxe.2]
        simp only [extraIdx, List.mem_cons, List.not_mem_nil, or_false] at hxm
        rcases hxm with rfl | rfl | rfl <;> exact sp_ref hinp hsv hk hS _
      · rw [hdepT] at hx
        obtain ⟨T, -, hTe⟩ := List.mem_map.mp hx
        simp only [Prod.mk.injEq] at hTe
        rw [← hTe.1, ← hTe.2]
        field_simp
    · simp only [ht, ite_false, List.not_mem_nil] at hx

end Build

/-! ## Part 15: Counting the queries of the layouts -/

section LayCount

variable {n K k : ℕ} (inp : EnclosedLevelInput n K k)

lemma sum_auditPairs (f : Fin k → ℕ) :
    ((auditPairs inp).map fun p => f p.2).sum = ∑ l, (readerReps inp l).card * f l := by
  classical
  have key : ∀ L : List (Fin k),
      ((L.flatMap fun l => (readerReps inp l).toList.map fun r => (r, l)).map fun p => f p.2).sum =
        (L.map fun l => (readerReps inp l).card * f l).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons l L ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
          List.sum_cons, List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
          Finset.length_toList, smul_eq_mul]
  unfold auditPairs
  rw [key, ← Fin.sum_univ_def]

lemma sum_reps_depot (d : Fin k) (c₀ c₁ : ℕ) :
    ∑ l, (readerReps inp l).card * (c₀ + (if l = d then c₁ else 0)) =
      c₀ * ∑ l, (readerReps inp l).card + (readerReps inp d).card * c₁ := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

variable {inp} {V : Fin n → CakeValuation} {j₀ : ℕ} {sv : Fin k → ℝ}

/-- The depot's pieces: at most `15 k` per reader class, and `k` reader classes of the depot cost
at most `2k + |activeEdges|`. -/
lemma depot_cost_le (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    {B : EntranceBank n (Fin k)} (hS : PreparedStockValid B V (stockP inp hk) S)
    {depT : List (CakeSlot × ℝ)} (hlen : depT.length = (depSlots S inp.W_slot).length) :
    (readerReps inp (depot₀ inp)).card * (3 + depT.length) ≤ 30 * k + 15 * inp.activeEdges.card := by
  have hk2 := hinp.two_le_k
  have h1 := length_depSlots S inp.W_slot
  have h2 := nf_le_k hk hS
  have h3 := k_mul_card_depot₀ (inp := inp) hk
  have h4 : 3 + depT.length ≤ 15 * k := by omega
  calc (readerReps inp (depot₀ inp)).card * (3 + depT.length)
      ≤ (readerReps inp (depot₀ inp)).card * (15 * k) := Nat.mul_le_mul_left _ h4
    _ = 15 * (k * (readerReps inp (depot₀ inp)).card) := by ring
    _ ≤ 15 * (2 * k + inp.activeEdges.card) := Nat.mul_le_mul_left _ h3
    _ = 30 * k + 15 * inp.activeEdges.card := by ring

lemma layTests_length_le (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    {B : EntranceBank n (Fin k)} (hS : PreparedStockValid B V (stockP inp hk) S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {p : Fin k → ℝ}
    {depT : List (CakeSlot × ℝ)} (hlen : depT.length = (depSlots S inp.W_slot).length) :
    (layTests inp (mkLay inp hk S sg base p depT)).length ≤ 68 * k + 38 * inp.activeEdges.card := by
  rw [length_layTests]
  have e : ∀ t, (placedT (mkLay inp hk S sg base p depT) 0 t).length +
      (placedT (mkLay inp hk S sg base p depT) 1 t).length =
      8 + (if t = depot₀ inp then 2 * (3 + depT.length) else 0) := by
    intro t
    rw [length_placedT, length_placedT]
    simp only [mkLay]
    by_cases ht : t = depot₀ inp
    · simp only [ht, ite_true]; ring
    · simp only [ht, ite_false]
  simp only [e]
  rw [sum_reps_depot]
  have h1 := sum_readerReps_le (inp := inp)
  have h2 := depot_cost_le hinp hk hS hlen
  nlinarith

lemma layoutBudget_le_C2 (hinp : inp.Valid j₀ V) (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    {B : EntranceBank n (Fin k)} (hS : PreparedStockValid B V (stockP inp hk) S)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {p : Fin k → ℝ}
    {depT : List (CakeSlot × ℝ)} (hlen : depT.length = (depSlots S inp.W_slot).length)
    (M : Fin k ≃ Fin k) (a : Fin 2) :
    layoutBudget inp sv M (placedL (mkLay inp hk S sg base p depT) a) ≤
      42 * k + 21 * inp.activeEdges.card + 2 * (k * dLev inp) := by
  unfold layoutBudget
  rw [sum_auditPairs inp (fun l => (placedL (mkLay inp hk S sg base p depT) a l).length)]
  have e : ∀ l, (placedL (mkLay inp hk S sg base p depT) a l).length =
      4 + (if l = depot₀ inp then 3 + depT.length else 0) := by
    intro l
    unfold placedL
    rw [List.length_map, length_placedT]
    rfl
  simp only [e]
  rw [sum_reps_depot]
  have h1 := sum_readerReps_le (inp := inp)
  have h2 := depot_cost_le hinp hk hS hlen
  have h3 := exactList_length_le inp sv M
  omega

end LayCount

/-! ## Part 16: The specification -/

section AfterTests

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma levelWorkBudget_mono' {C C' : ℝ} (h : C ≤ C') (K j : ℕ) :
    levelWorkBudget C K j ≤ levelWorkBudget C' K j := by
  unfold levelWorkBudget
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

/-- **After the tests pass.** The pruning exit, or the two layouts handed to the loop. -/
theorem afterTestsC2_spec {C_w : ℝ} (hCw : C_w_c2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k) (hfit : FitOK inp sv)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hno : ∀ i, S.bVal i ≤ τR k)
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (hfg : ∀ i s, fg i s =
      (inp.mval V i (S.fgLeft s).toSet, inp.mval V i (S.fgRight s).toSet))
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    (hzc : S.kind = .fine →
      CalOK (c2Bank inp sv) V (calPart inp S) S.specialSlots.calHostZ S.bVal zc)
    (hzc' : S.kind ≠ .fine → zc.2 = none)
    {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot} {depT : List (CakeSlot × ℝ)}
    (hc : CutsOK inp V hk S sg base (subs inp sv) depT)
    (hdepT : depT.map Prod.fst = depSlots S inp.W_slot)
    (hpass : ∀ τ ∈ layTests inp (mkLay inp hk S sg base (subs inp sv) depT),
      ¬ TestFails V inp τ) {vWs : Fin 2 → ℝ}
    (hvWs : ∀ a, vWs a = (V (inp.buyers (childRef inp))).val (atom S (.sp (wI a))).toSet) :
    SpecDep V (fun out q => q ≤ 2 * (42 * k + 21 * inp.activeEdges.card + 2 * (k * dLev inp)) ∧
      C2Outcome.Valid C_w j₀ V inp out) (afterTestsC2 inp hk sv S fg zc sg base depT vWs) := by
  classical
  have hk1 := hk
  have hcore := mkFullC2_core hinp hsv hk hdense hS hno hc hdepT hpass hvWs
  have hlen : depT.length = (depSlots S inp.W_slot).length := by rw [← hdepT, List.length_map]
  set L := mkLay inp hk S sg base (subs inp sv) depT with hLdef
  set fs := mkFullC2 inp hk sv S sg base depT vWs with hfs
  dsimp only [afterTestsC2]
  rw [← hfs]
  split_ifs with hp
  · refine .pure ⟨Nat.zero_le _, ⟨⟨c2_entry_surv_valid hinp hcore 0, fun row => ?_, hp.1⟩, ?_, ?_⟩⟩
    · rw [c2_entry_effVal hcore]
      have h1 := c2_W_pos hinp hcore 0 row
      have h2 : 0 ≤ inp.mval V row (TK.slotListSet (fs.st.layout 0).reserve) :=
        (V (inp.reader row)).val_nonneg _
      linarith
    · exact hp.2.trans (levelWorkBudget_mono' hCw K inp.j)
    · have hE : (fs.entryAccount 0 fs.G_surv).E.length ≤ 2 := by
        simp only [FullPrelimState.entryAccount, List.length_map, List.length_cons]
        show (if neOf S then [atom S .c0] else []).length + 1 ≤ 2
        split_ifs <;> simp
      calc (fs.entryAccount 0 fs.G_surv).E.length + 1 ≤ 3 := by omega
        _ ≤ 1000 * (k + 2) := by omega
        _ ≤ (1000 * (k + 2)) ^ 10 := Nat.le_self_pow (by norm_num) _
  · have hW := c2_W_pos hinp hcore
    refine (SpecDep.of_spec (layoutTree_spec inp V fs.sv fs.M _ _ (hW 0))).bind
      fun R0 q₁ ⟨hR0, hq₁⟩ => ?_
    refine (SpecDep.of_spec (layoutTree_spec inp V fs.sv fs.M _ _ (hW 1))).map
      fun R1 q₂ ⟨hR1, hq₂⟩ => ⟨?_, ?_⟩
    · have h0 : layoutBudget inp fs.sv fs.M (fs.st.layout 0).placed ≤
          42 * k + 21 * inp.activeEdges.card + 2 * (k * dLev inp) :=
        layoutBudget_le_C2 (sv := fs.sv) hinp hk hS (sg := sg) (base := base)
          (p := subs inp sv) hlen fs.M 0
      have h1 : layoutBudget inp fs.sv fs.M (fs.st.layout 1).placed ≤
          42 * k + 21 * inp.activeEdges.card + 2 * (k * dLev inp) :=
        layoutBudget_le_C2 (sv := fs.sv) hinp hk hS (sg := sg) (base := base)
          (p := subs inp sv) hlen fs.M 1
      omega
    · have hR : LaysValid V inp fs ![R0, R1] := by
        intro a
        fin_cases a
        · exact hR0
        · exact hR1
      have hx : C2Extras V inp fs (depot₀ inp) :=
        { child_reader := fun a i => child_reader (inp := inp) _ _ i
          shell := fun a i l hil => by
            have hmem : (L.sg a l, L.F / k) ∈ placedT L a l := by
              unfold placedT; simp
            have h := abs_le.mp (pass_le' hinp hpass (mem_layTests hil hmem))
            have hs := hinp.mval_pos i
            show inp.mval V i (L.sg a l).toSet ≤ (Fm k / k + δt k) * sv i
            rw [hsv]
            have : inp.mval V i (L.sg a l).toSet / inp.mval V i inp.W_slot.toSet ≤
                Fm k / k + δt k := by
              have hF : L.F = Fm k := rfl
              rw [hF] at h; linarith [h.2]
            rwa [div_le_iff₀ hs] at this
          anchor := fun a => by
            show atom S (.sp 6) ∈ placedL L a (depot₀ inp)
            rw [placedL_eq]
            simp [L, mkLay, extraIdx] }
      have hfaces : ∀ p ∈ armPairs S, p.1.toSet ⊆ inp.W_slot.toSet ∧
          p.2.toSet ⊆ inp.W_slot.toSet := by
        intro p hp
        obtain ⟨s, -, rfl⟩ := List.mem_map.mp hp
        exact hS.hFgSub s
      have hcal : ∀ Z ∈ zc.2.map (·.Z), Z.toSet ⊆ inp.W_slot.toSet := by
        intro Z hZ
        obtain ⟨res, hres, rfl⟩ := Option.mem_map.mp hZ
        by_cases hfine : S.kind = .fine
        · exact ((hzc hfine).2.2 res hres).1.trans
            (atom_sub hS (.sp 7))
        · rw [hzc' hfine] at hres; exact nomatch hres
      obtain ⟨hst, hext⟩ := c2_assembly_valid hinp hcore hfit hR hx hfaces hcal
        (kind := g3Kind S.kind)
      have hparked : ∀ a, ∀ T ∈ depSlots S inp.W_slot, T ∈ placedL L a (depot₀ inp) := by
        intro a T hT
        rw [placedL_eq]
        simp only [L, mkLay, ite_true, List.mem_append]
        exact Or.inr (Or.inr (by rw [hdepT]; exact hT))
      exact
        { st_valid := hst
          ext_valid := hext
          meta_valid := mkMeta_valid hinp hdense
          P_m := (stockP_m hk).trans (mS_eq hinp)
          P_m_le := ⟨(stockP inp hk).hm1, (stockP inp hk).hmk⟩
          P_frame := ⟨rfl, rfl, rfl⟩
          P_prec := ⟨rfl, rfl, rfl⟩
          sv_eq := hsv
          stock_valid := hS
          W_slot := fun a => rfl
          shells := fun a => ⟨rfl, hc.sgU a, fun _ => hc.sgRaw a⟩
          anchor := rfl
          homes := fun a t b => by
            show atom S (.home t b) ∈ placedL L a t
            rw [placedL_eq]
            rcases fin2_cases b with rfl | rfl <;> simp [L, mkLay]
          parked := fun a => ⟨hparked a, by
              show atom S (.sp (wI a.rev)) ∈ placedL L a (depot₀ inp)
              rw [placedL_eq]
              simp only [L, mkLay, ite_true, extraIdx, List.mem_append, List.mem_map,
                List.mem_cons]
              exact Or.inr (Or.inl ⟨.sp (wO a), Or.inl rfl, by rw [wO_eq]⟩), by
              show atom S (.sp (tI a.rev)) ∈ placedL L a (depot₀ inp)
              rw [placedL_eq]
              simp only [L, mkLay, ite_true, extraIdx, List.mem_append, List.mem_map,
                List.mem_cons]
              exact Or.inr (Or.inl ⟨.sp (tO a), Or.inr (Or.inl rfl), by rw [tO_eq]⟩), by
              show atom S (.sp 6) ∈ placedL L a (depot₀ inp)
              rw [placedL_eq]
              simp [L, mkLay, extraIdx]⟩
          reserve_eq := fun a => by
            show (if neOf S then [atom S .c0] else []) = _
            unfold neOf
            cases S.kind <;> rfl
          reserve_small := hno
          c0_eq := fun i => by
            show S.bVal i * sv i = _
            rw [hsv]
          fgRead_eq := hfg
          cal_fine := hzc
          cal_none := hzc'
          ext_stock := ⟨rfl, rfl, rfl, fun _ => rfl⟩
          full_core := ⟨_, hcore⟩
          fit := hfit
          cap_eq := fun a i => by
            show LayRec.cap inp (![R0, R1] a) i = _
            unfold LayRec.cap
            exact openRowMax_congr fun l hl =>
              LayRec.sc_eq hinp (hR a) (c2_placed_pw hcore a) hl
          matched_free := fun a i => by
            show LayRec.debits inp fs.sv fs.M _ _ i (fs.M i) = []
            unfold LayRec.debits
            simp
          entry_matching := fun _ => rfl
          surv := by
            by_cases he : fs.G_surv.IsElementary
            · exact Or.inl he
            · exact Or.inr (lt_of_not_ge fun hle => hp ⟨he, hle⟩) }

end AfterTests

section LayoutStageSpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

/-- The depot's further stock is disjoint. -/
lemma depSlots_pw {B : EntranceBank n (Fin k)} {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P} (hS : PreparedStockValid B V P S) (W : CakeSlot) :
    PW (depSlots S W) := by
  refine pw_append' (pw_atoms hS ?_) (lo_pw _ _) (lo_disj_list _ _ _).symm
  unfold depIdx
  rw [List.nodup_append]
  refine ⟨by simp, nodup_armIdx _ _, fun x hx y hy => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨s, b, rfl⟩ := armIdx_cases hy
  rcases hx with rfl | rfl | rfl <;> intro h <;> cases h

lemma depSlots_disj_base {B : EntranceBank n (Fin k)} {P : StockParams (Fin k) (Fin k)}
    {S : PreparedStock P} (hS : PreparedStockValid B V P S) (W : CakeSlot) :
    Disjoint (TK.slotListSet (depSlots S W)) (atom S .baseR).toSet := by
  unfold depSlots
  rw [TK.slotListSet_append, Set.disjoint_union_left]
  refine ⟨?_, lo_disj S W _⟩
  have h := disj_atoms hS (xs := depIdx k S.numForeground) (ys := [.baseR]) (by
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    simp only [depIdx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · obtain ⟨s, b, rfl⟩ := armIdx_cases hx
      intro h; cases h)
  simpa using h

/-- The reference shares of the depot's further stock add up to at most `TC F`, the cut stock
outside the base remainder. -/
lemma φD_bounds (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) :
    0 ≤ φD ((depSlots S inp.W_slot).map fun T => (T, (V (refBuyer inp)).val T.toSet / inp.vW)) ∧
      φD ((depSlots S inp.W_slot).map fun T => (T, (V (refBuyer inp)).val T.toSet / inp.vW)) ≤
        ((stockP inp hk).totalCutCount : ℝ) * Fm k := by
  have hv := hinp.vW_pos
  have hsum : φD ((depSlots S inp.W_slot).map fun T => (T, (V (refBuyer inp)).val T.toSet / inp.vW)) =
      (V (refBuyer inp)).val (TK.slotListSet (depSlots S inp.W_slot)) / inp.vW := by
    unfold φD
    rw [OracleDenseAuditG3.val_slotListSet_of_pw _ (depSlots_pw hS _), List.map_map]
    generalize depSlots S inp.W_slot = L
    induction L with
    | nil => simp
    | cons T L ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
        rw [ih, add_div]
  rw [hsum]
  refine ⟨div_nonneg ((V _).val_nonneg _) hv.le, ?_⟩
  have hB : (V (refBuyer inp)).val (atom S .baseR).toSet =
      (1 - ((stockP inp hk).totalCutCount : ℝ) * Fm k) * inp.vW := by
    have h := hS.hBaseRemRef
    rw [stockP_F] at h
    exact ref_val_of_norm hinp hsv h
  have hsub : TK.slotListSet (depSlots S inp.W_slot) ∪ (atom S .baseR).toSet ⊆ inp.W_slot.toSet :=
    Set.union_subset (by
      unfold depSlots
      rw [TK.slotListSet_append]
      refine Set.union_subset ?_ (lo_sub _ _)
      rw [slotListSet_map_atoms]
      exact Set.iUnion₂_subset fun x _ => atom_sub hS x) (atom_sub hS _)
  have hU := (V (refBuyer inp)).val_union_disjoint (depSlots_disj_base hS inp.W_slot)
    (atom S .baseR).measurableSet
  have hle := (V (refBuyer inp)).val_mono hsub
  have hvW : (V (refBuyer inp)).val inp.W_slot.toSet = inp.vW := hinp.vW_eq.symm
  rw [hU, hB, hvW] at hle
  rw [div_le_iff₀ hv]
  linarith

lemma totalCut_le (hk : 1 ≤ k) : ((stockP inp hk).totalCutCount : ℝ) ≤ 1103 * k := by
  rw [StockParams.totalCutCount_eq]
  have h := (stockP inp hk).hmk
  have h' : ((stockP inp hk).m : ℝ) ≤ k := by exact_mod_cast h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk : ((stockP inp hk).k : ℝ) = k := rfl
  push_cast
  linarith

/-- The base targets are nonnegative. -/
lemma βF_nonneg (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hk : 1 ≤ k) {depT : List (CakeSlot × ℝ)} (hφ0 : 0 ≤ φD depT)
    (hφ : φD depT ≤ ((stockP inp hk).totalCutCount : ℝ) * Fm k) (t : Fin k) :
    0 ≤ βF inp hk (subs inp sv) depT t := by
  obtain ⟨-, -, -, hP, -, -⟩ := pruning_facts hinp hsv
  have hp0 : ∀ l, 0 ≤ subs inp sv l := fun l => inp.G.minSubsidy_nonneg _ _ l
  have hkF := k_mul_Fm_le hk
  have hk2F := k_sq_mul_Fm_le hk
  have hF0 := (Fm_pos hk).le
  have hTC := totalCut_le (inp := inp) hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set TC := ((stockP inp hk).totalCutCount : ℝ)
  set F := Fm k
  set φ := φD depT
  set P := ∑ l, subs inp sv l
  have hTCF : TC * F ≤ 1103 * (k * F) := by nlinarith
  have hkφ : k * φ ≤ 1103 * ((k : ℝ) ^ 2 * F) := by
    have : (k : ℝ) * φ ≤ k * (TC * F) := mul_le_mul_of_nonneg_left hφ hk0.le
    nlinarith
  have hkey : 5 * F + F / k + φ ≤ (1 - TC * F - P) / k := by
    rw [le_div_iff₀ hk0]
    have e : (5 * F + F / k + φ) * k = 5 * (k * F) + F + k * φ := by field_simp
    rw [e]
    nlinarith
  have hc : (1 - TC * F - P) / k ≤ cShare inp hk (subs inp sv) depT := by
    unfold cShare
    apply div_le_div_of_nonneg_right _ hk0.le
    have : 0 ≤ 2 * (k : ℝ) * F := by positivity
    linarith
  unfold βF
  have hpt := hp0 t
  have hite : (if t = depot₀ inp then 3 * F + φ else 0) ≤ 3 * F + φ := by
    split_ifs <;> linarith
  have : F / k ≥ 0 := div_nonneg hF0 hk0.le
  linarith

/-- Budget of the layout stage. -/
noncomputable def layStageBudget (inp : EnclosedLevelInput n K k) : ℕ :=
  230 * k + 120 * inp.activeEdges.card + 4 * (k * dLev inp) + 16

/-- **The layout stage.** -/
theorem layoutStage_spec {C_w : ℝ} (hCw : C_w_c2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k) (hfit : FitOK inp sv)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) (hno : ∀ i, S.bVal i ≤ τR k)
    {fg : Fin k → Fin S.numForeground → ℝ × ℝ}
    (hfg : ∀ i s, fg i s =
      (inp.mval V i (S.fgLeft s).toSet, inp.mval V i (S.fgRight s).toSet))
    {zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))}
    (hzc : S.kind = .fine →
      CalOK (c2Bank inp sv) V (calPart inp S) S.specialSlots.calHostZ S.bVal zc)
    (hzc' : S.kind ≠ .fine → zc.2 = none) :
    SpecDep V (fun out q => q ≤ layStageBudget inp ∧ C2Outcome.Valid C_w j₀ V inp out)
      (layoutStage inp hk sv S fg zc) := by
  have hk2 := hinp.two_le_k
  have hvW0 := hinp.vW_pos
  unfold layoutStage
  have hshell0 : ∀ _t : Fin k, 0 ≤ Fm k / k * inp.vW := fun _ =>
    mul_nonneg (div_nonneg (Fm_pos hk).le (Nat.cast_nonneg k)) hvW0.le
  refine (cut_spec V inp k hk (atom S (.sp 4)) (fun _ => Fm k / k * inp.vW) hshell0 ?_).bind
    fun sg0 q₁ ⟨⟨h0P, h0U, h0V⟩, hq₁⟩ => ?_
  · rw [sum_shell hk]; exact (sp_ref hinp hsv hk hS 4).symm
  refine (cut_spec V inp k hk (atom S (.sp 5)) (fun _ => Fm k / k * inp.vW) hshell0 ?_).bind
    fun sg1 q₂ ⟨⟨h1P, h1U, h1V⟩, hq₂⟩ => ?_
  · rw [sum_shell hk]; exact (sp_ref hinp hsv hk hS 5).symm
  refine (SpecDep.of_spec (readTagged_spec V (refBuyer inp) inp.vW
    (depSlots S inp.W_slot))).bind fun depT q₃ ⟨hdepT, hq₃⟩ => ?_
  obtain ⟨hφ0, hφ⟩ := φD_bounds hinp hsv hk hS
  rw [← hdepT] at hφ0 hφ
  refine (cut_spec V inp k hk (atom S .baseR) (fun t => βF inp hk (subs inp sv) depT t * inp.vW)
    (fun t => mul_nonneg (βF_nonneg hinp hsv hk hφ0 hφ t) hvW0.le) ?_).bind
    fun base q₄ ⟨⟨hbP, hbU, hbV⟩, hq₄⟩ => ?_
  · rw [← Finset.sum_mul, sum_βF]
    have h := hS.hBaseRemRef
    rw [stockP_F] at h
    exact (ref_val_of_norm hinp hsv h).symm
  have hraw : ∀ a, (fun i => ordSg inp hk sg0 sg1 a (shellOrd inp hk i)) = ![sg0, sg1] a := by
    intro a; funext i
    simp [ordSg, shellOrd, Equiv.swap_apply_self]
  have hc : CutsOK inp V hk S (ordSg inp hk sg0 sg1) base (subs inp sv) depT :=
    { sgT := fun a t => by
        fin_cases a
        · exact h0P.subset_shell _
        · exact h1P.subset_shell _
      sgD := fun a t t' hne => by
        have hne' : shellOrd inp hk t ≠ shellOrd inp hk t' := (shellOrd inp hk).injective.ne hne
        fin_cases a
        · exact h0P.pairwise_disjoint hne'
        · exact h1P.pairwise_disjoint hne'
      sgU := fun a => by
        fin_cases a
        · show ⋃ t, (sg0 (shellOrd inp hk t)).toSet = (atom S (.sp 4)).toSet
          rw [← h0U]; exact (shellOrd inp hk).surjective.iUnion_comp fun i => (sg0 i).toSet
        · show ⋃ t, (sg1 (shellOrd inp hk t)).toSet = (atom S (.sp 5)).toSet
          rw [← h1U]; exact (shellOrd inp hk).surjective.iUnion_comp fun i => (sg1 i).toSet
      sgRaw := fun a => by
        rw [hraw a]
        fin_cases a
        · exact h0P
        · exact h1P
      sgV := fun a t => by
        fin_cases a
        · exact h0V _
        · exact h1V _
      baseP := hbP
      baseU := hbU
      baseV := hbV }
  have hdepT' : depT.map Prod.fst = depSlots S inp.W_slot := by
    rw [hdepT, List.map_map]; simp [Function.comp_def]
  have hlen : depT.length = (depSlots S inp.W_slot).length := by rw [hdepT, List.length_map]
  have hT := layTests_length_le hinp hk hS (sg := ordSg inp hk sg0 sg1) (base := base)
    (p := subs inp sv) hlen
  have hD := length_depSlots S inp.W_slot
  have hnf := nf_le_k hk hS
  refine (runTests_spec V inp _).bind fun res q₅ ⟨hq₅, hres⟩ => ?_
  cases res with
  | some τ =>
      obtain ⟨hmem, hfail⟩ := hres
      obtain ⟨hsub, hval⟩ := layTests_ref hinp hsv hk hS hc hdepT hmem
      refine .pure ⟨?_, discrepancy_sem hinp hsub hval hfail, trivial⟩
      unfold layStageBudget
      omega
  | none =>
      refine (readVW2_spec V inp (atom S (.sp 0)) (atom S (.sp 1))).bind
        fun vWs q₆ ⟨hvWs, hq₆⟩ => ?_
      have hvWs' : ∀ a, vWs a =
          (V (inp.buyers (childRef inp))).val (atom S (.sp (wI a))).toSet := by
        intro a; fin_cases a
        · exact hvWs 0
        · exact hvWs 1
      refine (afterTestsC2_spec hCw hinp hdense hsv hk hfit hS hno hfg hzc hzc' hc hdepT' hres
        hvWs').mono fun out q₇ ⟨hq₇, hv⟩ => ⟨?_, hv⟩
      unfold layStageBudget
      omega

end LayoutStageSpec

section MainSpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ}

lemma numCls_le (hinp : inp.Valid j₀ V) : inp.numCls ≤ k := by
  have h : Function.Injective inp.clsRep := fun c c' hcc => by
    rw [← hinp.rep_cls c, ← hinp.rep_cls c', hcc]
  simpa using Fintype.card_le_of_injective _ h

/-- **After the stock.** -/
theorem reserveStage_spec {C_w : ℝ} (hCw : C_w_c2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k) (hfit : FitOK inp sv)
    {S : PreparedStock (stockP inp hk)}
    (hS : PreparedStockValid (c2Bank inp sv) V (stockP inp hk) S) :
    SpecDep V (fun out q => q ≤ 2 * (k * mS inp) + 3 * k + layStageBudget inp ∧
      C2Outcome.Valid C_w j₀ V inp out) (reserveStage inp hk sv S) := by
  classical
  unfold reserveStage
  split_ifs with hx
  · exact .pure ⟨Nat.zero_le _, reserve_disc_sem hinp hsv hk hS (Classical.choose_spec hx), trivial⟩
  · have hno : ∀ i, S.bVal i ≤ τR k := fun i => le_of_not_gt fun h => hx ⟨i, h⟩
    refine (SpecDep.of_spec (readArms_spec V inp S)).bind fun fgC q₁ ⟨hfgC, hq₁⟩ => ?_
    refine (calTree_spec hinp hsv hk hS hno).bind fun zc q₂ ⟨hq₂, hzc, hzc'⟩ => ?_
    have hfg : ∀ i s, (fun i s => fgC (inp.cls i) s) i s =
        (inp.mval V i (S.fgLeft s).toSet, inp.mval V i (S.fgRight s).toSet) := by
      intro i s
      show fgC (inp.cls i) s = _
      rw [hfgC]
      rfl
    refine (layoutStage_spec hCw hinp hdense hsv hk hfit hS hno hfg hzc hzc').mono
      fun out q₃ ⟨hq₃, hv⟩ => ⟨?_, hv⟩
    have hc := numCls_le hinp
    have hnf := (nf_le_m hS).trans (le_of_eq (stockP_m hk))
    have h1 : inp.numCls * (S.numForeground * 2) ≤ k * (mS inp * 2) :=
      Nat.mul_le_mul hc (Nat.mul_le_mul_right 2 hnf)
    have h2 : k * (mS inp * 2) = 2 * (k * mS inp) := by ring
    omega

/-- **Section C.2 on the working slot.** -/
theorem stockStage_spec {C_w : ℝ} (hCw : C_w_c2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hk : 1 ≤ k) (hfit : FitOK inp sv) :
    SpecDep V (fun out q => q ≤ 4000 * k * mS inp + 18 * k + 12 * inp.activeEdges.card +
        (2 * (k * mS inp) + 3 * k + layStageBudget inp) ∧ C2Outcome.Valid C_w j₀ V inp out)
      (stockStage inp hk sv) := by
  have hpos := sv_pos hinp hsv
  have hstock := TK.prepareStockMemo_spec (c2Bank inp sv) (c2Bank_valid hsv hpos) (stockP inp hk)
  unfold stockStage
  refine (SpecDep.of_spec hstock).bind fun out q₁ ⟨hout, hq₁⟩ => ?_
  have hq₁' := hq₁.trans (stock_cost_le hk sv)
  cases out with
  | inl Wd =>
      exact .pure ⟨by omega, stock_disc_sem hinp hsv hk hout, trivial⟩
  | inr S =>
      exact (reserveStage_spec hCw hinp hdense hsv hk hfit hout).mono
        fun out q ⟨hq, hv⟩ => ⟨by omega, hv⟩

/-- The query count of the whole stage. -/
noncomputable def c2Budget (inp : EnclosedLevelInput n K k) : ℕ :=
  4002 * (k * mS inp) + 260 * k + 140 * inp.activeEdges.card + 4 * (k * dLev inp) + 16

lemma C_w_c2_pos : 0 < C_w_c2 := by unfold C_w_c2; norm_num

/-- The count fits `(30/64)` of the level budget for `C_w ≥ C_w_c2`. -/
theorem c2Budget_le {C_w : ℝ} (hCw : C_w_c2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {q : ℕ} (hq : q ≤ c2Budget inp) :
    (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hKA := K_le_budgetA hinp hdense
  have haud := hinp.audience
  unfold C_aud at haud
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hinp.k_le
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hkd : ((k * dLev inp : ℕ) : ℝ) ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    have h1 := kd_le (inp := inp) hinp.k_le
    have h2 := budgetA_succ_le K (inp.j - 1)
    rw [Nat.sub_add_cancel hj1] at h2
    linarith
  have hkm := k_mul_mS_le hinp hdense
  have hqR : (q : ℝ) ≤ 4002 * ((k * mS inp : ℕ) : ℝ) + 260 * (k : ℝ) +
      140 * (inp.activeEdges.card : ℝ) + 4 * ((k * dLev inp : ℕ) : ℝ) + 16 := by
    unfold c2Budget at hq
    exact_mod_cast hq
  have hA0 : 0 ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    unfold GlobalComplexity.budgetA; positivity
  have hK1 : (1 : ℝ) ≤ K := by
    have := hinp.two_le_k
    have : (2 : ℝ) ≤ k := by exact_mod_cast this
    linarith
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (10 ^ 6 : ℝ) ≤ C_w := by unfold C_w_c2 at hCw; exact hCw
  rw [levelWorkBudget_eq_budgetA]
  have h1 : 10 ^ 6 * GlobalComplexity.budgetA K (inp.j - 1) ≤
      C_w * (128 : ℝ) ^ (inp.j - 1) * GlobalComplexity.budgetA K (inp.j - 1) := by
    have : (10 ^ 6 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

/-- **The preliminary stage with the stock of Section C.2.** For a valid dense entrance,
`runDenseC2Prelim` either returns an outcome that it has verified, with `HeldBound` (a discrepancy
on the intact slot, a private-price continuation, or a graph division after the forcing-loss
pruning), or hands the loop two layouts built from a valid prepared stock, whose state and audit
extension are valid (`C2PrelimReady.Valid`). It asks at most `(30/64) levelWorkBudget C_w K j`
queries for `C_w ≥ C_w_c2`. -/
theorem runDenseC2Prelim_spec {C_w : ℝ} (hCw : C_w_c2 ≤ C_w)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    SpecDep V
      (fun out q =>
        (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp ∧
        OracleDenseLoop.PrelimHeldBound C_w inp out.toPrelim)
      (runDenseC2Prelim inp) := by
  classical
  have hk2 := hinp.two_le_k
  have hk1 : 1 ≤ k := by omega
  suffices hs : SpecDep V (fun out q => q ≤ c2Budget inp ∧ out.Valid C_w j₀ V inp)
      (runDenseC2Prelim inp) by
    exact hs.mono fun out q ⟨hq, hv⟩ =>
      ⟨c2Budget_le hCw hinp hdense hq, hv, hv.toPrelim.2⟩
  unfold runDenseC2Prelim
  rw [dite_eq_left hk1]
  refine (readW_spec V inp).bind fun sv q₁ ⟨hsv, hq₁⟩ => ?_
  split_ifs with hfit
  · refine (stockStage_spec hCw hinp hdense hsv hk1 hfit).mono fun out q ⟨hq, hv⟩ => ⟨?_, hv⟩
    unfold c2Budget layStageBudget at *
    have : 4000 * k * mS inp = 4000 * (k * mS inp) := by ring
    omega
  · refine (payTree_spec (C_w := C_w) hinp hdense hsv hfit).map fun out q ⟨hq, hsem, hheld⟩ =>
      ⟨?_, hsem, hheld⟩
    unfold c2Budget; omega

/-- The stage seen through the interface of `OracleDenseTypes`. -/
theorem runDenseC2Prelim_spec_toPrelim {C_w : ℝ} (hCw : C_w_c2 ≤ C_w)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    SpecDep V
      (fun out q =>
        (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp ∧ OracleDenseLoop.PrelimHeldBound C_w inp out)
      ((runDenseC2Prelim inp).map C2Outcome.toPrelim) :=
  (runDenseC2Prelim_spec hCw V inp hinp hdense).map fun _ _ ⟨hq, hv, hh⟩ =>
    ⟨hq, hv.toPrelim.1, hh⟩

end MainSpec

/-- **The preliminary-stage callback of `OracleDenseLoop`**, built from the stage with the stock
of Section C.2. -/
noncomputable def c2PrelimRunner : OracleDenseLoop.DensePrelimRunner where
  C_w_prelim := C_w_c2
  C_w_prelim_pos := C_w_c2_pos
  run := fun inp => (runDenseC2Prelim inp).map C2Outcome.toPrelim
  spec := by
    intro C_w hCw n K k V j₀ inp hinp hdense
    exact runDenseC2Prelim_spec_toPrelim hCw V inp hinp hdense

end LeanCubic.UpperBound.OracleDenseC2Prelim
