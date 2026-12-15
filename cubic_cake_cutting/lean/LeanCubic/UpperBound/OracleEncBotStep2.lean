import LeanCubic.UpperBound.OracleDenseTypes
import LeanCubic.UpperBound.OracleLastEnclosed
import LeanCubic.UpperBound.OracleLastStep1
import LeanCubic.UpperBound.OracleLastStep2

/-!
# The enclosed last scale, Stage 2: the decision table with an empty held chart

This module is Stage 2 of the runner for an enclosed call at the last scale `j = H + 1`
(`OracleDenseTypes.EnclosedLevelInput`). Stage 1 (`OracleEncBotStep1`) prepares a layout of the
working slot. This module takes that layout and runs the decision table of Lemma C.5 with
Section F.5 specialized to `E = ∅`. It returns an `EnclosedLevelOutcome` that satisfies
`EnclosedLevelOutcome.Sem`, and it asks at most `3 + 13k + 4 |active edges|` queries, which is at
most half of `levelWorkBudget C_w K (H + 1)` for `C_w ≥ C_w_enc2 = 5000`.

## The input (`EncFineDecisionInput`, `EncFineDecisionInput.Valid`)

The prepared layout `layout₀` partitions the working slot. Its pieces are core pieces of the
titles, one whole shell slot `sh s` at each title `ord s` (consecutive in `shell`, depot first),
the anchor host and both exchange hosts `rest₁ ∪ X`, `rest₂ ∪ Y` at the depot `d`, one backup
`bk t` at each title, and the reserve `C` (if any), which is held. The audit has marked the anchor
prefix `R` of the anchor host. The recorded table `A₁` and the recorded piece values agree with the
modeled measures wherever an audience reads them. `Valid` also asks for the following.
* (F.2) The anchor covers `K_tax` times every entrance shortfall `D_a` of `A₁` at `M₁` and every
  arm difference `z_a = σ_a(Y) - σ_a(X)`. Either nothing is owed and there is no reserve, or the row
  `u` whose mark ended the anchor is a signed attainer, `R_u ≤ C₃ K_tax |z_u|`.
* The reference row values the two arms equally. When a reserve is present, the arms are
  calibrated against it (Lemma C.3): some row has `q c_i ≤ |z_i|`.
* Whole slots are interchangeable up to `e_back c_a` in the rows that read them: the hosts and the
  anchor host with the backups, and the shell slots with each other (Section C.2). Without a
  reserve this means exact equality, as for equal stock.

## The decision table (`runEncFineDecision`)

1. If nothing is owed and there is no reserve, the prepared layout is an exact completion.
2. Otherwise withdraw the anchor by shifting the shell boundaries (Lemma C.4,
   `TK.withdrawAnchorMemo`).
3. A failed shift returns the two-crop division of Lemma A.2 (`a2Outcome`). The anchor host moves
   to the destination `titleR` (its backup goes to the depot), and the shell slot holding the crop
   `Q` is swapped with the shell slot of `titleQ`. Both crops are withdrawn and refunded at the
   rates of `lemma_A2_refund_two_crops` on `C ⊔ R ⊔ Q`. The account is null if some row is null on
   that bank. Otherwise the failed shift itself separates two rows in the share of `R` or of `Q`
   by `θ/16`.
4. After a successful shift, the audiences read the shifted shell slots, so the post-withdrawal
   table `A₂` is exact on the open edges (`postStage`). Its entrance shortfall is at most
   `t₀ B_a`, where `B_a = σ_a(R ⊔ C)`. A null row on the pool gives a null division, and reserve
   shares that differ by `ω` give a measured division.
5. Otherwise the arm signal has range `g = (1000k)^{-101}` in pool units. If the signal is funded,
   this follows from the attainer bound. If it is not, the reserve dominates the pool and the
   calibration gives the range (`signal_exists`, Section F.5, (F.3)–(F.4)). The exchange stage
   (`exchStage`) then pays from the pool with the audience-efficient payment
   `TK.payClosedComparisonsSlot`. If the surviving graph of `LastScale.funded_exchange_degree_halving`
   is disconnected, it pays for the pruned edges and returns a graph division. Otherwise it
   installs the signed exchange and pays for the low readers of `j`, which halves the degree of `j`
   (`PhaseLeafEvent.degreeHalving` at level `H + 1`). A failed payment returns a measured division
   on the saved post-withdrawal account.

## Main results

* `runEncFineDecision_spec`: every run returns an outcome satisfying `EnclosedLevelOutcome.Sem` within
  `½ levelWorkBudget C_w K inp.j` queries.
* `runEncFineDecision_spec_count`: the same with the explicit count `encQueries`.
* `exchStage_spec`, `postStage_spec`, `a2Outcome_sem`, `a2_acct`, `savedAcct_valid`: the branches.

## Where this departs from the Stage 2 prompt

* Lemma A.2 needs the hosts of both crops to move to the matched titles of the minimizing rows.
  Without these moves, the rows matched to the depot or to the shell title lose more than the
  refund returns. The paper uses the intact source layout for this. Here, the moves are swaps of
  interchangeable whole slots, hence the hypotheses `anchor_bk` and `sh_sh`, and the shell slots
  are whole slots, one per title.
* The anchor prefix `R` is an input with the coverage bounds (F.2). A cut of reference value
  `K_tax D_max` does not cover other rows, since their values of `R` can differ from the reference
  by more than `R` itself.
* One arm pair serves both the funded and the unfunded case only because `Valid` asks for both the
  attainer bound and the calibration against `C`. If the shortfall exceeds every stock
  discrepancy, Stage 1 must use the attaining pair as the arms.
* `HeldBound` is not proved. The measured division after a failed payment holds the payment's
  separating piece and its complement in the pool, which can have many slots.

All amounts are raw values in the rows' modeled measures. The constants are powers of
`x = (1000k)^{-1}`: `θ = x^24`, `K_tax⁻¹ = x^47`, `(C₃ K_tax)⁻¹ = x^48`, `t = x^49`, `ω = x^60`,
`q = x^100`, `g = x^101` and `e_back = x^104`.
-/

set_option maxRecDepth 4000

namespace LeanCubic.UpperBound.OracleEncBotStep2

open LeanCubic LeanCubic.UpperBound
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.TrialToolkit
open TrialToolkit.TK
open Set MeasureTheory
open scoped BigOperators
/-! ## Part 1: The precision unit and the constants of the decision table -/

/-- The precision unit `x = (1000k)⁻¹ = N⁻¹` of Appendix G.4. -/
noncomputable def xp (k : ℕ) : ℝ := (N_prec k)⁻¹

lemma xp_pos {k : ℕ} (hk : 1 ≤ k) : 0 < xp k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold xp N_prec; positivity

lemma k_mul_xp {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) * xp k = 1 / 1000 := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold xp N_prec; field_simp

lemma xp_le {k : ℕ} (hk : 1 ≤ k) : xp k ≤ 1 / 1000 := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := k_mul_xp hk
  have hx := xp_pos hk
  nlinarith

lemma xp_le_one {k : ℕ} (hk : 1 ≤ k) : xp k ≤ 1 := (xp_le hk).trans (by norm_num)

lemma xp_pow_anti {k : ℕ} (hk : 1 ≤ k) {a b : ℕ} (hab : a ≤ b) : xp k ^ b ≤ xp k ^ a :=
  pow_le_pow_of_le_one (xp_pos hk).le (xp_le_one hk) hab

lemma xp_pow_pos {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : 0 < xp k ^ a := pow_pos (xp_pos hk) a

/-- `x^{a+b} = x^a x^b`, used to split off small factors. -/
lemma xp_pow_add (k a b : ℕ) : xp k ^ (a + b) = xp k ^ a * xp k ^ b := pow_add _ _ _

/-- `c x^{a+1} ≤ x^a` for `c ≤ 1000`. -/
lemma mul_xp_pow_succ_le {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : c ≤ 1000) (a : ℕ) :
    c * xp k ^ (a + 1) ≤ xp k ^ a := by
  rw [pow_succ]
  have hx := xp_pos hk
  have hxa := xp_pow_pos hk a
  have h1 : c * xp k ≤ 1 := by
    have := xp_le hk
    nlinarith
  calc c * (xp k ^ a * xp k) = xp k ^ a * (c * xp k) := by ring
    _ ≤ xp k ^ a * 1 := mul_le_mul_of_nonneg_left h1 hxa.le
    _ = xp k ^ a := mul_one _

/-- C.4 boundary-shift tolerance `θ = x^{24}`. -/
noncomputable def θc (k : ℕ) : ℝ := xp k ^ 24
/-- Anchor coverage `K_tax⁻¹ = x^{47}`: the anchor `R` covers `K_tax` times every shortfall and
every arm difference. -/
noncomputable def κA (k : ℕ) : ℝ := xp k ^ 47
/-- Attainer slack `(C_3 K_tax)⁻¹ = x^{48}`. -/
noncomputable def κU (k : ℕ) : ℝ := xp k ^ 48
/-- Funding trigger `t = x^{49}` (Section F.5). -/
noncomputable def tF (k : ℕ) : ℝ := xp k ^ 49
/-- Share-range threshold `ω = x^{60}`. -/
noncomputable def ωS (k : ℕ) : ℝ := xp k ^ 60
/-- Calibration of the arms against the reserve: `q = x^{100}`. -/
noncomputable def qC (k : ℕ) : ℝ := xp k ^ 100
/-- Guaranteed signal range in pool units: `g = x^{101}`. -/
noncomputable def gE (k : ℕ) : ℝ := xp k ^ 101
/-- Interchangeability of whole slots in reserve units: `e_back = x^{104}`. -/
noncomputable def eB (k : ℕ) : ℝ := xp k ^ 104

lemma θc_pos {k : ℕ} (hk : 1 ≤ k) : 0 < θc k := by
  unfold θc; exact xp_pow_pos hk 24
lemma κA_pos {k : ℕ} (hk : 1 ≤ k) : 0 < κA k := by
  unfold κA; exact xp_pow_pos hk 47
lemma κU_pos {k : ℕ} (hk : 1 ≤ k) : 0 < κU k := by
  unfold κU; exact xp_pow_pos hk 48
lemma tF_pos {k : ℕ} (hk : 1 ≤ k) : 0 < tF k := by
  unfold tF; exact xp_pow_pos hk 49
lemma ωS_pos {k : ℕ} (hk : 1 ≤ k) : 0 < ωS k := by
  unfold ωS; exact xp_pow_pos hk 60
lemma qC_pos {k : ℕ} (hk : 1 ≤ k) : 0 < qC k := by
  unfold qC; exact xp_pow_pos hk 100
lemma gE_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gE k := by
  unfold gE; exact xp_pow_pos hk 101
lemma eB_pos {k : ℕ} (hk : 1 ≤ k) : 0 < eB k := by
  unfold eB; exact xp_pow_pos hk 104

lemma θc_le_third {k : ℕ} (hk : 1 ≤ k) : θc k ≤ 1 / 3 := by
  unfold θc
  have := xp_pow_anti hk (show 1 ≤ 24 by norm_num)
  have := xp_le hk
  rw [pow_one] at *
  linarith

/-- The inherited error after the withdrawal, `t₀ = K_tax⁻¹ + 12 θ`. -/
noncomputable def t₀ (k : ℕ) : ℝ := κA k + 12 * θc k

lemma t₀_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ t₀ k := by
  unfold t₀; linarith [κA_pos hk, θc_pos hk]

lemma t₀_le {k : ℕ} (hk : 1 ≤ k) : t₀ k ≤ xp k ^ 22 := by
  unfold t₀ κA θc
  have h1 : xp k ^ 47 ≤ xp k ^ 24 := xp_pow_anti hk (by norm_num)
  have h2 : 13 * xp k ^ (23 + 1) ≤ xp k ^ 23 := mul_xp_pow_succ_le hk (by norm_num) 23
  have h3 : 1 * xp k ^ (22 + 1) ≤ xp k ^ 22 := mul_xp_pow_succ_le hk (by norm_num) 22
  norm_num at h2 h3
  linarith

/-! ## Part 2: Layouts of a working slot as lists of owned slots -/

/-- A layout of the working slot: every slot is granted to a title (`inl t`) or held unspent with
a statistic value (`inr s`). Moving pieces between titles changes only the owners. -/
abbrev Lay (k : ℕ) := List (CakeSlot × (Fin k ⊕ ℝ))

namespace Lay

variable {k : ℕ}

/-- The slots of a layout. -/
def slots (L : Lay k) : List CakeSlot := L.map Prod.fst

/-- Whether an entry is granted to title `t`. -/
def owns (t : Fin k) (p : CakeSlot × (Fin k ⊕ ℝ)) : Bool :=
  match p.2 with
  | .inl t' => decide (t' = t)
  | .inr _ => false

/-- Whether an entry is held unspent. -/
def isHeld (p : CakeSlot × (Fin k ⊕ ℝ)) : Bool :=
  match p.2 with
  | .inl _ => false
  | .inr _ => true

/-- The statistic of a held entry. -/
def statOf (p : CakeSlot × (Fin k ⊕ ℝ)) : ℝ :=
  match p.2 with
  | .inl _ => 0
  | .inr s => s

/-- The grant of title `t`. -/
def grantsOf (L : Lay k) (t : Fin k) : List CakeSlot :=
  (L.filter (owns t)).map Prod.fst

/-- The held chart, with refund rates `f` on every held slot. -/
def heldOf (L : Lay k) (f : Fin k → ℝ) : List (WeightedSlot (Fin k)) :=
  (L.filter isHeld).map fun p => ⟨p.1, f, statOf p⟩

/-- The held slots. -/
def heldSlots (L : Lay k) : List CakeSlot := (L.filter isHeld).map Prod.fst

/-- Physical validity: the slots are pairwise disjoint and cover `W`. -/
structure Phys (W : Set ℝ) (L : Lay k) : Prop where
  pw : L.slots.Pairwise fun S T => Disjoint S.toSet T.toSet
  cover : slotListSet L.slots = W

lemma owns_isHeld (t : Fin k) (p : CakeSlot × (Fin k ⊕ ℝ)) (h1 : owns t p = true)
    (h2 : isHeld p = true) : False := by
  unfold owns at h1; unfold isHeld at h2
  rcases hp : p.2 with t' | s <;> rw [hp] at h1 h2 <;> simp at h1 h2

lemma owns_owns {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) (p : CakeSlot × (Fin k ⊕ ℝ))
    (h1 : owns t₁ p = true) (h2 : owns t₂ p = true) : False := by
  unfold owns at h1 h2
  rcases hp : p.2 with t' | s <;> rw [hp] at h1 h2 <;> simp at h1 h2
  exact hne (h1.symm.trans h2)

lemma heldOf_map_slot (L : Lay k) (f : Fin k → ℝ) :
    (L.heldOf f).map WeightedSlot.slot = L.heldSlots := by
  unfold heldOf heldSlots
  rw [List.map_map]
  rfl

lemma pairwise_map_iff {L : Lay k} :
    L.slots.Pairwise (fun S T => Disjoint S.toSet T.toSet) ↔
      L.Pairwise (fun p q => Disjoint p.1.toSet q.1.toSet) := by
  unfold slots
  rw [List.pairwise_map]

lemma sub_pairwise {L : Lay k} (hpw : L.slots.Pairwise fun S T => Disjoint S.toSet T.toSet)
    (P : CakeSlot × (Fin k ⊕ ℝ) → Bool) :
    ((L.filter P).map Prod.fst).Pairwise fun S T => Disjoint S.toSet T.toSet :=
  hpw.sublist ((List.filter_sublist).map Prod.fst)

/-- Slots of two exclusive selections of a pairwise disjoint layout are disjoint. -/
lemma cross_disjoint {L : Lay k} (hpw : L.slots.Pairwise fun S T => Disjoint S.toSet T.toSet)
    (P Q : CakeSlot × (Fin k ⊕ ℝ) → Bool) (hPQ : ∀ p, P p = true → Q p = true → False) :
    Disjoint (slotListSet ((L.filter P).map Prod.fst))
      (slotListSet ((L.filter Q).map Prod.fst)) := by
  rw [pairwise_map_iff] at hpw
  rw [Set.disjoint_left]
  intro x hx hy
  simp only [slotListSet, Set.mem_iUnion, List.mem_map, List.mem_filter] at hx hy
  obtain ⟨S, ⟨p, ⟨hpL, hpP⟩, rfl⟩, hxS⟩ := hx
  obtain ⟨T, ⟨q, ⟨hqL, hqQ⟩, rfl⟩, hxT⟩ := hy
  have hne : p ≠ q := by
    rintro rfl
    exact hPQ p hpP hqQ
  have hsymm : Std.Symm (fun p q : CakeSlot × (Fin k ⊕ ℝ) => Disjoint p.1.toSet q.1.toSet) :=
    ⟨fun _ _ h => h.symm⟩
  have hd := hpw.forall hpL hqL hne
  exact Set.disjoint_left.mp hd hxS hxT

lemma mem_slots_cover (L : Lay k) (x : ℝ) (hx : x ∈ slotListSet L.slots) :
    ∃ p ∈ L, x ∈ p.1.toSet := by
  simp only [slotListSet, slots, Set.mem_iUnion, List.mem_map] at hx
  obtain ⟨S, ⟨p, hp, rfl⟩, hxS⟩ := hx
  exact ⟨p, hp, hxS⟩

lemma slotListSet_filter_subset (L : Lay k) (P : CakeSlot × (Fin k ⊕ ℝ) → Bool) :
    slotListSet ((L.filter P).map Prod.fst) ⊆ slotListSet L.slots := by
  intro x hx
  simp only [slotListSet, slots, Set.mem_iUnion, List.mem_map, List.mem_filter] at hx ⊢
  obtain ⟨S, ⟨p, ⟨hpL, -⟩, rfl⟩, hxS⟩ := hx
  exact ⟨p.1, ⟨p, hpL, rfl⟩, hxS⟩

/-- A physically valid layout gives a cover of the working slot by its grants and held chart. -/
theorem slotCover {W : CakeSlot} {L : Lay k} (hL : Phys W.toSet L) :
    SlotCover W L.grantsOf L.heldSlots where
  grants_pw t := sub_pairwise hL.pw _
  rest_pw := sub_pairwise hL.pw _
  grants_disj t₁ t₂ hne := cross_disjoint hL.pw _ _ (fun p h1 h2 => owns_owns hne p h1 h2)
  grants_rest_disj t := cross_disjoint hL.pw _ _ (fun p h1 h2 => owns_isHeld t p h1 h2)
  cover := by
    rw [← hL.cover]
    apply Set.Subset.antisymm
    · refine Set.union_subset (Set.iUnion_subset fun t => ?_) ?_
      · exact slotListSet_filter_subset L _
      · exact slotListSet_filter_subset L _
    · intro x hx
      obtain ⟨p, hpL, hxp⟩ := mem_slots_cover L x hx
      rcases hp2 : p.2 with t | s
      · left
        refine Set.mem_iUnion.mpr ⟨t, ?_⟩
        simp only [grantsOf, slotListSet, Set.mem_iUnion, List.mem_map, List.mem_filter]
        exact ⟨p.1, ⟨p, ⟨hpL, by simp [owns, hp2]⟩, rfl⟩, hxp⟩
      · right
        simp only [heldSlots, slotListSet, Set.mem_iUnion, List.mem_map, List.mem_filter]
        exact ⟨p.1, ⟨p, ⟨hpL, by simp [isHeld, hp2]⟩, rfl⟩, hxp⟩

lemma grantsOf_subset (L : Lay k) (t : Fin k) :
    slotListSet (L.grantsOf t) ⊆ slotListSet L.slots :=
  slotListSet_filter_subset L _

/-- The value of a selection of a pairwise disjoint layout is the sum of its slot values. -/
lemma val_filter (v : CakeValuation) {L : Lay k}
    (hpw : L.slots.Pairwise fun S T => Disjoint S.toSet T.toSet)
    (P : CakeSlot × (Fin k ⊕ ℝ) → Bool) :
    v.val (slotListSet ((L.filter P).map Prod.fst)) =
      (L.map fun p => if P p then v.val p.1.toSet else 0).sum := by
  rw [val_slotListSet_eq_sum v _ (sub_pairwise hpw P), List.map_map]
  clear hpw
  induction L with
  | nil => simp
  | cons p rest ih =>
      by_cases hp : P p = true
      · simp [hp, ih]
      · simp only [Bool.not_eq_true] at hp
        simp [hp, ih]

lemma val_grantsOf (v : CakeValuation) {L : Lay k}
    (hpw : L.slots.Pairwise fun S T => Disjoint S.toSet T.toSet) (t : Fin k) :
    v.val (slotListSet (L.grantsOf t)) =
      (L.map fun p => if owns t p then v.val p.1.toSet else 0).sum :=
  val_filter v hpw _

lemma val_heldSlots (v : CakeValuation) {L : Lay k}
    (hpw : L.slots.Pairwise fun S T => Disjoint S.toSet T.toSet) :
    v.val (slotListSet L.heldSlots) =
      (L.map fun p => if isHeld p then v.val p.1.toSet else 0).sum :=
  val_filter v hpw _

/-- Re-owning entries keeps the slots. -/
def reown (L : Lay k) (o : CakeSlot × (Fin k ⊕ ℝ) → Fin k ⊕ ℝ) : Lay k :=
  L.map fun p => (p.1, o p)

lemma slots_reown (L : Lay k) (o : CakeSlot × (Fin k ⊕ ℝ) → Fin k ⊕ ℝ) :
    (L.reown o).slots = L.slots := by
  unfold reown slots; rw [List.map_map]; rfl

lemma phys_reown {W : Set ℝ} {L : Lay k} (hL : Phys W L)
    (o : CakeSlot × (Fin k ⊕ ℝ) → Fin k ⊕ ℝ) : Phys W (L.reown o) :=
  ⟨by rw [slots_reown]; exact hL.pw, by rw [slots_reown]; exact hL.cover⟩

lemma slots_append (L₁ L₂ : Lay k) : (L₁ ++ L₂).slots = L₁.slots ++ L₂.slots := by
  unfold slots; rw [List.map_append]

/-- Gluing two physically valid layouts of disjoint sets. -/
lemma phys_append {W₁ W₂ : Set ℝ} {L₁ L₂ : Lay k} (h₁ : Phys W₁ L₁) (h₂ : Phys W₂ L₂)
    (hd : Disjoint W₁ W₂) : Phys (W₁ ∪ W₂) (L₁ ++ L₂) := by
  refine ⟨?_, ?_⟩
  · rw [slots_append]
    refine List.pairwise_append.mpr ⟨h₁.pw, h₂.pw, fun S hS T hT => ?_⟩
    refine hd.mono ?_ ?_
    · rw [← h₁.cover]; intro x hx
      simp only [slotListSet, Set.mem_iUnion]; exact ⟨S, hS, hx⟩
    · rw [← h₂.cover]; intro x hx
      simp only [slotListSet, Set.mem_iUnion]; exact ⟨T, hT, hx⟩
  · rw [slots_append, slotListSet_append, h₁.cover, h₂.cover]

end Lay

/-! ## Part 3: Cutting a slot out of another, and the union of a consecutive shell -/

namespace SlotCut

/-- The part of `T` at or left of `P`'s left end. -/
def cutL (T P : CakeSlot) : CakeSlot where
  leftEnd := T.leftEnd
  rightEnd := max T.leftEnd (min T.rightEnd P.leftEnd)
  hLeft := T.hLeft
  hLe := le_max_left _ _
  hRight := max_le (T.hLe.trans T.hRight) ((min_le_left _ _).trans T.hRight)

/-- The part of `T` right of `P`'s right end. -/
def cutR (T P : CakeSlot) : CakeSlot where
  leftEnd := min T.rightEnd (max T.leftEnd P.rightEnd)
  rightEnd := T.rightEnd
  hLeft := le_min (T.hLeft.trans T.hLe) (T.hLeft.trans (le_max_left _ _))
  hLe := min_le_left _ _
  hRight := T.hRight

lemma cutL_toSet (T P : CakeSlot) : (cutL T P).toSet = T.toSet ∩ Set.Iic P.leftEnd := by
  ext x
  simp only [cutL, CakeSlot.toSet, Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total T.leftEnd (min T.rightEnd P.leftEnd) with h | h
    · rw [max_eq_right h] at h2
      exact ⟨⟨h1, h2.trans (min_le_left _ _)⟩, h2.trans (min_le_right _ _)⟩
    · rw [max_eq_left h] at h2; linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, le_max_of_le_right (le_min h2 h3)⟩

lemma cutR_toSet (T P : CakeSlot) : (cutR T P).toSet = T.toSet ∩ Set.Ioi P.rightEnd := by
  ext x
  simp only [cutR, CakeSlot.toSet, Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ioi]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total T.rightEnd (max T.leftEnd P.rightEnd) with h | h
    · rw [min_eq_left h] at h1; linarith
    · rw [min_eq_right h] at h1
      exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) h1, h2⟩, lt_of_le_of_lt (le_max_right _ _) h1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨lt_of_le_of_lt (min_le_right _ _) (max_lt h1 h3), h2⟩

lemma cutL_cutR_disjoint (T P : CakeSlot) : Disjoint (cutL T P).toSet (cutR T P).toSet := by
  rw [cutL_toSet, cutR_toSet, Set.disjoint_left]
  rintro x ⟨-, hx1⟩ ⟨-, hx2⟩
  simp only [Set.mem_Iic, Set.mem_Ioi] at hx1 hx2
  linarith [P.hLe]

lemma cutL_union_cutR (T P : CakeSlot) :
    (cutL T P).toSet ∪ (cutR T P).toSet = T.toSet \ P.toSet := by
  rw [cutL_toSet, cutR_toSet, ← Set.inter_union_distrib_left]
  ext x
  simp only [CakeSlot.toSet, Set.mem_inter_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ioi,
    Set.mem_sdiff, Set.mem_Ioc, not_and_or, not_lt, not_le]

/-- `T \ P` as a list of two slots. -/
def minus (T P : CakeSlot) : List CakeSlot := [cutL T P, cutR T P]

lemma minus_set (T P : CakeSlot) : slotListSet (minus T P) = T.toSet \ P.toSet := by
  rw [minus, slotListSet_cons, slotListSet_singleton, cutL_union_cutR]

lemma minus_pw (T P : CakeSlot) :
    (minus T P).Pairwise fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet := by
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
  intro S hS
  rw [List.mem_singleton] at hS
  subst hS
  exact cutL_cutR_disjoint T P

/-- Remove `P` from every slot of a list. -/
def minusList (Ts : List CakeSlot) (P : CakeSlot) : List CakeSlot := Ts.flatMap fun T => minus T P

lemma minusList_set (Ts : List CakeSlot) (P : CakeSlot) :
    slotListSet (minusList Ts P) = slotListSet Ts \ P.toSet := by
  induction Ts with
  | nil => simp [minusList]
  | cons T rest ih =>
      unfold minusList at ih ⊢
      rw [List.flatMap_cons, slotListSet_append, ih, minus_set, slotListSet_cons,
        Set.union_sdiff_distrib]

lemma minusList_subset (Ts : List CakeSlot) (P : CakeSlot) :
    slotListSet (minusList Ts P) ⊆ slotListSet Ts := by
  rw [minusList_set]; exact Set.sdiff_subset

lemma minusList_pw (Ts : List CakeSlot) (P : CakeSlot)
    (h : Ts.Pairwise fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :
    (minusList Ts P).Pairwise fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet := by
  induction Ts with
  | nil => simp [minusList]
  | cons T rest ih =>
      obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp h
      unfold minusList at ih ⊢
      rw [List.flatMap_cons]
      refine List.pairwise_append.mpr ⟨minus_pw T P, ih hrest, fun S hS S' hS' => ?_⟩
      have hS1 : S.toSet ⊆ T.toSet := by
        have : S.toSet ⊆ slotListSet (minus T P) := by
          intro x hx; simp only [slotListSet, Set.mem_iUnion]; exact ⟨S, hS, hx⟩
        rw [minus_set] at this; exact this.trans Set.sdiff_subset
      have hS2 : S'.toSet ⊆ slotListSet rest := by
        have : S'.toSet ⊆ slotListSet (rest.flatMap fun T => minus T P) := by
          intro x hx; simp only [slotListSet, Set.mem_iUnion]; exact ⟨S', hS', hx⟩
        exact this.trans (minusList_subset rest P)
      have hT : Disjoint T.toSet (slotListSet rest) := by
        rw [Set.disjoint_right]
        intro x hx hxT
        simp only [slotListSet, Set.mem_iUnion] at hx
        obtain ⟨U, hU, hxU⟩ := hx
        exact Set.disjoint_left.mp (hhead U hU) hxT hxU
      exact hT.mono hS1 hS2

/-- Remove every slot of `Ps` from `Ts`. -/
def complement (Ts : List CakeSlot) (Ps : List CakeSlot) : List CakeSlot :=
  Ps.foldl minusList Ts

lemma complement_set (Ts Ps : List CakeSlot) :
    slotListSet (complement Ts Ps) = slotListSet Ts \ slotListSet Ps := by
  induction Ps generalizing Ts with
  | nil => simp [complement]
  | cons P rest ih =>
      unfold complement at ih ⊢
      rw [List.foldl_cons, ih, minusList_set, slotListSet_cons, Set.sdiff_sdiff,
        Set.union_comm]

lemma complement_pw (Ts Ps : List CakeSlot)
    (h : Ts.Pairwise fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :
    (complement Ts Ps).Pairwise fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet := by
  induction Ps generalizing Ts with
  | nil => simpa [complement] using h
  | cons P rest ih =>
      unfold complement at ih ⊢
      rw [List.foldl_cons]
      exact ih _ (minusList_pw Ts P h)

end SlotCut

namespace ShellUnion

/-- A consecutive shell partition covers the shell. -/
lemma iUnion_eq {k : ℕ} {hk : 1 ≤ k} {shell : CakeSlot} {G : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk shell G) :
    (⋃ s, (G s).toSet) = shell.toSet := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun s => hP.subset_shell s
  · intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    classical
    let P : Finset (Fin k) := Finset.univ.filter fun s => (G s).leftEnd < x
    have hPne : P.Nonempty := ⟨⟨0, hk⟩, by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hP.hFirstLeft]; exact hx1⟩
    obtain ⟨s, hsP, hsmax⟩ := P.exists_max_image (fun s => s.val) hPne
    have hsl : (G s).leftEnd < x := (Finset.mem_filter.mp hsP).2
    refine Set.mem_iUnion.mpr ⟨s, hsl, ?_⟩
    by_cases hlast : s.val + 1 < k
    · have hadj := hP.hAdj s.val hlast
      have hs' : (⟨s.val, Nat.lt_of_succ_lt hlast⟩ : Fin k) = s := Fin.ext rfl
      rw [hs'] at hadj
      rw [hadj]
      by_contra hlt
      push Not at hlt
      have hmem : (⟨s.val + 1, hlast⟩ : Fin k) ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
      have := hsmax _ hmem
      simp at this
    · have hs' : s = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
        apply Fin.ext; simp only; have := s.isLt; omega
      rw [hs', hP.hLastRight]; exact hx2

end ShellUnion

/-! ## Part 4: The input of the decision table -/

/-- Value of the entries of a layout owned by `t`. -/
noncomputable def segVal {k : ℕ} (v : CakeValuation) (L : Lay k) (t : Fin k) : ℝ :=
  (L.map fun p => if Lay.owns t p then v.val p.1.toSet else 0).sum

lemma segVal_append {k : ℕ} (v : CakeValuation) (L₁ L₂ : Lay k) (t : Fin k) :
    segVal v (L₁ ++ L₂) t = segVal v L₁ t + segVal v L₂ t := by
  unfold segVal; rw [List.map_append, List.sum_append]

lemma segVal_nil {k : ℕ} (v : CakeValuation) (t : Fin k) : segVal v ([] : Lay k) t = 0 := by
  simp [segVal]

lemma segVal_cons {k : ℕ} (v : CakeValuation) (p : CakeSlot × (Fin k ⊕ ℝ)) (L : Lay k)
    (t : Fin k) :
    segVal v (p :: L) t = (if Lay.owns t p then v.val p.1.toSet else 0) + segVal v L t := by
  simp [segVal]

lemma owns_inl {k : ℕ} (t o : Fin k) (S : CakeSlot) :
    Lay.owns t (S, (Sum.inl o : Fin k ⊕ ℝ)) = decide (o = t) := rfl

lemma owns_inr {k : ℕ} (t : Fin k) (S : CakeSlot) (s : ℝ) :
    Lay.owns t (S, (Sum.inr s : Fin k ⊕ ℝ)) = false := rfl

lemma segVal_held {k : ℕ} (v : CakeValuation) (L : List CakeSlot) (s : CakeSlot → ℝ)
    (t : Fin k) : segVal v (L.map fun S => (S, (Sum.inr (s S) : Fin k ⊕ ℝ))) t = 0 := by
  induction L with
  | nil => simp [segVal]
  | cons S rest ih =>
      rw [List.map_cons, segVal_cons, ih, owns_inr]; simp

lemma segVal_owned {k : ℕ} (v : CakeValuation) (L : List CakeSlot) (o t : Fin k) :
    segVal v (L.map fun S => (S, (Sum.inl o : Fin k ⊕ ℝ))) t =
      if o = t then (L.map fun S => v.val S.toSet).sum else 0 := by
  induction L with
  | nil => simp [segVal]
  | cons S rest ih =>
      rw [List.map_cons, segVal_cons, ih, owns_inl]
      by_cases h : o = t <;> simp [h]

lemma segVal_finRange {k : ℕ} (v : CakeValuation) (S : Fin k → CakeSlot) (o : Fin k → Fin k)
    (t : Fin k) :
    segVal v ((List.finRange k).map fun s => (S s, (Sum.inl (o s) : Fin k ⊕ ℝ))) t =
      ∑ s, if o s = t then v.val (S s).toSet else 0 := by
  rw [Fin.sum_univ_def]
  unfold segVal
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  simp [owns_inl]

/-- Shell slots `S s`, owned by `o s`. -/
def shLay {k : ℕ} (S : Fin k → CakeSlot) (o : Fin k → Fin k) : Lay k :=
  (List.finRange k).map fun s => (S s, (Sum.inl (o s) : Fin k ⊕ ℝ))

/-- The input of the `E = ∅` decision table at the last scale: the layout that Step 1 prepared on
the working slot, the anchor prefix `R` of the depot's anchor host, the optional calibrated reserve
`C`, and the recorded readings of the pieces in their audiences. -/
structure EncFineDecisionInput (n K k : ℕ) where
  /-- Base pieces other than the shell slots, the anchor host, the backups and the hosts. -/
  core : List (CakeSlot × Fin k)
  /-- Shell order: shell slot `s` belongs to title `ord s`, and the depot is `ord 0`. -/
  ord : Fin k ≃ Fin k
  /-- The depot. -/
  d : Fin k
  shell : CakeSlot
  sh : Fin k → CakeSlot
  anchorHost : CakeSlot
  /-- The anchor prefix of the anchor host, marked by the audit (Section F.5, (F.2)). -/
  R : CakeSlot
  /-- Home backups. -/
  bk : Fin k → CakeSlot
  /-- The two exchange hosts at the depot: `rest₁ ∪ X` and `rest₂ ∪ Y`. -/
  rest₁ : List CakeSlot
  X : CakeSlot
  rest₂ : List CakeSlot
  Y : CakeSlot
  /-- The calibrated reserve, if any. -/
  C_opt : Option CakeSlot
  /-- The entrance matching. -/
  M₁ : Fin k ≃ Fin k
  /-- The row whose mark ended the anchor. -/
  u : Fin k
  /-- Recorded table `A_mod + σ(grant)` of the prepared layout on the open edges. -/
  A₁ : Fin k → Fin k → ℝ
  /-- Recorded readings of the shell slots at their titles' readers. -/
  shVal : Fin k → Fin k → ℝ
  /-- Recorded readings of the backups at the readers of their titles and of the depot. -/
  bkVal : Fin k → Fin k → ℝ
  /-- Recorded readings of the host parts, the reserve and the anchor in every row. -/
  r₁Val : Fin k → ℝ
  xVal : Fin k → ℝ
  r₂Val : Fin k → ℝ
  yVal : Fin k → ℝ
  cVal : Fin k → ℝ
  RVal : Fin k → ℝ

namespace EncFineDecisionInput

variable {n K k : ℕ} (I : EncFineDecisionInput n K k)

/-- The exchange hosts in the format of `OracleLastStep2` (the bases are kept elsewhere). -/
def hosts : OracleLastStep2.ExchangeHosts k :=
  ⟨fun _ => [], I.bk, I.d, I.rest₁, I.X, I.rest₂, I.Y⟩

/-- The arm signal `z_a = σ_a(Y) - σ_a(X)`. -/
noncomputable def z (a : Fin k) : ℝ := I.yVal a - I.xVal a

/-- The recorded entrance shortfall `D_a`. -/
noncomputable def D {n' K' : ℕ} (inp : EnclosedLevelInput n' K' k) (a : Fin k) : ℝ :=
  inp.G.rowShortfall I.A₁ I.M₁ a

def coreLay : Lay k := I.core.map fun p => (p.1, (Sum.inl p.2 : Fin k ⊕ ℝ))

/-- Backups and the two hosts, owned according to `own`. -/
def hostLay (own : Fin k ⊕ Fin 4 → Fin k) : Lay k :=
  (List.finRange k).map (fun t => (I.bk t, (Sum.inl (own (.inl t)) : Fin k ⊕ ℝ))) ++
    (I.rest₁.map fun S => (S, (Sum.inl (own (.inr 0)) : Fin k ⊕ ℝ))) ++
    [(I.X, (Sum.inl (own (.inr 1)) : Fin k ⊕ ℝ))] ++
    (I.rest₂.map fun S => (S, (Sum.inl (own (.inr 2)) : Fin k ⊕ ℝ))) ++
    [(I.Y, (Sum.inl (own (.inr 3)) : Fin k ⊕ ℝ))]

/-- The reserve, held with statistic `s`. -/
def cHeld (s : ℝ) : Lay k :=
  match I.C_opt with
  | some C => [(C, Sum.inr s)]
  | none => []

/-- The reserve as a slot list. -/
def cSlots : List CakeSlot :=
  match I.C_opt with
  | some C => [C]
  | none => []

/-- The anchor host minus the anchor, owned by `t`. -/
def ancRest (t : Fin k) : Lay k :=
  (SlotCut.minus I.anchorHost I.R).map fun S => (S, (Sum.inl t : Fin k ⊕ ℝ))

/-- The layout prepared by Step 1: the anchor host and both hosts at the depot, the backups at
home, the reserve held. -/
def layout₀ : Lay k :=
  I.coreLay ++ I.hostLay I.hosts.own₀ ++ shLay I.sh I.ord ++
    [(I.anchorHost, (Sum.inl I.d : Fin k ⊕ ℝ))] ++ I.cHeld 0

/-- Pool slots: the anchor first, then the reserve. -/
def poolSlots : List CakeSlot := I.R :: I.cSlots

/-- The non-pool part of a layout after the withdrawal, with shifted shell slots `G'` and the
hosts owned by `own`. -/
def npLay (own : Fin k ⊕ Fin 4 → Fin k) (G' : Fin k → CakeSlot) : Lay k :=
  I.coreLay ++ I.hostLay own ++ shLay G' I.ord ++ I.ancRest I.d

/-- The withdrawn pool held with statistics `sR` on the anchor and `sC` on the reserve. -/
def poolHeld (sR sC : ℝ) : Lay k := (I.R, (Sum.inr sR : Fin k ⊕ ℝ)) :: I.cHeld sC

/-- The piece values of the movable pieces, in the format of `OracleLastStep2.exchPieceVal`. -/
noncomputable def pieceVal : Fin k → Fin k ⊕ Fin 4 → ℝ :=
  OracleLastStep2.exchPieceVal I.bkVal I.r₁Val I.xVal I.r₂Val I.yVal

/-- The recorded score of the hosts and backups under `own`. -/
noncomputable def hostTbl (own : Fin k ⊕ Fin 4 → Fin k) (a t : Fin k) : ℝ :=
  ∑ i, if own i = t then I.pieceVal a i else 0

end EncFineDecisionInput

open EncFineDecisionInput in
/-- The precondition of the decision table (see the module docstring for the role of each
field). -/
structure EncFineDecisionInput.Valid {n K k : ℕ} (V : Fin n → CakeValuation)
    (inp : EnclosedLevelInput n K k) (I : EncFineDecisionInput n K k) : Prop where
  /-- The prepared layout is a physical partition of the working slot. -/
  phys : Lay.Phys inp.W_slot.toSet I.layout₀
  ord_zero : ∀ hk : 1 ≤ k, I.ord ⟨0, hk⟩ = I.d
  shell_part : ∀ hk : 1 ≤ k, IsConsecutiveShellPartition hk I.shell I.sh
  R_sub : I.R.toSet ⊆ I.anchorHost.toSet
  /-- Recorded readings. -/
  A₁_eq : ∀ a t, (a, t) ∈ inp.G.edges → I.A₁ a t = inp.score V I.layout₀.grantsOf a t
  shVal_eq : ∀ a s, (a, I.ord s) ∈ inp.G.edges → I.shVal a s = inp.mval V a (I.sh s).toSet
  bkVal_eq : ∀ a t, ((a, t) ∈ inp.G.edges ∨ (a, I.d) ∈ inp.G.edges) →
    I.bkVal a t = inp.mval V a (I.bk t).toSet
  r₁_eq : ∀ a, I.r₁Val a = inp.mval V a (slotListSet I.rest₁)
  x_eq : ∀ a, I.xVal a = inp.mval V a I.X.toSet
  r₂_eq : ∀ a, I.r₂Val a = inp.mval V a (slotListSet I.rest₂)
  y_eq : ∀ a, I.yVal a = inp.mval V a I.Y.toSet
  c_eq : ∀ a, I.cVal a = inp.mval V a (slotListSet I.cSlots)
  R_eq : ∀ a, I.RVal a = inp.mval V a I.R.toSet
  M₁_perfect : inp.G.IsPerfectMatching I.M₁
  /-- The anchor covers `K_tax` times every shortfall and every arm difference ((F.2)). -/
  cover_short : ∀ a, I.D inp a ≤ κA k * I.RVal a
  cover_arm : ∀ a, |I.z a| ≤ κA k * I.RVal a
  /-- Either nothing is owed, or the anchor attainer `u` is a signed attainer ((F.2)). -/
  attain : (I.C_opt = none ∧ ∀ a, I.D inp a = 0) ∨
    (0 < |I.z I.u| ∧ κU k * I.RVal I.u ≤ |I.z I.u|)
  /-- The shell slots have room for the boundary shifts of Lemma C.4. -/
  shell_room : ∀ s : Fin k, 1 ≤ s.val → 25 * I.RVal I.u ≤ inp.mval V I.u (I.sh s).toSet
  /-- The reference row values the two arms equally. -/
  ref_arms : I.z inp.r_ref = 0
  /-- The arms are calibrated against the reserve (Lemma C.3). -/
  calib : ∀ C, I.C_opt = some C → ∃ i, 0 < I.cVal i ∧ qC k * I.cVal i ≤ |I.z i|
  /-- Whole slots are interchangeable up to `e_back` in reserve units (Section C.2). -/
  host_bk : ∀ a t, ((a, t) ∈ inp.G.edges ∨ (a, I.d) ∈ inp.G.edges) →
    |I.r₁Val a + I.xVal a - I.bkVal a t| ≤ eB k * I.cVal a ∧
      |I.r₂Val a + I.yVal a - I.bkVal a t| ≤ eB k * I.cVal a
  anchor_bk : ∀ a t, ((a, t) ∈ inp.G.edges ∨ (a, I.d) ∈ inp.G.edges) →
    |inp.mval V a I.anchorHost.toSet - I.bkVal a t| ≤ eB k * I.cVal a
  sh_sh : ∀ a s s', ((a, I.ord s) ∈ inp.G.edges ∨ (a, I.ord s') ∈ inp.G.edges) →
    |inp.mval V a (I.sh s).toSet - inp.mval V a (I.sh s').toSet| ≤ eB k * I.cVal a

/-! ## Part 5: Audience readings -/

section Readings

variable {n K k : ℕ}

/-- Read each slot `S s` once per distinct reader of title `tOf s`. -/
noncomputable def readAud (inp : EnclosedLevelInput n K k) (S : Fin k → CakeSlot)
    (tOf : Fin k → Fin k) : RWTree n (Fin k → Fin n → ℝ) :=
  runFin k fun s => evalSlotListOnFinset [S s] ((inp.G.readers (tOf s)).image inp.reader)

/-- Read a slot once per distinct reader of the rows. -/
noncomputable def readAll (inp : EnclosedLevelInput n K k) (S : CakeSlot) : RWTree n (Fin n → ℝ) :=
  evalSlotListOnFinset [S] (Finset.univ.image inp.reader)

/-- Number of distinct readers of title `t`. -/
noncomputable def audCard (inp : EnclosedLevelInput n K k) (t : Fin k) : ℕ :=
  ((inp.G.readers t).image inp.reader).card

lemma readAud_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (S : Fin k → CakeSlot) (tOf : Fin k → Fin k) :
    RWTree.Spec V (fun f => ∀ s a, (a, tOf s) ∈ inp.G.edges →
        f s (inp.reader a) = inp.mval V a (S s).toSet)
      (∑ s, audCard inp (tOf s)) (readAud inp S tOf) := by
  have h := spec_runFin (V := V) k
    (fun s fn => ∀ a, (a, tOf s) ∈ inp.G.edges → fn (inp.reader a) = inp.mval V a (S s).toSet)
    (fun s => audCard inp (tOf s))
    (fun s => evalSlotListOnFinset [S s] ((inp.G.readers (tOf s)).image inp.reader))
    (fun s => by
      have h1 := evalSlotListOnFinset_spec V [S s] ((inp.G.readers (tOf s)).image inp.reader)
      simp only [List.length_singleton, one_mul] at h1
      refine h1.mono_post fun fn hfn a ha => ?_
      have hmem : inp.reader a ∈ (inp.G.readers (tOf s)).image inp.reader :=
        Finset.mem_image.mpr ⟨a, BipOpenGraph.mem_readers.mpr ha, rfl⟩
      rw [hfn _ hmem]
      simp [EnclosedLevelInput.mval])
  exact h

lemma readAll_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (S : CakeSlot) :
    RWTree.Spec V (fun f => ∀ a, f (inp.reader a) = inp.mval V a S.toSet)
      k (readAll inp S) := by
  have h1 := evalSlotListOnFinset_spec V [S] (Finset.univ.image inp.reader)
  simp only [List.length_singleton, one_mul] at h1
  refine (h1.mono_post fun fn hfn a => ?_).mono_budget ?_
  · rw [hfn _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)]
    simp [EnclosedLevelInput.mval]
  · exact Finset.card_image_le.trans (by simp)

/-- A title whose readers lie in one class has at most one distinct reader. -/
lemma audCard_le_one_of_private (inp : EnclosedLevelInput n K k) {t : Fin k}
    (ht : inp.IsPrivateTitle t) : audCard inp t ≤ 1 := by
  unfold audCard
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have := ht a b (BipOpenGraph.mem_readers.mp ha) (BipOpenGraph.mem_readers.mp hb)
  simp [EnclosedLevelInput.reader, this]

/-- The incidences at a public title are active. -/
lemma audCard_le_active (inp : EnclosedLevelInput n K k) {t : Fin k}
    (ht : ¬ inp.IsPrivateTitle t) :
    audCard inp t ≤ (inp.activeEdges.filter fun e => e.2 = t).card := by
  classical
  unfold audCard
  refine Finset.card_image_le.trans ?_
  refine Finset.card_le_card_of_injOn (fun a => (a, t)) ?_ ?_
  · intro a ha
    have hat := BipOpenGraph.mem_readers.mp ha
    simp only [Finset.coe_filter, EnclosedLevelInput.activeEdges]
    refine ⟨Finset.mem_filter.mpr ⟨hat, ht⟩, ?_⟩
    simp
  · intro a _ b _ h
    exact (Prod.mk.inj h).1

/-- **The audience bound.** Reading one piece per title at its distinct readers costs at most
`k + |active edges|` queries. -/
lemma sum_audCard_le (inp : EnclosedLevelInput n K k) :
    ∑ t, audCard inp t ≤ k + inp.activeEdges.card := by
  classical
  have h1 : ∀ t, audCard inp t ≤ 1 + (inp.activeEdges.filter fun e => e.2 = t).card := by
    intro t
    by_cases ht : inp.IsPrivateTitle t
    · have := audCard_le_one_of_private inp ht; omega
    · have := audCard_le_active inp ht; omega
  have h2 : ∑ t : Fin k, (inp.activeEdges.filter fun e => e.2 = t).card =
      inp.activeEdges.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨e.2, h, rfl⟩⟩
    · intro t₁ _ t₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
  calc ∑ t, audCard inp t ≤ ∑ t : Fin k, (1 + (inp.activeEdges.filter fun e => e.2 = t).card) :=
        Finset.sum_le_sum fun t _ => h1 t
    _ = k + inp.activeEdges.card := by rw [Finset.sum_add_distrib, h2]; simp

lemma sum_audCard_comp_le (inp : EnclosedLevelInput n K k) (σ : Fin k ≃ Fin k) :
    ∑ s, audCard inp (σ s) ≤ k + inp.activeEdges.card := by
  rw [Equiv.sum_comp σ (audCard inp)]
  exact sum_audCard_le inp

lemma sum_image_readers_le (inp : EnclosedLevelInput n K k) :
    ∑ t, ((inp.G.readers t).image inp.reader).card ≤ k + inp.activeEdges.card :=
  sum_audCard_le inp

end Readings

/-! ## Part 6: The protocol -/

section Protocol

variable {n K k : ℕ}

/-- Entrance bank with unit normalizers, so that `normVal = val` (rows read in their modeled
measures). -/
def bankOf (inp : EnclosedLevelInput n K k) : EntranceBank n (Fin k) :=
  ⟨inp.W_slot, inp.reader, fun _ => 1, fun _ => one_pos⟩

/-- The degree-halving choice of a signed exchange on the table `T` with signal `y` of range
`g` (as in `OracleLastStep2.FundedInput.ExchChoice`). -/
def ExchChoiceP (G : BipOpenGraph (Fin k) (Fin k)) (hM : G.perfectMatchings.Nonempty)
    (T : Fin k → Fin k → ℝ) (g : ℝ) (y : Fin k → ℝ) (j l : Fin k) (y' : Fin k → ℝ)
    (S : Finset (Fin k)) : Prop :=
  (y' = y ∨ y' = -y) ∧ l ≠ j ∧ S.Nonempty ∧ S ⊆ G.readers j ∧
  2 * (G.filterEdges (fun e => ¬ (e.2 = j ∧ e.1 ∈ S))).titleDeg j ≤ G.titleDeg j ∧
  ∀ (κ ε : ℝ) (E : Fin k → Fin k → ℝ), 1 / 2 ≤ κ → ε ≤ g / (8 * (k : ℝ)) →
    (∀ M ∈ G.perfectMatchings, ∀ M' ∈ G.perfectMatchings,
      |BipOpenGraph.matchingScore E M - BipOpenGraph.matchingScore E M'| ≤ ε) →
    ∀ u ∈ S, G.HasForcingLossAtLeast hM (LastScale.exchTable T y' κ j l E) (g / (10 * (k : ℝ)))
      u j

/-- The grants and the tail of a payment as a layout. -/
def payLay (grs : Fin k → List CakeSlot) (tail : CakeSlot) : Lay k :=
  ((List.finRange k).flatMap fun t => (grs t).map fun S => (S, (Sum.inl t : Fin k ⊕ ℝ))) ++
    [(tail, (Sum.inr 0 : Fin k ⊕ ℝ))]

/-- An account with zero refunds on the held part of a layout. -/
def acctOf (L : Lay k) (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) :
    EnclosedAccount k :=
  ⟨L.grantsOf, L.heldOf fun _ => 0, G, M⟩

namespace EncFineDecisionInput

variable (inp : EnclosedLevelInput n K k) (I : EncFineDecisionInput n K k)

/-- The paying bank `run :: other`, with the larger part in the attainer's measure first. -/
noncomputable def payPool : CakeSlot × List CakeSlot :=
  match I.C_opt with
  | some C => if I.cVal I.u ≤ I.RVal I.u then (I.R, [C]) else (C, [I.R])
  | none => (I.R, [])

/-- Recorded table after the withdrawal, from the recorded old shell values and the new shell
readings `shNew`. -/
noncomputable def A₂ (shNew : Fin k → Fin k → ℝ) (a t : Fin k) : ℝ :=
  I.A₁ a t - ((if t = I.d then I.RVal a else 0) + (I.shVal a (I.ord.symm t) - shNew a (I.ord.symm t)))

/-- Pool values `B_a = R_a + c_a`. -/
noncomputable def B (a : Fin k) : ℝ := I.RVal a + I.cVal a

/-- The saved account after the withdrawal, with a held layout `held` of the pool. -/
def savedAcct (G' : Fin k → CakeSlot) (held : Lay k) : EnclosedAccount k :=
  acctOf (I.npLay I.hosts.own₀ G' ++ held) inp.G I.M₁

/-- A held layout of the pool that marks the slots of `piece` with statistic `1`. -/
def pieceHeld (piece : List CakeSlot) : Lay k :=
  (piece.map fun S => (S, (Sum.inr 1 : Fin k ⊕ ℝ))) ++
    ((SlotCut.complement I.poolSlots piece).map fun S => (S, (Sum.inr 0 : Fin k ⊕ ℝ)))

/-- The pool-normalized form of a table. -/
noncomputable def normTbl (A : Fin k → Fin k → ℝ) : Fin k → Fin k → ℝ := fun a t => A a t / I.B a

/-- The arm signal in pool units. -/
noncomputable def ySig : Fin k → ℝ := fun a => I.z a / I.B a

/-- Owners of the installed exchange for the orientation `y'` (`+y'` at `j`, `-y'` at `l`). -/
noncomputable def exchOwn (j l : Fin k) (y' : Fin k → ℝ) : Fin k ⊕ Fin 4 → Fin k :=
  if y' = I.ySig then I.hosts.own₁ j l else I.hosts.own₁ l j

/-- Recorded table after installing the hosts with owners `own`. -/
noncomputable def exchAbs (shNew : Fin k → Fin k → ℝ) (own : Fin k ⊕ Fin 4 → Fin k) :
    Fin k → Fin k → ℝ :=
  fun a t => I.A₂ shNew a t + (I.hostTbl own a t - I.hostTbl I.hosts.own₀ a t)

/-- A maximum-weight matching. -/
noncomputable def optM (G : BipOpenGraph (Fin k) (Fin k)) (hMne : G.perfectMatchings.Nonempty)
    (A : Fin k → Fin k → ℝ) : Fin k ≃ Fin k :=
  Classical.choose (G.exists_max_matching hMne A)

/-- Pay for the low readers `S` of `j` after installing the exchange with owners `own`. -/
noncomputable def exchPay (hk : 0 < k) (G' : Fin k → CakeSlot) (j : Fin k) (S : Finset (Fin k))
    (own : Fin k ⊕ Fin 4 → Fin k) (Aabs : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (p : Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  (payClosedComparisonsSlot hk inp.reader (I.payPool).1 (I.payPool).2 I.B
      (max (I.RVal I.u) (I.cVal I.u)) inp.G p I.u (Equiv.refl _)
      (gE k / (10 * (k : ℝ)) / k) (u_cont_tol TK.T_trial K k inp.j)).map fun out =>
    match out with
    | .verified grs tail ogv _ =>
        EnclosedLevelOutcome.continued (I.npLay own G' ++ payLay grs tail).grantsOf tail
          (inp.G.filterEdges fun e => ¬ (e.2 = j ∧ e.1 ∈ S)) M (fun a b => Aabs a b + ogv a b)
    | .discrepant piece _ i₁ i₂ =>
        EnclosedLevelOutcome.earlyDivision (I.savedAcct inp G' (I.pieceHeld piece))
          (.measured i₁ i₂)

/-- Pay for the edges outside the disconnected surviving graph `Gs` and divide. -/
noncomputable def graphPay (hk : 0 < k) (G' : Fin k → CakeSlot)
    (Gs : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (p : Fin k → ℝ) (hh : ℝ) :
    RWTree n (EnclosedLevelOutcome k) :=
  (payClosedComparisonsSlot hk inp.reader (I.payPool).1 (I.payPool).2 I.B
      (max (I.RVal I.u) (I.cVal I.u)) inp.G p I.u (Equiv.refl _) hh
      (a_tol TK.A_trial k inp.j / k)).map fun out =>
    match out with
    | .verified grs tail _ _ =>
        EnclosedLevelOutcome.earlyDivision
          (acctOf (I.npLay I.hosts.own₀ G' ++ payLay grs tail) Gs M) .graph
    | .discrepant piece _ i₁ i₂ =>
        EnclosedLevelOutcome.earlyDivision (I.savedAcct inp G' (I.pieceHeld piece))
          (.measured i₁ i₂)

/-- The signed exchange at `j, l` in orientation `y'`, paying for the low readers `S`. -/
noncomputable def exchBranch (hk : 0 < k) (hMne : inp.G.perfectMatchings.Nonempty)
    (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) (j l : Fin k) (y' : Fin k → ℝ)
    (S : Finset (Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  I.exchPay inp hk G' j S (I.exchOwn j l y') (I.exchAbs shNew (I.exchOwn j l y'))
    (optM inp.G hMne (I.normTbl (I.exchAbs shNew (I.exchOwn j l y'))))
    (inp.G.minSubsidy (raisedTable (I.normTbl (I.exchAbs shNew (I.exchOwn j l y')))
      (S.image fun s => (s, j)) (gE k / (10 * (k : ℝ))))
      (optM inp.G hMne (I.normTbl (I.exchAbs shNew (I.exchOwn j l y')))))

open Classical in
/-- Pay for the pruned edges of baseline forcing loss at least `ζ = g/(100k²)` and divide. -/
noncomputable def graphBranch (hk : 0 < k) (hMne : inp.G.perfectMatchings.Nonempty)
    (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) : RWTree n (EnclosedLevelOutcome k) :=
  I.graphPay inp hk G'
    (LastScale.survivingGraph inp.G hMne (I.normTbl (I.A₂ shNew)) (gE k / (100 * (k : ℝ) ^ 2)))
    (optM inp.G hMne (I.normTbl (I.A₂ shNew)))
    (inp.G.minSubsidy (raisedTable (I.normTbl (I.A₂ shNew))
      (inp.G.edges.filter fun e => inp.G.HasForcingLossAtLeast hMne (I.normTbl (I.A₂ shNew))
        (gE k / (100 * (k : ℝ) ^ 2)) e.1 e.2) (gE k / (100 * (k : ℝ) ^ 2)))
      (optM inp.G hMne (I.normTbl (I.A₂ shNew))))
    (gE k / (100 * (k : ℝ) ^ 2) / k)

open Classical in
/-- **The exchange stage** on the withdrawn pool. If the graph surviving the omission of edges of
baseline forcing loss at least `ζ = g/(100k²)` is disconnected, pay for the omitted edges and
divide. Otherwise install the signed exchange of `funded_exchange_degree_halving` and pay for the
low readers of `j`. A failed payment gives a measured division on the saved account. -/
noncomputable def exchStage (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 0 < k then
    if hMne : inp.G.perfectMatchings.Nonempty then
      if (LastScale.survivingGraph inp.G hMne (I.normTbl (I.A₂ shNew))
          (gE k / (100 * (k : ℝ) ^ 2))).toSimpleGraph.Connected then
        if hex : ∃ (jl : Fin k × Fin k) (y' : Fin k → ℝ) (S : Finset (Fin k)),
            ExchChoiceP inp.G hMne (I.normTbl (I.A₂ shNew)) (gE k) I.ySig jl.1 jl.2 y' S then
          I.exchBranch inp hk hMne G' shNew (Classical.choose hex).1 (Classical.choose hex).2
            (Classical.choose (Classical.choose_spec hex))
            (Classical.choose (Classical.choose_spec (Classical.choose_spec hex)))
        else .pure (.completed (I.npLay I.hosts.own₀ G').grantsOf I.M₁)
      else I.graphBranch inp hk hMne G' shNew
    else .pure (.completed (I.npLay I.hosts.own₀ G').grantsOf I.M₁)
  else .pure (.completed I.layout₀.grantsOf I.M₁)

open Classical in
/-- **After a successful withdrawal**: resolve null rows, test the reserve share, and run the
exchange stage. -/
noncomputable def postStage (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) :
    RWTree n (EnclosedLevelOutcome k) :=
  if ∃ a, I.B a = 0 then
    .pure (.earlyDivision (I.savedAcct inp G' (I.poolHeld 0 0)) .null)
  else if hsh : ∃ a b, ωS k ≤ |I.cVal a / I.B a - I.cVal b / I.B b| then
    .pure (.earlyDivision (I.savedAcct inp G' (I.poolHeld 0 1))
      (.measured (Classical.choose hsh) (Classical.choose (Classical.choose_spec hsh))))
  else I.exchStage inp G' shNew

/-- The data of Lemma A.2 that the protocol needs: refund rates on the combined bank, the
residual `Δ`, and the two destination titles. -/
def A2Good (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) (Rv Qv cv : Fin k → ℝ)
    (θ : ℝ) (res : TwoCropsRefundResult (Fin k)) : Prop :=
  (∀ l, 0 ≤ res.refundRate l) ∧
  1 - ∑ l, res.refundRate l = res.Delta ∧
  θ / 2 ≤ res.Delta ∧ res.Delta ≤ 1 ∧
  (∀ (A_moved : Fin k → Fin k → ℝ),
    let netChange : Fin k → Fin k → ℝ := fun i l =>
      res.refundRate l * (cv i + Rv i + Qv i) -
        ((if l = res.titleR then Rv i else 0) + (if l = res.titleQ then Qv i else 0))
    (∀ i, netChange i (M i) = 0) ∧ (∀ i l, netChange i l ≤ 0) ∧
    (∀ i l, cv i + Rv i + Qv i = 0 → netChange i l = 0) ∧
    (∀ i, G.rowShortfall (fun i' l' => A_moved i' l' + netChange i' l') M i ≤
      G.rowShortfall A_moved M i))

/-- The held bank of the two-crop account: the anchor, the crop `Q` and the reserve. -/
def a2Held (Q : CakeSlot) (sR sQ : ℝ) : Lay k :=
  [(I.R, (Sum.inr sR : Fin k ⊕ ℝ)), (Q, (Sum.inr sQ : Fin k ⊕ ℝ))] ++ I.cHeld 0

/-- The shell after moving `sh tf` (minus the crop `Q`) to `tQ` and the shell slot of `tQ` to
`ord tf`. -/
def a2Shell (tf : Fin k) (Q : CakeSlot) (tQ : Fin k) : Lay k :=
  (List.finRange k).flatMap fun s =>
    if s = tf then (SlotCut.minus (I.sh s) Q).map fun S => (S, (Sum.inl tQ : Fin k ⊕ ℝ))
    else [(I.sh s, (Sum.inl (if s = I.ord.symm tQ then I.ord tf else I.ord s) : Fin k ⊕ ℝ))]

/-- Owners after moving the backup of `tR` to the depot. -/
def a2Own (tR : Fin k) : Fin k ⊕ Fin 4 → Fin k
  | .inl t => if t = tR then I.d else t
  | .inr _ => I.d

/-- The two-crop layout of Lemma A.2: the anchor host moved to `tR`, the shell slot of the crop
moved to `tQ`, both crops withdrawn and held with the reserve. -/
def a2Lay (tf : Fin k) (Q : CakeSlot) (tR tQ : Fin k) (sR sQ : ℝ) : Lay k :=
  I.coreLay ++ I.hostLay (I.a2Own tR) ++ I.a2Shell tf Q tQ ++ I.ancRest tR ++ I.a2Held Q sR sQ

open Classical in
/-- **After a failed withdrawal** (Lemma A.2): refund the two crops on `C ⊔ R ⊔ Q` and return the
null or measured division. -/
noncomputable def a2Outcome (tf : Fin k) (Q : CakeSlot) (Qv : Fin k → ℝ) :
    EnclosedLevelOutcome k :=
  if hres : ∃ res, A2Good inp.G I.M₁ I.RVal Qv I.cVal (θc k) res then
    let res := Classical.choose hres
    let D : Fin k → ℝ := fun a => I.cVal a + I.RVal a + Qv a
    let mk : ℝ → ℝ → EnclosedAccount k := fun sR sQ =>
      ⟨(I.a2Lay tf Q res.titleR res.titleQ sR sQ).grantsOf,
        (I.a2Lay tf Q res.titleR res.titleQ sR sQ).heldOf res.refundRate, inp.G, I.M₁⟩
    if ∃ a, D a = 0 then .earlyDivision (mk 0 0) .null
    else if hR : ∃ a b, θc k / 16 ≤ |I.RVal a / D a - I.RVal b / D b| then
      .earlyDivision (mk 1 0)
        (.measured (Classical.choose hR) (Classical.choose (Classical.choose_spec hR)))
    else if hQ : ∃ a b, θc k / 16 ≤ |Qv a / D a - Qv b / D b| then
      .earlyDivision (mk 0 1)
        (.measured (Classical.choose hQ) (Classical.choose (Classical.choose_spec hQ)))
    else .completed I.layout₀.grantsOf I.M₁
  else .completed I.layout₀.grantsOf I.M₁

end EncFineDecisionInput

open Classical in
/-- **The `E = ∅` decision table at the last scale (Lemma C.5, Section F.5).**
* Nothing owed and no reserve: complete the prepared layout.
* Otherwise withdraw the anchor by shifting the shell boundaries (Lemma C.4).
  * A failed shift refunds the two crops (Lemma A.2) and divides.
  * After a successful shift, read the shifted shell slots in their audiences, resolve null rows,
    test the reserve share, and run the exchange stage. -/
noncomputable def runEncFineDecision {n K k : ℕ} (inp : EnclosedLevelInput n K k)
    (I : EncFineDecisionInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  if I.C_opt = none ∧ ∀ a, I.D inp a = 0 then
    .pure (.completed I.layout₀.grantsOf I.M₁)
  else if hk : 1 ≤ k then
    if hP : IsConsecutiveShellPartition hk I.shell I.sh then
      (withdrawAnchorMemo hk (bankOf inp) inp.G I.ord I.shell I.sh hP I.u I.RVal I.cVal
          (θc k)).bind fun res =>
        match res with
        | .failed t Q _ _ =>
            (readAll inp Q).map fun qf => I.a2Outcome inp t Q (fun a => qf (inp.reader a))
        | .passed G' =>
            (readAud inp G' I.ord).bind fun nf =>
              I.postStage inp G' (fun a s => nf s (inp.reader a))
    else .pure (.completed I.layout₀.grantsOf I.M₁)
  else .pure (.completed I.layout₀.grantsOf I.M₁)

end Protocol

/-! ## Part 7: Physical validity of the layouts -/

/-- Pairwise disjoint slots. -/
abbrev PW (L : List CakeSlot) : Prop := L.Pairwise fun S T => Disjoint S.toSet T.toSet

section Physical

variable {k : ℕ}


lemma subset_slotListSet_of_mem {L : List CakeSlot} {S : CakeSlot} (h : S ∈ L) :
    S.toSet ⊆ slotListSet L := by
  intro x hx; simp only [slotListSet, Set.mem_iUnion]; exact ⟨S, h, hx⟩

/-- A slot disjoint from every slot of a list is disjoint from its union. -/
lemma disjoint_slotListSet_of_forall {S : CakeSlot} {L : List CakeSlot}
    (h : ∀ T ∈ L, Disjoint S.toSet T.toSet) : Disjoint S.toSet (slotListSet L) := by
  rw [Set.disjoint_right]
  intro x hx hxS
  simp only [slotListSet, Set.mem_iUnion] at hx
  obtain ⟨T, hT, hxT⟩ := hx
  exact Set.disjoint_left.mp (h T hT) hxS hxT

/-- Pairwise disjointness of a concatenation, through the unions. -/
lemma pw_append_iff {L₁ L₂ : List CakeSlot} :
    PW (L₁ ++ L₂) ↔ PW L₁ ∧ PW L₂ ∧ Disjoint (slotListSet L₁) (slotListSet L₂) := by
  unfold PW
  rw [List.pairwise_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [slotListSet, Set.mem_iUnion] at hx hy
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨T, hT, hxT⟩ := hy
    exact Set.disjoint_left.mp (h3 S hS T hT) hxS hxT
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun S hS T hT =>
      h3.mono (subset_slotListSet_of_mem hS) (subset_slotListSet_of_mem hT)⟩

/-- Replacing a tail by one with the same union and pairwise disjoint slots keeps a pairwise
disjoint list. -/
lemma pw_replace_tail {P P' T T' : List CakeSlot} (h : PW (P ++ T)) (hP : P' = P)
    (hT' : PW T') (hU : slotListSet T' = slotListSet T) : PW (P' ++ T') := by
  subst hP
  obtain ⟨h1, _, h3⟩ := pw_append_iff.mp h
  exact pw_append_iff.mpr ⟨h1, hT', by rw [hU]; exact h3⟩

lemma slotListSet_append_eq {P P' T T' : List CakeSlot} (hP : P' = P)
    (hU : slotListSet T' = slotListSet T) : slotListSet (P' ++ T') = slotListSet (P ++ T) := by
  rw [slotListSet_append, slotListSet_append, hP, hU]

lemma pw_finRange_map {S : Fin k → CakeSlot}
    (h : Pairwise fun s₁ s₂ => Disjoint (S s₁).toSet (S s₂).toSet) :
    PW ((List.finRange k).map S) := by
  unfold PW
  rw [List.pairwise_map]
  exact (List.nodup_finRange k).imp fun hne => h hne

lemma slotListSet_finRange_map (S : Fin k → CakeSlot) :
    slotListSet ((List.finRange k).map S) = ⋃ s, (S s).toSet := by
  ext x
  simp [slotListSet]

lemma slotListSet_finRange_flatMap (F : Fin k → List CakeSlot) :
    slotListSet ((List.finRange k).flatMap F) = ⋃ s, slotListSet (F s) := by
  ext x
  simp only [slotListSet, Set.mem_iUnion, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨S, ⟨s, hS⟩, hx⟩; exact ⟨s, S, hS, hx⟩
  · rintro ⟨s, S, hS, hx⟩; exact ⟨S, ⟨s, hS⟩, hx⟩

lemma pw_finRange_flatMap {F : Fin k → List CakeSlot} (h₁ : ∀ s, PW (F s))
    (h₂ : Pairwise fun s₁ s₂ => Disjoint (slotListSet (F s₁)) (slotListSet (F s₂))) :
    PW ((List.finRange k).flatMap F) := by
  unfold PW at h₁ ⊢
  rw [List.pairwise_flatMap]
  refine ⟨fun s _ => h₁ s, ?_⟩
  refine (List.nodup_finRange k).imp fun {s₁ s₂} hne => ?_
  intro S hS T hT
  exact (h₂ hne).mono (subset_slotListSet_of_mem hS) (subset_slotListSet_of_mem hT)

lemma pw_singleton (S : CakeSlot) : PW [S] := List.pairwise_singleton _ _

namespace EncFineDecisionInput

variable {n K : ℕ} (I : EncFineDecisionInput n K k)

lemma hostLay_slots (own own' : Fin k ⊕ Fin 4 → Fin k) :
    (I.hostLay own).slots = (I.hostLay own').slots := by
  simp [hostLay, Lay.slots, List.map_append, List.map_map, Function.comp_def]

lemma shLay_slots (S : Fin k → CakeSlot) (o : Fin k → Fin k) :
    (shLay S o).slots = (List.finRange k).map S := by
  simp [shLay, Lay.slots, List.map_map, Function.comp_def]

lemma cHeld_slots (s : ℝ) : (I.cHeld s).slots = I.cSlots := by
  unfold cHeld cSlots; cases I.C_opt <;> rfl

lemma ancRest_slots (t : Fin k) : (I.ancRest t).slots = SlotCut.minus I.anchorHost I.R := by
  simp [ancRest, Lay.slots, List.map_map, Function.comp_def]

lemma poolHeld_slots (sR sC : ℝ) : (I.poolHeld sR sC).slots = I.poolSlots := by
  simp only [poolHeld, poolSlots, Lay.slots, List.map_cons]
  rw [← Lay.slots, cHeld_slots]

lemma pieceHeld_slots (piece : List CakeSlot) :
    (I.pieceHeld piece).slots = piece ++ SlotCut.complement I.poolSlots piece := by
  simp [pieceHeld, Lay.slots, List.map_append, List.map_map, Function.comp_def]

lemma a2Held_slots (Q : CakeSlot) (sR sQ : ℝ) :
    (I.a2Held Q sR sQ).slots = [I.R, Q] ++ I.cSlots := by
  simp only [a2Held, Lay.slots_append]
  rw [cHeld_slots]; rfl

lemma a2Shell_slots (tf : Fin k) (Q : CakeSlot) (tQ : Fin k) :
    (I.a2Shell tf Q tQ).slots = (List.finRange k).flatMap fun s =>
      if s = tf then SlotCut.minus (I.sh s) Q else [I.sh s] := by
  unfold a2Shell Lay.slots
  rw [List.map_flatMap]
  congr 1
  funext s
  by_cases hs : s = tf <;> simp [hs, List.map_map, Function.comp_def]

lemma payLay_slots (grs : Fin k → List CakeSlot) (tail : CakeSlot) :
    (payLay grs tail).slots = (List.finRange k).flatMap grs ++ [tail] := by
  unfold payLay Lay.slots
  rw [List.map_append, List.map_flatMap]
  simp [List.map_map, Function.comp_def]

/-- The prepared layout splits into the fixed part (core and hosts) and the movable tail. -/
lemma layout₀_slots :
    I.layout₀.slots = (I.coreLay ++ I.hostLay I.hosts.own₀).slots ++
      ((List.finRange k).map I.sh ++ [I.anchorHost] ++ I.cSlots) := by
  simp only [layout₀, Lay.slots_append, shLay_slots, cHeld_slots, List.append_assoc]
  rfl

/-- The union of the movable tail: shell, anchor host and reserve. -/
def tailSet : Set ℝ := I.shell.toSet ∪ I.anchorHost.toSet ∪ slotListSet I.cSlots

lemma tail₀_set (hk : 1 ≤ k) (hP : IsConsecutiveShellPartition hk I.shell I.sh) :
    slotListSet ((List.finRange k).map I.sh ++ [I.anchorHost] ++ I.cSlots) = I.tailSet := by
  rw [slotListSet_append, slotListSet_append, slotListSet_finRange_map,
    ShellUnion.iUnion_eq hP, slotListSet_singleton]
  rfl

/-- **Rebuilding a layout.** A layout with the fixed part of `layout₀` (under any owners) and a
tail with the same union is physically valid whenever its tail slots are pairwise disjoint. -/
lemma phys_of_tail {W : Set ℝ} (h₀ : Lay.Phys W I.layout₀) (hk : 1 ≤ k)
    (hP : IsConsecutiveShellPartition hk I.shell I.sh) (own : Fin k ⊕ Fin 4 → Fin k)
    (T : Lay k) (hT : PW T.slots) (hU : slotListSet T.slots = I.tailSet) :
    Lay.Phys W (I.coreLay ++ I.hostLay own ++ T) := by
  have hslots : (I.coreLay ++ I.hostLay own).slots = (I.coreLay ++ I.hostLay I.hosts.own₀).slots := by
    rw [Lay.slots_append, Lay.slots_append, hostLay_slots I own I.hosts.own₀]
  have h0 := h₀.pw
  have hc := h₀.cover
  rw [layout₀_slots] at h0 hc
  have hU' : slotListSet T.slots =
      slotListSet ((List.finRange k).map I.sh ++ [I.anchorHost] ++ I.cSlots) := by
    rw [hU, tail₀_set I hk hP]
  refine ⟨?_, ?_⟩
  · rw [Lay.slots_append]
    exact pw_replace_tail h0 hslots hT hU'
  · rw [Lay.slots_append, slotListSet_append_eq hslots hU']
    exact hc

/-- The tail of `layout₀` is pairwise disjoint; its three parts are disjoint. -/
lemma tail₀_facts {W : Set ℝ} (h₀ : Lay.Phys W I.layout₀) :
    (Pairwise fun s₁ s₂ => Disjoint (I.sh s₁).toSet (I.sh s₂).toSet) ∧
    (∀ s, Disjoint (I.sh s).toSet I.anchorHost.toSet) ∧
    (∀ s, Disjoint (I.sh s).toSet (slotListSet I.cSlots)) ∧
    Disjoint I.anchorHost.toSet (slotListSet I.cSlots) ∧
    (PW I.cSlots) := by
  have h0 := h₀.pw
  rw [layout₀_slots] at h0
  obtain ⟨-, htail, -⟩ := pw_append_iff.mp h0
  obtain ⟨h12, h3, hd3⟩ := pw_append_iff.mp htail
  obtain ⟨h1, -, hd12⟩ := pw_append_iff.mp h12
  rw [slotListSet_append] at hd3
  refine ⟨?_, ?_, ?_, ?_, h3⟩
  · intro s₁ s₂ hne
    unfold PW at h1
    rw [List.pairwise_map] at h1
    have hsymm : Std.Symm fun a b : Fin k => Disjoint (I.sh a).toSet (I.sh b).toSet :=
      ⟨fun _ _ h => h.symm⟩
    exact h1.forall (List.mem_finRange s₁) (List.mem_finRange s₂) hne
  · intro s
    rw [slotListSet_singleton] at hd12
    exact hd12.mono_left (subset_slotListSet_of_mem (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩))
  · intro s
    exact (Set.disjoint_union_left.mp hd3).1.mono_left
      (subset_slotListSet_of_mem (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩))
  · have := (Set.disjoint_union_left.mp hd3).2
    rwa [slotListSet_singleton] at this

lemma shell_disj_anchor {W : Set ℝ} (h₀ : Lay.Phys W I.layout₀) (hk : 1 ≤ k)
    (hP : IsConsecutiveShellPartition hk I.shell I.sh) :
    Disjoint I.shell.toSet I.anchorHost.toSet := by
  rw [← ShellUnion.iUnion_eq hP, Set.disjoint_iUnion_left]
  exact (I.tail₀_facts h₀).2.1

lemma shell_disj_C {W : Set ℝ} (h₀ : Lay.Phys W I.layout₀) (hk : 1 ≤ k)
    (hP : IsConsecutiveShellPartition hk I.shell I.sh) :
    Disjoint I.shell.toSet (slotListSet I.cSlots) := by
  rw [← ShellUnion.iUnion_eq hP, Set.disjoint_iUnion_left]
  exact (I.tail₀_facts h₀).2.2.1

/-- The union of `AH \ R`, a pool part with union `R ∪ C`. -/
lemma anc_pool_set (hR : I.R.toSet ⊆ I.anchorHost.toSet) (H : List CakeSlot)
    (hH : slotListSet H = slotListSet I.poolSlots) :
    slotListSet (SlotCut.minus I.anchorHost I.R ++ H) =
      I.anchorHost.toSet ∪ slotListSet I.cSlots := by
  rw [slotListSet_append, SlotCut.minus_set, hH, poolSlots, slotListSet_cons, ← Set.union_assoc,
    Set.sdiff_union_self, Set.union_eq_left.mpr hR]

lemma poolSlots_pw {W : Set ℝ} (h₀ : Lay.Phys W I.layout₀) (hR : I.R.toSet ⊆ I.anchorHost.toSet) :
    PW I.poolSlots := by
  obtain ⟨-, -, -, hAC, hC⟩ := I.tail₀_facts h₀
  refine List.pairwise_cons.mpr ⟨fun T hT => ?_, hC⟩
  exact (hAC.mono_left hR).mono_right (subset_slotListSet_of_mem hT)

/-- Physical validity of every layout after a successful withdrawal: the shifted shell, the
anchor host minus the anchor at the depot, and any partition `H` of the pool `R ∪ C`. -/
lemma phys_post {W : Set ℝ} (h₀ : Lay.Phys W I.layout₀) (hk : 1 ≤ k)
    (hP : IsConsecutiveShellPartition hk I.shell I.sh) (hR : I.R.toSet ⊆ I.anchorHost.toSet)
    {G' : Fin k → CakeSlot} (hG' : IsConsecutiveShellPartition hk I.shell G')
    (own : Fin k ⊕ Fin 4 → Fin k) (H : Lay k) (hH : PW H.slots)
    (hHU : slotListSet H.slots = slotListSet I.poolSlots) :
    Lay.Phys W (I.npLay own G' ++ H) := by
  have hrw : I.npLay own G' ++ H = I.coreLay ++ I.hostLay own ++ (shLay G' I.ord ++ I.ancRest I.d ++ H) := by
    simp [npLay, List.append_assoc]
  rw [hrw]
  have hAH := I.shell_disj_anchor h₀ hk hP
  have hSC := I.shell_disj_C h₀ hk hP
  refine I.phys_of_tail h₀ hk hP own _ ?_ ?_
  · rw [Lay.slots_append, Lay.slots_append, shLay_slots, ancRest_slots]
    refine pw_append_iff.mpr ⟨pw_append_iff.mpr ⟨pw_finRange_map hG'.pairwise_disjoint,
      SlotCut.minus_pw _ _, ?_⟩, hH, ?_⟩
    · rw [slotListSet_finRange_map, ShellUnion.iUnion_eq hG', SlotCut.minus_set]
      exact hAH.mono_right Set.sdiff_subset
    · rw [slotListSet_append, slotListSet_finRange_map, ShellUnion.iUnion_eq hG', hHU,
        SlotCut.minus_set, poolSlots, slotListSet_cons]
      refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact Set.disjoint_union_right.mpr ⟨hAH.mono_right hR, hSC⟩
      · refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact Set.disjoint_sdiff_left
        · exact ((I.tail₀_facts h₀).2.2.2.1).mono_left Set.sdiff_subset
  · rw [Lay.slots_append, Lay.slots_append, shLay_slots, ancRest_slots, List.append_assoc,
      slotListSet_append, slotListSet_finRange_map, ShellUnion.iUnion_eq hG',
      I.anc_pool_set hR _ hHU]
    unfold tailSet
    rw [Set.union_assoc]

end EncFineDecisionInput

end Physical

/-! ## Part 8: Values of the layouts -/

section Values

variable {n K k : ℕ}

lemma score_eq_segVal (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) {W : Set ℝ}
    {L : Lay k} (hL : Lay.Phys W L) (a t : Fin k) :
    inp.score V L.grantsOf a t = inp.A_mod a t + segVal (V (inp.reader a)) L t := by
  unfold EnclosedLevelInput.score EnclosedLevelInput.mval
  rw [Lay.val_grantsOf _ hL.pw]
  rfl

lemma val_slotListSet_of_pw (v : CakeValuation) {L : List CakeSlot} (h : PW L) :
    v.val (slotListSet L) = (L.map fun S => v.val S.toSet).sum :=
  val_slotListSet_eq_sum v L h

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

/-- True values of the movable pieces. -/
noncomputable def truePV (v : CakeValuation) : Fin k ⊕ Fin 4 → ℝ
  | .inl t => v.val (I.bk t).toSet
  | .inr i => ![(I.rest₁.map fun S => v.val S.toSet).sum, v.val I.X.toSet,
      (I.rest₂.map fun S => v.val S.toSet).sum, v.val I.Y.toSet] i

lemma segVal_hostLay (v : CakeValuation) (own : Fin k ⊕ Fin 4 → Fin k) (t : Fin k) :
    segVal v (I.hostLay own) t = ∑ i, if own i = t then I.truePV v i else 0 := by
  unfold hostLay
  rw [segVal_append, segVal_append, segVal_append, segVal_append, segVal_finRange,
    segVal_owned, segVal_owned, segVal_cons, segVal_cons, segVal_nil,
    owns_inl, owns_inl, Fintype.sum_sum_type, Fin.sum_univ_four]
  simp only [truePV, decide_eq_true_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  split_ifs <;> simp <;> ring

lemma segVal_shLay_ord (v : CakeValuation) (S : Fin k → CakeSlot) (t : Fin k) :
    segVal v (shLay S I.ord) t = v.val (S (I.ord.symm t)).toSet := by
  unfold shLay
  rw [segVal_finRange]
  rw [Finset.sum_eq_single (I.ord.symm t)]
  · simp
  · intro s _ hs
    have : I.ord s ≠ t := fun h => hs (by rw [← h]; simp)
    simp [this]
  · simp

lemma segVal_cHeld (v : CakeValuation) (s : ℝ) (t : Fin k) : segVal v (I.cHeld s) t = 0 := by
  unfold cHeld
  cases I.C_opt with
  | none => exact segVal_nil v t
  | some C => rw [segVal_cons, segVal_nil, owns_inr]; simp

lemma segVal_poolHeld (v : CakeValuation) (sR sC : ℝ) (t : Fin k) :
    segVal v (I.poolHeld sR sC) t = 0 := by
  unfold poolHeld
  rw [segVal_cons, segVal_cHeld, owns_inr]; simp

lemma segVal_pieceHeld (v : CakeValuation) (piece : List CakeSlot) (t : Fin k) :
    segVal v (I.pieceHeld piece) t = 0 := by
  unfold pieceHeld
  rw [segVal_append, segVal_held v piece (fun _ => 1) t,
    segVal_held v _ (fun _ => 0) t]; simp

lemma segVal_a2Held (v : CakeValuation) (Q : CakeSlot) (sR sQ : ℝ) (t : Fin k) :
    segVal v (I.a2Held Q sR sQ) t = 0 := by
  unfold a2Held
  rw [segVal_append, segVal_cons, segVal_cons, segVal_nil, segVal_cHeld, owns_inr, owns_inr]
  simp

lemma segVal_ancRest (v : CakeValuation) (hR : I.R.toSet ⊆ I.anchorHost.toSet) (t₀ t : Fin k) :
    segVal v (I.ancRest t₀) t =
      if t₀ = t then v.val I.anchorHost.toSet - v.val I.R.toSet else 0 := by
  unfold ancRest
  rw [segVal_owned]
  split_ifs
  · rw [← val_slotListSet_of_pw v (SlotCut.minus_pw _ _), SlotCut.minus_set]
    have hd : Disjoint (I.anchorHost.toSet \ I.R.toSet) I.R.toSet := Set.disjoint_sdiff_left
    have h := v.val_union_disjoint hd I.R.measurableSet
    rw [Set.sdiff_union_self, Set.union_eq_left.mpr hR] at h
    linarith
  · rfl

lemma segVal_payLay (v : CakeValuation) (grs : Fin k → List CakeSlot) (tail : CakeSlot)
    (t : Fin k) : segVal v (payLay grs tail) t = ((grs t).map fun S => v.val S.toSet).sum := by
  unfold payLay
  rw [segVal_append, segVal_cons, segVal_nil, owns_inr]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  have h : ∀ L : List (Fin k), segVal v (L.flatMap fun t' => (grs t').map fun S =>
      (S, (Sum.inl t' : Fin k ⊕ ℝ))) t =
      (L.map fun t' => if t' = t then ((grs t').map fun S => v.val S.toSet).sum else 0).sum := by
    intro L
    induction L with
    | nil => simp [segVal]
    | cons t' rest ih =>
        rw [List.flatMap_cons, segVal_append, segVal_owned, ih, List.map_cons, List.sum_cons]
  rw [h, ← Fin.sum_univ_def]
  simp

/-- Values of the fixed part are the same in every layout. -/
lemma segVal_layout₀ (v : CakeValuation) (t : Fin k) :
    segVal v I.layout₀ t = segVal v I.coreLay t + segVal v (I.hostLay I.hosts.own₀) t +
      v.val (I.sh (I.ord.symm t)).toSet + (if I.d = t then v.val I.anchorHost.toSet else 0) := by
  unfold layout₀
  rw [segVal_append, segVal_append, segVal_append, segVal_append, segVal_shLay_ord,
    segVal_cHeld, segVal_cons, segVal_nil, owns_inl]
  simp only [decide_eq_true_eq, add_zero]

lemma segVal_npLay (v : CakeValuation) (hR : I.R.toSet ⊆ I.anchorHost.toSet)
    (own : Fin k ⊕ Fin 4 → Fin k) (G' : Fin k → CakeSlot) (t : Fin k) :
    segVal v (I.npLay own G') t = segVal v I.coreLay t + segVal v (I.hostLay own) t +
      v.val (G' (I.ord.symm t)).toSet +
        (if I.d = t then v.val I.anchorHost.toSet - v.val I.R.toSet else 0) := by
  unfold npLay
  rw [segVal_append, segVal_append, segVal_append, segVal_shLay_ord, segVal_ancRest _ _ hR]

/-- Recorded host values agree with the true ones at an open edge whenever every backup stays
home or moves to the depot. -/
lemma hostTbl_eq_true {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hI : I.Valid V inp) (hpw : PW I.rest₁ ∧ PW I.rest₂) (own : Fin k ⊕ Fin 4 → Fin k)
    (hown : ∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d) {a t : Fin k}
    (hat : (a, t) ∈ inp.G.edges) :
    I.hostTbl own a t = ∑ i, if own i = t then I.truePV (V (inp.reader a)) i else 0 := by
  unfold hostTbl
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rcases i with t' | i
    · change I.bkVal a t' = (V (inp.reader a)).val (I.bk t').toSet
      have hor : (a, t') ∈ inp.G.edges ∨ (a, I.d) ∈ inp.G.edges := by
        rcases hown t' with h' | h'
        · left; rw [← h', h]; exact hat
        · right; rw [← h', h]; exact hat
      exact hI.bkVal_eq a t' hor
    · fin_cases i
      · change I.r₁Val a = _
        rw [hI.r₁_eq]; exact val_slotListSet_of_pw _ hpw.1
      · change I.xVal a = _; rw [hI.x_eq]; rfl
      · change I.r₂Val a = _
        rw [hI.r₂_eq]; exact val_slotListSet_of_pw _ hpw.2
      · change I.yVal a = _; rw [hI.y_eq]; rfl
  · rfl

lemma own₀_home (I : EncFineDecisionInput n K k) (t' : Fin k) :
    I.hosts.own₀ (.inl t') = t' ∨ I.hosts.own₀ (.inl t') = I.d := Or.inl rfl

lemma own₁_home (I : EncFineDecisionInput n K k) (j l t' : Fin k) :
    I.hosts.own₁ j l (.inl t') = t' ∨ I.hosts.own₁ j l (.inl t') = I.d := by
  change (if t' = j ∨ t' = l then I.d else t') = t' ∨ (if t' = j ∨ t' = l then I.d else t') = I.d
  split_ifs <;> simp

lemma a2Own_home (I : EncFineDecisionInput n K k) (tR t' : Fin k) :
    I.a2Own tR (.inl t') = t' ∨ I.a2Own tR (.inl t') = I.d := by
  change (if t' = tR then I.d else t') = t' ∨ (if t' = tR then I.d else t') = I.d
  split_ifs <;> simp

end EncFineDecisionInput

end Values

/-! ## Part 9: Accounts with zero refunds, and the tables after the withdrawal -/

section Accounts

variable {n K k : ℕ}

lemma heldOf_mem {L : Lay k} {f : Fin k → ℝ} {e : WeightedSlot (Fin k)} (he : e ∈ L.heldOf f) :
    ∃ p ∈ L, Lay.isHeld p = true ∧ e = ⟨p.1, f, Lay.statOf p⟩ := by
  unfold Lay.heldOf at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  exact ⟨p, (List.mem_filter.mp hp).1, (List.mem_filter.mp hp).2, rfl⟩

lemma wslotRefundVal_heldOf_zero (v : CakeValuation) (L : Lay k) (l : Fin k) :
    wslotRefundVal v (L.heldOf fun _ => 0) l = 0 := by
  unfold wslotRefundVal Lay.heldOf
  rw [List.map_map]
  induction (L.filter Lay.isHeld) with
  | nil => simp
  | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, zero_mul, zero_add]
      exact ih

lemma wslotEffVal_heldOf_zero (v : CakeValuation) {L : Lay k} (hpw : PW L.slots) :
    wslotEffVal v (L.heldOf fun _ => 0) = v.val (slotListSet L.heldSlots) := by
  unfold Lay.heldSlots
  rw [val_slotListSet_of_pw v (Lay.sub_pairwise hpw _)]
  unfold wslotEffVal wslotResidual Lay.heldOf
  simp [List.map_map, Function.comp_def]

lemma wslotStatInt_heldOf_zero (v : CakeValuation) (L : Lay k) :
    wslotStatInt v (L.heldOf fun _ => 0) =
      ((L.filter Lay.isHeld).map fun p => Lay.statOf p * v.val p.1.toSet).sum := by
  unfold wslotStatInt wslotResidual Lay.heldOf
  simp [List.map_map, Function.comp_def]

lemma inv_pow_84_le_one {k : ℕ} (hk : 1 ≤ k) : (N_prec k)⁻¹ ^ c_r_trial ≤ 1 := by
  have h := xp_le_one hk
  unfold xp at h
  exact pow_le_one₀ (inv_nonneg.mpr (by unfold N_prec; positivity)) h

/-- **Accounts with zero refunds.** A physically valid layout whose held slots carry statistics
in `[0, 1]` is a valid account as soon as the pruned edges are guarded and the shortfall fits. -/
theorem acctOf_valid (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k)
    {L : Lay k} (hL : Lay.Phys inp.W_slot.toSet L)
    (hstat : ∀ p ∈ L, Lay.isHeld p = true → 0 ≤ Lay.statOf p ∧ Lay.statOf p ≤ 1)
    {G_div : BipOpenGraph (Fin k) (Fin k)} {M : Fin k ≃ Fin k}
    (hsub : G_div.edges ⊆ inp.G.edges) (hM : G_div.IsPerfectMatching M)
    (hguard : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∉ G_div.edges →
      ∃ w, (a, w) ∈ G_div.edges ∧
        gamma_margin K inp.j * inp.mval V a (slotListSet L.heldSlots) ≤
          inp.score V L.grantsOf a w - inp.score V L.grantsOf a b)
    (hshort : ∀ a, G_div.rowShortfall (inp.score V L.grantsOf) M a ≤
      a_tol TK.A_trial k inp.j / k * inp.mval V a (slotListSet L.heldSlots)) :
    (acctOf L G_div M).Valid V inp := by
  have hE : wslotSet (acctOf L G_div M).E = slotListSet L.heldSlots := by
    change slotListSet ((L.heldOf fun _ => 0).map WeightedSlot.slot) = _
    rw [Lay.heldOf_map_slot]
  have heff : ∀ a, (acctOf L G_div M).effVal V inp a = inp.mval V a (slotListSet L.heldSlots) :=
    fun a => wslotEffVal_heldOf_zero _ hL.pw
  have hscore : (acctOf L G_div M).effScore V inp = inp.score V L.grantsOf := by
    funext a l
    change inp.score V L.grantsOf a l + wslotRefundVal _ (L.heldOf fun _ => 0) l = _
    rw [wslotRefundVal_heldOf_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, hsub, hM, ?_, ?_⟩
  · change SlotCover inp.W_slot L.grantsOf ((L.heldOf fun _ => 0).map WeightedSlot.slot)
    rw [Lay.heldOf_map_slot]
    exact Lay.slotCover hL
  · intro e he l
    obtain ⟨p, -, -, rfl⟩ := heldOf_mem he
    exact le_refl _
  · intro e he
    obtain ⟨p, -, -, rfl⟩ := heldOf_mem he
    unfold wslotResidual
    simp only [Finset.sum_const_zero, sub_zero]
    exact inv_pow_84_le_one hk
  · intro e he
    obtain ⟨p, hp, hheld, rfl⟩ := heldOf_mem he
    exact hstat p hp hheld
  · have : (acctOf L G_div M).refundTitles = ∅ := by
      unfold EnclosedAccount.refundTitles
      rw [Finset.filter_eq_empty_iff]
      rintro l - ⟨e, he, hne⟩
      obtain ⟨p, -, -, rfl⟩ := heldOf_mem he
      exact hne rfl
    rw [this, Finset.card_empty]
    exact Nat.zero_le _
  · intro a b hab hnot
    obtain ⟨w, hw, hlead⟩ := hguard a b hab hnot
    refine ⟨w, hw, ?_⟩
    rw [hE]; exact hlead
  · intro a
    rw [hscore, heff]
    exact hshort a

end Accounts

section PostTables

variable {n K k : ℕ}

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

lemma rest_pw {W : Set ℝ} (h₀ : Lay.Phys W I.layout₀) : PW I.rest₁ ∧ PW I.rest₂ := by
  have h0 := h₀.pw
  unfold layout₀ at h0
  simp only [Lay.slots_append] at h0
  have hh : PW (I.hostLay I.hosts.own₀).slots := by
    have h1 := (pw_append_iff.mp h0).1
    have h2 := (pw_append_iff.mp h1).1
    have h3 := (pw_append_iff.mp h2).1
    exact (pw_append_iff.mp h3).2.1
  unfold hostLay at hh
  simp only [Lay.slots_append] at hh
  have e1 := (pw_append_iff.mp hh).1
  have e2 := (pw_append_iff.mp e1).1
  have e3 := (pw_append_iff.mp e2).1
  refine ⟨?_, ?_⟩
  · have := (pw_append_iff.mp e3).2.1
    simpa [Lay.slots, List.map_map, Function.comp_def] using this
  · have := (pw_append_iff.mp e1).2.1
    simpa [Lay.slots, List.map_map, Function.comp_def] using this

/-- **Scores after the withdrawal.** In a layout with the shifted shell, the anchor withdrawn, the
hosts owned by `own`, and a pool part `H` that is worth `extra t` to title `t`, the score of an
open edge is the recorded post-withdrawal table plus the recorded host move plus `extra`. -/
lemma score_post {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} (hI : I.Valid V inp)
    {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet)
    (own : Fin k ⊕ Fin 4 → Fin k) (hown : ∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d)
    (H : Lay k) (hL : Lay.Phys inp.W_slot.toSet (I.npLay own G' ++ H))
    {a t : Fin k} (hat : (a, t) ∈ inp.G.edges) :
    inp.score V (I.npLay own G' ++ H).grantsOf a t =
      I.A₂ shNew a t + (I.hostTbl own a t - I.hostTbl I.hosts.own₀ a t) +
        segVal (V (inp.reader a)) H t := by
  have hpw := I.rest_pw hI.phys
  rw [score_eq_segVal V inp hL, segVal_append, segVal_npLay _ _ hI.R_sub,
    I.hostTbl_eq_true hI hpw own hown hat, I.hostTbl_eq_true hI hpw _ (I.own₀_home) hat,
    ← I.segVal_hostLay, ← I.segVal_hostLay]
  have h₀ := hI.A₁_eq a t hat
  rw [score_eq_segVal V inp hI.phys, segVal_layout₀] at h₀
  have hot : (a, I.ord (I.ord.symm t)) ∈ inp.G.edges := by simpa using hat
  have hsh := hI.shVal_eq a _ hot
  have hnew := hshNew a _ hot
  have hRv := hI.R_eq a
  unfold A₂
  rw [hsh, hnew, hRv]
  unfold EnclosedLevelInput.mval at *
  by_cases hdt : I.d = t
  · subst hdt; simp only [ite_true] at h₀ ⊢; linarith
  · have htd : ¬ t = I.d := fun h => hdt h.symm
    simp only [hdt, htd, ite_false] at h₀ ⊢; linarith

end EncFineDecisionInput

/-- Normalized values of the bank of `bankOf` are plain values. -/
lemma bankOf_normVal (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (i : Fin k)
    (S : Set ℝ) : (bankOf inp).normVal V i S = inp.mval V i S := by
  unfold EntranceBank.normVal bankOf EnclosedLevelInput.mval
  simp

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

/-- **The withdrawal costs little in every comparison (Lemma C.4).** After a successful shift, the
post-withdrawal table has entrance shortfall at most `t₀ B_a`. -/
lemma post_shortfall {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hI : I.Valid V inp) (hk : 1 ≤ k) {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet)
    (hC4 : ∀ (A : Fin k → Fin k → ℝ) (i : Fin k) (l₁ l₂ : Fin k),
      (i, l₁) ∈ inp.G.edges → (i, l₂) ∈ inp.G.edges →
      |((A i l₁ - anchorShiftNetLoss (bankOf inp) V I.ord hk I.R.toSet I.sh G' i l₁) -
          (A i l₂ - anchorShiftNetLoss (bankOf inp) V I.ord hk I.R.toSet I.sh G' i l₂)) -
        (A i l₁ - A i l₂)| ≤ 12 * θc k * (I.cVal i + (bankOf inp).normVal V i I.R.toSet))
    (a : Fin k) :
    inp.G.rowShortfall (I.A₂ shNew) I.M₁ a ≤ t₀ k * I.B a := by
  have hloss : ∀ l, (a, l) ∈ inp.G.edges →
      anchorShiftNetLoss (bankOf inp) V I.ord hk I.R.toSet I.sh G' a l = I.A₁ a l - I.A₂ shNew a l := by
    intro l hl
    have hot : (a, I.ord (I.ord.symm l)) ∈ inp.G.edges := by simpa using hl
    unfold anchorShiftNetLoss A₂
    rw [bankOf_normVal, bankOf_normVal, bankOf_normVal, hI.ord_zero hk,
      hI.shVal_eq a _ hot, hshNew a _ hot, hI.R_eq a]
    ring
  have hMa := hI.M₁_perfect a
  have hc : 0 ≤ I.cVal a := by rw [hI.c_eq]; exact (V _).val_nonneg _
  have hR : 0 ≤ I.RVal a := by rw [hI.R_eq]; exact (V _).val_nonneg _
  have hD := hI.cover_short a
  have hθ := θc_pos (show 1 ≤ k from hk)
  refine OracleLastStep2.rowShortfall_le_of_forall _ _ a
    (mul_nonneg (t₀_nonneg hk) (add_nonneg hR hc)) fun l hl => ?_
  have h := hC4 I.A₁ a l (I.M₁ a) hl hMa
  rw [hloss l hl, hloss _ hMa, bankOf_normVal, ← hI.R_eq] at h
  have h1 := (abs_le.mp h).2
  have h2 := inp.G.sub_le_rowShortfall I.A₁ I.M₁ hl
  unfold D at hD
  unfold t₀ B
  have h4 : κA k * I.RVal a ≤ κA k * (I.RVal a + I.cVal a) :=
    mul_le_mul_of_nonneg_left (by linarith) (κA_pos hk).le
  have h5 : (κA k + 12 * θc k) * (I.RVal a + I.cVal a) =
      κA k * (I.RVal a + I.cVal a) + 12 * θc k * (I.cVal a + I.RVal a) := by ring
  linarith

end EncFineDecisionInput

end PostTables

/-! ## Part 10: Tolerances, the paying bank and the layouts of a payment -/

section Tolerances

variable {n K k : ℕ}

lemma embedToPhase_titleDeg' {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) (l : Fin u) :
    (embedToPhase inPB inPT G).titleDeg (inPT l) = G.titleDeg l := by
  unfold BipOpenGraph.titleDeg
  rw [← Finset.card_map inPB]
  congr 1
  ext i
  simp only [BipOpenGraph.mem_readers, Finset.mem_map, embedToPhase]
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    simp only [Function.Embedding.coe_prodMap, Prod.map_apply, Prod.mk.injEq] at heq
    obtain ⟨rfl, hb⟩ := heq
    rw [inPT.injective hb] at hab
    exact ⟨a, by simpa using hab, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(a, l), by simpa using ha, rfl⟩

/-- `8^{H+1} ≤ 16 k` above the population cutoff. -/
lemma eight_pow_le {inp : EnclosedLevelInput n K k} {V : Fin n → CakeValuation} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) :
    (8 : ℝ) ^ (GlobalComplexity.levelsH K + 1) ≤ 16 * k := by
  set H := GlobalComplexity.levelsH K
  have hT := OracleLastEnclosed.scaleT_levelsH_le_of_large hinp.K_cutoff
  have hK := hinp.K_lt
  have h1 : (8 : ℝ) ^ H ≤ (GlobalComplexity.scaleT H : ℝ) := by
    unfold GlobalComplexity.scaleT
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) H
  have h2 : (GlobalComplexity.scaleT H : ℝ) ≤ K := by exact_mod_cast hT
  have h3 : (K : ℝ) ≤ 2 * k := by exact_mod_cast hK.le
  rw [pow_succ]
  nlinarith

lemma a_tol_div_ge {inp : EnclosedLevelInput n K k} {V : Fin n → CakeValuation} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) :
    xp k ^ 22 ≤ a_tol TK.A_trial k inp.j / k := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have h8 := eight_pow_le hinp
  have hx := xp_pos hk1
  have hkx := k_mul_xp hk1
  rw [hj]
  unfold a_tol TK.A_trial
  have hxe : (N_prec k)⁻¹ = xp k := rfl
  rw [hxe, inv_pow]
  have h8pos : (0 : ℝ) < 8 ^ (GlobalComplexity.levelsH K + 1) := by positivity
  rw [le_div_iff₀ hkR, ← div_eq_inv_mul, le_div_iff₀ h8pos]
  have e : xp k ^ 22 = xp k ^ 20 * xp k ^ 2 := by rw [← pow_add]
  rw [e]
  have hx20 : 0 < xp k ^ 20 := pow_pos hx 20
  have hsq : xp k ^ 2 * k * (16 * k) ≤ 1 := by
    have : xp k ^ 2 * k * (16 * k) = 16 * ((k : ℝ) * xp k) ^ 2 := by ring
    rw [this, hkx]; norm_num
  calc xp k ^ 20 * xp k ^ 2 * k * 8 ^ (GlobalComplexity.levelsH K + 1)
      ≤ xp k ^ 20 * xp k ^ 2 * k * (16 * k) := by
        apply mul_le_mul_of_nonneg_left h8; positivity
    _ = xp k ^ 20 * (xp k ^ 2 * k * (16 * k)) := by ring
    _ ≤ xp k ^ 20 * 1 := mul_le_mul_of_nonneg_left hsq hx20.le
    _ = xp k ^ 20 := mul_one _

lemma a_tol_div_le_one {inp : EnclosedLevelInput n K k} {V : Fin n → CakeValuation} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) : a_tol TK.A_trial k inp.j / k ≤ 1 := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hx := xp_le_one hk1
  have hx0 := (xp_pos hk1).le
  unfold a_tol
  have hxe : (N_prec k)⁻¹ = xp k := rfl
  rw [hxe, div_le_one (by linarith)]
  have h1 : (8 : ℝ)⁻¹ ^ inp.j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : xp k ^ TK.A_trial ≤ 1 := pow_le_one₀ hx0 hx
  have h3 : 0 ≤ xp k ^ TK.A_trial := pow_nonneg hx0 _
  nlinarith

lemma u_cont_ge {inp : EnclosedLevelInput n K k} {V : Fin n → CakeValuation} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) :
    xp k ^ 36 ≤ u_cont_tol TK.T_trial K k inp.j ∧ u_cont_tol TK.T_trial K k inp.j ≤ 1 := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have hx := xp_pos hk1
  have hkx := k_mul_xp hk1
  rw [hj]
  unfold u_cont_tol eps_g_tol tau_0_tol TK.T_trial
  have hH : GlobalComplexity.levelsH K = H_levels K := rfl
  rw [hH, show H_levels K + 2 - (H_levels K + 1) = 1 by omega]
  have hxe : (N_prec k)⁻¹ = xp k := rfl
  rw [hxe]
  simp only [Nat.cast_one, one_mul]
  have h35 : 0 < xp k ^ 35 := pow_pos hx 35
  constructor
  · rw [le_div_iff₀ (by positivity), pow_succ]
    have : xp k ^ 35 * xp k * (100 * k) = xp k ^ 35 * (100 * (k * xp k)) := by ring
    rw [this, hkx]
    nlinarith
  · rw [div_le_one (by positivity)]
    have : xp k ^ 35 ≤ 1 := pow_le_one₀ hx.le (xp_le_one hk1)
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith

lemma gamma_le_thirty {K j : ℕ} (hj : j ≤ H_levels K + 2) : gamma_margin K j ≤ 30 := by
  unfold gamma_margin
  have hpos : (0 : ℝ) < ((H_levels K + 2 : ℕ) : ℝ) := by positivity
  have : (j : ℝ) / ((H_levels K + 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hpos]; exact_mod_cast hj
  linarith

/-- The reading tolerance of a payment is above the measured gap. -/
lemma readTol_ge {k : ℕ} (hk : 1 ≤ k) {τ h r B : ℝ} (hτ : xp k ^ 36 ≤ τ) (hτ1 : τ ≤ 1)
    (hh : xp k ^ 104 ≤ h) (hrB : B ≤ 2 * r) (hB : 0 < B) :
    (N_prec k)⁻¹ ^ c_gap_trial ≤ paymentReadTol τ (paymentRefTailFrac h r B) := by
  have hx := xp_pos hk
  have hx1 := xp_le hk
  have hxe : (N_prec k)⁻¹ = xp k := rfl
  rw [hxe]
  have hb : xp k ^ 104 / 40 ≤ paymentRefTailFrac h r B := by
    unfold paymentRefTailFrac
    have h104 : xp k ^ 104 ≤ 1 := pow_le_one₀ hx.le (xp_le_one hk)
    refine le_min (le_min (by linarith) (by linarith)) ?_
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hB]
    have : 0 ≤ xp k ^ 104 := (pow_pos hx _).le
    nlinarith
  unfold paymentReadTol
  rw [min_eq_left hτ1]
  have hcg : xp k ^ c_gap_trial ≤ xp k ^ 141 := xp_pow_anti hk (by unfold c_gap_trial; norm_num)
  have e : xp k ^ 141 = xp k ^ 36 * xp k ^ 104 * xp k := by
    rw [← pow_add, ← pow_succ]
  have h36 : 0 < xp k ^ 36 := pow_pos hx 36
  have h104 : 0 < xp k ^ 104 := pow_pos hx 104
  calc xp k ^ c_gap_trial ≤ xp k ^ 36 * xp k ^ 104 * xp k := hcg.trans e.le
    _ ≤ xp k ^ 36 * xp k ^ 104 * (1 / 400) := by
        apply mul_le_mul_of_nonneg_left (by linarith); positivity
    _ = xp k ^ 36 * (xp k ^ 104 / 40) / 10 := by ring
    _ ≤ τ * paymentRefTailFrac h r B / 10 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul hτ hb (by positivity) (h36.le.trans hτ)

end Tolerances

section PayFacts

variable {n K k : ℕ}

lemma rowShortfall_congr {G : BipOpenGraph (Fin k) (Fin k)} {A A' : Fin k → Fin k → ℝ}
    {M : Fin k ≃ Fin k} {a : Fin k} (hM : (a, M a) ∈ G.edges)
    (h : ∀ l, (a, l) ∈ G.edges → A a l = A' a l) :
    G.rowShortfall A M a = G.rowShortfall A' M a := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · refine Finset.sup'_congr hne rfl fun l hl => ?_
    rw [h l (G.mem_neighbors.mp hl), h _ hM]
  · rfl

lemma segVal_of_held {v : CakeValuation} {H : Lay k} (hH : ∀ p ∈ H, Lay.isHeld p = true)
    (t : Fin k) : segVal v H t = 0 := by
  induction H with
  | nil => simp [segVal]
  | cons p rest ih =>
      rw [segVal_cons, ih (fun q hq => hH q (List.mem_cons_of_mem _ hq))]
      have hp := hH p List.mem_cons_self
      have : Lay.owns t p = false := by
        obtain ⟨S, o⟩ := p
        rcases o with t' | s
        · simp [Lay.isHeld] at hp
        · rfl
      simp [this]

lemma heldSlots_append (L₁ L₂ : Lay k) :
    (L₁ ++ L₂).heldSlots = L₁.heldSlots ++ L₂.heldSlots := by
  simp [Lay.heldSlots, List.filter_append]

lemma heldSlots_of_owned (L : Lay k) (hL : ∀ p ∈ L, Lay.isHeld p = false) :
    L.heldSlots = [] := by
  unfold Lay.heldSlots
  rw [List.filter_eq_nil_iff.mpr (fun p hp => by simp [hL p hp])]
  rfl

lemma heldSlots_of_held (L : Lay k) (hL : ∀ p ∈ L, Lay.isHeld p = true) :
    L.heldSlots = L.slots := by
  unfold Lay.heldSlots Lay.slots
  rw [List.filter_eq_self.mpr hL]

lemma isHeld_inl (S : CakeSlot) (t : Fin k) :
    Lay.isHeld (S, (Sum.inl t : Fin k ⊕ ℝ)) = false := rfl

lemma isHeld_inr (S : CakeSlot) (s : ℝ) :
    Lay.isHeld (S, (Sum.inr s : Fin k ⊕ ℝ)) = true := rfl

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

lemma npLay_owned (own : Fin k ⊕ Fin 4 → Fin k) (G' : Fin k → CakeSlot) :
    ∀ p ∈ I.npLay own G', Lay.isHeld p = false := by
  intro p hp
  simp only [npLay, coreLay, hostLay, shLay, ancRest, List.mem_append, List.mem_map,
    List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with ((((⟨q, -, rfl⟩ | ((((⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | rfl) | ⟨q, -, rfl⟩) | rfl)) |
    ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩)) <;> rfl

lemma poolHeld_held (sR sC : ℝ) : ∀ p ∈ I.poolHeld sR sC, Lay.isHeld p = true := by
  intro p hp
  simp only [poolHeld, cHeld, List.mem_cons] at hp
  rcases hp with rfl | hp
  · rfl
  · cases h : I.C_opt with
    | none => rw [h] at hp; simp at hp
    | some C => rw [h] at hp; simp at hp; rw [hp]; rfl

lemma pieceHeld_held (piece : List CakeSlot) : ∀ p ∈ I.pieceHeld piece, Lay.isHeld p = true := by
  intro p hp
  simp only [pieceHeld, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨S, -, rfl⟩ | ⟨S, -, rfl⟩ <;> rfl

lemma payPool_set : slotListSet ((I.payPool).1 :: (I.payPool).2) = slotListSet I.poolSlots := by
  unfold payPool poolSlots cSlots
  cases I.C_opt with
  | none => rfl
  | some C =>
      simp only
      split_ifs
      · rfl
      · simp only [slotListSet_cons, slotListSet_nil, Set.union_empty]
        exact Set.union_comm _ _

lemma payPool_pw {W : Set ℝ} (h₀ : Lay.Phys W I.layout₀) (hR : I.R.toSet ⊆ I.anchorHost.toSet) :
    PW ((I.payPool).1 :: (I.payPool).2) := by
  have h := I.poolSlots_pw h₀ hR
  unfold payPool
  unfold poolSlots cSlots at h
  cases hC : I.C_opt with
  | none => exact List.pairwise_singleton _ _
  | some C =>
      rw [hC] at h
      simp only
      split_ifs
      · exact h
      · have hd : Disjoint I.R.toSet C.toSet :=
          (List.pairwise_cons.mp h).1 C List.mem_cons_self
        exact List.pairwise_pair.mpr hd.symm

lemma B_eq {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} (hI : I.Valid V inp)
    (a : Fin k) : I.B a = inp.mval V a (slotListSet ((I.payPool).1 :: (I.payPool).2)) := by
  rw [payPool_set, poolSlots, slotListSet_cons]
  unfold B
  rw [hI.R_eq, hI.c_eq]
  unfold EnclosedLevelInput.mval
  have hpw := I.poolSlots_pw hI.phys hI.R_sub
  unfold poolSlots at hpw
  have hd : Disjoint I.R.toSet (slotListSet I.cSlots) :=
    disjoint_slotListSet_of_forall (List.pairwise_cons.mp hpw).1
  rw [(V (inp.reader a)).val_union_disjoint hd (measurableSet_slotListSet _)]

lemma runRef_eq {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} (hI : I.Valid V inp) :
    max (I.RVal I.u) (I.cVal I.u) = inp.mval V I.u (I.payPool).1.toSet := by
  unfold payPool
  have hc := hI.c_eq I.u
  unfold cSlots at hc
  cases hC : I.C_opt with
  | none =>
      rw [hC] at hc
      simp only [slotListSet_nil, EnclosedLevelInput.mval, CakeValuation.val_empty] at hc
      rw [hc, hI.R_eq]
      exact max_eq_left ((V _).val_nonneg _)
  | some C =>
      rw [hC] at hc
      simp only [slotListSet_singleton] at hc
      simp only
      split_ifs with h
      · rw [max_eq_left h, hI.R_eq]
      · rw [max_eq_right (le_of_not_ge h), hc]

lemma phys_payLay {grs : Fin k → List CakeSlot} {tail : CakeSlot} {P : List CakeSlot}
    (h1 : ∀ l, PW (grs l))
    (h3 : Pairwise fun l₁ l₂ : Fin k => Disjoint (slotListSet (grs l₁)) (slotListSet (grs l₂)))
    (h4 : ∀ l, Disjoint (slotListSet (grs l)) tail.toSet)
    (h5 : (⋃ l, slotListSet (grs l)) ∪ tail.toSet = slotListSet P) :
    PW (payLay grs tail).slots ∧ slotListSet (payLay grs tail).slots = slotListSet P := by
  rw [payLay_slots]
  refine ⟨pw_append_iff.mpr ⟨pw_finRange_flatMap h1 h3, pw_singleton _, ?_⟩, ?_⟩
  · rw [slotListSet_finRange_flatMap, slotListSet_singleton, Set.disjoint_iUnion_left]
    exact h4
  · rw [slotListSet_append, slotListSet_finRange_flatMap, slotListSet_singleton, h5]

lemma phys_pieceHeld {piece : List CakeSlot} (hpw : PW piece)
    (hsub : slotListSet piece ⊆ slotListSet I.poolSlots) (hP : PW I.poolSlots) :
    PW (I.pieceHeld piece).slots ∧
      slotListSet (I.pieceHeld piece).slots = slotListSet I.poolSlots := by
  rw [pieceHeld_slots]
  refine ⟨pw_append_iff.mpr ⟨hpw, SlotCut.complement_pw _ _ hP, ?_⟩, ?_⟩
  · rw [SlotCut.complement_set]; exact Set.disjoint_sdiff_right
  · rw [slotListSet_append, SlotCut.complement_set, Set.union_sdiff_self,
      Set.union_eq_right.mpr hsub]

lemma statInt_poolHeld (v : CakeValuation) (own : Fin k ⊕ Fin 4 → Fin k) (G' : Fin k → CakeSlot)
    (sR sC : ℝ) :
    wslotStatInt v ((I.npLay own G' ++ I.poolHeld sR sC).heldOf fun _ => 0) =
      sR * v.val I.R.toSet + sC * v.val (slotListSet I.cSlots) := by
  rw [wslotStatInt_heldOf_zero, List.filter_append,
    List.filter_eq_nil_iff.mpr (fun p hp => by simp [I.npLay_owned own G' p hp]), List.nil_append,
    List.filter_eq_self.mpr (I.poolHeld_held sR sC)]
  unfold poolHeld cHeld cSlots
  cases I.C_opt with
  | none => simp [Lay.statOf]
  | some C => simp [Lay.statOf]

lemma statInt_pieceHeld (v : CakeValuation) (own : Fin k ⊕ Fin 4 → Fin k)
    (G' : Fin k → CakeSlot) {piece : List CakeSlot} (hpw : PW piece) :
    wslotStatInt v ((I.npLay own G' ++ I.pieceHeld piece).heldOf fun _ => 0) =
      v.val (slotListSet piece) := by
  rw [wslotStatInt_heldOf_zero, List.filter_append,
    List.filter_eq_nil_iff.mpr (fun p hp => by simp [I.npLay_owned own G' p hp]), List.nil_append,
    List.filter_eq_self.mpr (I.pieceHeld_held piece), val_slotListSet_of_pw v hpw]
  unfold pieceHeld
  simp [List.map_map, Function.comp_def, Lay.statOf]

/-- **The saved account after the withdrawal.** Any partition of the pool held with statistics in
`[0, 1]`, with the post-withdrawal layout granted, is a valid account whose effective value is the
pool value. -/
theorem savedAcct_valid {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) (hI : I.Valid V inp)
    (hk : 1 ≤ k) {G' : Fin k → CakeSlot} (hG' : IsConsecutiveShellPartition hk I.shell G')
    {shNew : Fin k → Fin k → ℝ}
    (hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet)
    (hshort : ∀ a, inp.G.rowShortfall (I.A₂ shNew) I.M₁ a ≤ t₀ k * I.B a)
    (H : Lay k) (hheld : ∀ p ∈ H, Lay.isHeld p = true)
    (hstat : ∀ p ∈ H, 0 ≤ Lay.statOf p ∧ Lay.statOf p ≤ 1) (hpw : PW H.slots)
    (hU : slotListSet H.slots = slotListSet I.poolSlots) :
    (I.savedAcct inp G' H).Valid V inp ∧
      ∀ a, (I.savedAcct inp G' H).effVal V inp a = I.B a := by
  have hP := hI.shell_part hk
  have hL := I.phys_post hI.phys hk hP hI.R_sub hG' I.hosts.own₀ H hpw hU
  have hheldS : (I.npLay I.hosts.own₀ G' ++ H).heldSlots = H.slots := by
    rw [heldSlots_append, heldSlots_of_owned _ (I.npLay_owned _ _), heldSlots_of_held _ hheld,
      List.nil_append]
  have hBv : ∀ a, inp.mval V a (slotListSet (I.npLay I.hosts.own₀ G' ++ H).heldSlots) = I.B a := by
    intro a; rw [hheldS, hU, ← payPool_set, ← I.B_eq hI]
  have hBnn : ∀ a, 0 ≤ I.B a := fun a => by rw [I.B_eq hI]; exact (V _).val_nonneg _
  refine ⟨acctOf_valid V inp hk hL ?_ (subset_refl _) hI.M₁_perfect ?_ ?_, fun a => ?_⟩
  · intro p hp hph
    rcases List.mem_append.mp hp with hp | hp
    · rw [I.npLay_owned _ _ p hp] at hph; exact absurd hph (by simp)
    · exact hstat p hp
  · intro a b hab hnot; exact absurd hab hnot
  · intro a
    rw [hBv]
    have hcongr : inp.G.rowShortfall (inp.score V (I.npLay I.hosts.own₀ G' ++ H).grantsOf) I.M₁ a =
        inp.G.rowShortfall (I.A₂ shNew) I.M₁ a := by
      refine rowShortfall_congr (hI.M₁_perfect a) fun l hl => ?_
      rw [I.score_post hI hshNew _ (I.own₀_home) H hL hl, segVal_of_held hheld]
      ring
    rw [hcongr]
    refine (hshort a).trans (mul_le_mul_of_nonneg_right ?_ (hBnn a))
    exact (t₀_le hk).trans (a_tol_div_ge hinp hj)
  · change wslotEffVal _ ((I.npLay I.hosts.own₀ G' ++ H).heldOf fun _ => 0) = _
    rw [wslotEffVal_heldOf_zero _ hL.pw]
    exact hBv a

end EncFineDecisionInput

end PayFacts

section ExchExits

variable {n K k : ℕ}

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

/-- Common hypotheses of the exchange stage. -/
structure ExchHyp (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (j₀ : ℕ)
    (hk : 1 ≤ k) (G' : Fin k → CakeSlot) (shNew : Fin k → Fin k → ℝ) : Prop where
  hinp : inp.Valid j₀ V
  hj : inp.j = GlobalComplexity.levelsH K + 1
  hI : I.Valid V inp
  hG' : IsConsecutiveShellPartition hk I.shell G'
  hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet
  hshort : ∀ a, inp.G.rowShortfall (I.A₂ shNew) I.M₁ a ≤ t₀ k * I.B a
  hBpos : ∀ a, 0 < I.B a

/-- **Measured division after a failed payment.** A piece of the pool whose pool-normalized
values separate two rows by the reading tolerance gives a measured division on the saved
account. -/
lemma measured_of_piece {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (h : I.ExchHyp V inp j₀ hk G' shNew) {C_w : ℝ} {piece : List CakeSlot} (hpw : PW piece)
    (hsub : slotListSet piece ⊆ slotListSet ((I.payPool).1 :: (I.payPool).2))
    {i₁ i₂ : Fin k} {e : ℝ} (he : (N_prec k)⁻¹ ^ c_gap_trial ≤ e)
    (hgap : e ≤ |inp.mval V i₂ (slotListSet piece) / I.B i₂ -
      inp.mval V i₁ (slotListSet piece) / I.B i₁|) :
    (EnclosedLevelOutcome.earlyDivision (I.savedAcct inp G' (I.pieceHeld piece))
      (.measured i₁ i₂)).Sem C_w V inp := by
  have hP := I.poolSlots_pw h.hI.phys h.hI.R_sub
  rw [payPool_set] at hsub
  obtain ⟨hpwH, hUH⟩ := I.phys_pieceHeld hpw hsub hP
  have hstat : ∀ p ∈ I.pieceHeld piece, 0 ≤ Lay.statOf p ∧ Lay.statOf p ≤ 1 := by
    intro p hp
    simp only [pieceHeld, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨S, -, rfl⟩ | ⟨S, -, rfl⟩ <;> simp [Lay.statOf]
  obtain ⟨hvalid, heff⟩ := I.savedAcct_valid h.hinp h.hj h.hI hk h.hG' h.hshNew h.hshort
    (I.pieceHeld piece) (I.pieceHeld_held piece) hstat hpwH hUH
  refine ⟨hvalid, fun a => by rw [heff]; exact h.hBpos a, ?_⟩
  have hmean : ∀ a, (I.savedAcct inp G' (I.pieceHeld piece)).effMean V inp a =
      inp.mval V a (slotListSet piece) / I.B a := by
    intro a
    unfold EnclosedAccount.effMean
    rw [heff]
    change wslotStatInt _ ((I.npLay I.hosts.own₀ G' ++ I.pieceHeld piece).heldOf fun _ => 0) / _ = _
    rw [I.statInt_pieceHeld _ _ _ hpw]
    rfl
  rw [hmean, hmean, abs_sub_comm]
  exact he.trans hgap

/-- The layout of a verified payment: the post-withdrawal layout with the hosts owned by `own`,
the payment grants and the tail. -/
lemma pay_layout {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (h : I.ExchHyp V inp j₀ hk G' shNew) (own : Fin k ⊕ Fin 4 → Fin k)
    (hown : ∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d)
    {grs : Fin k → List CakeSlot} {tail : CakeSlot}
    (h1 : ∀ l, PW (grs l))
    (h3 : Pairwise fun l₁ l₂ : Fin k => Disjoint (slotListSet (grs l₁)) (slotListSet (grs l₂)))
    (h4 : ∀ l, Disjoint (slotListSet (grs l)) tail.toSet)
    (h5 : (⋃ l, slotListSet (grs l)) ∪ tail.toSet = slotListSet ((I.payPool).1 :: (I.payPool).2)) :
    Lay.Phys inp.W_slot.toSet (I.npLay own G' ++ payLay grs tail) ∧
    (I.npLay own G' ++ payLay grs tail).heldSlots = [tail] ∧
    ∀ a t, (a, t) ∈ inp.G.edges →
      inp.score V (I.npLay own G' ++ payLay grs tail).grantsOf a t =
        I.A₂ shNew a t + (I.hostTbl own a t - I.hostTbl I.hosts.own₀ a t) +
          inp.mval V a (slotListSet (grs t)) := by
  obtain ⟨hpw, hU⟩ := phys_payLay h1 h3 h4 h5
  rw [payPool_set] at hU
  have hL := I.phys_post h.hI.phys hk (h.hI.shell_part hk) h.hI.R_sub h.hG' own _ hpw hU
  refine ⟨hL, ?_, fun a t hat => ?_⟩
  · rw [heldSlots_append, heldSlots_of_owned _ (I.npLay_owned _ _), List.nil_append]
    unfold payLay Lay.heldSlots
    rw [List.filter_append, List.filter_eq_nil_iff.mpr]
    · rfl
    · intro p hp
      simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨t', -, S, -, rfl⟩ := hp
      simp [Lay.isHeld]
  · rw [I.score_post h.hI h.hshNew own hown _ hL hat, segVal_payLay,
      ← val_slotListSet_of_pw _ (h1 t)]
    rfl

end EncFineDecisionInput

end ExchExits

section ExchStage

variable {n K k : ℕ}

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

lemma cVal_nonneg {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} (hI : I.Valid V inp)
    (a : Fin k) : 0 ≤ I.cVal a := by rw [hI.c_eq]; exact (V _).val_nonneg _

lemma RVal_nonneg {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} (hI : I.Valid V inp)
    (a : Fin k) : 0 ≤ I.RVal a := by rw [hI.R_eq]; exact (V _).val_nonneg _

lemma hostTbl_eq_filter (own : Fin k ⊕ Fin 4 → Fin k) (a t : Fin k) :
    I.hostTbl own a t = ∑ i ∈ Finset.univ.filter (fun i => own i = t), I.pieceVal a i := by
  unfold hostTbl; rw [Finset.sum_filter]

/-- **The installed exchange.** On an open edge, moving the two hosts to `j` and `l` changes the
pool-normalized table by the signed signal up to `8 e_back`. -/
lemma exch_err {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (h : I.ExchHyp V inp j₀ hk G' shNew) {j l : Fin k} (hjl : j ≠ l) {a t : Fin k}
    (hat : (a, t) ∈ inp.G.edges) :
    |(I.hostTbl (I.hosts.own₁ j l) a t - I.hostTbl I.hosts.own₀ a t) / I.B a -
      ((if t = j then I.z a / I.B a else 0) - (if t = l then I.z a / I.B a else 0))| ≤
      8 * eB k := by
  classical
  set bkC : Fin k → Fin k → ℝ := fun a' t' =>
    if (a', t') ∈ inp.G.edges ∨ (a', I.d) ∈ inp.G.edges then I.bkVal a' t'
    else I.r₁Val a' + I.xVal a' with hbkC
  have hcB : ∀ a', eB k * I.cVal a' ≤ 8 * eB k / 4 * I.B a' := by
    intro a'
    have := I.RVal_nonneg h.hI a'
    have := I.cVal_nonneg h.hI a'
    have := eB_pos hk
    unfold B; nlinarith
  have hint₁ : ∀ a' t', |I.r₁Val a' + I.xVal a' - bkC a' t'| ≤ 8 * eB k / 4 * I.B a' := by
    intro a' t'
    by_cases hr : (a', t') ∈ inp.G.edges ∨ (a', I.d) ∈ inp.G.edges
    · simp only [hbkC, hr, ite_true]
      exact (h.hI.host_bk a' t' hr).1.trans (hcB a')
    · simp only [hbkC, hr, ite_false, sub_self, abs_zero]
      have := h.hBpos a'; have := eB_pos hk; positivity
  have hint₂ : ∀ a' t', |I.r₂Val a' + I.yVal a' - bkC a' t'| ≤ 8 * eB k / 4 * I.B a' := by
    intro a' t'
    by_cases hr : (a', t') ∈ inp.G.edges ∨ (a', I.d) ∈ inp.G.edges
    · simp only [hbkC, hr, ite_true]
      have := (h.hI.host_bk a' t' hr).2
      have := hcB a'; have := I.cVal_nonneg h.hI a'; have := eB_pos hk
      linarith
    · simp only [hbkC, hr, ite_false]
      have hM := h.hI.host_bk a' (I.M₁ a') (Or.inl (h.hI.M₁_perfect a'))
      have h1 := abs_le.mp hM.1
      have h2 := abs_le.mp hM.2
      have hc := I.cVal_nonneg h.hI a'
      have hR := I.RVal_nonneg h.hI a'
      have := eB_pos hk
      rw [abs_le]
      unfold B
      constructor <;> nlinarith
  have herr := OracleLastStep2.exchangeHosts_err I.hosts (fun _ _ => 0) bkC I.r₁Val I.xVal I.r₂Val
    I.yVal I.B h.hBpos hint₁ hint₂ hjl a t
  -- recorded host tables agree with the cleaned ones at an open edge
  have hclean : ∀ own : Fin k ⊕ Fin 4 → Fin k,
      (∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d) →
      I.hostTbl own a t = (OracleLastStep2.ownedLayout I.hosts.base I.hosts.piece own
        (fun _ _ => 0) (OracleLastStep2.exchPieceVal bkC I.r₁Val I.xVal I.r₂Val I.yVal)).tbl a t := by
    intro own hown
    change _ = 0 + _
    rw [zero_add, hostTbl_eq_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : own i = t := (Finset.mem_filter.mp hi).2
    rcases i with t' | i
    · change I.bkVal a t' = bkC a t'
      have hr : (a, t') ∈ inp.G.edges ∨ (a, I.d) ∈ inp.G.edges := by
        rcases hown t' with h' | h'
        · left; rw [← h', hi']; exact hat
        · right; rw [← h', hi']; exact hat
      simp only [hbkC, hr, ite_true]
    · rfl
  rw [hclean _ (I.own₁_home j l), hclean _ (I.own₀_home)]
  have hz : I.z a = I.yVal a - I.xVal a := rfl
  rw [hz]
  exact herr

lemma abs_matchingScore_le_edges {G : BipOpenGraph (Fin k) (Fin k)} (E : Fin k → Fin k → ℝ)
    {e : ℝ} (hE : ∀ a t, (a, t) ∈ G.edges → |E a t| ≤ e) {M : Fin k ≃ Fin k}
    (hM : M ∈ G.perfectMatchings) : |BipOpenGraph.matchingScore E M| ≤ k * e := by
  unfold BipOpenGraph.matchingScore
  have hMe := G.mem_perfectMatchings.mp hM
  calc |∑ i : Fin k, E i (M i)| ≤ ∑ i : Fin k, |E i (M i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, e := Finset.sum_le_sum fun i _ => hE i (M i) (hMe i)
    _ = k * e := by simp

end EncFineDecisionInput

end ExchStage

section ExchNumeric

variable {k : ℕ}

lemma k2_xp_pow_le (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m) : (k : ℝ) ^ 2 * xp k ^ m ≤ 1 / 10 ^ 6 := by
  have h1 : xp k ^ m ≤ xp k ^ 2 := xp_pow_anti hk hm
  have h2 : (k : ℝ) ^ 2 * xp k ^ 2 = 1 / 10 ^ 6 := by
    rw [← mul_pow, k_mul_xp hk]; norm_num
  calc (k : ℝ) ^ 2 * xp k ^ m ≤ (k : ℝ) ^ 2 * xp k ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / 10 ^ 6 := h2

lemma eB_small (hk : 1 ≤ k) : 16 * (k : ℝ) ^ 2 * (8 * eB k) ≤ gE k := by
  unfold eB gE
  have h := k2_xp_pow_le hk (m := 3) (by norm_num)
  have e : xp k ^ 104 = xp k ^ 3 * xp k ^ 101 := by rw [← pow_add]
  rw [e]
  have h101 := xp_pow_pos hk 101
  nlinarith

lemma gE_le_one (hk : 1 ≤ k) : gE k ≤ 1 := by
  unfold gE; exact pow_le_one₀ (xp_pos hk).le (xp_le_one hk)

lemma gE_le_small (hk : 1 ≤ k) : gE k ≤ 1 / 1000 := by
  unfold gE
  have h := xp_pow_anti hk (show 1 ≤ 101 by norm_num)
  rw [pow_one] at h
  exact h.trans (xp_le hk)

lemma afford_exch (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * (t₀ k + 2 * κA k + 2 * (8 * eB k) + gE k / (10 * k) / k) ≤ 1 / 4 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℝ) ^ 2 * (t₀ k + 2 * κA k + 2 * (8 * eB k) + gE k / (10 * k) / k) =
      (k : ℝ) ^ 2 * xp k ^ 47 * 3 + 12 * ((k : ℝ) ^ 2 * xp k ^ 24) +
        16 * ((k : ℝ) ^ 2 * xp k ^ 104) + gE k / 10 := by
    unfold t₀ κA θc eB; field_simp; ring
  rw [e]
  have h1 := k2_xp_pow_le hk (m := 47) (by norm_num)
  have h2 := k2_xp_pow_le hk (m := 24) (by norm_num)
  have h3 := k2_xp_pow_le hk (m := 104) (by norm_num)
  have h4 := gE_le_one hk
  nlinarith

lemma afford_graph (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * (t₀ k + gE k / (100 * (k : ℝ) ^ 2) / k) ≤ 1 / 4 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : (k : ℝ) ^ 2 * (t₀ k + gE k / (100 * (k : ℝ) ^ 2) / k) =
      (k : ℝ) ^ 2 * xp k ^ 47 + 12 * ((k : ℝ) ^ 2 * xp k ^ 24) + gE k / (100 * k) := by
    unfold t₀ κA θc; field_simp
  rw [e]
  have h1 := k2_xp_pow_le hk (m := 47) (by norm_num)
  have h2 := k2_xp_pow_le hk (m := 24) (by norm_num)
  have h4 := gE_le_small hk
  have h5 : gE k / (100 * k) ≤ gE k := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [gE_pos hk]
  nlinarith

lemma ζ_div_ge (hk : 1 ≤ k) : xp k ^ 104 ≤ gE k / (100 * (k : ℝ) ^ 2) / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_div, le_div_iff₀ (by positivity)]
  unfold gE
  have e : xp k ^ 104 * (100 * (k : ℝ) ^ 2 * k) = xp k ^ 101 * (100 * ((k : ℝ) * xp k) ^ 3) := by
    ring
  rw [e, k_mul_xp hk]
  have := xp_pow_pos hk 101
  nlinarith

lemma ζ_le_hEx (hk : 1 ≤ k) :
    gE k / (100 * (k : ℝ) ^ 2) / k ≤ gE k / (10 * k) / k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply div_le_div_of_nonneg_left (gE_pos hk).le (by positivity)
  nlinarith

end ExchNumeric

section ExchMain

variable {n K k : ℕ}

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

lemma hτ_facts {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (h : I.ExchHyp V inp j₀ hk G' shNew) :
    gamma_margin K inp.j ≤ 30 ∧
    I.B I.u ≤ 2 * max (I.RVal I.u) (I.cVal I.u) ∧ 0 < max (I.RVal I.u) (I.cVal I.u) := by
  have hBu := h.hBpos I.u
  have hRu0 := I.RVal_nonneg h.hI I.u
  have hcu0 := I.cVal_nonneg h.hI I.u
  refine ⟨gamma_le_thirty ?_, ?_, ?_⟩
  · rw [h.hj]
    have : GlobalComplexity.levelsH K = H_levels K := rfl
    omega
  · unfold B; linarith [le_max_left (I.RVal I.u) (I.cVal I.u), le_max_right (I.RVal I.u) (I.cVal I.u)]
  · unfold B at hBu
    rcases le_total (I.RVal I.u) (I.cVal I.u) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith

/-- The exits of the payment for the low readers of `j` after installing the exchange. -/
lemma exch_cont_branch {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (h : I.ExchHyp V inp j₀ hk G' shNew) {C_w : ℝ} (hk0 : 0 < k) {j : Fin k}
    {S : Finset (Fin k)} {own : Fin k ⊕ Fin 4 → Fin k}
    (hown : ∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d) (Aabs : Fin k → Fin k → ℝ)
    (hAabs : ∀ a t, (a, t) ∈ inp.G.edges →
      Aabs a t = I.A₂ shNew a t + (I.hostTbl own a t - I.hostTbl I.hosts.own₀ a t))
    {M : Fin k ≃ Fin k} {p : Fin k → ℝ} (hMperf : inp.G.IsPerfectMatching M)
    (hMD : ∀ i, (i, M i) ∉ S.image fun s => (s, j))
    (hsupp : inp.G.IsSupportingSubsidy (fun i l => Aabs i l / I.B i) M p)
    (hp_sum : ∑ l, p l ≤ 1 / 4)
    (hslack : ∀ i l, (i, l) ∈ S.image (fun s => (s, j)) →
      gE k / (10 * (k : ℝ)) / k ≤ BipOpenGraph.supportSlack (fun i l => Aabs i l / I.B i) M p i l)
    (hSne : S.Nonempty) (hSsub : S ⊆ inp.G.readers j)
    (hdeg : 2 * (inp.G.filterEdges (fun e => ¬ (e.2 = j ∧ e.1 ∈ S))).titleDeg j ≤
      inp.G.titleDeg j) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
        ∑ l, ((inp.G.readers l).image inp.reader).card)
      (I.exchPay inp hk0 G' j S own Aabs M p) := by
  classical
  unfold exchPay
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  obtain ⟨hγ, hrB, hrun_pos⟩ := I.hτ_facts h
  obtain ⟨hτc, hτc1⟩ := u_cont_ge h.hinp h.hj
  have hpool_pw := I.payPool_pw h.hI.phys h.hI.R_sub
  have hbankVal : ∀ i, I.B i =
      (V (inp.reader i)).val (slotListSet ((I.payPool).1 :: (I.payPool).2)) :=
    fun i => I.B_eq h.hI i
  have hD : (S.image fun s => (s, j)) ⊆ inp.G.edges := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact inp.G.mem_readers.mp (hSsub hu)
  have hhpos : 0 < gE k / (10 * (k : ℝ)) / k := by
    have := gE_pos hk; have : (0 : ℝ) < k := by exact_mod_cast hk0
    positivity
  obtain ⟨-, -, hpay⟩ := payClosedComparisonsSlot_spec V hk0 hcard inp.reader I.u
    (I.payPool).1 (I.payPool).2 hpool_pw I.B (max (I.RVal I.u) (I.cVal I.u)) hbankVal
    h.hBpos (I.runRef_eq h.hI) hrun_pos inp.G Aabs M p _ (Equiv.refl _) hMperf hsupp hp_sum hD
    (fun i l hil => hslack i l hil) hhpos (lt_of_lt_of_le (xp_pow_pos hk 36) hτc)
  refine hpay.map fun out hout => ?_
  cases out with
  | verified grs tail ogv tv =>
    obtain ⟨h1, -, h3, h4, h5, -, hogv, htpos, hsh, hld⟩ := hout
    obtain ⟨hL, hheld, hscore⟩ := I.pay_layout h own hown h1 h3 h4 h5
    have hG''sub : (inp.G.filterEdges fun e => ¬ (e.2 = j ∧ e.1 ∈ S)).edges ⊆ inp.G.edges :=
      Finset.filter_subset _ _
    have hscoreA : ∀ a b, (a, b) ∈ inp.G.edges →
        inp.score V (I.npLay own G' ++ payLay grs tail).grantsOf a b = Aabs a b + ogv a b := by
      intro a b hab
      rw [hscore a b hab, hogv a b hab, hAabs a b hab]
      rfl
    refine ⟨?_, fun a => htpos a, hG''sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := Lay.slotCover hL
      rwa [hheld] at this
    · obtain ⟨s, hs⟩ := hSne
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset hG''sub).mpr ⟨(s, j), ?_, ?_⟩
      · exact inp.G.mem_readers.mp (hSsub hs)
      · simp [BipOpenGraph.filterEdges, hs]
    · intro i
      simp only [BipOpenGraph.filterEdges, Finset.mem_filter]
      refine ⟨hMperf i, fun ⟨hi1, hi2⟩ => hMD i ?_⟩
      exact Finset.mem_image.mpr ⟨i, hi2, by rw [hi1]⟩
    · intro a b hab
      exact (hscoreA a b (hG''sub hab)).symm
    · intro a
      refine OracleLastStep2.rowShortfall_le_of_forall _ M a
        (mul_nonneg (le_trans (xp_pow_pos hk 36).le hτc) (htpos a).le) fun l hl => ?_
      have := hsh a l (hG''sub hl)
      rw [← hogv a l (hG''sub hl), ← hogv a (M a) (hMperf a)] at this
      unfold EnclosedLevelInput.mval
      linarith
    · intro a b hab hnot
      have hDab : (a, b) ∈ S.image fun s => (s, j) := by
        have hb : b = j ∧ a ∈ S := by
          by_contra hc
          exact hnot (by simp only [BipOpenGraph.filterEdges, Finset.mem_filter]; exact ⟨hab, hc⟩)
        obtain ⟨rfl, haS⟩ := hb
        exact Finset.mem_image.mpr ⟨a, haS, rfl⟩
      have hlead := hld a b hDab
      rw [hscoreA a b hab, hscoreA a (M a) (hMperf a)]
      rw [← hogv a b hab, ← hogv a (M a) (hMperf a)] at hlead
      have htp := htpos a
      unfold EnclosedLevelInput.mval
      have : gamma_margin K inp.j * (V (inp.reader a)).val tail.toSet ≤
          30 * (V (inp.reader a)).val tail.toSet := mul_le_mul_of_nonneg_right hγ htp.le
      linarith
    · refine ⟨_, le_refl _, chain_single hG''sub ?_⟩
      rw [h.hj]
      have hS1 : 1 ≤ inp.G.titleDeg j := by
        obtain ⟨s, hs⟩ := hSne
        exact Finset.card_pos.mpr ⟨s, hSsub hs⟩
      refine PhaseLeafEvent.degreeHalving (inp.inPT j) ?_ ?_
      · rw [embedToPhase_titleDeg']; exact hS1
      · rw [embedToPhase_titleDeg', embedToPhase_titleDeg']; exact hdeg
  | discrepant piece pv i₁ i₂ =>
    obtain ⟨hpw, hsub, hpv, hgap⟩ := hout
    have hfloor := readTol_ge hk hτc hτc1 ((ζ_div_ge hk).trans (ζ_le_hEx hk)) hrB (h.hBpos I.u)
    rw [hpv, hpv] at hgap
    exact I.measured_of_piece h hpw hsub hfloor hgap

end EncFineDecisionInput

end ExchMain

section GraphBranch

variable {n K k : ℕ}

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

/-- The exits of the payment for the pruned edges when the surviving graph is disconnected. -/
lemma graph_branch {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (h : I.ExchHyp V inp j₀ hk G' shNew) {C_w : ℝ} (hk0 : 0 < k)
    {Gs : BipOpenGraph (Fin k) (Fin k)} (hGs_sub : Gs.edges ⊆ inp.G.edges)
    (hGs_nc : ¬ Gs.toSimpleGraph.Connected) {D : Finset (Fin k × Fin k)}
    (hDsub : D ⊆ inp.G.edges) (hDout : ∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∉ Gs.edges → (a, b) ∈ D)
    {M : Fin k ≃ Fin k} {p : Fin k → ℝ} (hMperf : inp.G.IsPerfectMatching M)
    (hMs : Gs.IsPerfectMatching M) {hh : ℝ} (hhpos : 0 < hh) (hhge : xp k ^ 104 ≤ hh)
    (hsupp : inp.G.IsSupportingSubsidy (fun i l => I.A₂ shNew i l / I.B i) M p)
    (hp_sum : ∑ l, p l ≤ 1 / 4)
    (hslack : ∀ i l, (i, l) ∈ D →
      hh ≤ BipOpenGraph.supportSlack (fun i l => I.A₂ shNew i l / I.B i) M p i l) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
        ∑ l, ((inp.G.readers l).image inp.reader).card)
      (I.graphPay inp hk0 G' Gs M p hh) := by
  classical
  unfold graphPay
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  obtain ⟨hγ, hrB, hrun_pos⟩ := I.hτ_facts h
  have hτg := a_tol_div_ge h.hinp h.hj
  have hτg1 := a_tol_div_le_one h.hinp
  have hx36 : xp k ^ 36 ≤ xp k ^ 22 := xp_pow_anti hk (by norm_num)
  have hpool_pw := I.payPool_pw h.hI.phys h.hI.R_sub
  have hbankVal : ∀ i, I.B i =
      (V (inp.reader i)).val (slotListSet ((I.payPool).1 :: (I.payPool).2)) :=
    fun i => I.B_eq h.hI i
  have hτpos : 0 < a_tol TK.A_trial k inp.j / k := lt_of_lt_of_le (xp_pow_pos hk 22) hτg
  obtain ⟨-, -, hpay⟩ := payClosedComparisonsSlot_spec V hk0 hcard inp.reader I.u
    (I.payPool).1 (I.payPool).2 hpool_pw I.B (max (I.RVal I.u) (I.cVal I.u)) hbankVal
    h.hBpos (I.runRef_eq h.hI) hrun_pos inp.G (I.A₂ shNew) M p D (Equiv.refl _) hMperf hsupp
    hp_sum hDsub (fun i l hil => hslack i l hil) hhpos hτpos
  refine hpay.map fun out hout => ?_
  cases out with
  | verified grs tail ogv tv =>
    obtain ⟨h1, -, h3, h4, h5, -, hogv, htpos, hsh, hld⟩ := hout
    obtain ⟨hL, hheld, hscore⟩ := I.pay_layout h I.hosts.own₀ (I.own₀_home) h1 h3 h4 h5
    have hscoreA : ∀ a b, (a, b) ∈ inp.G.edges →
        inp.score V (I.npLay I.hosts.own₀ G' ++ payLay grs tail).grantsOf a b =
          I.A₂ shNew a b + (V (inp.reader a)).val (slotListSet (grs b)) := by
      intro a b hab; rw [hscore a b hab]; unfold EnclosedLevelInput.mval; ring
    have hheldv : ∀ a, inp.mval V a (slotListSet
        (I.npLay I.hosts.own₀ G' ++ payLay grs tail).heldSlots) = (V (inp.reader a)).val tail.toSet := by
      intro a; rw [hheld, slotListSet_singleton]; rfl
    refine ⟨acctOf_valid V inp hk hL ?_ hGs_sub hMs ?_ ?_, ?_, hGs_nc ∘ fun hel => hel.1⟩
    · intro p hp hph
      rcases List.mem_append.mp hp with hp | hp
      · rw [I.npLay_owned _ _ p hp] at hph; exact absurd hph (by simp)
      · simp only [payLay, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_singleton] at hp
        rcases hp with ⟨t', -, S, -, rfl⟩ | rfl
        · simp [Lay.isHeld] at hph
        · simp [Lay.statOf]
    · intro a b hab hnot
      refine ⟨M a, hMs a, ?_⟩
      have hlead := hld a b (hDout a b hab hnot)
      rw [hscoreA a b hab, hscoreA a (M a) (hMperf a), hheldv]
      have htp := htpos a
      have : gamma_margin K inp.j * (V (inp.reader a)).val tail.toSet ≤
          30 * (V (inp.reader a)).val tail.toSet := mul_le_mul_of_nonneg_right hγ htp.le
      linarith
    · intro a
      rw [hheldv]
      refine OracleLastStep2.rowShortfall_le_of_forall _ M a
        (mul_nonneg hτpos.le (htpos a).le) fun l hl => ?_
      have := hsh a l (hGs_sub hl)
      rw [hscoreA a l (hGs_sub hl), hscoreA a (M a) (hMperf a)]
      linarith
    · intro a
      change 0 < wslotEffVal _ ((I.npLay I.hosts.own₀ G' ++ payLay grs tail).heldOf fun _ => 0)
      rw [wslotEffVal_heldOf_zero _ hL.pw]
      rw [hheld, slotListSet_singleton]
      exact htpos a
  | discrepant piece pv i₁ i₂ =>
    obtain ⟨hpw, hsub, hpv, hgap⟩ := hout
    have hfloor := readTol_ge hk (hx36.trans hτg) hτg1 hhge hrB (h.hBpos I.u)
    rw [hpv, hpv] at hgap
    exact I.measured_of_piece h hpw hsub hfloor hgap

end EncFineDecisionInput

end GraphBranch

section ExchSpec

variable {n K k : ℕ}

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

lemma exchOwn_home (j l : Fin k) (y' : Fin k → ℝ) (t' : Fin k) :
    I.exchOwn j l y' (.inl t') = t' ∨ I.exchOwn j l y' (.inl t') = I.d := by
  unfold exchOwn; split_ifs
  · exact I.own₁_home _ _ t'
  · exact I.own₁_home _ _ t'

/-- **The signed exchange branch.** -/
theorem exchBranch_spec {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (h : I.ExchHyp V inp j₀ hk G' shNew) {C_w : ℝ} (hk0 : 0 < k)
    (hMne : inp.G.perfectMatchings.Nonempty) {j l : Fin k} {y' : Fin k → ℝ} {S : Finset (Fin k)}
    (hch : ExchChoiceP inp.G hMne (I.normTbl (I.A₂ shNew)) (gE k) I.ySig j l y' S)
    (hzmax : ∀ a, |I.ySig a| ≤ κA k) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
        ∑ l, ((inp.G.readers l).image inp.reader).card)
      (I.exchBranch inp hk0 hMne G' shNew j l y' S) := by
  classical
  obtain ⟨hy', hlj, hSne, hSsub, hdeg, hforce⟩ := hch
  have hjl_ne : j ≠ l := fun h' => hlj h'.symm
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hM₀mem : I.M₁ ∈ inp.G.perfectMatchings := inp.G.mem_perfectMatchings.mpr h.hI.M₁_perfect
  have ht₀ := t₀_nonneg hk
  have hbase_short : ∀ a, inp.G.rowShortfall (I.normTbl (I.A₂ shNew)) I.M₁ a ≤ t₀ k :=
    fun a => OracleLastStep2.rowShortfall_div_le _ I.B I.M₁ ht₀ a (h.hBpos a) (h.hshort a)
  unfold exchBranch
  generalize hown_def : I.exchOwn j l y' = own
  have hown_home : ∀ t', own (.inl t') = t' ∨ own (.inl t') = I.d := by
    rw [← hown_def]; exact I.exchOwn_home j l y'
  generalize hA'_def : I.normTbl (I.exchAbs shNew own) = A'
  obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (inp.G.exists_max_matching hMne A')
  have hMdef : optM inp.G hMne A' = Classical.choose (inp.G.exists_max_matching hMne A') := rfl
  rw [hMdef]
  generalize Classical.choose (inp.G.exists_max_matching hMne A') = M at hMmem hMopt ⊢
  -- the error matrix of the installation
  set E : Fin k → Fin k → ℝ := fun a t => A' a t - I.normTbl (I.A₂ shNew) a t -
    1 * ((if t = j then y' a else 0) - (if t = l then y' a else 0)) with hE_def
  have hE : ∀ a t, (a, t) ∈ inp.G.edges → |E a t| ≤ 8 * eB k := by
    intro a t hat
    have hBa := h.hBpos a
    have hdiff : A' a t - I.normTbl (I.A₂ shNew) a t =
        (I.hostTbl own a t - I.hostTbl I.hosts.own₀ a t) / I.B a := by
      rw [← hA'_def]; unfold normTbl exchAbs; field_simp; ring
    by_cases hyy : y' = I.ySig
    · have hown : own = I.hosts.own₁ j l := by
        rw [← hown_def]; unfold exchOwn; exact ite_eq_left_iff.mpr (fun h' => absurd hyy h')
      have herr := I.exch_err h hjl_ne hat
      simp only [hE_def]
      rw [hdiff, hown, one_mul, hyy]
      exact herr
    · have hyneg : y' = -I.ySig := hy'.resolve_left hyy
      have hown : own = I.hosts.own₁ l j := by
        rw [← hown_def]; unfold exchOwn; exact ite_eq_right_iff.mpr (fun h' => absurd h' hyy)
      have herr := I.exch_err h hlj hat
      simp only [hE_def]
      rw [hdiff, hown, one_mul, hyneg]
      have hrw : ((if t = j then (-I.ySig) a else 0) - (if t = l then (-I.ySig) a else 0)) =
          ((if t = l then I.z a / I.B a else 0) - (if t = j then I.z a / I.B a else 0)) := by
        split_ifs <;> simp only [Pi.neg_apply, ySig] <;> ring
      rw [hrw]; exact herr
  have hexch : LastScale.exchTable (I.normTbl (I.A₂ shNew)) y' 1 j l E = A' := by
    funext a t; simp only [LastScale.exchTable, hE_def]; ring
  have herrM : ∀ M₁ ∈ inp.G.perfectMatchings, ∀ M₂ ∈ inp.G.perfectMatchings,
      |BipOpenGraph.matchingScore E M₁ - BipOpenGraph.matchingScore E M₂| ≤
        2 * (k : ℝ) * (8 * eB k) := by
    intro M₁ hM₁ M₂ hM₂
    have h1 := abs_matchingScore_le_edges E hE hM₁
    have h2 := abs_matchingScore_le_edges E hE hM₂
    calc _ ≤ |BipOpenGraph.matchingScore E M₁| + |BipOpenGraph.matchingScore E M₂| :=
          abs_sub _ _
      _ ≤ k * (8 * eB k) + k * (8 * eB k) := add_le_add h1 h2
      _ = 2 * (k : ℝ) * (8 * eB k) := by ring
  have hε : 2 * (k : ℝ) * (8 * eB k) ≤ gE k / (8 * (k : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have := eB_small hk
    nlinarith
  have hloss : ∀ u ∈ S, inp.G.HasForcingLossAtLeast hMne A' (gE k / (10 * k)) u j := by
    intro u hu
    have := hforce 1 (2 * (k : ℝ) * (8 * eB k)) E (by norm_num) hε herrM u hu
    rwa [hexch] at this
  have hD : (S.image fun s => (s, j)) ⊆ inp.G.edges := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact inp.G.mem_readers.mp (hSsub hu)
  have hlossD : ∀ i l', (i, l') ∈ S.image (fun s => (s, j)) →
      inp.G.HasForcingLossAtLeast hMne A' (gE k / (10 * k)) i l' := by
    intro i l' hil
    obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hil
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact hloss u hu
  have hshort' : ∀ a, inp.G.rowShortfall A' I.M₁ a ≤ t₀ k + 2 * κA k + 2 * (8 * eB k) := by
    intro a
    have hEB := eB_pos hk
    have hκ := κA_pos hk
    refine OracleLastStep2.rowShortfall_le_of_forall _ I.M₁ a (by positivity) fun l' hl' => ?_
    have hb := (inp.G.sub_le_rowShortfall _ I.M₁ hl').trans (hbase_short a)
    have hA'eq : ∀ t, A' a t = I.normTbl (I.A₂ shNew) a t +
        ((if t = j then y' a else 0) - (if t = l then y' a else 0)) + E a t := by
      intro t; simp only [hE_def]; ring
    have hy1 := OracleLastStep2.ite_sub_ite_abs_le (y' a) hlj l'
    have hy2 := OracleLastStep2.ite_sub_ite_abs_le (y' a) hlj (I.M₁ a)
    have hya : |y' a| ≤ κA k := by
      rcases hy' with h' | h' <;> rw [h']
      · exact hzmax a
      · simp only [Pi.neg_apply, abs_neg]; exact hzmax a
    have he1 := hE a l' hl'
    have he2 := hE a (I.M₁ a) (h.hI.M₁_perfect a)
    rw [hA'eq, hA'eq]
    have := abs_le.mp hy1
    have := abs_le.mp hy2
    have := abs_le.mp he1
    have := abs_le.mp he2
    linarith
  have hEpos : 0 < gE k / (10 * (k : ℝ)) := by have := gE_pos hk; positivity
  obtain ⟨hMD, -, hsupp, hslack, hsum, -⟩ := inp.G.raisedTable_minSubsidy_properties hMne A'
    hM₀mem hMmem hMopt (by have := eB_pos hk; have := κA_pos hk; positivity) hshort'
    hEpos hD hlossD
  rw [hcard] at hslack hsum
  have hp_sum := hsum.trans (afford_exch hk)
  have hMperf : inp.G.IsPerfectMatching M := inp.G.mem_perfectMatchings.mp hMmem
  have e : (fun i l => I.exchAbs shNew own i l / I.B i) = A' := hA'_def
  refine I.exch_cont_branch h hk0 hown_home (I.exchAbs shNew own) (fun a t _ => rfl) hMperf hMD
    ?_ hp_sum ?_ hSne hSsub hdeg
  · rw [e]; exact hsupp
  · rw [e]; exact fun i l' hil => hslack i l' hil

/-- **The graph branch.** -/
theorem graphBranch_spec {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (h : I.ExchHyp V inp j₀ hk G' shNew) {C_w : ℝ} (hk0 : 0 < k)
    (hMne : inp.G.perfectMatchings.Nonempty)
    (hnc : ¬ (LastScale.survivingGraph inp.G hMne (I.normTbl (I.A₂ shNew))
      (gE k / (100 * (k : ℝ) ^ 2))).toSimpleGraph.Connected) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
        ∑ l, ((inp.G.readers l).image inp.reader).card)
      (I.graphBranch inp hk0 hMne G' shNew) := by
  classical
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hM₀mem : I.M₁ ∈ inp.G.perfectMatchings := inp.G.mem_perfectMatchings.mpr h.hI.M₁_perfect
  have ht₀ := t₀_nonneg hk
  have hbase_short : ∀ a, inp.G.rowShortfall (I.normTbl (I.A₂ shNew)) I.M₁ a ≤ t₀ k :=
    fun a => OracleLastStep2.rowShortfall_div_le _ I.B I.M₁ ht₀ a (h.hBpos a) (h.hshort a)
  unfold graphBranch
  generalize hT_def : I.normTbl (I.A₂ shNew) = T at hbase_short hnc ⊢
  generalize hζ_def : gE k / (100 * (k : ℝ) ^ 2) = ζ at hnc ⊢
  have hζpos : 0 < ζ := by rw [← hζ_def]; have := gE_pos hk; positivity
  obtain ⟨hMmem, hMopt⟩ := Classical.choose_spec (inp.G.exists_max_matching hMne T)
  have hMdef : optM inp.G hMne T = Classical.choose (inp.G.exists_max_matching hMne T) := rfl
  rw [hMdef]
  generalize Classical.choose (inp.G.exists_max_matching hMne T) = M at hMmem hMopt ⊢
  have hlossD : ∀ i l, (i, l) ∈ inp.G.edges.filter
      (fun e => inp.G.HasForcingLossAtLeast hMne T ζ e.1 e.2) →
      inp.G.HasForcingLossAtLeast hMne T ζ i l :=
    fun i l hil => (Finset.mem_filter.mp hil).2
  obtain ⟨-, -, hsupp, hslack, hsum, -⟩ := inp.G.raisedTable_minSubsidy_properties hMne T
    hM₀mem hMmem hMopt ht₀ hbase_short hζpos (Finset.filter_subset _ _) hlossD
  rw [hcard] at hslack hsum
  have hp_sum : ∑ l : Fin k, inp.G.minSubsidy (raisedTable T (inp.G.edges.filter
      (fun e => inp.G.HasForcingLossAtLeast hMne T ζ e.1 e.2)) ζ) M l ≤ 1 / 4 := by
    refine hsum.trans ?_
    rw [← hζ_def]; exact afford_graph hk
  have hMperf : inp.G.IsPerfectMatching M := inp.G.mem_perfectMatchings.mp hMmem
  have hMs : (LastScale.survivingGraph inp.G hMne T ζ).IsPerfectMatching M :=
    BipOpenGraph.mem_perfectMatchings.mp
      (LastScale.max_matching_mem_surviving inp.G hMne T hMmem hMopt hζpos)
  have hhge : xp k ^ 104 ≤ ζ / k := by rw [← hζ_def]; exact ζ_div_ge hk
  have e : (fun i l => I.A₂ shNew i l / I.B i) = T := hT_def
  refine I.graph_branch h hk0 (fun e he => (LastScale.mem_survivingGraph_edges.mp he).1) hnc
    (D := inp.G.edges.filter fun e => inp.G.HasForcingLossAtLeast hMne T ζ e.1 e.2)
    (Finset.filter_subset _ _) ?_ hMperf hMs (by positivity) hhge ?_ hp_sum ?_
  rotate_left
  · rw [e]; exact hsupp
  · rw [e]; exact fun i l hil => hslack i l hil
  intro a b hab hnot
  refine Finset.mem_filter.mpr ⟨hab, ?_⟩
  by_contra hc
  exact hnot (LastScale.mem_survivingGraph_edges.mpr ⟨hab, hc⟩)

/-- **The exchange stage is correct.** -/
theorem exchStage_spec {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    {hk : 1 ≤ k} {G' : Fin k → CakeSlot} {shNew : Fin k → Fin k → ℝ}
    (h : I.ExchHyp V inp j₀ hk G' shNew) {C_w : ℝ}
    (hsig : ∃ i₁ i₂, gE k ≤ I.ySig i₂ - I.ySig i₁)
    (hzmax : ∀ a, |I.ySig a| ≤ κA k) :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
        ∑ l, ((inp.G.readers l).image inp.reader).card)
      (I.exchStage inp G' shNew) := by
  classical
  have hk0 : 0 < k := hk
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hM₀mem : I.M₁ ∈ inp.G.perfectMatchings := inp.G.mem_perfectMatchings.mpr h.hI.M₁_perfect
  have hMne : inp.G.perfectMatchings.Nonempty := ⟨I.M₁, hM₀mem⟩
  unfold exchStage
  rw [dite_eq_left hk0, dite_eq_left hMne]
  split_ifs with hconn hex
  · exact I.exchBranch_spec h hk0 hMne
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))) hzmax
  · exfalso
    obtain ⟨-, -, -, -, hrest⟩ := LastScale.funded_exchange_degree_halving inp.G hMne
      (k := k) (le_of_eq hcard) (I.normTbl (I.A₂ shNew)) I.ySig (gE_pos hk) hsig
      (ζ := gE k / (100 * (k : ℝ) ^ 2)) rfl
    obtain ⟨j, l, y', iHigh, uMin, S, M₀', -, hy', hiHigh, hSsub, hScard, -, -, -, -, -, -,
      hlj, hforce, hdeg, -⟩ := hrest hconn
    have hSne : S.Nonempty := by
      have h1 : 1 ≤ inp.G.titleDeg j := Finset.card_pos.mpr
        ⟨iHigh, LastScale.survivingGraph_readers_subset j hiHigh⟩
      exact Finset.card_pos.mp (by omega)
    exact hex ⟨(j, l), y', S, hy', hlj, hSne, hSsub, hdeg, hforce⟩
  · exact I.graphBranch_spec h hk0 hMne hconn

end EncFineDecisionInput

end ExchSpec

/-! ## Part 11: After a successful withdrawal -/

section PostStage

variable {n K k : ℕ}

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

lemma RVal_u_pos {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} (hI : I.Valid V inp)
    (hnot : ¬ (I.C_opt = none ∧ ∀ a, I.D inp a = 0)) :
    0 < |I.z I.u| ∧ κU k * I.RVal I.u ≤ |I.z I.u| ∧ 0 < I.RVal I.u := by
  rcases hI.attain with h0 | ⟨hz, hκ⟩
  · exact absurd h0 hnot
  · refine ⟨hz, hκ, ?_⟩
    have h1 := hI.cover_arm I.u
    have hRn := I.RVal_nonneg hI I.u
    by_contra hR
    have hR0 : I.RVal I.u = 0 := le_antisymm (not_lt.mp hR) hRn
    rw [hR0, mul_zero] at h1
    linarith

/-- **A funded or a calibrated signal (Section F.5, (F.3)–(F.4)).** If the reserve shares agree up
to `ω`, some row sees the arm signal at least `g` in pool units. -/
lemma signal_exists {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hI : I.Valid V inp) (hk : 1 ≤ k) (hnot : ¬ (I.C_opt = none ∧ ∀ a, I.D inp a = 0))
    (hBpos : ∀ a, 0 < I.B a) (hshare : ∀ a b, |I.cVal a / I.B a - I.cVal b / I.B b| < ωS k) :
    ∃ i, gE k * I.B i ≤ |I.z i| := by
  obtain ⟨hzu, hκu, hRu⟩ := I.RVal_u_pos hI hnot
  have hx := xp_pos hk
  have hx1 := xp_le hk
  have hcu := I.cVal_nonneg hI I.u
  by_cases hfund : tF k * I.cVal I.u ≤ |I.z I.u|
  · refine ⟨I.u, ?_⟩
    unfold gE B
    unfold tF at hfund
    unfold κU at hκu
    have e1 : xp k ^ 101 * I.RVal I.u = xp k ^ 53 * (xp k ^ 48 * I.RVal I.u) := by ring
    have e2 : xp k ^ 101 * I.cVal I.u = xp k ^ 52 * (xp k ^ 49 * I.cVal I.u) := by ring
    have h53 : xp k ^ 53 ≤ 1 / 2 := by
      have := xp_pow_anti hk (show 1 ≤ 53 by norm_num); rw [pow_one] at this; linarith
    have h52 : xp k ^ 52 ≤ 1 / 2 := by
      have := xp_pow_anti hk (show 1 ≤ 52 by norm_num); rw [pow_one] at this; linarith
    have hz0 := abs_nonneg (I.z I.u)
    have hp53 := xp_pow_pos hk 53
    have hp52 := xp_pow_pos hk 52
    have i1 : xp k ^ 53 * (xp k ^ 48 * I.RVal I.u) ≤ xp k ^ 53 * |I.z I.u| :=
      mul_le_mul_of_nonneg_left hκu hp53.le
    have i2 : xp k ^ 52 * (xp k ^ 49 * I.cVal I.u) ≤ xp k ^ 52 * |I.z I.u| :=
      mul_le_mul_of_nonneg_left hfund hp52.le
    nlinarith
  · push Not at hfund
    -- the reserve dominates the pool
    have hCsome : ∃ C, I.C_opt = some C := by
      cases hC : I.C_opt with
      | none =>
          exfalso
          have hc0 := hI.c_eq I.u
          unfold cSlots at hc0; rw [hC] at hc0
          simp only [slotListSet_nil, EnclosedLevelInput.mval, CakeValuation.val_empty] at hc0
          rw [hc0, mul_zero] at hfund
          linarith [abs_nonneg (I.z I.u)]
      | some C => exact ⟨C, rfl⟩
    obtain ⟨C, hC⟩ := hCsome
    obtain ⟨i, hci, hqi⟩ := hI.calib C hC
    refine ⟨i, ?_⟩
    have hRux : I.RVal I.u ≤ xp k * I.cVal I.u := by
      unfold κU at hκu; unfold tF at hfund
      have h1 : xp k ^ 48 * I.RVal I.u < xp k ^ 48 * (xp k * I.cVal I.u) := by
        calc xp k ^ 48 * I.RVal I.u ≤ |I.z I.u| := hκu
          _ < xp k ^ 49 * I.cVal I.u := hfund
          _ = xp k ^ 48 * (xp k * I.cVal I.u) := by ring
      exact (lt_of_mul_lt_mul_left h1 (xp_pow_pos hk 48).le).le
    have hBu := hBpos I.u
    have hshu : 1 - xp k ≤ I.cVal I.u / I.B I.u := by
      rw [le_div_iff₀ hBu]
      unfold B
      nlinarith
    have hsh := hshare i I.u
    have hω : ωS k ≤ 1 / 1000 := by
      unfold ωS
      have := xp_pow_anti hk (show 1 ≤ 60 by norm_num); rw [pow_one] at this; linarith
    have hci_half : I.B i ≤ 2 * I.cVal i := by
      have hBi := hBpos i
      have h2 : 1 / 2 ≤ I.cVal i / I.B i := by
        have := (abs_lt.mp hsh).1
        linarith
      rw [le_div_iff₀ hBi] at h2
      linarith
    unfold gE
    unfold qC at hqi
    have e : xp k ^ 101 * (2 * I.cVal i) = 2 * xp k * (xp k ^ 100 * I.cVal i) := by ring
    have h2x : 2 * xp k ≤ 1 := by linarith
    have hp101 := xp_pow_pos hk 101
    have hz0 := abs_nonneg (I.z i)
    calc xp k ^ 101 * I.B i ≤ xp k ^ 101 * (2 * I.cVal i) :=
          mul_le_mul_of_nonneg_left hci_half hp101.le
      _ = 2 * xp k * (xp k ^ 100 * I.cVal i) := e
      _ ≤ 2 * xp k * |I.z i| := mul_le_mul_of_nonneg_left hqi (by positivity)
      _ ≤ 1 * |I.z i| := mul_le_mul_of_nonneg_right h2x hz0
      _ = |I.z i| := one_mul _

lemma signal_range {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hI : I.Valid V inp) (hk : 1 ≤ k) (hnot : ¬ (I.C_opt = none ∧ ∀ a, I.D inp a = 0))
    (hBpos : ∀ a, 0 < I.B a) (hshare : ∀ a b, |I.cVal a / I.B a - I.cVal b / I.B b| < ωS k) :
    ∃ i₁ i₂, gE k ≤ I.ySig i₂ - I.ySig i₁ := by
  obtain ⟨i, hi⟩ := I.signal_exists hI hk hnot hBpos hshare
  have hr : I.ySig inp.r_ref = 0 := by unfold ySig; rw [hI.ref_arms, zero_div]
  have hBi := hBpos i
  have hyi : gE k ≤ |I.ySig i| := by
    unfold ySig; rw [abs_div, abs_of_pos hBi, le_div_iff₀ hBi]; exact hi
  rcases le_abs'.mp hyi with h | h
  · exact ⟨i, inp.r_ref, by rw [hr]; linarith⟩
  · exact ⟨inp.r_ref, i, by rw [hr]; linarith⟩

lemma ySig_le {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    (hI : I.Valid V inp) (hk : 1 ≤ k) (hBpos : ∀ a, 0 < I.B a) (a : Fin k) :
    |I.ySig a| ≤ κA k := by
  unfold ySig
  rw [abs_div, abs_of_pos (hBpos a), div_le_iff₀ (hBpos a)]
  have := hI.cover_arm a
  have := I.cVal_nonneg hI a
  have := κA_pos hk
  unfold B; nlinarith

/-- **The stage after a successful withdrawal is correct.** -/
theorem postStage_spec {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) (hI : I.Valid V inp)
    (hk : 1 ≤ k) (hnot : ¬ (I.C_opt = none ∧ ∀ a, I.D inp a = 0))
    {G' : Fin k → CakeSlot} (hG' : IsConsecutiveShellPartition hk I.shell G')
    {shNew : Fin k → Fin k → ℝ}
    (hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges → shNew a s = inp.mval V a (G' s).toSet)
    (hshort : ∀ a, inp.G.rowShortfall (I.A₂ shNew) I.M₁ a ≤ t₀ k * I.B a) {C_w : ℝ} :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp)
      (1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
        ∑ l, ((inp.G.readers l).image inp.reader).card)
      (I.postStage inp G' shNew) := by
  classical
  have hP := I.poolSlots_pw hI.phys hI.R_sub
  have hpoolH : ∀ sR sC : ℝ, 0 ≤ sR → sR ≤ 1 → 0 ≤ sC → sC ≤ 1 →
      (I.savedAcct inp G' (I.poolHeld sR sC)).Valid V inp ∧
        ∀ a, (I.savedAcct inp G' (I.poolHeld sR sC)).effVal V inp a = I.B a := by
    intro sR sC h0 h1 h2 h3
    refine I.savedAcct_valid hinp hj hI hk hG' hshNew hshort _ (I.poolHeld_held sR sC) ?_ ?_ ?_
    · intro p hp
      simp only [poolHeld, cHeld, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨h0, h1⟩
      · cases hC : I.C_opt with
        | none => rw [hC] at hp; simp at hp
        | some C => rw [hC] at hp; simp at hp; rw [hp]; exact ⟨h2, h3⟩
    · rw [poolHeld_slots]; exact hP
    · rw [poolHeld_slots]
  unfold postStage
  split_ifs with hnull hsh
  · -- some row is null on the pool
    obtain ⟨hv, heff⟩ := hpoolH 0 0 le_rfl zero_le_one le_rfl zero_le_one
    refine .pure ⟨hv, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hnull; exact ⟨a, by rw [heff]; exact ha⟩
    · obtain ⟨-, -, hRu⟩ := I.RVal_u_pos hI hnot
      refine ⟨I.u, ?_⟩
      rw [heff]; unfold B; linarith [I.cVal_nonneg hI I.u]
  · -- the reserve shares differ
    push Not at hnull
    have hBpos : ∀ a, 0 < I.B a := by
      intro a
      have := hnull a
      have : 0 ≤ I.B a := by unfold B; linarith [I.cVal_nonneg hI a, I.RVal_nonneg hI a]
      positivity
    obtain ⟨hv, heff⟩ := hpoolH 0 1 le_rfl zero_le_one zero_le_one le_rfl
    refine .pure ⟨hv, fun a => by rw [heff]; exact hBpos a, ?_⟩
    have hgap' := Classical.choose_spec (Classical.choose_spec hsh)
    have hmean : ∀ a, (I.savedAcct inp G' (I.poolHeld 0 1)).effMean V inp a =
        I.cVal a / I.B a := by
      intro a
      unfold EnclosedAccount.effMean
      rw [heff]
      change wslotStatInt _ ((I.npLay I.hosts.own₀ G' ++ I.poolHeld 0 1).heldOf fun _ => 0) / _ = _
      rw [I.statInt_poolHeld, hI.c_eq]
      simp [EnclosedLevelInput.mval]
    rw [hmean, hmean]
    refine le_trans ?_ hgap'
    unfold ωS
    have hxe : (N_prec k)⁻¹ = xp k := rfl
    rw [hxe]
    exact xp_pow_anti hk (by unfold c_gap_trial; norm_num)
  · push Not at hnull hsh
    have hBpos : ∀ a, 0 < I.B a := by
      intro a
      have := hnull a
      have : 0 ≤ I.B a := by unfold B; linarith [I.cVal_nonneg hI a, I.RVal_nonneg hI a]
      positivity
    have hshare : ∀ a b, |I.cVal a / I.B a - I.cVal b / I.B b| < ωS k := hsh
    exact I.exchStage_spec ⟨hinp, hj, hI, hG', hshNew, hshort, hBpos⟩
      (I.signal_range hI hk hnot hBpos hshare) (I.ySig_le hI hk hBpos)

end EncFineDecisionInput

end PostStage

/-! ## Part 12: After a failed withdrawal (Lemma A.2) -/

section TwoCrops

variable {n K k : ℕ}

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

/-- Shell owners after swapping the shell slots of `tf` and of `tQ`. -/
def oSw (tf tQ : Fin k) (s : Fin k) : Fin k := I.ord (Equiv.swap tf (I.ord.symm tQ) s)

lemma a2Shell_block (tf tQ : Fin k) (s : Fin k) (hs : s ≠ tf) :
    (if s = I.ord.symm tQ then I.ord tf else I.ord s) = I.oSw tf tQ s := by
  unfold oSw
  by_cases h : s = I.ord.symm tQ
  · rw [ite_eq_left h, h, Equiv.swap_apply_right]
  · rw [ite_eq_right h, Equiv.swap_apply_of_ne_of_ne hs h]

lemma oSw_tf (tf tQ : Fin k) : I.oSw tf tQ tf = tQ := by
  unfold oSw; rw [Equiv.swap_apply_left]; simp

lemma segVal_flatMap_finRange (v : CakeValuation) (F : Fin k → Lay k) (l : Fin k) :
    segVal v ((List.finRange k).flatMap F) l = ∑ s, segVal v (F s) l := by
  rw [Fin.sum_univ_def]
  induction (List.finRange k) with
  | nil => simp [segVal]
  | cons s rest ih => rw [List.flatMap_cons, segVal_append, ih, List.map_cons, List.sum_cons]

lemma segVal_a2Shell (v : CakeValuation) {tf : Fin k} {Q : CakeSlot}
    (hQ : Q.toSet ⊆ (I.sh tf).toSet) (tQ l : Fin k) :
    segVal v (I.a2Shell tf Q tQ) l =
      v.val (I.sh (Equiv.swap tf (I.ord.symm tQ) (I.ord.symm l))).toSet -
        (if tQ = l then v.val Q.toSet else 0) := by
  have hblock : ∀ s, segVal v (if s = tf then (SlotCut.minus (I.sh s) Q).map
      (fun S => (S, (Sum.inl tQ : Fin k ⊕ ℝ)))
      else [(I.sh s, (Sum.inl (if s = I.ord.symm tQ then I.ord tf else I.ord s) : Fin k ⊕ ℝ))]) l =
      (if I.oSw tf tQ s = l then v.val (I.sh s).toSet else 0) -
        (if s = tf then (if tQ = l then v.val Q.toSet else 0) else 0) := by
    intro s
    by_cases hs : s = tf
    · subst hs
      rw [ite_eq_left rfl, ite_eq_left rfl, segVal_owned, oSw_tf]
      split_ifs with h
      · rw [← val_slotListSet_of_pw v (SlotCut.minus_pw _ _), SlotCut.minus_set]
        have hd : Disjoint ((I.sh s).toSet \ Q.toSet) Q.toSet := Set.disjoint_sdiff_left
        have hu := v.val_union_disjoint hd Q.measurableSet
        rw [Set.sdiff_union_self, Set.union_eq_left.mpr hQ] at hu
        linarith
      · ring
    · rw [ite_eq_right hs, ite_eq_right hs, segVal_cons, segVal_nil, owns_inl, I.a2Shell_block tf tQ s hs]
      simp
  unfold a2Shell
  rw [segVal_flatMap_finRange]
  simp_rw [hblock]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ tf, ite_eq_left (Finset.mem_univ _)]
  congr 1
  rw [Finset.sum_eq_single (Equiv.swap tf (I.ord.symm tQ) (I.ord.symm l))]
  · simp [oSw]
  · intro s _ hs
    have : I.oSw tf tQ s ≠ l := by
      intro h'
      apply hs
      unfold oSw at h'
      rw [← h', Equiv.symm_apply_apply, Equiv.swap_apply_self]
    simp [this]
  · simp

lemma segVal_hostLay_a2 (v : CakeValuation) (tR l : Fin k) :
    segVal v (I.hostLay (I.a2Own tR)) l - segVal v (I.hostLay I.hosts.own₀) l =
      ((if I.d = l then v.val (I.bk tR).toSet else 0) -
        (if tR = l then v.val (I.bk tR).toSet else 0)) := by
  rw [I.segVal_hostLay, I.segVal_hostLay, ← Finset.sum_sub_distrib, Fintype.sum_sum_type]
  have hinr : ∑ i : Fin 4, ((if I.a2Own tR (.inr i) = l then I.truePV v (.inr i) else 0) -
      (if I.hosts.own₀ (.inr i) = l then I.truePV v (.inr i) else 0)) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    change ((if I.d = l then _ else 0) - (if I.d = l then _ else 0)) = (0 : ℝ)
    exact sub_self _
  rw [hinr, add_zero]
  rw [Finset.sum_eq_single tR]
  · change ((if (if tR = tR then I.d else tR) = l then v.val (I.bk tR).toSet else 0) -
      (if tR = l then v.val (I.bk tR).toSet else 0)) = _
    rw [ite_eq_left rfl]
  · intro t' _ ht'
    change ((if (if t' = tR then I.d else t') = l then v.val (I.bk t').toSet else 0) -
      (if t' = l then v.val (I.bk t').toSet else 0)) = 0
    rw [ite_eq_right ht', sub_self]
  · simp

lemma a2Shell_slots_set {W : Set ℝ} (h₀ : Lay.Phys W I.layout₀) (hk : 1 ≤ k)
    (hP : IsConsecutiveShellPartition hk I.shell I.sh) {tf : Fin k} {Q : CakeSlot}
    (hQ : Q.toSet ⊆ (I.sh tf).toSet) (tQ : Fin k) :
    PW (I.a2Shell tf Q tQ).slots ∧
      slotListSet (I.a2Shell tf Q tQ).slots ∪ Q.toSet = I.shell.toSet ∧
      slotListSet (I.a2Shell tf Q tQ).slots ⊆ I.shell.toSet \ Q.toSet := by
  have hsh := (I.tail₀_facts h₀).1
  have hblock_sub : ∀ s, slotListSet (if s = tf then SlotCut.minus (I.sh s) Q else [I.sh s]) ⊆
      (I.sh s).toSet \ (if s = tf then Q.toSet else ∅) := by
    intro s
    by_cases hs : s = tf
    · subst hs; rw [ite_eq_left rfl, ite_eq_left rfl, SlotCut.minus_set]
    · rw [ite_eq_right hs, ite_eq_right hs, slotListSet_singleton, Set.sdiff_empty]
  have hQ_sh : ∀ s, s ≠ tf → Disjoint Q.toSet (I.sh s).toSet :=
    fun s hs => (hsh (Ne.symm hs)).mono_left hQ
  rw [a2Shell_slots]
  refine ⟨pw_finRange_flatMap ?_ ?_, ?_, ?_⟩
  · intro s
    by_cases hs : s = tf
    · subst hs; rw [ite_eq_left rfl]; exact SlotCut.minus_pw _ _
    · rw [ite_eq_right hs]; exact pw_singleton _
  · intro s₁ s₂ hne
    exact ((hsh hne).mono ((hblock_sub s₁).trans Set.sdiff_subset)
      ((hblock_sub s₂).trans Set.sdiff_subset))
  · rw [slotListSet_finRange_flatMap, ← ShellUnion.iUnion_eq hP]
    apply Set.Subset.antisymm
    · refine Set.union_subset (Set.iUnion_subset fun s => ?_) ?_
      · exact ((hblock_sub s).trans Set.sdiff_subset).trans
          (Set.subset_iUnion (fun s => (I.sh s).toSet) s)
      · exact hQ.trans (Set.subset_iUnion (fun s => (I.sh s).toSet) tf)
    · intro x hx
      obtain ⟨s, hxs⟩ := Set.mem_iUnion.mp hx
      by_cases hs : s = tf
      · subst hs
        by_cases hxQ : x ∈ Q.toSet
        · exact Or.inr hxQ
        · left; refine Set.mem_iUnion.mpr ⟨s, ?_⟩
          rw [ite_eq_left rfl, SlotCut.minus_set]; exact ⟨hxs, hxQ⟩
      · left; refine Set.mem_iUnion.mpr ⟨s, ?_⟩
        rw [ite_eq_right hs, slotListSet_singleton]; exact hxs
  · rw [slotListSet_finRange_flatMap]
    refine Set.iUnion_subset fun s x hx => ?_
    have hx' := hblock_sub s hx
    refine ⟨(hP.subset_shell s) hx'.1, fun hxQ => ?_⟩
    by_cases hs : s = tf
    · subst hs; rw [ite_eq_left rfl] at hx'; exact hx'.2 hxQ
    · exact Set.disjoint_left.mp (hQ_sh s hs) hxQ hx'.1

/-- Physical validity of the two-crop layout. -/
lemma phys_a2 {W : Set ℝ} (h₀ : Lay.Phys W I.layout₀) (hk : 1 ≤ k)
    (hP : IsConsecutiveShellPartition hk I.shell I.sh) (hR : I.R.toSet ⊆ I.anchorHost.toSet)
    {tf : Fin k} {Q : CakeSlot} (hQ : Q.toSet ⊆ (I.sh tf).toSet) (hRQ : Disjoint I.R.toSet Q.toSet)
    (tR tQ : Fin k) (sR sQ : ℝ) :
    Lay.Phys W (I.a2Lay tf Q tR tQ sR sQ) := by
  obtain ⟨hpwS, hUS, hsubS⟩ := I.a2Shell_slots_set h₀ hk hP hQ tQ
  have hAH := I.shell_disj_anchor h₀ hk hP
  have hSC := I.shell_disj_C h₀ hk hP
  obtain ⟨-, -, -, hAC, hC⟩ := I.tail₀_facts h₀
  have hQshell : Q.toSet ⊆ I.shell.toSet := hQ.trans (hP.subset_shell tf)
  have hrw : I.a2Lay tf Q tR tQ sR sQ = I.coreLay ++ I.hostLay (I.a2Own tR) ++
      (I.a2Shell tf Q tQ ++ I.ancRest tR ++ I.a2Held Q sR sQ) := by
    simp [a2Lay, List.append_assoc]
  rw [hrw]
  refine I.phys_of_tail h₀ hk hP _ _ ?_ ?_
  · rw [Lay.slots_append, Lay.slots_append, ancRest_slots, a2Held_slots]
    refine pw_append_iff.mpr ⟨pw_append_iff.mpr ⟨hpwS, SlotCut.minus_pw _ _, ?_⟩, ?_, ?_⟩
    · rw [SlotCut.minus_set]
      exact (hAH.mono (hsubS.trans Set.sdiff_subset) Set.sdiff_subset)
    · refine pw_append_iff.mpr ⟨List.pairwise_pair.mpr hRQ, hC, ?_⟩
      rw [slotListSet_cons, slotListSet_singleton]
      exact Set.disjoint_union_left.mpr ⟨hAC.mono_left hR, hSC.mono_left hQshell⟩
    · rw [slotListSet_append, SlotCut.minus_set, slotListSet_append, slotListSet_cons,
        slotListSet_singleton]
      refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
      · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
        · exact (hAH.mono (hsubS.trans Set.sdiff_subset) hR)
        · exact Set.disjoint_of_subset_left hsubS Set.disjoint_sdiff_left
        · exact hSC.mono_left (hsubS.trans Set.sdiff_subset)
      · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Set.disjoint_sdiff_left
        · exact (hAH.symm.mono Set.sdiff_subset hQshell)
        · exact hAC.mono_left Set.sdiff_subset
  · rw [Lay.slots_append, Lay.slots_append, ancRest_slots, a2Held_slots, slotListSet_append,
      slotListSet_append, SlotCut.minus_set, slotListSet_append, slotListSet_cons,
      slotListSet_singleton]
    unfold tailSet
    rw [← hUS]
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (((h | ⟨h, -⟩) | ((h | h) | h)))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inr (hR h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    · rintro ((((h | h)) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inr h))
      · by_cases hxR : x ∈ I.R.toSet
        · exact Or.inr (Or.inl (Or.inl hxR))
        · exact Or.inl (Or.inr ⟨h, hxR⟩)
      · exact Or.inr (Or.inr h)

end EncFineDecisionInput

end TwoCrops

section TwoCropsSpec

variable {n K k : ℕ}

lemma wslotRefundVal_heldOf (v : CakeValuation) {L : Lay k} (hpw : PW L.slots) (f : Fin k → ℝ)
    (l : Fin k) : wslotRefundVal v (L.heldOf f) l = f l * v.val (slotListSet L.heldSlots) := by
  unfold Lay.heldSlots
  rw [val_slotListSet_of_pw v (Lay.sub_pairwise hpw _)]
  unfold wslotRefundVal Lay.heldOf
  rw [List.map_map, List.map_map, ← List.sum_map_mul_left]
  rfl

lemma wslotEffVal_heldOf (v : CakeValuation) {L : Lay k} (hpw : PW L.slots) (f : Fin k → ℝ) :
    wslotEffVal v (L.heldOf f) = (1 - ∑ l, f l) * v.val (slotListSet L.heldSlots) := by
  unfold Lay.heldSlots
  rw [val_slotListSet_of_pw v (Lay.sub_pairwise hpw _)]
  unfold wslotEffVal wslotResidual Lay.heldOf
  rw [List.map_map, List.map_map, ← List.sum_map_mul_left]
  rfl

lemma wslotStatInt_heldOf (v : CakeValuation) (L : Lay k) (f : Fin k → ℝ) :
    wslotStatInt v (L.heldOf f) =
      (1 - ∑ l, f l) * ((L.filter Lay.isHeld).map fun p => Lay.statOf p * v.val p.1.toSet).sum := by
  unfold wslotStatInt wslotResidual Lay.heldOf
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply]
  ring

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

lemma a2Lay_owned_part (tf : Fin k) (Q : CakeSlot) (tR tQ : Fin k) :
    ∀ p ∈ I.coreLay ++ I.hostLay (I.a2Own tR) ++ I.a2Shell tf Q tQ ++ I.ancRest tR,
      Lay.isHeld p = false := by
  intro p hp
  simp only [coreLay, hostLay, a2Shell, ancRest, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with (((⟨q, -, rfl⟩ | ((((⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | rfl) | ⟨q, -, rfl⟩) | rfl)) |
    ⟨s, -, hs⟩) | ⟨q, -, rfl⟩)
  all_goals try rfl
  split_ifs at hs
  all_goals first
    | (obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs; rfl)
    | (rw [List.mem_singleton] at hs; rw [hs]; rfl)

lemma a2Held_held (Q : CakeSlot) (sR sQ : ℝ) : ∀ p ∈ I.a2Held Q sR sQ, Lay.isHeld p = true := by
  intro p hp
  simp only [a2Held, cHeld, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with (rfl | rfl) | hp
  · rfl
  · rfl
  · cases hC : I.C_opt with
    | none => rw [hC] at hp; simp at hp
    | some C => rw [hC] at hp; simp at hp; rw [hp]; rfl

lemma a2Lay_heldSlots (tf : Fin k) (Q : CakeSlot) (tR tQ : Fin k) (sR sQ : ℝ) :
    (I.a2Lay tf Q tR tQ sR sQ).heldSlots = [I.R, Q] ++ I.cSlots := by
  unfold a2Lay
  rw [heldSlots_append, heldSlots_of_owned _ (I.a2Lay_owned_part tf Q tR tQ), List.nil_append,
    heldSlots_of_held _ (I.a2Held_held Q sR sQ), a2Held_slots]

lemma a2Lay_statSum (v : CakeValuation) (tf : Fin k) (Q : CakeSlot) (tR tQ : Fin k) (sR sQ : ℝ) :
    (((I.a2Lay tf Q tR tQ sR sQ).filter Lay.isHeld).map
      fun p => Lay.statOf p * v.val p.1.toSet).sum = sR * v.val I.R.toSet + sQ * v.val Q.toSet := by
  unfold a2Lay
  rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun p hp => by
    simp [I.a2Lay_owned_part tf Q tR tQ p hp]), List.nil_append,
    List.filter_eq_self.mpr (I.a2Held_held Q sR sQ)]
  unfold a2Held cHeld
  cases I.C_opt with
  | none => simp [Lay.statOf]
  | some C => simp [Lay.statOf]

end EncFineDecisionInput

end TwoCropsSpec

section TwoCropsAcct

variable {n K k : ℕ}

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

/-- The table of the two-crop layout before the crops are withdrawn. -/
noncomputable def Amv (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (tf tQ tR : Fin k) (a l : Fin k) : ℝ :=
  inp.A_mod a l + segVal (V (inp.reader a)) I.coreLay l +
    segVal (V (inp.reader a)) (I.hostLay (I.a2Own tR)) l +
    (V (inp.reader a)).val (I.sh (Equiv.swap tf (I.ord.symm tQ) (I.ord.symm l))).toSet +
    (if tR = l then (V (inp.reader a)).val I.anchorHost.toSet else 0)

lemma score_a2 {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} (hI : I.Valid V inp)
    (hk : 1 ≤ k) {tf : Fin k} {Q : CakeSlot} (hQ : Q.toSet ⊆ (I.sh tf).toSet)
    (hRQ : Disjoint I.R.toSet Q.toSet) (tR tQ : Fin k) (sR sQ : ℝ) (a l : Fin k) :
    inp.score V (I.a2Lay tf Q tR tQ sR sQ).grantsOf a l =
      I.Amv V inp tf tQ tR a l - (if tR = l then (V (inp.reader a)).val I.R.toSet else 0) -
        (if tQ = l then (V (inp.reader a)).val Q.toSet else 0) := by
  have hL := I.phys_a2 hI.phys hk (hI.shell_part hk) hI.R_sub hQ hRQ tR tQ sR sQ
  rw [score_eq_segVal V inp hL]
  unfold a2Lay Amv
  rw [segVal_append, segVal_append, segVal_append, segVal_append, I.segVal_a2Shell _ hQ,
    I.segVal_ancRest _ hI.R_sub, I.segVal_a2Held]
  split_ifs <;> ring

lemma Amv_close {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} (hI : I.Valid V inp)
    (tf tQ tR : Fin k) {a l : Fin k} (hal : (a, l) ∈ inp.G.edges) :
    |I.Amv V inp tf tQ tR a l - I.A₁ a l| ≤ 2 * eB k * I.cVal a := by
  have h₀ := hI.A₁_eq a l hal
  rw [score_eq_segVal V inp hI.phys, segVal_layout₀] at h₀
  have hhost := I.segVal_hostLay_a2 (V (inp.reader a)) tR l
  have hsh := hI.sh_sh a (I.ord.symm l) (Equiv.swap tf (I.ord.symm tQ) (I.ord.symm l))
    (Or.inl (by simpa using hal))
  have hc := I.cVal_nonneg hI a
  have heB := eB_pos (show 1 ≤ k from by
    rcases Nat.eq_zero_or_pos k with h | h
    · exact absurd (Fin.elim0 (h ▸ a)) id
    · exact h)
  unfold Amv
  unfold EnclosedLevelInput.mval at hsh
  set AH := (V (inp.reader a)).val I.anchorHost.toSet
  set bk := (V (inp.reader a)).val (I.bk tR).toSet
  have hanc : (I.d = l ∨ tR = l) → |AH - bk| ≤ eB k * I.cVal a := by
    intro hor
    have hor' : (a, tR) ∈ inp.G.edges ∨ (a, I.d) ∈ inp.G.edges := by
      rcases hor with h | h
      · right; rw [h]; exact hal
      · left; rw [h]; exact hal
    have h1 := hI.anchor_bk a tR hor'
    rw [hI.bkVal_eq a tR hor'] at h1
    exact h1
  have key : I.Amv V inp tf tQ tR a l - I.A₁ a l =
      ((if I.d = l then bk else 0) - (if tR = l then bk else 0)) +
        ((if tR = l then AH else 0) - (if I.d = l then AH else 0)) +
        ((V (inp.reader a)).val (I.sh (Equiv.swap tf (I.ord.symm tQ) (I.ord.symm l))).toSet -
          (V (inp.reader a)).val (I.sh (I.ord.symm l)).toSet) := by
    unfold Amv; rw [h₀]; linarith
  unfold Amv at key
  rw [key]
  have hsh' := abs_sub_comm ((V (inp.reader a)).val (I.sh (I.ord.symm l)).toSet)
    ((V (inp.reader a)).val (I.sh (Equiv.swap tf (I.ord.symm tQ) (I.ord.symm l))).toSet)
  rw [hsh'] at hsh
  have hec : 0 ≤ eB k * I.cVal a := mul_nonneg heB.le hc
  by_cases hd : I.d = l <;> by_cases ht : tR = l
  · simp only [hd, ht, ite_true, sub_self, zero_add]; linarith
  · simp only [hd, ht, ite_true, ite_false, sub_zero, zero_sub]
    have := hanc (Or.inl hd)
    calc |bk + -AH + _| ≤ |bk + -AH| + |_| := abs_add_le _ _
      _ ≤ eB k * I.cVal a + eB k * I.cVal a := by
          refine add_le_add ?_ hsh
          rw [show bk + -AH = -(AH - bk) by ring, abs_neg]; exact this
      _ = 2 * eB k * I.cVal a := by ring
  · simp only [hd, ht, ite_true, ite_false, zero_sub, sub_zero]
    have := hanc (Or.inr ht)
    calc |-bk + AH + _| ≤ |-bk + AH| + |_| := abs_add_le _ _
      _ ≤ eB k * I.cVal a + eB k * I.cVal a := by
          refine add_le_add ?_ hsh
          rw [show -bk + AH = AH - bk by ring]; exact this
      _ = 2 * eB k * I.cVal a := by ring
  · simp only [hd, ht, ite_false, sub_self, zero_add]; linarith

end EncFineDecisionInput

end TwoCropsAcct

section TwoCropsMain

variable {n K k : ℕ}

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

lemma refundCap_last {K : ℕ} : refundCap K (GlobalComplexity.levelsH K + 1) = 2 := by
  unfold refundCap; omega

/-- **The two-crop account (Lemma A.2) is valid.** -/
theorem a2_acct {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) (hI : I.Valid V inp)
    (hk : 1 ≤ k) {tf : Fin k} {Q : CakeSlot} (hQ : Q.toSet ⊆ (I.sh tf).toSet)
    (hRQ : Disjoint I.R.toSet Q.toSet) {Qv : Fin k → ℝ} (hQv : ∀ a, Qv a = inp.mval V a Q.toSet)
    {res : TwoCropsRefundResult (Fin k)} (hres : A2Good inp.G I.M₁ I.RVal Qv I.cVal (θc k) res)
    (hDu : 0 < I.cVal I.u + I.RVal I.u + Qv I.u) (sR sQ : ℝ)
    (hs : 0 ≤ sR ∧ sR ≤ 1 ∧ 0 ≤ sQ ∧ sQ ≤ 1) :
    (⟨(I.a2Lay tf Q res.titleR res.titleQ sR sQ).grantsOf,
        (I.a2Lay tf Q res.titleR res.titleQ sR sQ).heldOf res.refundRate, inp.G, I.M₁⟩ :
        EnclosedAccount k).Valid V inp ∧
    (∀ a, EnclosedAccount.effVal V inp ⟨(I.a2Lay tf Q res.titleR res.titleQ sR sQ).grantsOf,
        (I.a2Lay tf Q res.titleR res.titleQ sR sQ).heldOf res.refundRate, inp.G, I.M₁⟩ a =
      res.Delta * (I.cVal a + I.RVal a + Qv a)) ∧
    (∀ a, wslotStatInt (V (inp.reader a))
        ((I.a2Lay tf Q res.titleR res.titleQ sR sQ).heldOf res.refundRate) =
      res.Delta * (sR * I.RVal a + sQ * Qv a)) := by
  classical
  obtain ⟨hrate, hΔ, hΔlo, hΔhi, hnet⟩ := hres
  set L := I.a2Lay tf Q res.titleR res.titleQ sR sQ with hL_def
  have hL : Lay.Phys inp.W_slot.toSet L :=
    I.phys_a2 hI.phys hk (hI.shell_part hk) hI.R_sub hQ hRQ _ _ sR sQ
  have hθ := θc_pos hk
  have hΔpos : 0 < res.Delta := by linarith
  -- the held bank is `R ⊔ Q ⊔ C`
  have hheldv : ∀ a, (V (inp.reader a)).val (slotListSet L.heldSlots) =
      I.cVal a + I.RVal a + Qv a := by
    intro a
    have hpw : PW L.heldSlots := by
      have := Lay.sub_pairwise hL.pw Lay.isHeld; exact this
    rw [val_slotListSet_of_pw _ hpw, hL_def, a2Lay_heldSlots]
    rw [hQv, hI.R_eq, hI.c_eq]
    unfold EnclosedLevelInput.mval
    have hpc : PW I.cSlots := (I.tail₀_facts hI.phys).2.2.2.2
    rw [val_slotListSet_of_pw _ hpc]
    simp only [List.cons_append, List.map_cons, List.sum_cons, List.nil_append]
    ring
  have heff : ∀ a, EnclosedAccount.effVal V inp ⟨L.grantsOf, L.heldOf res.refundRate, inp.G, I.M₁⟩ a =
      res.Delta * (I.cVal a + I.RVal a + Qv a) := by
    intro a
    change wslotEffVal _ (L.heldOf res.refundRate) = _
    rw [wslotEffVal_heldOf _ hL.pw, hΔ, hheldv]
  have hstat : ∀ a, wslotStatInt (V (inp.reader a)) (L.heldOf res.refundRate) =
      res.Delta * (sR * I.RVal a + sQ * Qv a) := by
    intro a
    rw [wslotStatInt_heldOf, hΔ, hL_def, I.a2Lay_statSum, hQv, hI.R_eq]
    rfl
  refine ⟨?_, heff, hstat⟩
  -- the refund titles
  have hrate0 : ∀ l, l ≠ res.titleR → l ≠ res.titleQ → res.refundRate l = 0 := by
    intro l h1 h2
    have := (hnet (fun _ _ => 0)).2.1 I.u l
    simp only [h1, h2, ite_false, add_zero, sub_zero] at this
    have h3 := hrate l
    have h4 : res.refundRate l * (I.cVal I.u + I.RVal I.u + Qv I.u) ≤ 0 := this
    nlinarith
  -- the effective score is the moved table plus the net change of Lemma A.2
  have hscore : ∀ a l, EnclosedAccount.effScore V inp
      ⟨L.grantsOf, L.heldOf res.refundRate, inp.G, I.M₁⟩ a l =
      I.Amv V inp tf res.titleQ res.titleR a l +
        (res.refundRate l * (I.cVal a + I.RVal a + Qv a) -
          ((if l = res.titleR then I.RVal a else 0) + (if l = res.titleQ then Qv a else 0))) := by
    intro a l
    change inp.score V L.grantsOf a l + wslotRefundVal _ (L.heldOf res.refundRate) l = _
    rw [wslotRefundVal_heldOf _ hL.pw, hheldv, hL_def,
      I.score_a2 hI hk hQ hRQ _ _ sR sQ a l, hQv, hI.R_eq]
    unfold EnclosedLevelInput.mval
    have e1 : (if res.titleR = l then (V (inp.reader a)).val I.R.toSet else 0) =
        (if l = res.titleR then (V (inp.reader a)).val I.R.toSet else 0) := by
      by_cases h : l = res.titleR
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    have e2 : (if res.titleQ = l then (V (inp.reader a)).val Q.toSet else 0) =
        (if l = res.titleQ then (V (inp.reader a)).val Q.toSet else 0) := by
      by_cases h : l = res.titleQ
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    rw [e1, e2]
    ring
  have hshort_mv : ∀ a, inp.G.rowShortfall (I.Amv V inp tf res.titleQ res.titleR) I.M₁ a ≤
      κA k * I.RVal a + 4 * eB k * I.cVal a := by
    intro a
    have hc := I.cVal_nonneg hI a
    have hR := I.RVal_nonneg hI a
    have hD := hI.cover_short a
    refine OracleLastStep2.rowShortfall_le_of_forall _ I.M₁ a
      (by have := κA_pos hk; have := eB_pos hk; positivity) fun l hl => ?_
    have h1 := I.Amv_close hI tf res.titleQ res.titleR hl
    have h2 := I.Amv_close hI tf res.titleQ res.titleR (hI.M₁_perfect a)
    have h3 := inp.G.sub_le_rowShortfall I.A₁ I.M₁ hl
    unfold D at hD
    have := (abs_le.mp h1).2
    have := (abs_le.mp h2).1
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, subset_refl _, hI.M₁_perfect, ?_, ?_⟩
  · change SlotCover inp.W_slot L.grantsOf ((L.heldOf res.refundRate).map WeightedSlot.slot)
    rw [Lay.heldOf_map_slot]
    exact Lay.slotCover hL
  · intro e he l
    obtain ⟨p, -, -, rfl⟩ := heldOf_mem he
    exact hrate l
  · intro e he
    obtain ⟨p, -, -, rfl⟩ := heldOf_mem he
    unfold wslotResidual
    simp only
    rw [hΔ]
    have hx := xp_le hk
    have h84 : (N_prec k)⁻¹ ^ c_r_trial ≤ xp k ^ 25 := xp_pow_anti hk (by unfold c_r_trial; norm_num)
    have h25 : xp k ^ 25 ≤ θc k / 2 := by
      unfold θc; rw [pow_succ]
      have := xp_pow_pos hk 24
      nlinarith
    linarith
  · intro e he
    obtain ⟨p, hp, hph, rfl⟩ := heldOf_mem he
    rw [hL_def] at hp
    unfold a2Lay at hp
    rcases List.mem_append.mp hp with hp | hp
    · rw [I.a2Lay_owned_part tf Q _ _ p hp] at hph
      exact absurd hph (by simp)
    · simp only [a2Held, cHeld, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with (rfl | rfl) | hp
      · exact ⟨hs.1, hs.2.1⟩
      · exact ⟨hs.2.2.1, hs.2.2.2⟩
      · cases hC : I.C_opt with
        | none => rw [hC] at hp; simp at hp
        | some C => rw [hC] at hp; simp at hp; rw [hp]; simp [Lay.statOf]
  · rw [hj, refundCap_last]
    refine (Finset.card_le_card (t := {res.titleR, res.titleQ}) ?_).trans Finset.card_le_two
    intro l hl
    unfold EnclosedAccount.refundTitles at hl
    obtain ⟨e, he, hne⟩ := (Finset.mem_filter.mp hl).2
    obtain ⟨p, -, -, rfl⟩ := heldOf_mem he
    by_contra hlRQ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hlRQ
    exact hne (hrate0 l hlRQ.1 hlRQ.2)
  · intro a b hab hnot; exact absurd hab hnot
  · intro a
    rw [heff]
    have hsc : inp.G.rowShortfall (EnclosedAccount.effScore V inp
        ⟨L.grantsOf, L.heldOf res.refundRate, inp.G, I.M₁⟩) I.M₁ a =
        inp.G.rowShortfall (fun i' l' => I.Amv V inp tf res.titleQ res.titleR i' l' +
          (res.refundRate l' * (I.cVal i' + I.RVal i' + Qv i') -
            ((if l' = res.titleR then I.RVal i' else 0) +
              (if l' = res.titleQ then Qv i' else 0)))) I.M₁ a := by
      congr 1; funext a' l'; exact hscore a' l'
    rw [hsc]
    refine ((hnet (I.Amv V inp tf res.titleQ res.titleR)).2.2.2 a).trans ?_
    refine (hshort_mv a).trans ?_
    have hc := I.cVal_nonneg hI a
    have hR := I.RVal_nonneg hI a
    have hQn : 0 ≤ Qv a := by rw [hQv]; exact (V _).val_nonneg _
    have hτ := a_tol_div_ge hinp hj
    have hβ : xp k ^ 46 / 2 ≤ a_tol TK.A_trial k inp.j / k * res.Delta := by
      have e : xp k ^ 46 / 2 = xp k ^ 22 * (θc k / 2) := by
        unfold θc; rw [show (46 : ℕ) = 22 + 24 by norm_num, pow_add]; ring
      rw [e]
      exact mul_le_mul hτ hΔlo (by positivity) (le_trans (xp_pow_pos hk 22).le hτ)
    have hκ : κA k ≤ xp k ^ 46 / 2 := by
      unfold κA; rw [pow_succ]
      have := xp_pow_pos hk 46; have := xp_le hk
      nlinarith
    have he : 4 * eB k ≤ xp k ^ 46 / 2 := by
      have h8 := mul_xp_pow_succ_le hk (show (8 : ℝ) ≤ 1000 by norm_num) 46
      norm_num at h8
      have h104 : eB k ≤ xp k ^ 47 := by unfold eB; exact xp_pow_anti hk (by norm_num)
      linarith
    have hDs : 0 ≤ I.cVal a + I.RVal a + Qv a := by linarith
    calc κA k * I.RVal a + 4 * eB k * I.cVal a
        ≤ xp k ^ 46 / 2 * I.RVal a + xp k ^ 46 / 2 * I.cVal a :=
          add_le_add (mul_le_mul_of_nonneg_right hκ hR) (mul_le_mul_of_nonneg_right he hc)
      _ ≤ xp k ^ 46 / 2 * (I.cVal a + I.RVal a + Qv a) := by
          have := xp_pow_pos hk 46; nlinarith
      _ ≤ a_tol TK.A_trial k inp.j / k * res.Delta * (I.cVal a + I.RVal a + Qv a) :=
          mul_le_mul_of_nonneg_right hβ hDs
      _ = a_tol TK.A_trial k inp.j / k * (res.Delta * (I.cVal a + I.RVal a + Qv a)) := by ring

end EncFineDecisionInput

end TwoCropsMain

section TwoCropsOutcome

variable {n K k : ℕ}

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

lemma gap_floor_θ {k : ℕ} (hk : 1 ≤ k) : (N_prec k)⁻¹ ^ c_gap_trial ≤ θc k / 16 := by
  have h1 : (N_prec k)⁻¹ ^ c_gap_trial ≤ xp k ^ 25 := xp_pow_anti hk (by unfold c_gap_trial; norm_num)
  have h2 : xp k ^ 25 ≤ θc k / 16 := by
    unfold θc; rw [pow_succ]
    have := xp_pow_pos hk 24; have := xp_le hk
    nlinarith
  linarith

/-- **A failed withdrawal gives a division (Lemma A.2).** -/
theorem a2Outcome_sem {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) (hI : I.Valid V inp)
    (hk : 1 ≤ k) {C_w : ℝ} {tf : Fin k} {Q : CakeSlot} {w : ℝ} {i : Fin k} {Qv : Fin k → ℝ}
    (hQ : Q.toSet ⊆ (I.sh tf).toSet) (hRQ : Disjoint I.R.toSet Q.toSet)
    (hw : 0 < w ∧ w ≤ 1) (hu : Qv I.u = w * I.RVal I.u) (hupos : 0 < Qv I.u)
    (hfail : θc k * (I.cVal i + I.RVal i + Qv i) < |Qv i - w * I.RVal i|)
    (hQv : ∀ a, Qv a = inp.mval V a Q.toSet) :
    (I.a2Outcome inp tf Q Qv).Sem C_w V inp := by
  classical
  have hθ := θc_pos hk
  have hθ1 : θc k ≤ 1 := (θc_le_third hk).trans (by norm_num)
  have hQn : ∀ a, 0 ≤ Qv a := fun a => by rw [hQv]; exact (V _).val_nonneg _
  have hexists : ∃ res, A2Good inp.G I.M₁ I.RVal Qv I.cVal (θc k) res := by
    obtain ⟨res, h1, h2, h3, h4, h5, -⟩ := lemma_A2_refund_two_crops inp.G I.M₁ I.RVal Qv I.cVal
      (I.RVal_nonneg hI) hQn (I.cVal_nonneg hI) hw ⟨hθ, hθ1⟩ hu hupos hfail
    exact ⟨res, h1, h2, h3, h4, h5⟩
  have hDn : ∀ a, 0 ≤ I.cVal a + I.RVal a + Qv a := fun a => by
    linarith [I.cVal_nonneg hI a, I.RVal_nonneg hI a, hQn a]
  have hDu : 0 < I.cVal I.u + I.RVal I.u + Qv I.u := by
    linarith [I.cVal_nonneg hI I.u, I.RVal_nonneg hI I.u]
  unfold a2Outcome
  rw [dite_eq_left hexists]
  have hres := Classical.choose_spec hexists
  generalize Classical.choose hexists = res at hres ⊢
  have hΔpos : 0 < res.Delta := by linarith [hres.2.2.1]
  dsimp only
  split_ifs with hnull hR hQ'
  · obtain ⟨hv, heff, -⟩ := I.a2_acct hinp hj hI hk hQ hRQ hQv hres hDu 0 0
      ⟨le_rfl, zero_le_one, le_rfl, zero_le_one⟩
    refine ⟨hv, ?_, ⟨I.u, ?_⟩⟩
    · obtain ⟨a, ha⟩ := hnull; exact ⟨a, by rw [heff, ha, mul_zero]⟩
    · rw [heff]; exact mul_pos hΔpos hDu
  · push Not at hnull
    have hDpos : ∀ a, 0 < I.cVal a + I.RVal a + Qv a := fun a =>
      lt_of_le_of_ne (hDn a) (Ne.symm (hnull a))
    obtain ⟨hv, heff, hstat⟩ := I.a2_acct hinp hj hI hk hQ hRQ hQv hres hDu 1 0
      ⟨zero_le_one, le_rfl, le_rfl, zero_le_one⟩
    refine ⟨hv, fun a => by rw [heff]; exact mul_pos hΔpos (hDpos a), ?_⟩
    have hmean : ∀ a, EnclosedAccount.effMean V inp ⟨(I.a2Lay tf Q res.titleR res.titleQ 1 0).grantsOf,
        (I.a2Lay tf Q res.titleR res.titleQ 1 0).heldOf res.refundRate, inp.G, I.M₁⟩ a =
        I.RVal a / (I.cVal a + I.RVal a + Qv a) := by
      intro a
      unfold EnclosedAccount.effMean
      rw [heff]
      rw [hstat]
      field_simp [hΔpos.ne', (hDpos a).ne']
      ring
    rw [hmean, hmean]
    exact (gap_floor_θ hk).trans (Classical.choose_spec (Classical.choose_spec hR))
  · push Not at hnull
    have hDpos : ∀ a, 0 < I.cVal a + I.RVal a + Qv a := fun a =>
      lt_of_le_of_ne (hDn a) (Ne.symm (hnull a))
    obtain ⟨hv, heff, hstat⟩ := I.a2_acct hinp hj hI hk hQ hRQ hQv hres hDu 0 1
      ⟨le_rfl, zero_le_one, zero_le_one, le_rfl⟩
    refine ⟨hv, fun a => by rw [heff]; exact mul_pos hΔpos (hDpos a), ?_⟩
    have hmean : ∀ a, EnclosedAccount.effMean V inp ⟨(I.a2Lay tf Q res.titleR res.titleQ 0 1).grantsOf,
        (I.a2Lay tf Q res.titleR res.titleQ 0 1).heldOf res.refundRate, inp.G, I.M₁⟩ a =
        Qv a / (I.cVal a + I.RVal a + Qv a) := by
      intro a
      unfold EnclosedAccount.effMean
      rw [heff]
      rw [hstat]
      field_simp [hΔpos.ne', (hDpos a).ne']
      ring
    rw [hmean, hmean]
    exact (gap_floor_θ hk).trans (Classical.choose_spec (Classical.choose_spec hQ'))
  · -- impossible: the failed shift separates the anchor or the crop share
    exfalso
    push Not at hnull hR hQ'
    have hDpos : ∀ a, 0 < I.cVal a + I.RVal a + Qv a := fun a =>
      lt_of_le_of_ne (hDn a) (Ne.symm (hnull a))
    set Di := I.cVal i + I.RVal i + Qv i
    set Du := I.cVal I.u + I.RVal I.u + Qv I.u
    have hDi := hDpos i
    have hx := hR i I.u
    have hy := hQ' i I.u
    have hyu : Qv I.u / Du - w * (I.RVal I.u / Du) = 0 := by
      rw [hu]; field_simp; ring
    have hyi : θc k < |Qv i / Di - w * (I.RVal i / Di)| := by
      have e : Qv i / Di - w * (I.RVal i / Di) = (Qv i - w * I.RVal i) / Di := by
        field_simp
      rw [e, abs_div, abs_of_pos hDi, lt_div_iff₀ hDi]
      exact hfail
    have hsplit : Qv i / Di - w * (I.RVal i / Di) =
        (Qv i / Di - Qv I.u / Du) - w * (I.RVal i / Di - I.RVal I.u / Du) +
          (Qv I.u / Du - w * (I.RVal I.u / Du)) := by ring
    rw [hsplit, hyu, add_zero] at hyi
    have h1 := abs_sub _ _ |>.trans_lt' hyi
    have h2 : |w * (I.RVal i / Di - I.RVal I.u / Du)| ≤ θc k / 16 := by
      rw [abs_mul, abs_of_pos hw.1]
      calc w * |I.RVal i / Di - I.RVal I.u / Du| ≤ 1 * (θc k / 16) :=
            mul_le_mul hw.2 hx.le (abs_nonneg _) zero_le_one
        _ = θc k / 16 := one_mul _
    have h3 := (abs_sub _ _).trans (add_le_add hy.le h2)
    linarith

end EncFineDecisionInput

end TwoCropsOutcome

/-! ## Part 13: The verified return and its query budget -/

section Main

variable {n K k : ℕ}

/-- The weight constant of the decision table. -/
noncomputable def C_w_enc2 : ℝ := 5000

theorem C_w_enc2_pos : 0 < C_w_enc2 := by unfold C_w_enc2; norm_num

/-- Explicit query count of the decision table. -/
noncomputable def encQueries (inp : EnclosedLevelInput n K k) : ℕ :=
  3 + 13 * k + 4 * inp.activeEdges.card

namespace EncFineDecisionInput

variable (I : EncFineDecisionInput n K k)

lemma payPool_other_len : (I.payPool).2.length ≤ 1 := by
  unfold payPool
  cases I.C_opt with
  | none => simp
  | some C => simp only; split_ifs <;> simp

/-- **The decision table with its explicit query count.** -/
theorem runEncFineDecision_spec_count {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
    {j₀ : ℕ} (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1)
    (hI : I.Valid V inp) {C_w : ℝ} :
    RWTree.Spec V (fun out : EnclosedLevelOutcome k => out.Sem C_w V inp) (encQueries inp)
      (runEncFineDecision inp I) := by
  classical
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have haud := sum_image_readers_le inp
  have hlen := I.payPool_other_len
  unfold runEncFineDecision
  split_ifs with h0 hP
  · -- nothing owed and no reserve: the prepared layout is a completion
    obtain ⟨hC, hD⟩ := h0
    refine .pure ⟨?_, hI.M₁_perfect, fun a b hab => ?_⟩
    · have hcov := Lay.slotCover hI.phys
      have hheld : I.layout₀.heldSlots = [] := by
        unfold layout₀ cHeld
        rw [hC]
        simp only [List.append_nil]
        exact heldSlots_of_owned _ (fun p hp => by
          simp only [coreLay, hostLay, shLay, List.mem_append, List.mem_map, List.mem_cons,
            List.mem_nil_iff, or_false] at hp
          rcases hp with ((⟨q, -, rfl⟩ | ((((⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | rfl) | ⟨q, -, rfl⟩) | rfl)) |
            ⟨q, -, rfl⟩) | rfl <;> rfl)
      rwa [hheld] at hcov
    · have h1 := inp.G.sub_le_rowShortfall I.A₁ I.M₁ hab
      have h2 := hD a
      unfold D at h2
      rw [← hI.A₁_eq a b hab, ← hI.A₁_eq a (I.M₁ a) (hI.M₁_perfect a)]
      linarith
  · -- withdraw the anchor (Lemma C.4)
    have hP' := hI.shell_part hk
    obtain ⟨hzu, hκu, hRu⟩ := I.RVal_u_pos hI h0
    have hRun : (bankOf inp).normVal V I.u I.R.toSet = I.RVal I.u := by
      rw [bankOf_normVal, hI.R_eq]
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hC4 := withdrawAnchorMemo_spec hk (bankOf inp) V inp.G I.ord I.shell I.sh hP
      (R := I.R.toSet) ((I.shell_disj_anchor hI.phys hk hP').symm.mono_left hI.R_sub)
      (F := 100 * k * I.RVal I.u) (u := I.u) (θ := θc k) (valR := I.RVal) (c0 := I.cVal)
      (by positivity) (fun i => by rw [bankOf_normVal, hI.R_eq]) (by rw [hRun]; exact hRu)
      (by rw [hRun]; field_simp; rfl)
      (fun t ht => by
        rw [bankOf_normVal]
        have h := hI.shell_room t ht
        have e : 100 * (k : ℝ) * I.RVal I.u / (4 * k) = 25 * I.RVal I.u := by field_simp; ring
        rw [e]; exact h)
      (I.cVal_nonneg hI) (θc_pos hk) (θc_le_third hk)
    have hbudget : 2 * (∑ l, ((inp.G.readers l).image (bankOf inp).buyerIdx).card) + 2 * k +
        (3 + 9 * k + 2 * inp.activeEdges.card) ≤ encQueries inp := by
      have hb : ∑ l, ((inp.G.readers l).image (bankOf inp).buyerIdx).card ≤
          k + inp.activeEdges.card := haud
      unfold encQueries; omega
    refine (hC4.bind (q₂ := 3 + 9 * k + 2 * inp.activeEdges.card) fun res hres => ?_).mono_budget
      hbudget
    cases res with
    | failed t Q w i =>
      obtain ⟨hpos, hQsub, hRQ, -, hw0, hw1, -, hu, hupos, hfail, -⟩ := hres
      refine ((readAll_spec V inp Q).map fun qf hqf => ?_).mono_budget (by omega)
      have hQv : ∀ a, qf (inp.reader a) = inp.mval V a Q.toSet := hqf
      simp only [bankOf_normVal] at hu hupos hfail
      rw [← hQv, ← hI.R_eq] at hu
      rw [← hQv] at hupos
      rw [← hQv, ← hI.R_eq] at hfail
      exact I.a2Outcome_sem hinp hj hI hk hQsub hRQ ⟨hw0, hw1⟩ hu hupos hfail hQv
    | passed G' =>
      obtain ⟨hG', -, hcmp⟩ := hres
      refine (readAud_spec V inp G' I.ord).bind
        (q₂ := 1 + ((I.payPool).2.length + 1) + 3 * k + 2 * k * ((I.payPool).2.length + 1) +
          ∑ l, ((inp.G.readers l).image inp.reader).card) (fun nf hnf => ?_) |>.mono_budget ?_
      · have hshNew : ∀ a s, (a, I.ord s) ∈ inp.G.edges →
            (fun a s => nf s (inp.reader a)) a s = inp.mval V a (G' s).toSet :=
          fun a s h => hnf s a h
        have hshort := I.post_shortfall hI hk hshNew hcmp
        exact I.postStage_spec hinp hj hI hk h0 hG' hshNew hshort
      · have h1 := sum_audCard_comp_le inp I.ord
        have h2 : 2 * k * ((I.payPool).2.length + 1) ≤ 4 * k := by
          have := Nat.mul_le_mul_left (2 * k) (show (I.payPool).2.length + 1 ≤ 2 by omega)
          omega
        generalize 2 * k * ((I.payPool).2.length + 1) = X at h2 ⊢
        omega
  · exact absurd (hI.shell_part hk) hP

end EncFineDecisionInput

/-- The explicit count fits half of the level budget at the last scale. -/
lemma encQueries_le_budget {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
    (hinp : inp.Valid j₀ V) (hj : inp.j = GlobalComplexity.levelsH K + 1) {C_w : ℝ}
    (hCw : C_w_enc2 ≤ C_w) :
    (encQueries inp : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j := by
  set H := GlobalComplexity.levelsH K with hH
  have hTK := OracleLastEnclosed.scaleT_levelsH_le_of_large hinp.K_cutoff
  rw [← hH] at hTK
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hkK := hinp.k_le
  have haud := hinp.audience
  rw [hj, Nat.add_sub_cancel] at haud
  set P : ℝ := (128 : ℝ) ^ (4 * H) with hP
  set T : ℝ := (GlobalComplexity.scaleT H : ℝ) with hT
  have hPpos : 0 < P := by positivity
  have hTeq : T = (128 : ℝ) ^ (5 * H) := by
    rw [hT]; unfold GlobalComplexity.scaleT; push_cast; ring
  have hPT : P ≤ T := by
    rw [hTeq, hP]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hTKr : T ≤ K := by rw [hT]; exact_mod_cast hTK
  have hPK : P ≤ K := hPT.trans hTKr
  have hW : levelWorkBudget C_w K inp.j = C_w * (K : ℝ) ^ 2 / P := by
    unfold levelWorkBudget; rw [hj, Nat.add_sub_cancel]
  have hA : GlobalComplexity.budgetA K H = (K : ℝ) ^ 2 / T := rfl
  rw [hA] at haud
  unfold C_aud at haud
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans hk hkK
  have hkKr : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hKP : (K : ℝ) ≤ (K : ℝ) ^ 2 / P := by
    rw [le_div_iff₀ hPpos, sq]
    exact mul_le_mul_of_nonneg_left hPK (by linarith)
  have hact : (inp.activeEdges.card : ℝ) ≤ 601 * ((K : ℝ) ^ 2 / P) :=
    haud.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hPpos hPT)
      (by norm_num))
  have hcount : (encQueries inp : ℝ) = 3 + 13 * k + 4 * inp.activeEdges.card := by
    unfold encQueries; push_cast; ring
  rw [hcount, hW]
  have hCw' : (5000 : ℝ) ≤ C_w := hCw
  have hX : 0 ≤ (K : ℝ) ^ 2 / P := by positivity
  have h1 : C_w * (K : ℝ) ^ 2 / P = C_w * ((K : ℝ) ^ 2 / P) := by ring
  rw [h1]
  have h2 : 5000 * ((K : ℝ) ^ 2 / P) ≤ C_w * ((K : ℝ) ^ 2 / P) :=
    mul_le_mul_of_nonneg_right hCw' hX
  nlinarith

/-- **The `E = ∅` decision table at the last scale (Lemma C.5 with Section F.5).** On a valid
input prepared by Step 1, every run returns a valid enclosed outcome within half of the level-
`(H + 1)` budget. -/
theorem runEncFineDecision_spec {n K k : ℕ} {C_w : ℝ} (hCw : C_w_enc2 ≤ C_w)
    (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (hj : inp.j = GlobalComplexity.levelsH K + 1) (hinp : inp.Valid j₀ V)
    (I : EncFineDecisionInput n K k) (hI : I.Valid V inp) :
    SpecDep V (fun out q =>
      (q : ℝ) ≤ (1 / 2 : ℝ) * levelWorkBudget C_w K inp.j ∧ out.Sem C_w V inp)
      (runEncFineDecision inp I) := by
  refine (SpecDep.of_spec (I.runEncFineDecision_spec_count hinp hj hI (C_w := C_w))).mono ?_
  rintro out q ⟨hsem, hq⟩
  exact ⟨(Nat.cast_le.mpr hq).trans (encQueries_le_budget hinp hj hCw), hsem⟩

end Main

end LeanCubic.UpperBound.OracleEncBotStep2
