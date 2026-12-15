import LeanCubic.UpperBound.DivisionToolkitV2
import LeanCubic.UpperBound.OracleDivAtoms
import LeanCubic.UpperBound.OracleDivSetup
import LeanCubic.UpperBound.OracleDivOutcomes

/-!
# Section B.4 for `k ≥ 16`, part B: the restart layout and the prescribed child division

This module turns a successful restart of the Section B.4 controller (`k ≥ 16`,
`DivisionToolkitV2`, `D₀ = divD0`) into a division `res₁` of the bank, gives the largest child the
prescribed plan of Section B.4 (lines 1817–1835), and composes `res₁` with a division of that child
under the amortized cost of Section B.5.

1. **The restart layout** (`RestartIn`, `RestartIn.res`). Base colors follow the plan's routing
   (a `RoundedPlan` on the base colors). Each buyer's second option piece goes to the title she
   holds, her primary piece to the title of the augmented rematch (`AugmentData.ofOptions`,
   `augRematch`), and the parts' banks are read from the recorded chart in `0` queries
   (`roundedLayout`). The routing uses only recorded values, so it is `V`-free.
2. **`res₁` is valid** (`RestartHyp`, `RestartHyp.core`, `RestartHyp.physMargins`,
   `RestartHyp.semValid`, `RestartHyp.flatMargin`, `RestartHyp.child_null`, `RestartHyp.edges`).
   `PhysicalDivision.child_prescribed_division` supplies within-part shortfalls of at most
   `(9k + 6) η ≤ τ_k (γ₀ - η)` and outside leads above `18 γ₀`, which cover two banks worth at most
   `γ₀ + η` each. So every semantic clause of `PhysicalDivisionResult.Valid` holds, the restart closes
   no charged comparisons (`e₁ = 0`), `FlatMargin` holds at the largest child `c₀`, and each buyer of
   `c₀` values its bank at `(γ₀ ± η) v_i(E) > 0`.
3. **The prescribed child plan** (`RestartIn.childAcct`, `RestartIn.childPlan`,
   `RestartHyp.childAcct_valid`, `RestartHyp.childPlan_proper`, `RestartHyp.childPlan_quant`,
   `RestartHyp.childPlan_sides`). The child receives the zero account and constant rates
   `(combinedSubsidy - min) / γ₀`, with the two primary families as sides and `β = Λ^{15}`. The plan is
   proper, has no exceptional titles, constant rates and one logical atom,
   `Λ_{|C|}^{30} ≤ β` and `8 |C| Λ_{|C|} ≤ 3/4 ≤ S`. Each side keeps more than `t / 3` buyers of `C`.
4. **Flattening with the amortized cost** (`restartFlatten_pay`, `restartFlatten_valid`,
   `telescope`, `inherited_charge_le`).
5. **From the controller** (`restartHyp_of_controller`, `largestPart_of_controller`,
   `restart_cost`, `restart_stage`).

Two points differ from the task's outline.

* The restart's query count is not `O(k² (1 + (k - |C|)))`. `DivCost` charges `6 σ κ · bud` with
  `bud ≥ 2t > 2 (7s + 8)`, and `t` is bounded only by the rank threshold (`t < thr`), so the count
  is `O(k² (1 + s) + k² t)` (`restart_cost`: `18 σ₀ κ₀ (k² (1 + s) + k² t)`). As in Section B.5, the
  extra `k² t` is charged to the prescribed division of `C`, whose two sides each keep more than
  `t / 3` buyers. Its validity alone does not bound its largest child, so `restartFlatten_pay`
  asks the child division to pay the inherited charge
  (`m₂ + C_att k² t ≤ C_div (|C|² (1 + s_C) + |C| e₂)`), and allows the parent its own inherited
  charge `X ≤ 12 C_att k² s` (`inherited_charge_le`). With these charges, the proof telescopes
  for `52 C_att ≤ C_div`.
* The child's plan satisfies the recursion invariant `Λ_{|C|}^{30} ≤ β`, not
  `IsQuantProperPlan b₀` for a fixed `b₀`, since `β = Λ^{15}` is far below `(1000 k)^{-b₀}`.

The margins of the plan's base routing (`RestartMargins`) are hypotheses: intended values with exact
support inside each part, a lead of `20 γ₀ + η` outside it, and banks of `γ₀ v_i(E)`.
-/

namespace LeanCubic.UpperBound.OracleDivK16Restart

open LeanCubic.UpperBound
open Set MeasureTheory
open scoped BigOperators Classical

open OracleDivOutcomes

/-! ## Section 1: A rounded layout from physical inequalities

`OracleDivOutcomes.roundedLayout_hyp` derives the hypotheses of the assembly theorem from intended
values with exact support inside each part. After a restart, the comparisons inside a part are only
supported up to a small shortfall, and the largest child needs leads of two banks on every
comparison leaving it (`OracleDivAtoms.FlatMargin`). We therefore state the inequalities directly
on the physical values of the destinations. -/

section PhysLayout

variable {k : ℕ} {Color : Type}

/-- **Physical margins of a rounded layout**: the parts are proper and nonempty, the positive
buyers are exactly the buyers with a part, the matching is perfect, every kept comparison inside a
part falls short by at most `τ_k` times the part's bank, every comparison leaving a part leads by
the buyer's own bank plus the bank of the other part, every comparison with a frozen title leads by
the buyer's own bank, and frozen buyers hold exact favorites of the pre-scores. -/
structure PhysMargins {n : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (E : Chart) (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ)
    (R : RoundedPlan k Color) (G : List (PhysicalDivision.Piece Color)) : Prop where
  m_pos : 1 ≤ R.m
  part_ne : ∀ p, ∃ i, R.part i = some p
  part_lt : ∀ p, ∃ i, R.part i ≠ some p
  pos_iff : ∀ i, R.part i ≠ none ↔ 0 < (V (buyers i)).val E.toSet
  M_perf : G_div.IsPerfectMatching R.M
  within : ∀ i p l, R.part i = some p → (i, l) ∈ G_div.edges → R.part (R.M.symm l) = some p →
    preScores i l + (V (buyers i)).val (R.destSet G (.title l)) ≤
      preScores i (R.M i) + (V (buyers i)).val (R.destSet G (.title (R.M i))) +
        tauParam k * (V (buyers i)).val (R.destSet G (.bank p))
  outside : ∀ i p l p', R.part i = some p → (i, l) ∈ G_div.edges →
    R.part (R.M.symm l) = some p' → p' ≠ p →
    preScores i l + (V (buyers i)).val (R.destSet G (.title l)) +
        (V (buyers i)).val (R.destSet G (.bank p)) +
        (V (buyers i)).val (R.destSet G (.bank p')) ≤
      preScores i (R.M i) + (V (buyers i)).val (R.destSet G (.title (R.M i)))
  frozen : ∀ i p l, R.part i = some p → (i, l) ∈ G_div.edges → R.part (R.M.symm l) = none →
    preScores i l + (V (buyers i)).val (R.destSet G (.title l)) +
        (V (buyers i)).val (R.destSet G (.bank p)) ≤
      preScores i (R.M i) + (V (buyers i)).val (R.destSet G (.title (R.M i)))
  null_fav : ∀ a b, R.part a = none → (a, b) ∈ G_div.edges → preScores a b ≤ preScores a (R.M a)

variable {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
  {E : Chart} {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
  {R : RoundedPlan k Color} {L : List (PhysicalDivision.RPiece k Color)}

/-- **A rounded layout with physical margins is a valid layout**: on a completed chart whose pieces
are all owned and cover the half-open segments of `E`, the physical margins give every hypothesis
of `OracleDivOutcomes.Layout.valid`. -/
theorem roundedLayout_hyp_phys (hE : E.Valid)
    (hOK : PhysicalDivision.ChartOK (fun i => V (buyers i)) L)
    (hU : PhysicalDivision.chartSet (PhysicalDivision.geo L) = DivisionToolkit.unionSegIco E)
    (hown : ∀ s ∈ PhysicalDivision.geo L, s.own ≠ none)
    (H : PhysMargins V buyers E G_div preScores R (PhysicalDivision.geo L)) :
    (roundedLayout E G_div preScores R L).Hyp V buyers E G_div preScores := by
  obtain ⟨hrv, hrd, hdisjU, hunion, -⟩ := OracleDivOutcomes.remPts_facts (fun i => V (buyers i)) hE
  have hgeo := hOK.1
  have hgv : ∀ i l, (V (buyers i)).val ((roundedLayout E G_div preScores R L).grants l).toSet =
      (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) (.title l)) :=
    fun i l => OracleDivOutcomes.grant_val hOK hE l i
  have hbv : ∀ i p, (V (buyers i)).val ((roundedLayout E G_div preScores R L).bank p).toSet =
      (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) (.bank p)) :=
    fun i p => by rw [OracleDivOutcomes.bank_toSet hOK p]
  have hphys : ∀ i l,
      physScore V buyers preScores (roundedLayout E G_div preScores R L).grants i l =
        preScores i l + (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) (.title l)) := by
    intro i l; unfold physScore; rw [hgv]
  have hdestRem : ∀ d, Disjoint (R.destSet (PhysicalDivision.geo L) d)
      (DivisionToolkit.segListSet (DivisionToolkit.remPtsList E)) := fun d =>
    hdisjU.mono_left ((OracleDivOutcomes.destSet_subset d).trans hU.le)
  refine
    { m_pos := H.m_pos
      grants_valid := ?_
      bank_valid := ?_
      grants_disj := ?_
      bank_disj := ?_
      grant_bank_disj := ?_
      cover := ?_
      S_ne := ?_
      S_lt := ?_
      S_disj := ?_
      M_perf := H.M_perf
      Gc_sub := ?_
      Gc_M := ?_
      bankVals := ?_
      sc_eq := ?_
      short := ?_
      closed := ?_
      cross := ?_
      frozen := ?_ }
  · -- grants are valid charts
    intro l
    obtain ⟨hv, hd, -⟩ := OracleDivOutcomes.ownedPairs_facts hOK (R.toDest (.title l))
    refine DivisionToolkit.canonicalizeChart_valid ?_ ?_
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
        exact (hv q hq).1
      · split_ifs at hs with h
        · exact hrv s hs
        · simp at hs
    · refine List.pairwise_append.mpr ⟨hd, ?_, ?_⟩
      · split_ifs
        · exact hrd
        · exact List.Pairwise.nil
      · intro s₁ hs₁ s₂ hs₂
        split_ifs at hs₂ with h
        · have h1 : s₁.toSet ⊆ R.destSet (PhysicalDivision.geo L) (.title l) := by
            rw [RoundedPlan.destSet, ← OracleDivOutcomes.segListSet_ownedPairs]
            exact fun x hx => Set.mem_iUnion₂.mpr ⟨s₁, hs₁, hx⟩
          have h2 : s₂.toSet ⊆ DivisionToolkit.segListSet (DivisionToolkit.remPtsList E) :=
            fun x hx => Set.mem_iUnion₂.mpr ⟨s₂, hs₂, hx⟩
          exact (hdestRem _).mono h1 h2
        · simp at hs₂
  · -- banks are valid charts
    intro p
    obtain ⟨hv, hd, -⟩ := OracleDivOutcomes.ownedPairs_facts hOK (R.toDest (.bank p))
    exact OracleDivOutcomes.pairsChart_valid (fun q hq => ⟨(hv q hq).1, (hv q hq).2.1⟩) hd
  · -- grants are disjoint
    intro l₁ l₂ hne
    rw [OracleDivOutcomes.grants_toSet hOK hE l₁, OracleDivOutcomes.grants_toSet hOK hE l₂]
    have hd := OracleDivOutcomes.destSet_disjoint (R := R) hgeo (d₁ := .title l₁)
      (d₂ := .title l₂) (fun h => hne (Dest.title.inj h))
    refine Disjoint.union_left (Disjoint.union_right hd ?_) (Disjoint.union_right ?_ ?_)
    · split_ifs
      · exact hdestRem _
      · exact Set.disjoint_empty _
    · split_ifs
      · exact (hdestRem _).symm
      · exact Set.empty_disjoint _
    · split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Set.disjoint_empty _
      · exact Set.empty_disjoint _
      · exact Set.empty_disjoint _
  · -- banks are disjoint
    intro p₁ p₂ hne
    rw [OracleDivOutcomes.bank_toSet hOK p₁, OracleDivOutcomes.bank_toSet hOK p₂]
    exact OracleDivOutcomes.destSet_disjoint hgeo (fun h => hne (Dest.bank.inj h))
  · -- grants and banks are disjoint
    intro l p
    rw [OracleDivOutcomes.grants_toSet hOK hE l, OracleDivOutcomes.bank_toSet hOK p]
    refine Disjoint.union_left (OracleDivOutcomes.destSet_disjoint hgeo (by simp)) ?_
    split_ifs
    · exact (hdestRem _).symm
    · exact Set.empty_disjoint _
  · -- grants and banks cover `E`
    change (⋃ l, ((roundedLayout E G_div preScores R L).grants l).toSet) ∪
      (⋃ p, ((roundedLayout E G_div preScores R L).bank p).toSet) = E.toSet
    simp_rw [OracleDivOutcomes.grants_toSet hOK hE, OracleDivOutcomes.bank_toSet hOK]
    rw [← hunion, ← hU]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ((⟨l, hl | hl⟩) | ⟨p, hp⟩)
      · exact Or.inl (OracleDivOutcomes.destSet_subset _ hl)
      · split_ifs at hl
        · exact Or.inr hl
        · exact hl.elim
      · exact Or.inl (OracleDivOutcomes.destSet_subset _ hp)
    · rintro (hx | hx)
      · simp only [PhysicalDivision.chartSet, Set.mem_iUnion] at hx
        obtain ⟨s, hs, hxs⟩ := hx
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hown s hs)
        have hmem : x ∈ R.destSet (PhysicalDivision.geo L) (R.dest c) :=
          OracleDivOutcomes.mem_ownedSet hs (by simp [ownedBy, hc, RoundedPlan.toDest]) hxs
        cases hdc : R.dest c with
        | title l => rw [hdc] at hmem; exact Or.inl ⟨l, Or.inl hmem⟩
        | bank p => rw [hdc] at hmem; exact Or.inr ⟨p, hmem⟩
      · exact Or.inl ⟨R.l₀, Or.inr (by simpa using hx)⟩
  · intro p
    obtain ⟨i, hi⟩ := H.part_ne p
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · intro p
    obtain ⟨i, hi⟩ := H.part_lt p
    rw [OracleDivOutcomes.roundedLayout_S (p := p)]
    exact OracleDivOutcomes.filter_part_card_lt R p hi
  · intro p₁ p₂ hne
    rw [OracleDivOutcomes.roundedLayout_S (p := p₁), OracleDivOutcomes.roundedLayout_S (p := p₂),
      Finset.disjoint_left]
    intro i h₁ h₂
    have := (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
    exact hne (Option.some.inj this)
  · intro p e he
    obtain ⟨he, h1, h2⟩ := Finset.mem_filter.mp he
    exact ⟨he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  · intro p i hi
    have hi' : R.part i = some p := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨H.M_perf i, hi', ?_⟩
    show R.part (R.M.symm (R.M i)) = some p
    simpa using hi'
  · intro p i _
    obtain ⟨-, -, hval⟩ := OracleDivOutcomes.ownedPairs_facts hOK (R.toDest (.bank p))
    exact OracleDivOutcomes.pairsVals_eq (V := fun i => V (buyers i)) (fun q hq => hval q hq i)
  · intro p e _
    exact OracleDivOutcomes.sc_eq_val hOK hE e.1 e.2
  · -- kept comparisons inside a part
    intro p e he
    obtain ⟨hedge, h1, h2⟩ := Finset.mem_filter.mp he
    have hw := H.within e.1 p e.2 h1 hedge h2
    have hS1 : 1 ≤ ((roundedLayout E G_div preScores R L).S p).card :=
      Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    have hSk : ((roundedLayout E G_div preScores R L).S p).card ≤ k := by
      calc ((roundedLayout E G_div preScores R L).S p).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := by simp
    have hτ := OracleDivOutcomes.tauParam_anti hS1 hSk
    have hb0 := (V (buyers e.1)).val_nonneg (R.destSet (PhysicalDivision.geo L) (.bank p))
    have hmul := mul_le_mul_of_nonneg_right hτ hb0
    rw [hphys, hphys, hbv, OracleDivOutcomes.roundedLayout_M]
    linarith
  · -- the open comparisons of a child are all comparisons inside its part
    intro p i hi l hl hedge hnot
    exact absurd (Finset.mem_filter.mpr ⟨hedge, (Finset.mem_filter.mp hi).2,
      (Finset.mem_filter.mp hl).2⟩) hnot
  · -- comparisons leaving a part
    intro p i hi l hl hedge
    have hip : R.part i = some p := (Finset.mem_filter.mp hi).2
    have hlp : R.part (R.M.symm l) ≠ some p := fun h =>
      hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hb0 := (V (buyers i)).val_nonneg (R.destSet (PhysicalDivision.geo L) (.bank p))
    refine ⟨fun c' hc' => ?_, fun hall => ?_⟩
    · have hc'' : R.part (R.M.symm l) = some c' := (Finset.mem_filter.mp hc').2
      have hne : c' ≠ p := fun h => hlp (h ▸ hc'')
      have := H.outside i p l c' hip hedge hc'' hne
      rw [OracleDivOutcomes.roundedLayout_M, hphys, hphys, hbv]
      linarith
    · have hnone : R.part (R.M.symm l) = none := by
        by_contra h
        obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.mp h
        exact hall p' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩)
      have := H.frozen i p l hip hedge hnone
      rw [OracleDivOutcomes.roundedLayout_M, hphys, hphys]
      linarith
  · -- frozen buyers
    intro a ha
    have hnone : R.part a = none := by
      by_contra h
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp h
      exact ha p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    have hv0 : (V (buyers a)).val E.toSet = 0 := by
      have h := (H.pos_iff a).not.mp (not_not.mpr hnone)
      exact le_antisymm (not_lt.mp h) ((V (buyers a)).val_nonneg _)
    have hz : ∀ l, (V (buyers a)).val ((roundedLayout E G_div preScores R L).grants l).toSet = 0 :=
      fun l => le_antisymm (((V (buyers a)).val_mono
        (OracleDivOutcomes.grants_subset hU hOK hE l)).trans hv0.le) ((V (buyers a)).val_nonneg _)
    refine ⟨hv0, fun b hb => ?_⟩
    unfold physScore
    rw [hz, hz, add_zero, add_zero]
    exact H.null_fav a b hnone hb

/-- **The flattening margin of a layout**: if every open comparison of a buyer of child `c₀`
with a title of `c₀` is kept, and every comparison leaving `c₀` leads by the value of `c₀`'s bank
beyond the guards of `Valid`, then `FlatMargin` holds at `c₀`. -/
theorem Layout.flatMargin_of {L : Layout k} (c₀ : Fin L.m)
    (hGc : ∀ i ∈ L.S c₀, ∀ l, (i, l) ∈ G_div.edges → L.M.symm l ∈ L.S c₀ → (i, l) ∈ L.Gc c₀)
    (hout : ∀ i ∈ L.S c₀, ∀ l, (i, l) ∈ G_div.edges → L.M.symm l ∉ L.S c₀ →
      (∀ c, L.M.symm l ∈ L.S c →
        physScore V buyers preScores L.grants i l + (V (buyers i)).val (L.bank c₀).toSet +
            (V (buyers i)).val (L.bank c).toSet ≤
          physScore V buyers preScores L.grants i (L.M i)) ∧
      ((∀ c, L.M.symm l ∉ L.S c) →
        physScore V buyers preScores L.grants i l + (V (buyers i)).val (L.bank c₀).toSet ≤
          physScore V buyers preScores L.grants i (L.M i))) :
    OracleDivAtoms.FlatMargin V buyers G_div preScores L.toResult c₀ := by
  intro a' b hedge hnot
  have hiS : L.childBuyers c₀ a' ∈ L.S c₀ := L.childBuyers_mem c₀ a'
  have hbS : L.M.symm b ∉ L.S c₀ := by
    intro hb
    obtain ⟨b', hb'⟩ := L.exists_childBuyers hb
    refine hnot b' ?_ ?_
    · show L.M (L.childBuyers c₀ b') = b
      rw [hb']; exact L.M.apply_symm_apply b
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      show (L.childBuyers c₀ a', L.M (L.childBuyers c₀ b')) ∈ L.Gc c₀
      rw [hb', L.M.apply_symm_apply]
      exact hGc _ hiS b hedge hb
  obtain ⟨h1, h2⟩ := hout _ hiS b hedge hbS
  refine ⟨fun c hc => h1 c ((L.mem_range_titles (c := c)).mp hc), fun hall => h2 fun c hc => ?_⟩
  exact hall c ((L.mem_range_titles (c := c)).mpr hc)

/-- **The flattening margin of a rounded layout**: with physical margins, every child of the layout
leads its buyers' outside comparisons by the extra value of its own bank. -/
theorem roundedLayout_flatMargin (hE : E.Valid)
    (hOK : PhysicalDivision.ChartOK (fun i => V (buyers i)) L)
    (H : PhysMargins V buyers E G_div preScores R (PhysicalDivision.geo L)) (c₀ : Fin R.m) :
    OracleDivAtoms.FlatMargin V buyers G_div preScores
      (roundedLayout E G_div preScores R L).toResult c₀ := by
  have hphys : ∀ i l,
      physScore V buyers preScores (roundedLayout E G_div preScores R L).grants i l =
        preScores i l + (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) (.title l)) := by
    intro i l; unfold physScore; rw [OracleDivOutcomes.grant_val hOK hE l i]
  have hbv : ∀ i (p : Fin R.m),
      (V (buyers i)).val ((roundedLayout E G_div preScores R L).bank p).toSet =
        (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) (.bank p)) :=
    fun i p => by rw [OracleDivOutcomes.bank_toSet hOK p]
  refine Layout.flatMargin_of (L := roundedLayout E G_div preScores R L) c₀ ?_ ?_
  · intro i hi l hl hl'
    exact Finset.mem_filter.mpr ⟨hl, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hl').2⟩
  · intro i hi l hl hl'
    have hip : R.part i = some c₀ := (Finset.mem_filter.mp hi).2
    have hout : R.part (R.M.symm l) ≠ some c₀ := fun h =>
      hl' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    refine ⟨fun c hc => ?_, fun hall => ?_⟩
    · have hc' : R.part (R.M.symm l) = some c := (Finset.mem_filter.mp hc).2
      have hne : c ≠ c₀ := fun h => hout (h ▸ hc')
      have := H.outside i c₀ l c hip hl hc' hne
      have hb := hbv i c
      rw [OracleDivOutcomes.roundedLayout_M, hphys, hphys, hbv]
      linarith
    · have hnone : R.part (R.M.symm l) = none := by
        by_contra h
        obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.mp h
        exact hall p' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩)
      have := H.frozen i c₀ l hip hl hnone
      rw [OracleDivOutcomes.roundedLayout_M, hphys, hphys, hbv]
      exact this

end PhysLayout

/-! ## Section 2: Routing the pieces after a restart

After a successful restart, every color of the recorded chart is granted. The base colors go to
titles and banks as the plan routes them (a `RoundedPlan` on the base colors). The `2p` option
copies go to titles: buyer `j`'s second piece to the title she holds under the plan's matching, and
her primary piece to the title she receives in the augmented rematch (Section B.4, lines
1807–1813). All values needed to route the pieces are recorded on the chart, so the routing is
`V`-free. -/

section Routing

open PhysicalDivision

variable {k : ℕ} {Base : Type}

/-- The color index of an option copy. -/
def castOpt (D : DivData k Base) (c : Bool × Fin (Fintype.card D.pos)) : Bool × Fin D.p :=
  (c.1, Fin.cast (Fintype.card_coe D.pos) c.2)

lemma optColor_eq_castOpt (D : DivData k Base) (c : Bool × Fin (Fintype.card D.pos)) :
    D.optColor c.1 c.2 = .inr (castOpt D c) := rfl

lemma castOpt_injective (D : DivData k Base) : Function.Injective (castOpt D) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  simp only [castOpt, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Fin.cast_injective _ h.2)

lemma castOpt_surjective (D : DivData k Base) : Function.Surjective (castOpt D) := by
  rintro ⟨x, a⟩
  exact ⟨(x, Fin.cast (Fintype.card_coe D.pos).symm a), Prod.ext rfl (Fin.ext rfl)⟩

/-- **The recorded options** (Section B.4, lines 1773–1786): the values of the option copies are
read from the recorded chart, normalized by the recorded totals. Under a correct chart this is
`DivData.optionData` (`recOptionData_eq`). -/
noncomputable def recOptionData [DecidableEq Base] (D : DivData k Base) (L : List (RPiece k (DColor Base D.p)))
    (q : Fin k → ℝ) (cmed η δ : ℝ) (des : Finset (Fin k)) : OptionData D.pos where
  X := fun i a => DivisionToolkitV2.recGrantVal L (D.optColor true a) i / D.tot i
  Y := fun i a => DivisionToolkitV2.recGrantVal L (D.optColor false a) i / D.tot i
  q := fun i => q i
  c₀ := cmed
  Λ := D.Λ
  η := η
  δ := δ
  d := D.d
  Des := des.subtype (· ∈ D.pos)

lemma recOptionData_eq [DecidableEq Base] {V : Fin k → CakeValuation} (D : DivData k Base)
    {s1 : B1State k (DColor Base D.p)} (hOK : ChartOK V s1.chart) (q : Fin k → ℝ)
    (cmed η δ : ℝ) (des : Finset (Fin k)) :
    recOptionData D s1.chart q cmed η δ des = D.optionData V s1 q cmed η δ des := by
  unfold recOptionData DivData.optionData
  congr 1 <;> funext i a <;> rw [DivisionToolkitV2.recGrantVal_eq hOK] <;> rfl

/-- The positive titles: those held by positive buyers under the matching `M`. -/
abbrev PosTitle (D : DivData k Base) (M : Fin k ≃ Fin k) := {l : Fin k // M.symm l ∈ D.pos}

/-- The frozen titles: those held by null buyers under the matching `M`. -/
abbrev FrTitle (D : DivData k Base) (M : Fin k ≃ Fin k) := {l : Fin k // M.symm l ∉ D.pos}

/-- The matching `M` between positive buyers and positive titles. -/
def augM (D : DivData k Base) (M : Fin k ≃ Fin k) : D.pos ≃ PosTitle D M :=
  M.subtypeEquiv fun a => by simp

/-- The open comparisons among positive buyers and positive titles. -/
def augG (G_div : BipOpenGraph (Fin k) (Fin k)) (D : DivData k Base) (M : Fin k ≃ Fin k) :
    BipOpenGraph D.pos (PosTitle D M) :=
  ⟨Finset.univ.filter fun e => (e.1.1, e.2.1) ∈ G_div.edges⟩

lemma mem_augG {G_div : BipOpenGraph (Fin k) (Fin k)} {D : DivData k Base} {M : Fin k ≃ Fin k}
    {i : D.pos} {l : PosTitle D M} : (i, l) ∈ (augG G_div D M).edges ↔ (i.1, l.1) ∈ G_div.edges := by
  simp [augG]

/-- Whether a color is a base color routed to `d`. -/
def baseToDest (R : RoundedPlan k Base) (d : Dest k R.m) {p : ℕ} : DColor Base p → Bool
  | .inl b => R.toDest d b
  | .inr _ => false

/-- The recorded value of the base pieces routed to `d`, in row `i`. -/
noncomputable def baseRec (R : RoundedPlan k Base) {p : ℕ} (L : List (RPiece k (DColor Base p)))
    (d : Dest k R.m) (i : Fin k) : ℝ :=
  ((ownedPairs L (baseToDest R d)).map fun q => q.2 i).sum

/-- The rounded bases `Bas i l` of the positive titles, in parent bank units. -/
noncomputable def recBas (preScores : Fin k → Fin k → ℝ) (D : DivData k Base)
    (R : RoundedPlan k Base) (L : List (RPiece k (DColor Base D.p))) (i : D.pos)
    (l : PosTitle D R.M) : ℝ :=
  (preScores i l.1 + baseRec R L (.title l.1) i) / D.tot i

/-- The values `FrV i f` of the frozen titles, in parent bank units. -/
noncomputable def recFrV (preScores : Fin k → Fin k → ℝ) (D : DivData k Base)
    (R : RoundedPlan k Base) (L : List (RPiece k (DColor Base D.p))) (i : D.pos)
    (f : FrTitle D R.M) : ℝ :=
  (preScores i f.1 + baseRec R L (.title f.1) i) / D.tot i

/-- The new matching: positive buyers take their titles from the augmented rematch `e`, and null
buyers keep their titles under `M`. -/
noncomputable def newMatch (D : DivData k Base) (M : Fin k ≃ Fin k) (e : D.pos ≃ PosTitle D M) :
    Fin k ≃ Fin k where
  toFun a := if h : a ∈ D.pos then (e ⟨a, h⟩).1 else M a
  invFun l := if h : M.symm l ∈ D.pos then (e.symm ⟨l, h⟩).1 else M.symm l
  left_inv a := by
    by_cases h : a ∈ D.pos
    · have h2 : M.symm (e ⟨a, h⟩).1 ∈ D.pos := (e ⟨a, h⟩).2
      simp [h, h2]
    · have h2 : M.symm (M a) ∉ D.pos := by simpa using h
      simp [h]
  right_inv l := by
    by_cases h : M.symm l ∈ D.pos
    · have h2 : (e.symm ⟨l, h⟩).1 ∈ D.pos := (e.symm ⟨l, h⟩).2
      simp [h, h2]
    · simp [h]

lemma newMatch_pos (D : DivData k Base) (M : Fin k ≃ Fin k) (e : D.pos ≃ PosTitle D M)
    (j : D.pos) : newMatch D M e j = (e j).1 := by
  simp [newMatch, j.2]

lemma newMatch_neg (D : DivData k Base) (M : Fin k ≃ Fin k) (e : D.pos ≃ PosTitle D M)
    {a : Fin k} (h : a ∉ D.pos) : newMatch D M e a = M a := by
  simp [newMatch, h]

lemma newMatch_symm_pos (D : DivData k Base) (M : Fin k ≃ Fin k) (e : D.pos ≃ PosTitle D M)
    (l : PosTitle D M) : (newMatch D M e).symm l.1 = (e.symm l).1 := by
  rw [Equiv.symm_apply_eq, newMatch_pos, Equiv.apply_symm_apply]

lemma newMatch_symm_neg (D : DivData k Base) (M : Fin k ≃ Fin k) (e : D.pos ≃ PosTitle D M)
    {l : Fin k} (h : M.symm l ∉ D.pos) : (newMatch D M e).symm l = M.symm l := by
  rw [Equiv.symm_apply_eq, newMatch_neg D M e h, Equiv.apply_symm_apply]

lemma newMatch_symm_mem_iff (D : DivData k Base) (M : Fin k ≃ Fin k) (e : D.pos ≃ PosTitle D M)
    (l : Fin k) : (newMatch D M e).symm l ∈ D.pos ↔ M.symm l ∈ D.pos := by
  by_cases h : M.symm l ∈ D.pos
  · rw [newMatch_symm_pos D M e ⟨l, h⟩]; exact ⟨fun _ => h, fun _ => (e.symm ⟨l, h⟩).2⟩
  · rw [newMatch_symm_neg D M e h]

/-- The title of an option copy: the primary piece of `j` goes to `tPrim j`, her second piece to
`tSec j`. -/
noncomputable def optTitle (D : DivData k Base) (O : OptionData D.pos) (tPrim tSec : D.pos → Fin k)
    (l₀ : Fin k) (x : Bool × Fin D.p) : Fin k :=
  if h : ∃ u, castOpt D (Sum.elim O.prim O.second u) = x then
    Sum.elim tPrim tSec (Classical.choose h)
  else l₀

lemma optTitle_spec (D : DivData k Base) {O : OptionData D.pos}
    (hinj : Function.Injective (Sum.elim O.prim O.second)) (tPrim tSec : D.pos → Fin k)
    (l₀ : Fin k) (u : D.pos ⊕ D.pos) :
    optTitle D O tPrim tSec l₀ (castOpt D (Sum.elim O.prim O.second u)) = Sum.elim tPrim tSec u := by
  have h : ∃ u', castOpt D (Sum.elim O.prim O.second u') =
      castOpt D (Sum.elim O.prim O.second u) := ⟨u, rfl⟩
  unfold optTitle
  split
  · rename_i h'
    congr 1
    exact hinj (castOpt_injective D (Classical.choose_spec h'))
  · exact absurd h ‹_›

/-- **The routing after a restart**: base colors follow the plan, option copies go to their titles,
and positive buyers are rematched by `newM`. -/
noncomputable def restartPlan (D : DivData k Base) (R : RoundedPlan k Base) (O : OptionData D.pos)
    (newM : Fin k ≃ Fin k) : RoundedPlan k (DColor Base D.p) where
  m := R.m
  dest
    | .inl b => R.dest b
    | .inr x => .title (optTitle D O (fun j => newM j) (fun j => R.M j) R.l₀ x)
  part := R.part
  M := newM
  l₀ := R.l₀

/-- The runtime input of the restart layout: the bank `E`, the parent's graph and scores, the
division data, the routing of the base colors, the recorded chart of the successful restart, the
statistic `Q` and median score `cmed` of its options, the accuracies `η, δ`, the bank rate `γ₀`,
and the designated buyers. -/
structure RestartIn (k : ℕ) (Base : Type) where
  E : Chart
  G_div : BipOpenGraph (Fin k) (Fin k)
  preScores : Fin k → Fin k → ℝ
  D : DivData k Base
  R : RoundedPlan k Base
  L : List (RPiece k (DColor Base D.p))
  Q : ℝ → ℝ
  cmed : ℝ
  η : ℝ
  δ : ℝ
  γ₀ : ℝ
  des : Finset (Fin k)

namespace RestartIn

variable [DecidableEq Base] (I : RestartIn k Base)

/-- The recorded means `q_j` of the statistic. -/
noncomputable def q : Fin k → ℝ := DivisionToolkitV2.recStatMean I.L I.Q I.D.tot

/-- The recorded options. -/
noncomputable def opt : OptionData I.D.pos :=
  recOptionData I.D I.L I.q I.cmed I.η I.δ I.des

/-- The augmented-base data of Section B.4 (lines 1801–1816). -/
noncomputable def aug : AugmentData I.D.pos (PosTitle I.D I.R.M) (Option (Fin I.R.m))
    (FrTitle I.D I.R.M) :=
  AugmentData.ofOptions I.opt (augG I.G_div I.D I.R.M) (augM I.D I.R.M) (fun j => I.R.part j)
    (recBas I.preScores I.D I.R I.L) (recFrV I.preScores I.D I.R I.L)
    (fun i f => (i.1, f.1) ∈ I.G_div.edges) I.γ₀

/-- The new division matching. -/
noncomputable def newM : Fin k ≃ Fin k := newMatch I.D I.R.M I.aug.augRematch

/-- The routing of all colors. -/
noncomputable def plan : RoundedPlan k (DColor Base I.D.p) :=
  restartPlan I.D I.R I.opt I.newM

/-- **The restart layout** `res₁`. -/
noncomputable def layout : Layout k := roundedLayout I.E I.G_div I.preScores I.plan I.L

/-- **The intermediate division `res₁`** after a successful restart. -/
noncomputable def res : PhysicalDivisionResult k := I.layout.toResult

end RestartIn

end Routing

/-! ## Section 3: The values of the routed pieces

A title's grant after the restart consists of its base pieces, the second piece of its holder
under the plan's matching, and the primary piece of its holder under the new matching. Its value is
therefore the buyer's value of the augmented base, which is exactly what the augmented rematch of
`PhysicalDivision` works with (`tot_mul_finVal`). -/

section Values

open PhysicalDivision

variable {k : ℕ} {Color : Type}

lemma ownedSet_eq_biUnion' {G : List (Piece Color)} {ord : List Color}
    (hown : ∀ s ∈ G, ∀ c, s.own = some c → c ∈ ord) (P : Color → Bool) :
    ownedSet G P = ⋃ c ∈ ord.filter P, ownSet (some c) G := by
  ext x
  simp only [ownedSet, ownSet, Set.mem_iUnion, List.mem_filter, exists_prop]
  constructor
  · rintro ⟨s, hs, hP, hx⟩
    cases ho : s.own with
    | none => rw [ho] at hP; exact absurd hP Bool.false_ne_true
    | some c =>
        rw [ho] at hP
        exact ⟨c, ⟨hown s hs c ho, hP⟩, s, hs, ho, hx⟩
  · rintro ⟨c, ⟨-, hc⟩, s, hs, ho, hx⟩
    exact ⟨s, hs, by rw [ho]; exact hc, hx⟩

/-- **Accuracy of a set of colors**: if every color is granted within `e` of its intended total, the
pieces of the colors satisfying `P` are worth their intended total within `e` per color. -/
lemma ownedSet_acc (v : CakeValuation) {G : List (Piece Color)} (hG : GeoOK G) {ord : List Color}
    (hnd : ord.Nodup) (hown : ∀ s ∈ G, ∀ c, s.own = some c → c ∈ ord) (P : Color → Bool)
    (O : Color → ℝ) {e : ℝ} (hacc : ∀ c ∈ ord, |v.val (ownSet (some c) G) - O c| ≤ e) :
    |v.val (ownedSet G P) - ((ord.filter P).map O).sum| ≤ (ord.filter P).length * e := by
  rw [ownedSet_eq_biUnion' hown P, OracleDivOutcomes.val_biUnion_ownSet v hG _ (hnd.filter _)]
  exact OracleDivOutcomes.abs_sum_map_sub_le _ _ _ fun c hc => hacc c (List.mem_of_mem_filter hc)

lemma ownedSet_or (G : List (Piece Color)) (P P' : Color → Bool) :
    ownedSet G (fun c => P c || P' c) = ownedSet G P ∪ ownedSet G P' := by
  ext x
  simp only [ownedSet, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨s, hs, hP, hx⟩
    cases ho : s.own with
    | none => rw [ho] at hP; exact absurd hP Bool.false_ne_true
    | some c =>
        rw [ho] at hP
        simp only [ownedBy, Bool.or_eq_true] at hP
        rcases hP with h | h
        · exact Or.inl ⟨s, hs, by rw [ho]; exact h, hx⟩
        · exact Or.inr ⟨s, hs, by rw [ho]; exact h, hx⟩
  · rintro (⟨s, hs, hP, hx⟩ | ⟨s, hs, hP, hx⟩)
    · refine ⟨s, hs, ?_, hx⟩
      cases ho : s.own with
      | none => rw [ho] at hP; exact hP
      | some c =>
          rw [ho] at hP
          simp only [ownedBy] at hP ⊢
          simp [hP]
    · refine ⟨s, hs, ?_, hx⟩
      cases ho : s.own with
      | none => rw [ho] at hP; exact hP
      | some c =>
          rw [ho] at hP
          simp only [ownedBy] at hP ⊢
          simp [hP]

lemma val_ownedSet_or (v : CakeValuation) {G : List (Piece Color)} (hG : GeoOK G)
    {P P' : Color → Bool} (hPP' : ∀ c, P c = true → P' c = true → False) :
    v.val (ownedSet G (fun c => P c || P' c)) = v.val (ownedSet G P) + v.val (ownedSet G P') := by
  rw [ownedSet_or]
  exact v.val_union_disjoint (OracleDivOutcomes.ownedSet_disjoint hG hPP')
    (OracleDivOutcomes.measurableSet_ownedSet G P')

variable {Base : Type} [DecidableEq Base]

namespace RestartIn

variable (I : RestartIn k Base)

/-- Whether a color is an option copy routed to title `l`. -/
noncomputable def optToDest (l : Fin k) : DColor Base I.D.p → Bool
  | .inl _ => false
  | .inr x => decide (optTitle I.D I.opt (fun j => I.newM j) (fun j => I.R.M j) I.R.l₀ x = l)

lemma plan_toDest_title (l : Fin k) :
    I.plan.toDest (.title l) = fun c => baseToDest I.R (.title l) c || I.optToDest l c := by
  funext c
  cases c with
  | inl b =>
      simp only [RoundedPlan.toDest, plan, restartPlan, baseToDest, optToDest, Bool.or_false]
      congr 1
  | inr x => simp [RoundedPlan.toDest, plan, restartPlan, baseToDest, optToDest]

lemma plan_toDest_bank (p : Fin I.R.m) :
    I.plan.toDest (.bank p) = baseToDest I.R (.bank p) := by
  funext c
  cases c with
  | inl b =>
      simp only [RoundedPlan.toDest, plan, restartPlan, baseToDest]
      congr 1
  | inr x => simp [RoundedPlan.toDest, plan, restartPlan, baseToDest]

lemma plan_destSet_bank (G : List (Piece (DColor Base I.D.p))) (p : Fin I.R.m) :
    I.plan.destSet G (.bank p) = ownedSet G (baseToDest I.R (.bank p)) := by
  unfold RoundedPlan.destSet
  rw [plan_toDest_bank]

/-- The value of a title's grant splits into its base pieces and its option pieces. -/
lemma val_destSet_title (v : CakeValuation) (hG : GeoOK (geo I.L)) (l : Fin k) :
    v.val (I.plan.destSet (geo I.L) (.title l)) =
      v.val (ownedSet (geo I.L) (baseToDest I.R (.title l))) +
        v.val (ownedSet (geo I.L) (I.optToDest l)) := by
  unfold RoundedPlan.destSet
  rw [plan_toDest_title]
  refine val_ownedSet_or v hG fun c h₁ h₂ => ?_
  cases c with
  | inl b => simp [optToDest] at h₂
  | inr x => simp [baseToDest] at h₁

omit [DecidableEq Base] in
lemma augM_symm_val (l : PosTitle I.D I.R.M) : ((augM I.D I.R.M).symm l).1 = I.R.M.symm l.1 := rfl

lemma newM_pos (j : I.D.pos) : I.newM j = (I.aug.augRematch j).1 :=
  newMatch_pos I.D I.R.M I.aug.augRematch j

lemma newM_symm_pos (l : PosTitle I.D I.R.M) : I.newM.symm l.1 = (I.aug.augRematch.symm l).1 :=
  newMatch_symm_pos I.D I.R.M I.aug.augRematch l

lemma newM_neg {a : Fin k} (h : a ∉ I.D.pos) : I.newM a = I.R.M a :=
  newMatch_neg I.D I.R.M I.aug.augRematch h

lemma newM_symm_neg {l : Fin k} (h : I.R.M.symm l ∉ I.D.pos) : I.newM.symm l = I.R.M.symm l :=
  newMatch_symm_neg I.D I.R.M I.aug.augRematch h

lemma newM_symm_mem_iff (l : Fin k) : I.newM.symm l ∈ I.D.pos ↔ I.R.M.symm l ∈ I.D.pos :=
  newMatch_symm_mem_iff I.D I.R.M I.aug.augRematch l

/-- Every option color is the copy of a unique primary or second piece. -/
lemma exists_opt_preimage (hbij : Function.Bijective (Sum.elim I.opt.prim I.opt.second))
    (x : Bool × Fin I.D.p) : ∃ u, castOpt I.D (Sum.elim I.opt.prim I.opt.second u) = x := by
  obtain ⟨c, rfl⟩ := castOpt_surjective I.D x
  obtain ⟨u, hu⟩ := hbij.2 c
  exact ⟨u, by rw [hu]⟩

/-- The option pieces of a positive title: the primary piece of its new holder and the second
piece of its holder under the plan. -/
lemma optPart_pos (hbij : Function.Bijective (Sum.elim I.opt.prim I.opt.second))
    (l : PosTitle I.D I.R.M) :
    ownedSet (geo I.L) (I.optToDest l.1) =
      ownSet (some (.inr (castOpt I.D (I.opt.prim (I.aug.augRematch.symm l))))) (geo I.L) ∪
        ownSet (some (.inr (castOpt I.D (I.opt.second ((augM I.D I.R.M).symm l))))) (geo I.L) := by
  have hspec := optTitle_spec I.D hbij.1 (fun j => I.newM j) (fun j => I.R.M j) I.R.l₀
  -- the option colors routed to `l`
  have key : ∀ y : Bool × Fin I.D.p,
      optTitle I.D I.opt (fun j => I.newM j) (fun j => I.R.M j) I.R.l₀ y = l.1 ↔
        y = castOpt I.D (I.opt.prim (I.aug.augRematch.symm l)) ∨
          y = castOpt I.D (I.opt.second ((augM I.D I.R.M).symm l)) := by
    intro y
    obtain ⟨u, rfl⟩ := I.exists_opt_preimage hbij y
    rw [hspec u]
    constructor
    · intro h
      cases u with
      | inl j =>
          left
          have hj : I.aug.augRematch j = l := by
            apply Subtype.ext; rw [← I.newM_pos j]; exact h
          rw [← hj, Equiv.symm_apply_apply]; rfl
      | inr j =>
          right
          have hj : j = (augM I.D I.R.M).symm l := by
            apply Subtype.ext; rw [augM_symm_val, ← h]; simp
          rw [hj]; rfl
    · rintro (h | h)
      · have hu := castOpt_injective I.D h
        have hu' : u = Sum.inl (I.aug.augRematch.symm l) := hbij.1 hu
        subst hu'
        simp only [Sum.elim_inl]
        rw [I.newM_pos, Equiv.apply_symm_apply]
      · have hu := castOpt_injective I.D h
        have hu' : u = Sum.inr ((augM I.D I.R.M).symm l) := hbij.1 hu
        subst hu'
        simp only [Sum.elim_inr]
        rw [augM_symm_val, Equiv.apply_symm_apply]
  ext x
  simp only [ownedSet, ownSet, Set.mem_iUnion, Set.mem_union, exists_prop]
  constructor
  · rintro ⟨s, hs, hP, hx⟩
    cases ho : s.own with
    | none => rw [ho] at hP; exact absurd hP Bool.false_ne_true
    | some c =>
        rw [ho] at hP
        cases c with
        | inl b => exact absurd hP (by simp [ownedBy, optToDest])
        | inr y =>
            have hy : optTitle I.D I.opt (fun j => I.newM j) (fun j => I.R.M j) I.R.l₀ y = l.1 := by
              simpa [ownedBy, optToDest] using hP
            rcases (key y).mp hy with h | h
            · exact Or.inl ⟨s, hs, by rw [ho, h], hx⟩
            · exact Or.inr ⟨s, hs, by rw [ho, h], hx⟩
  · rintro (⟨s, hs, ho, hx⟩ | ⟨s, hs, ho, hx⟩)
    · refine ⟨s, hs, ?_, hx⟩
      rw [ho]
      simp only [ownedBy, optToDest, decide_eq_true_eq]
      exact (key _).mpr (Or.inl rfl)
    · refine ⟨s, hs, ?_, hx⟩
      rw [ho]
      simp only [ownedBy, optToDest, decide_eq_true_eq]
      exact (key _).mpr (Or.inr rfl)

/-- A frozen title receives no option pieces. -/
lemma optPart_frozen (hbij : Function.Bijective (Sum.elim I.opt.prim I.opt.second)) {f : Fin k}
    (hf : I.R.M.symm f ∉ I.D.pos) : ownedSet (geo I.L) (I.optToDest f) = ∅ := by
  have hspec := optTitle_spec I.D hbij.1 (fun j => I.newM j) (fun j => I.R.M j) I.R.l₀
  have key : ∀ y : Bool × Fin I.D.p,
      optTitle I.D I.opt (fun j => I.newM j) (fun j => I.R.M j) I.R.l₀ y ≠ f := by
    intro y
    obtain ⟨u, rfl⟩ := I.exists_opt_preimage hbij y
    rw [hspec u]
    cases u with
    | inl j =>
        simp only [Sum.elim_inl]
        rw [I.newM_pos j]
        intro h
        apply hf
        have := (I.aug.augRematch j).2
        rwa [h] at this
    | inr j =>
        simp only [Sum.elim_inr]
        intro h
        apply hf
        rw [← h, Equiv.symm_apply_apply]
        exact j.2
  ext x
  simp only [ownedSet, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
  intro s _ hP _
  cases ho : s.own with
  | none => rw [ho] at hP; exact Bool.false_ne_true hP
  | some c =>
      rw [ho] at hP
      cases c with
      | inl b => simp [ownedBy, optToDest] at hP
      | inr y =>
          have hy : optTitle I.D I.opt (fun j => I.newM j) (fun j => I.R.M j) I.R.l₀ y = f := by
            simpa [ownedBy, optToDest] using hP
          exact key y hy

lemma opt_raw (i : I.D.pos) (c : Bool × Fin (Fintype.card I.D.pos)) :
    I.opt.raw i c = DivisionToolkitV2.recGrantVal I.L (.inr (castOpt I.D c)) i / I.D.tot i := by
  obtain ⟨b, a⟩ := c
  cases b <;> rfl

end RestartIn

end Values

/-! ## Section 4: The restart hypotheses and the augmented rematch

We collect what a successful restart provides in `RestartHyp`: a correct, completely granted chart
of the bank, valid recorded options at the parameters of Section B.4, and base grants within `η` of
intended values with the margins of the plan (`RestartMargins`). Then `restart_core` applies
`PhysicalDivision.child_prescribed_division` to the augmented bases of the restart. -/

section Core

open PhysicalDivision

variable {k : ℕ} {Base : Type} [DecidableEq Base]

namespace RestartIn

variable (I : RestartIn k Base)

/-- In parent bank units, a positive title's final value is its physical score. -/
lemma tot_mul_finVal {W : Fin k → CakeValuation} (hOK : ChartOK W I.L)
    (hbij : Function.Bijective (Sum.elim I.opt.prim I.opt.second)) (i : I.D.pos)
    (htot : I.D.tot i ≠ 0) (l : PosTitle I.D I.R.M) :
    I.D.tot i * I.aug.finVal i l =
      I.preScores i l.1 + (W i).val (I.plan.destSet (geo I.L) (.title l.1)) := by
  have hne : (Sum.inr (castOpt I.D (I.opt.prim (I.aug.augRematch.symm l))) : DColor Base I.D.p) ≠
      .inr (castOpt I.D (I.opt.second ((augM I.D I.R.M).symm l))) := by
    intro h
    have h1 := castOpt_injective I.D (Sum.inr.inj h)
    have h2 := hbij.1 (a₁ := Sum.inl (I.aug.augRematch.symm l))
      (a₂ := Sum.inr ((augM I.D I.R.M).symm l)) h1
    exact Sum.inl_ne_inr h2
  rw [I.val_destSet_title (W i) hOK.1, I.optPart_pos hbij l,
    (W i).val_union_disjoint (disjoint_ownSet hOK.1 hne) (measurableSet_ownSet _ _)]
  have hBas : I.aug.Bas i l = (I.preScores i l.1 +
      (W i).val (ownedSet (geo I.L) (baseToDest I.R (.title l.1)))) / I.D.tot i := by
    show recBas I.preScores I.D I.R I.L i l = _
    unfold recBas baseRec
    rw [OracleDivOutcomes.sum_ownedPairs hOK]
  have hSec : I.aug.Sec i ((augM I.D I.R.M).symm l) =
      (W i).val (ownSet (some (.inr (castOpt I.D (I.opt.second ((augM I.D I.R.M).symm l)))))
        (geo I.L)) / I.D.tot i := by
    show I.opt.raw i (I.opt.second _) = _
    rw [opt_raw, DivisionToolkitV2.recGrantVal_eq hOK]
  have hPri : I.aug.Pri i (I.aug.augRematch.symm l) =
      (W i).val (ownSet (some (.inr (castOpt I.D (I.opt.prim (I.aug.augRematch.symm l)))))
        (geo I.L)) / I.D.tot i := by
    show I.opt.raw i (I.opt.prim _) = _
    rw [opt_raw, DivisionToolkitV2.recGrantVal_eq hOK]
  have hM : I.aug.M = augM I.D I.R.M := rfl
  unfold AugmentData.finVal AugmentData.aug
  rw [hM, hBas, hSec, hPri]
  field_simp
  ring

/-- In parent bank units, a frozen title's value is its physical score. -/
lemma tot_mul_FrV {W : Fin k → CakeValuation} (hOK : ChartOK W I.L)
    (hbij : Function.Bijective (Sum.elim I.opt.prim I.opt.second)) (i : I.D.pos)
    (htot : I.D.tot i ≠ 0) (f : FrTitle I.D I.R.M) :
    I.D.tot i * I.aug.FrV i f =
      I.preScores i f.1 + (W i).val (I.plan.destSet (geo I.L) (.title f.1)) := by
  rw [I.val_destSet_title (W i) hOK.1, I.optPart_frozen hbij f.2, (W i).val_empty, add_zero]
  show I.D.tot i * recFrV I.preScores I.D I.R I.L i f = _
  unfold recFrV baseRec
  rw [OracleDivOutcomes.sum_ownedPairs hOK]
  field_simp

end RestartIn

/-- **The margins of the plan after a restart** (Section B.4): the parts are proper and nonempty,
the parts are exactly the positive buyers, which are the buyers valuing `E` positively; the plan's
matching is perfect; the intended values `Tgt i d` of the base destinations support every
comparison inside a part, trail by `20 γ₀ + η` on every comparison leaving a part, and give each
bank `γ₀` of `E`; and frozen buyers hold exact favorites. -/
structure RestartMargins {n : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (E : Chart) (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ)
    (D : DivData k Base) (R : RoundedPlan k Base) (Tgt : Fin k → Dest k R.m → ℝ) (γ₀ η : ℝ) :
    Prop where
  m_pos : 1 ≤ R.m
  part_ne : ∀ p, ∃ i, R.part i = some p
  part_lt : ∀ p, ∃ i, R.part i ≠ some p
  part_pos : ∀ i, R.part i ≠ none ↔ i ∈ D.pos
  pos_iff : ∀ i, R.part i ≠ none ↔ 0 < (V (buyers i)).val E.toSet
  M_perf : G_div.IsPerfectMatching R.M
  within : ∀ i p l, R.part i = some p → (i, l) ∈ G_div.edges → R.part (R.M.symm l) = some p →
    preScores i l + Tgt i (.title l) ≤ preScores i (R.M i) + Tgt i (.title (R.M i))
  outside : ∀ i p l, R.part i = some p → (i, l) ∈ G_div.edges → R.part (R.M.symm l) ≠ some p →
    preScores i l + Tgt i (.title l) + (20 * γ₀ + η) * (V (buyers i)).val E.toSet ≤
      preScores i (R.M i) + Tgt i (.title (R.M i))
  bank_lo : ∀ i p, R.part i = some p → γ₀ * (V (buyers i)).val E.toSet ≤ Tgt i (.bank p)
  bank_hi : ∀ i p, R.part i ≠ none → Tgt i (.bank p) ≤ γ₀ * (V (buyers i)).val E.toSet
  null_fav : ∀ a b, R.part a = none → (a, b) ∈ G_div.edges → preScores a b ≤ preScores a (R.M a)

/-- **What a successful restart provides** (Section B.4): a correct recorded chart of the bank `E`
whose pieces are all granted, recorded totals equal to the values of `E`, valid recorded options at
`Λ = Λ(1000, D₀, k)` and `η = Λ^{10} γ₀` with `d > Λ η`, the margins of the plan, and base grants
within `η v_i(E)` of their intended values. -/
structure RestartHyp {n : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (I : RestartIn k Base) (Tgt : Fin k → Dest k I.R.m → ℝ) : Prop where
  E_valid : I.E.Valid
  chartOK : ChartOK (fun i => V (buyers i)) I.L
  cover : chartSet (geo I.L) = DivisionToolkit.unionSegIco I.E
  owned : ∀ s ∈ geo I.L, s.own ≠ none
  tot_eq : ∀ i, I.D.tot i = (V (buyers i)).val I.E.toSet
  opt_valid : I.opt.Valid
  k_pos : 1 ≤ k
  γ_pos : 0 < I.γ₀
  Λ_eq : I.D.Λ = Lam 1000 DivisionToolkitV2.divD0 k
  η_eq : I.η = I.D.Λ ^ 10 * I.γ₀
  d_gt : I.D.Λ * I.η < I.D.d
  margins : RestartMargins V buyers I.E I.G_div I.preScores I.D I.R Tgt I.γ₀ I.η
  acc : ∀ i ∈ I.D.pos, ∀ d,
    |(V (buyers i)).val (ownedSet (geo I.L) (baseToDest I.R d)) - Tgt i d| ≤
      I.η * (V (buyers i)).val I.E.toSet

/-- **The largest part after a restart** (Section B.4, lines 1741–1781): part `p₀` is the plan's
largest positive part `C`, more than half of all buyers, and the designated buyers lie in `C` and
number more than `7 s + 8`, where `s = k - |C|`. -/
structure LargestPart (I : RestartIn k Base) (p₀ : Fin I.R.m) : Prop where
  C_eq : Finset.univ.filter (fun i => I.R.part i = some p₀) = I.D.C
  half : k < 2 * I.D.C.card
  des_sub : I.des ⊆ I.D.C
  many : 7 * (k - I.D.C.card) + 8 < I.des.card

/-- The positive buyers of part `p₀`, as a set of `PB`. -/
def partSet (I : RestartIn k Base) (p₀ : Fin I.R.m) : Finset I.D.pos :=
  Finset.univ.filter fun j => I.R.part j = some p₀

namespace RestartHyp

variable {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {I : RestartIn k Base}
  {Tgt : Fin k → Dest k I.R.m → ℝ}

lemma pos_of_part (H : RestartHyp V buyers I Tgt) {i : Fin k} {p : Fin I.R.m}
    (hp : I.R.part i = some p) : i ∈ I.D.pos :=
  (H.margins.part_pos i).mp (by rw [hp]; exact Option.some_ne_none p)

lemma part_of_pos (H : RestartHyp V buyers I Tgt) {i : Fin k} (hi : i ∈ I.D.pos) :
    ∃ p, I.R.part i = some p :=
  Option.ne_none_iff_exists'.mp ((H.margins.part_pos i).mpr hi)

lemma val_pos (H : RestartHyp V buyers I Tgt) {i : Fin k} (hi : i ∈ I.D.pos) :
    0 < (V (buyers i)).val I.E.toSet :=
  (H.margins.pos_iff i).mp ((H.margins.part_pos i).mpr hi)

lemma tot_pos (H : RestartHyp V buyers I Tgt) {i : Fin k} (hi : i ∈ I.D.pos) : 0 < I.D.tot i := by
  rw [H.tot_eq]; exact H.val_pos hi

lemma η_nonneg (H : RestartHyp V buyers I Tgt) : 0 ≤ I.η := by
  rw [H.η_eq]
  have := (Lam_small (L₀ := 1000) (D₀ := DivisionToolkitV2.divD0) (k := k) le_rfl
    (by norm_num [DivisionToolkitV2.divD0]) H.k_pos).1
  rw [← H.Λ_eq] at this
  exact mul_nonneg (pow_nonneg this.le 10) H.γ_pos.le

lemma Λ_pos (H : RestartHyp V buyers I Tgt) : 0 < I.D.Λ := by
  have := (Lam_small (L₀ := 1000) (D₀ := DivisionToolkitV2.divD0) (k := k) le_rfl
    (by norm_num [DivisionToolkitV2.divD0]) H.k_pos).1
  rwa [← H.Λ_eq] at this

lemma Λ_le_half (H : RestartHyp V buyers I Tgt) : I.D.Λ ≤ 1 / 2 := by
  have := (Lam_small (L₀ := 1000) (D₀ := DivisionToolkitV2.divD0) (k := k) le_rfl
    (by norm_num [DivisionToolkitV2.divD0]) H.k_pos).2.1
  rwa [← H.Λ_eq] at this

lemma opt_nonneg (H : RestartHyp V buyers I Tgt) (x : Bool) (i : I.D.pos)
    (a : Fin (Fintype.card I.D.pos)) :
    0 ≤ DivisionToolkitV2.recGrantVal I.L (I.D.optColor x a) i / I.D.tot i := by
  rw [DivisionToolkitV2.recGrantVal_eq H.chartOK]
  exact div_nonneg ((V _).val_nonneg _) (H.tot_pos i.2).le

/-- The intended values of the positive titles, in parent bank units. -/
noncomputable def tgtN (Tgt : Fin k → Dest k I.R.m → ℝ) (i : I.D.pos) (l : PosTitle I.D I.R.M) :
    ℝ :=
  (I.preScores i l.1 + Tgt i (.title l.1)) / I.D.tot i

/-- The hypotheses of `AugmentData.ofOptions_valid` for the restart data. -/
lemma aug_inputs (H : RestartHyp V buyers I Tgt) :
    (∀ i a, 0 ≤ I.opt.X i a) ∧ (∀ i a, 0 ≤ I.opt.Y i a) ∧
    (∀ i, (i, augM I.D I.R.M i) ∈ (augG I.G_div I.D I.R.M).edges) ∧
    (∀ i l, |recBas I.preScores I.D I.R I.L i l - tgtN Tgt i l| ≤ I.opt.η) ∧
    (∀ i l, (i, l) ∈ (augG I.G_div I.D I.R.M).edges →
      I.R.part ((augM I.D I.R.M).symm l) = I.R.part i →
      tgtN Tgt i l ≤ tgtN Tgt i (augM I.D I.R.M i)) ∧
    (∀ i l, (i, l) ∈ (augG I.G_div I.D I.R.M).edges →
      I.R.part ((augM I.D I.R.M).symm l) ≠ I.R.part i →
      tgtN Tgt i l + 20 * I.γ₀ ≤ tgtN Tgt i (augM I.D I.R.M i)) ∧
    (∀ (i : I.D.pos) (f : FrTitle I.D I.R.M), (i.1, f.1) ∈ I.G_div.edges →
      recFrV I.preScores I.D I.R I.L i f + 20 * I.γ₀ ≤ tgtN Tgt i (augM I.D I.R.M i)) := by
  have hη0 := H.η_nonneg
  -- the base value of a destination, read from the records
  have hbase : ∀ (i : Fin k) d, baseRec I.R I.L d i =
      (V (buyers i)).val (ownedSet (geo I.L) (baseToDest I.R d)) := fun i d =>
    OracleDivOutcomes.sum_ownedPairs H.chartOK _ i
  refine ⟨fun i a => H.opt_nonneg true i a, fun i a => H.opt_nonneg false i a,
    fun i => mem_augG.mpr (H.margins.M_perf i), ?_, ?_, ?_, ?_⟩
  · intro i l
    have ht := H.tot_pos i.2
    have hacc := H.acc i i.2 (.title l.1)
    rw [← H.tot_eq] at hacc
    have heq : recBas I.preScores I.D I.R I.L i l - tgtN Tgt i l =
        ((V (buyers i)).val (ownedSet (geo I.L) (baseToDest I.R (.title l.1))) -
          Tgt i (.title l.1)) / I.D.tot i := by
      unfold recBas tgtN; rw [hbase]; ring
    rw [heq, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact hacc
  · intro i l hil hp
    obtain ⟨p, hip⟩ := H.part_of_pos i.2
    have ht := H.tot_pos i.2
    have hw := H.margins.within i p l.1 hip (mem_augG.mp hil) (by
      rw [← hip]; exact hp)
    unfold tgtN
    exact div_le_div_of_nonneg_right hw ht.le
  · intro i l hil hp
    obtain ⟨p, hip⟩ := H.part_of_pos i.2
    have ht := H.tot_pos i.2
    have hw := H.margins.outside i p l.1 hip (mem_augG.mp hil) (by
      rw [← hip]; exact hp)
    rw [← H.tot_eq] at hw
    have hMi : ((augM I.D I.R.M) i).1 = I.R.M i := rfl
    unfold tgtN
    rw [div_add' _ _ _ ht.ne', div_le_div_iff_of_pos_right ht, hMi]
    nlinarith [mul_nonneg hη0 ht.le]
  · intro i f hif
    obtain ⟨p, hip⟩ := H.part_of_pos i.2
    have ht := H.tot_pos i.2
    have hnone : I.R.part (I.R.M.symm f.1) ≠ some p := by
      intro h
      exact f.2 (H.pos_of_part h)
    have hw := H.margins.outside i p f.1 hip hif hnone
    have hacc := (abs_le.mp (H.acc i i.2 (.title f.1))).2
    rw [← H.tot_eq] at hw hacc
    have hMi : ((augM I.D I.R.M) i).1 = I.R.M i := rfl
    unfold recFrV tgtN
    rw [hbase, div_add' _ _ _ ht.ne', div_le_div_iff_of_pos_right ht, hMi]
    nlinarith [mul_nonneg hη0 ht.le]

/-- The augmented-base data of the restart is valid (Section B.4, lines 1801–1816). -/
theorem aug_valid (H : RestartHyp V buyers I Tgt) : I.aug.Valid := by
  obtain ⟨hX0, hY0, hM, hBas, hTw, hTo, hFr⟩ := H.aug_inputs
  exact AugmentData.ofOptions_valid (T := tgtN Tgt) H.opt_valid hX0 hY0 hM hBas hTw hTo hFr

lemma partSet_card (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀) :
    (partSet I p₀).card = I.D.C.card := by
  rw [← hC.C_eq]
  refine Finset.card_bij (fun j _ => j.1) (fun j hj => ?_) (fun j₁ _ j₂ _ h => Subtype.ext h)
    (fun i hi => ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · have hip : I.R.part i = some p₀ := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i, H.pos_of_part hip⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip⟩, rfl⟩

lemma C_sub_pos (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀) :
    I.D.C ⊆ I.D.pos := by
  intro i hi
  rw [← hC.C_eq] at hi
  exact H.pos_of_part (Finset.mem_filter.mp hi).2

omit [DecidableEq Base] in
lemma card_pos_le (I : RestartIn k Base) : Fintype.card I.D.pos ≤ k := by
  rw [Fintype.card_coe]
  simpa using Finset.card_le_univ I.D.pos

lemma des_card (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀) :
    I.opt.Des.card = I.des.card := by
  show (I.des.subtype (· ∈ I.D.pos)).card = _
  rw [Finset.card_subtype, Finset.filter_true_of_mem]
  intro i hi
  exact H.C_sub_pos hC (hC.des_sub hi)

/-- **The core of a successful restart**: Section B.4's passage to the child
(`PhysicalDivision.child_prescribed_division`) for the restart data, together with the facts of
the augmented rematch that the layout needs (it is a perfect matching inside the parts and keeps
every buyer in her part). -/
theorem core (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀) :
    (I.aug.augRematch ∈ I.aug.withinGraph.perfectMatchings ∧
      ∀ j, I.aug.part (I.aug.M.symm (I.aug.augRematch j)) = I.aug.part j) ∧
    Function.Bijective (Sum.elim I.opt.prim I.opt.second) ∧
    (I.opt.Des.card < 3 * ((partSet I p₀).filter (fun i => I.opt.primX i = true)).card ∧
      I.opt.Des.card < 3 * ((partSet I p₀).filter (fun i => I.opt.primX i = false)).card) ∧
    (∀ i l, (i, l) ∈ I.aug.withinGraph.edges →
      I.aug.finVal i l + I.aug.combinedSubsidy l +
          (if I.aug.fam (I.aug.augRematch.symm l) ≠ I.aug.fam i then I.aug.g / 2 else 0) ≤
        I.aug.finVal i (I.aug.augRematch i) + I.aug.combinedSubsidy (I.aug.augRematch i)) ∧
    (∀ l l', I.aug.combinedSubsidy l - I.aug.combinedSubsidy l' ≤ (9 * (k : ℝ) + 6) * I.η) ∧
    (∀ i l, (i, l) ∈ I.aug.withinGraph.edges →
      I.aug.finVal i l - I.aug.finVal i (I.aug.augRematch i) ≤ (9 * (k : ℝ) + 6) * I.η) ∧
    (∀ i l, (i, l) ∈ I.aug.G.edges → I.aug.part (I.aug.M.symm l) ≠ I.aug.part i →
      I.aug.finVal i l + 18 * I.γ₀ < I.aug.finVal i (I.aug.augRematch i)) ∧
    (∀ i f, I.aug.FrOpen i f → I.aug.FrV i f + 18 * I.γ₀ < I.aug.finVal i (I.aug.augRematch i)) ∧
    I.γ₀ + I.η < 18 * I.γ₀ ∧
    Lam 1000 DivisionToolkitV2.divD0 I.D.C.card ^ 30 ≤ Lam 1000 DivisionToolkitV2.divD0 k ^ 15 ∧
    20 * (k : ℝ) ^ 2 * I.D.Λ ^ 20 ≤ tauK I.D.C.card * I.D.Λ ^ 15 ∧
    4 * I.D.Λ ^ 15 < I.D.Λ ^ 12 / (32 * Fintype.card I.D.pos) -
      2 * (20 * (k : ℝ) ^ 2 * I.D.Λ ^ 20) ∧
    (k : ℝ) * (9 * k + 6) * I.D.Λ ^ 10 < 1 / 4 ∧
    (9 * (k : ℝ) + 6) * I.η / (I.γ₀ - I.η) ≤ 2 * (9 * (k : ℝ) + 6) * I.D.Λ ^ 10 := by
  obtain ⟨hX0, hY0, hM, hBas, hTw, hTo, hFr⟩ := H.aug_inputs
  have hA := H.aug_valid
  obtain ⟨hmatch, -⟩ := AugmentData.augment_rematch_spec I.aug hA
  have hCs : (Finset.univ \ partSet I p₀).card ≤ k - I.D.C.card := by
    rw [Finset.card_univ_sdiff, H.partSet_card hC]
    have := card_pos_le I
    omega
  have ht : 7 * (k - I.D.C.card) + 8 < I.opt.Des.card := by
    rw [H.des_card hC]; exact hC.many
  have hkC1 : 1 ≤ I.D.C.card := by have := hC.half; omega
  have hkCle : I.D.C.card ≤ k := by simpa using Finset.card_le_univ I.D.C
  have hcore := child_prescribed_division (O := I.opt) H.opt_valid hX0 hY0
    (G := augG I.G_div I.D I.R.M) (M := augM I.D I.R.M) (part := fun j => I.R.part j)
    (Bas := recBas I.preScores I.D I.R I.L) (T := tgtN Tgt) (FrV := recFrV I.preScores I.D I.R I.L)
    (FrOpen := fun i f => (i.1, f.1) ∈ I.G_div.edges) (L₀ := 1000)
    (D₀ := DivisionToolkitV2.divD0) (k := k) (kC := I.D.C.card) (γ₀ := I.γ₀) H.γ_pos le_rfl
    (by norm_num [DivisionToolkitV2.divD0]) H.k_pos (card_pos_le I) H.Λ_eq H.η_eq hM hBas hTw hTo
    hFr (partSet I p₀) (k - I.D.C.card) hCs ht hkC1 hC.half hkCle
  exact ⟨hmatch, hcore⟩

end RestartHyp

end Core

/-! ## Section 5: The intermediate division `res₁`

The restart layout satisfies the physical margins of Section 1: inside a part the augmented rematch
falls short by at most `(9k + 6) η`, which is below `τ_k (γ₀ - η)`, a `τ_k` fraction of the part's
bank, and outside the parts it leads by more than `18 γ₀`, which covers two banks worth at most
`γ₀ + η` each. -/

section Res1

open PhysicalDivision

/-- `τ_k = N^{-12}` in the notation of `PhysicalDivision`. -/
lemma tauK_eq_tauParam (k : ℕ) : tauK k = tauParam k := by
  unfold tauK tauParam bigN
  push_cast
  rw [inv_pow]

/-- The within-part shortfall after a restart fits the entrance tolerance:
`(9k + 6) Λ^{10} ≤ τ_k (1 - Λ^{10})`. -/
lemma within_shortfall_le_tau {k : ℕ} (hk : 1 ≤ k) :
    (9 * (k : ℝ) + 6) * Lam 1000 DivisionToolkitV2.divD0 k ^ 10 ≤
      tauParam k * (1 - Lam 1000 DivisionToolkitV2.divD0 k ^ 10) := by
  obtain ⟨hΛ0, hΛh, -, -, hΛ5, -⟩ := Lam_small (L₀ := 1000) (D₀ := DivisionToolkitV2.divD0)
    (k := k) le_rfl (by norm_num [DivisionToolkitV2.divD0]) hk
  rw [tauK_eq_tauParam] at hΛ5
  set Λ := Lam 1000 DivisionToolkitV2.divD0 k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hτ0 : 0 < tauParam k := tauParam_pos (by omega)
  have h5 : Λ ^ 5 ≤ 1 / 32 := by
    calc Λ ^ 5 ≤ (1 / 2) ^ 5 := pow_le_pow_left₀ hΛ0.le hΛh 5
      _ = 1 / 32 := by norm_num
  have h50 : 0 ≤ Λ ^ 5 := pow_nonneg hΛ0.le 5
  have h10 : Λ ^ 10 = Λ ^ 5 * Λ ^ 5 := by ring
  have hτ5 : 20 * (k : ℝ) ^ 2 * Λ ^ 5 ≤ tauParam k := by
    rw [le_div_iff₀ (by positivity)] at hΛ5
    linarith
  -- `(9k + 6) Λ^5 ≤ τ_k`, since `9k + 6 ≤ 20 k²`
  have hk2 : 9 * (k : ℝ) + 6 ≤ 20 * (k : ℝ) ^ 2 := by nlinarith
  have h1 : (9 * (k : ℝ) + 6) * Λ ^ 5 ≤ tauParam k :=
    (mul_le_mul_of_nonneg_right hk2 h50).trans hτ5
  have h55 : Λ ^ 5 * Λ ^ 5 ≤ 1 / 1024 := by
    calc Λ ^ 5 * Λ ^ 5 ≤ (1 / 32) * (1 / 32) := mul_le_mul h5 h5 h50 (by norm_num)
      _ = 1 / 1024 := by norm_num
  have h2 : (9 * (k : ℝ) + 6) * Λ ^ 5 * Λ ^ 5 ≤ tauParam k * Λ ^ 5 :=
    mul_le_mul_of_nonneg_right h1 h50
  have h3 : tauParam k * Λ ^ 5 ≤ tauParam k * (1 / 32) := mul_le_mul_of_nonneg_left h5 hτ0.le
  have h4 : tauParam k * (1 - 1 / 1024) ≤ tauParam k * (1 - Λ ^ 5 * Λ ^ 5) :=
    mul_le_mul_of_nonneg_left (by linarith) hτ0.le
  rw [h10]
  nlinarith

variable {k : ℕ} {Base : Type} [DecidableEq Base]

namespace RestartHyp

variable {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {I : RestartIn k Base}
  {Tgt : Fin k → Dest k I.R.m → ℝ}

lemma phys_finVal (H : RestartHyp V buyers I Tgt)
    (hbij : Function.Bijective (Sum.elim I.opt.prim I.opt.second)) (i : I.D.pos)
    (l : PosTitle I.D I.R.M) :
    I.D.tot i * I.aug.finVal i l =
      I.preScores i l.1 + (V (buyers i)).val (I.plan.destSet (geo I.L) (.title l.1)) :=
  I.tot_mul_finVal (W := fun i => V (buyers i)) H.chartOK hbij i (H.tot_pos i.2).ne' l

lemma phys_FrV (H : RestartHyp V buyers I Tgt)
    (hbij : Function.Bijective (Sum.elim I.opt.prim I.opt.second)) (i : I.D.pos)
    (f : FrTitle I.D I.R.M) :
    I.D.tot i * I.aug.FrV i f =
      I.preScores i f.1 + (V (buyers i)).val (I.plan.destSet (geo I.L) (.title f.1)) :=
  I.tot_mul_FrV (W := fun i => V (buyers i)) H.chartOK hbij i (H.tot_pos i.2).ne' f

/-- Every bank is worth at most `(γ₀ + η) v_i(E)` to a positive buyer. -/
lemma bank_val_le (H : RestartHyp V buyers I Tgt) {i : Fin k} (hi : i ∈ I.D.pos)
    (q : Fin I.R.m) :
    (V (buyers i)).val (I.plan.destSet (geo I.L) (.bank q)) ≤
      (I.γ₀ + I.η) * (V (buyers i)).val I.E.toSet := by
  rw [I.plan_destSet_bank]
  have h1 := (abs_le.mp (H.acc i hi (.bank q))).2
  have h2 := H.margins.bank_hi i q ((H.margins.part_pos i).mpr hi)
  linarith

/-- A positive buyer's own bank is worth at least `(γ₀ - η) v_i(E)` to her. -/
lemma bank_val_ge (H : RestartHyp V buyers I Tgt) {i : Fin k} {q : Fin I.R.m}
    (hiq : I.R.part i = some q) :
    (I.γ₀ - I.η) * (V (buyers i)).val I.E.toSet ≤
      (V (buyers i)).val (I.plan.destSet (geo I.L) (.bank q)) := by
  rw [I.plan_destSet_bank]
  have h1 := (abs_le.mp (H.acc i (H.pos_of_part hiq) (.bank q))).1
  have h2 := H.margins.bank_lo i q hiq
  linarith

lemma η_le_γ (H : RestartHyp V buyers I Tgt) : I.η ≤ I.γ₀ := by
  rw [H.η_eq]
  have h0 := H.Λ_pos
  have h1 := H.Λ_le_half
  have : I.D.Λ ^ 10 ≤ 1 := pow_le_one₀ h0.le (by linarith)
  nlinarith [H.γ_pos]

lemma newM_mem (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀)
    (j : I.D.pos) : (j, I.aug.augRematch j) ∈ I.aug.withinGraph.edges :=
  BipOpenGraph.mem_perfectMatchings.mp (H.core hC).1.1 j

/-- The augmented rematch keeps every positive buyer in her part. -/
lemma part_newM_symm (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀)
    (l : PosTitle I.D I.R.M) :
    I.R.part (I.R.M.symm l.1) = I.R.part (I.newM.symm l.1) := by
  have h := (H.core hC).1.2 (I.aug.augRematch.symm l)
  rw [Equiv.apply_symm_apply] at h
  rw [I.newM_symm_pos]
  exact h

/-- **The physical margins of the restart layout.** -/
theorem physMargins (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀) :
    PhysMargins V buyers I.E I.G_div I.preScores I.plan (geo I.L) := by
  obtain ⟨-, hbij, -, -, -, hshort, hout, hfr, -, -, -, -, -, -⟩ := H.core hC
  have hη0 := H.η_nonneg
  have hηγ := H.η_le_γ
  have hγ := H.γ_pos
  have hplanM : I.plan.M = I.newM := rfl
  have hplanP : I.plan.part = I.R.part := rfl
  refine
    { m_pos := H.margins.m_pos
      part_ne := H.margins.part_ne
      part_lt := H.margins.part_lt
      pos_iff := H.margins.pos_iff
      M_perf := ?_
      within := ?_
      outside := ?_
      frozen := ?_
      null_fav := ?_ }
  · intro j
    rw [hplanM]
    by_cases hj : j ∈ I.D.pos
    · have := H.newM_mem hC ⟨j, hj⟩
      rw [AugmentData.mem_withinGraph_edges] at this
      have h2 := mem_augG.mp this.1
      rw [show I.newM j = I.newM (⟨j, hj⟩ : I.D.pos) from rfl, I.newM_pos]
      exact h2
    · rw [I.newM_neg hj]; exact H.margins.M_perf j
  · intro i p l hip hil hlp
    rw [hplanP] at hip hlp
    rw [hplanM] at hlp ⊢
    have hi : i ∈ I.D.pos := H.pos_of_part hip
    have hl0 : I.newM.symm l ∈ I.D.pos := H.pos_of_part hlp
    have hl : I.R.M.symm l ∈ I.D.pos := (I.newM_symm_mem_iff l).mp hl0
    set l' : PosTitle I.D I.R.M := ⟨l, hl⟩
    set i' : I.D.pos := ⟨i, hi⟩
    have hwg : (i', l') ∈ I.aug.withinGraph.edges := by
      rw [AugmentData.mem_withinGraph_edges]
      refine ⟨mem_augG.mpr hil, ?_⟩
      show I.R.part (I.R.M.symm l) = I.R.part i
      rw [H.part_newM_symm hC l', hlp, hip]
    have hs := hshort i' l' hwg
    have e1 := H.phys_finVal hbij i' l'
    have e2 := H.phys_finVal hbij i' (I.aug.augRematch i')
    rw [← I.newM_pos i'] at e2
    have ht := H.tot_pos hi
    have hbank := H.bank_val_ge hip
    have htau := within_shortfall_le_tau H.k_pos
    rw [← H.Λ_eq] at htau
    have hvE : I.D.tot i = (V (buyers i)).val I.E.toSet := H.tot_eq i
    -- the shortfall in physical units
    have hs' : I.D.tot i * I.aug.finVal i' l' - I.D.tot i * I.aug.finVal i' (I.aug.augRematch i') ≤
        I.D.tot i * ((9 * (k : ℝ) + 6) * I.η) := by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hs ht.le
    have hkey : (9 * (k : ℝ) + 6) * I.η ≤ tauParam k * (I.γ₀ - I.η) := by
      rw [H.η_eq]
      have := mul_le_mul_of_nonneg_right htau hγ.le
      nlinarith
    have hkey' : I.D.tot i * ((9 * (k : ℝ) + 6) * I.η) ≤
        tauParam k * (V (buyers i)).val (I.plan.destSet (geo I.L) (.bank p)) := by
      have hτ0 := tauParam_nonneg k
      calc I.D.tot i * ((9 * (k : ℝ) + 6) * I.η)
          ≤ I.D.tot i * (tauParam k * (I.γ₀ - I.η)) := mul_le_mul_of_nonneg_left hkey ht.le
        _ = tauParam k * ((I.γ₀ - I.η) * (V (buyers i)).val I.E.toSet) := by rw [hvE]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbank hτ0
    linarith
  · intro i p l p' hip hil hlp hne
    rw [hplanP] at hip hlp
    rw [hplanM] at hlp ⊢
    have hi : i ∈ I.D.pos := H.pos_of_part hip
    have hl0 : I.newM.symm l ∈ I.D.pos := H.pos_of_part hlp
    have hl : I.R.M.symm l ∈ I.D.pos := (I.newM_symm_mem_iff l).mp hl0
    set l' : PosTitle I.D I.R.M := ⟨l, hl⟩
    set i' : I.D.pos := ⟨i, hi⟩
    have hge : (i', l') ∈ I.aug.G.edges := mem_augG.mpr hil
    have hpart : I.aug.part (I.aug.M.symm l') ≠ I.aug.part i' := by
      show I.R.part (I.R.M.symm l) ≠ I.R.part i
      rw [H.part_newM_symm hC l', hlp, hip]
      exact fun h => hne (Option.some.inj h)
    have ho := hout i' l' hge hpart
    have e1 := H.phys_finVal hbij i' l'
    have e2 := H.phys_finVal hbij i' (I.aug.augRematch i')
    rw [← I.newM_pos i'] at e2
    have ht := H.tot_pos hi
    have hb1 := H.bank_val_le hi p
    have hb2 := H.bank_val_le hi p'
    have hvE : I.D.tot i = (V (buyers i)).val I.E.toSet := H.tot_eq i
    have ho' : I.D.tot i * I.aug.finVal i' l' + I.D.tot i * (18 * I.γ₀) <
        I.D.tot i * I.aug.finVal i' (I.aug.augRematch i') := by
      rw [← mul_add]; exact mul_lt_mul_of_pos_left ho ht
    rw [hvE] at ho'
    nlinarith
  · intro i p l hip hil hlp
    rw [hplanP] at hip hlp
    rw [hplanM] at hlp ⊢
    have hi : i ∈ I.D.pos := H.pos_of_part hip
    have hl0 : I.newM.symm l ∉ I.D.pos := fun h =>
      ((H.margins.part_pos _).mpr h) hlp
    have hl : I.R.M.symm l ∉ I.D.pos := fun h => hl0 ((I.newM_symm_mem_iff l).mpr h)
    set f : FrTitle I.D I.R.M := ⟨l, hl⟩
    set i' : I.D.pos := ⟨i, hi⟩
    have ho := hfr i' f hil
    have e1 := H.phys_FrV hbij i' f
    have e2 := H.phys_finVal hbij i' (I.aug.augRematch i')
    rw [← I.newM_pos i'] at e2
    have ht := H.tot_pos hi
    have hb1 := H.bank_val_le hi p
    have hvE : I.D.tot i = (V (buyers i)).val I.E.toSet := H.tot_eq i
    have ho' : I.D.tot i * I.aug.FrV i' f + I.D.tot i * (18 * I.γ₀) <
        I.D.tot i * I.aug.finVal i' (I.aug.augRematch i') := by
      rw [← mul_add]; exact mul_lt_mul_of_pos_left ho ht
    rw [hvE] at ho'
    nlinarith
  · intro a b ha hab
    rw [hplanP] at ha
    rw [hplanM]
    have hna : a ∉ I.D.pos := fun h => ((H.margins.part_pos a).mpr h) ha
    rw [I.newM_neg hna]
    exact H.margins.null_fav a b ha hab

end RestartHyp

end Res1

section Res1Valid

open PhysicalDivision

variable {k : ℕ} {Base : Type} [DecidableEq Base]

/-- The child of `res₁` built for part `p₀`. -/
noncomputable def RestartIn.cidx (I : RestartIn k Base) (p₀ : Fin I.R.m) : Fin I.res.numChildren := p₀

namespace RestartHyp

variable {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {I : RestartIn k Base}
  {Tgt : Fin k → Dest k I.R.m → ℝ}

/-- **The restart layout is a valid layout.** -/
theorem layout_hyp (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀) :
    I.layout.Hyp V buyers I.E I.G_div I.preScores :=
  roundedLayout_hyp_phys H.E_valid H.chartOK H.cover H.owned (H.physMargins hC)

/-- **`res₁` satisfies every semantic clause of `PhysicalDivisionResult.Valid`.** -/
theorem semValid (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀) :
    OracleDivAtoms.SemValid V buyers I.E I.G_div I.preScores I.res := by
  have HL := H.layout_hyp hC
  obtain ⟨hsum, hsub⟩ := Layout.sum_Gc_card_le HL
  have hv := Layout.valid (C_div := 0) (m_div := 0) (e_plus := 0) HL
    (by rw [zero_add, hsum]; exact Finset.card_le_card hsub) (Nat.zero_le _)
  exact (OracleDivAtoms.valid_iff.mp hv).1

/-- **Closed edges of `res₁`**: the restart closes no charged comparisons (`e₁ = 0`). -/
theorem edges (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀) :
    0 + ∑ c : Fin I.res.numChildren, (I.res.child c).G.numEdges ≤ I.G_div.numEdges := by
  have HL := H.layout_hyp hC
  obtain ⟨hsum, hsub⟩ := Layout.sum_Gc_card_le HL
  have h : ∑ c : Fin I.layout.m, (I.layout.child c).G.numEdges =
      ∑ c : Fin I.layout.m, (I.layout.Gc c).card :=
    Finset.sum_congr rfl fun c _ => I.layout.child_numEdges c (fun e he => (HL.Gc_sub c e he).2)
  rw [zero_add]
  change ∑ c : Fin I.layout.m, (I.layout.child c).G.numEdges ≤ _
  rw [h, hsum]
  exact Finset.card_le_card hsub

/-- **The flattening margin of `res₁`** at the largest child (Section B.4: outside comparisons
trail by more than `18 γ₀`, which covers two banks). -/
theorem flatMargin (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀) :
    OracleDivAtoms.FlatMargin V buyers I.G_div I.preScores I.res (I.cidx p₀) :=
  roundedLayout_flatMargin H.E_valid H.chartOK (H.physMargins hC) p₀

lemma child_buyer_part (p₀ : Fin I.R.m) (a' : Fin (I.res.child (I.cidx p₀)).k_sub) :
    I.R.part ((I.res.child (I.cidx p₀)).buyers a') = some p₀ :=
  (Finset.mem_filter.mp (I.layout.childBuyers_mem p₀ a')).2

lemma child_bank_toSet (H : RestartHyp V buyers I Tgt) (p₀ : Fin I.R.m) :
    (I.res.child (I.cidx p₀)).bank.toSet = I.plan.destSet (geo I.L) (.bank p₀) := by
  show ((roundedLayout I.E I.G_div I.preScores I.plan I.L).bank p₀).toSet = _
  exact OracleDivOutcomes.bank_toSet (E := I.E) (G_div := I.G_div) (preScores := I.preScores)
    (R := I.plan) H.chartOK p₀

/-- **The bank of the largest child** is worth `γ₀ ± η` of `E` to each of its buyers. -/
theorem child_bank_val (H : RestartHyp V buyers I Tgt) (p₀ : Fin I.R.m)
    (a' : Fin (I.res.child (I.cidx p₀)).k_sub) :
    0 < (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val I.E.toSet ∧
    (I.γ₀ - I.η) * (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val I.E.toSet ≤
      (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val (I.res.child (I.cidx p₀)).bank.toSet ∧
    (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val (I.res.child (I.cidx p₀)).bank.toSet ≤
      (I.γ₀ + I.η) * (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val I.E.toSet := by
  have hp := child_buyer_part (I := I) p₀ a'
  have hi := H.pos_of_part hp
  rw [H.child_bank_toSet p₀]
  exact ⟨H.val_pos hi, H.bank_val_ge hp, H.bank_val_le hi p₀⟩

lemma child_bank_pos (H : RestartHyp V buyers I Tgt) (p₀ : Fin I.R.m)
    (a' : Fin (I.res.child (I.cidx p₀)).k_sub) :
    0 < (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val (I.res.child (I.cidx p₀)).bank.toSet := by
  obtain ⟨h0, h1, -⟩ := H.child_bank_val p₀ a'
  have hηγ : I.η < I.γ₀ := by
    rw [H.η_eq]
    have h0 := H.Λ_pos
    have h1 := H.Λ_le_half
    have : I.D.Λ ^ 10 < 1 := pow_lt_one₀ h0.le (by linarith) (by norm_num)
    nlinarith [H.γ_pos]
  have := mul_pos (sub_pos.mpr hηγ) h0
  linarith

/-- **Every buyer of the largest child values its bank positively**, so the null hypothesis of
the flattening holds. -/
theorem child_null (H : RestartHyp V buyers I Tgt) (p₀ : Fin I.R.m) :
    ∀ a' : Fin (I.res.child (I.cidx p₀)).k_sub,
      (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val (I.res.child (I.cidx p₀)).bank.toSet =
          0 →
        (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val I.E.toSet = 0 := by
  intro a' h
  exact absurd h (H.child_bank_pos p₀ a').ne'

/-- The size of the largest child is `|C|`. -/
lemma child_k_sub {p₀ : Fin I.R.m} (hC : LargestPart I p₀) :
    (I.res.child (I.cidx p₀)).k_sub = I.D.C.card := by
  show (I.layout.S p₀).card = _
  rw [← hC.C_eq]
  congr 1

/-- The banks of `res₁` are pieces of the recorded chart, read in `0` queries. -/
lemma child_bank_length_le (c : Fin I.res.numChildren) :
    (I.res.child c).bank.segs.length ≤ I.L.length := by
  change ((OracleDivOutcomes.sortPairs (ownedPairs I.L (I.plan.toDest (.bank c)))).map
    Prod.fst).length ≤ _
  rw [List.length_map, OracleDivOutcomes.sortPairs, List.length_insertionSort, ownedPairs,
    List.length_map]
  exact List.length_filter_le _ _

end RestartHyp

end Res1Valid

/-! ## Section 6: The prescribed plan of the largest child

In `C` we shift the combined subsidies to minimum zero and divide them by `γ₀`, to obtain constant
rates in child units (Section B.4, lines 1817–1826). The two primary families are the two sides of
the plan. A buyer values her new bank at `z_i = (γ₀ ± η) v_i(E)`, so the change of units costs at
most `R η / (γ₀ (γ₀ - η)) ≤ 20 k² Λ^{20}` per comparison. Inside a family this fits the child's
entrance tolerance at parameter `Λ^{15}`, and across families the advantage `g / 2` leaves more
than `4 Λ^{15}`. -/

section ChildPlan

open PhysicalDivision

/-- **The change of units** (Section B.4, lines 1817–1822): a comparison supported in parent units
with advantage `bonus`, rescaled by a bank worth `z = (γ₀ ± η) t`, keeps the advantage up to
`R η t / γ₀`. -/
lemma unit_change {t z γ₀ η R fl fi cl ci m bonus : ℝ} (hγ : 0 < γ₀) (ht : 0 ≤ t)
    (hsup : fl + cl + bonus ≤ fi + ci) (hR1 : cl - ci ≤ R) (hR2 : ci - cl ≤ R)
    (hz1 : z ≤ (γ₀ + η) * t) (hz2 : (γ₀ - η) * t ≤ z) :
    (t * fl + (cl - m) / γ₀ * z) - (t * fi + (ci - m) / γ₀ * z) ≤
      -(bonus * t) + R * (η * t) / γ₀ := by
  have heq : (t * fl + (cl - m) / γ₀ * z) - (t * fi + (ci - m) / γ₀ * z) =
      t * (fl - fi) + (cl - ci) * (z - γ₀ * t) / γ₀ + (cl - ci) * t := by
    field_simp; ring
  rw [heq]
  have h1 : t * (fl - fi) ≤ t * (ci - cl - bonus) := mul_le_mul_of_nonneg_left (by linarith) ht
  have hR0 : 0 ≤ R := by linarith
  have ha : |cl - ci| ≤ R := abs_le.mpr ⟨by linarith, hR1⟩
  have hb : |z - γ₀ * t| ≤ η * t := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : (cl - ci) * (z - γ₀ * t) ≤ R * (η * t) := by
    calc (cl - ci) * (z - γ₀ * t) ≤ |(cl - ci) * (z - γ₀ * t)| := le_abs_self _
      _ = |cl - ci| * |z - γ₀ * t| := abs_mul _ _
      _ ≤ R * (η * t) := mul_le_mul ha hb (abs_nonneg _) hR0
  have h3 : (cl - ci) * (z - γ₀ * t) / γ₀ ≤ R * (η * t) / γ₀ := div_le_div_of_nonneg_right h2 hγ.le
  nlinarith

/-- The error of the change of units: `(9k + 6) η · η t / γ₀ ≤ 20 k² Λ^{20} z`. -/
lemma unit_error_le {k : ℕ} (hk : 2 ≤ k) {Λ γ₀ η t z : ℝ} (hγ : 0 < γ₀) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ 1 / 2) (hη : η = Λ ^ 10 * γ₀) (ht : 0 ≤ t) (hz : (γ₀ - η) * t ≤ z) :
    (9 * (k : ℝ) + 6) * η * (η * t) / γ₀ ≤ 20 * (k : ℝ) ^ 2 * Λ ^ 20 * z := by
  have ha : Λ ^ 10 ≤ 1 / 1024 := pd4_pow_ten_le hΛ0 hΛ
  have ha0 : 0 ≤ Λ ^ 10 := pow_nonneg hΛ0 10
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hz' : γ₀ * t / 2 ≤ z := by
    have : (γ₀ - η) * t = γ₀ * t * (1 - Λ ^ 10) := by rw [hη]; ring
    rw [this] at hz
    have : γ₀ * t / 2 ≤ γ₀ * t * (1 - Λ ^ 10) := by
      have hγt : 0 ≤ γ₀ * t := mul_nonneg hγ.le ht
      nlinarith
    linarith
  have heq : (9 * (k : ℝ) + 6) * η * (η * t) / γ₀ = (9 * (k : ℝ) + 6) * Λ ^ 20 * (γ₀ * t) := by
    rw [hη]; field_simp
  rw [heq]
  have hk2 : 2 * (9 * (k : ℝ) + 6) ≤ 20 * (k : ℝ) ^ 2 := by nlinarith
  have h20 : 0 ≤ Λ ^ 20 := pow_nonneg hΛ0 20
  have hγt : 0 ≤ γ₀ * t := mul_nonneg hγ.le ht
  calc (9 * (k : ℝ) + 6) * Λ ^ 20 * (γ₀ * t) = 2 * (9 * (k : ℝ) + 6) * Λ ^ 20 * (γ₀ * t / 2) := by
        ring
    _ ≤ 20 * (k : ℝ) ^ 2 * Λ ^ 20 * (γ₀ * t / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hk2 h20
    _ ≤ 20 * (k : ℝ) ^ 2 * Λ ^ 20 * z := mul_le_mul_of_nonneg_left hz' (by positivity)

/-- `8 k Λ_k ≤ 1/2`. -/
lemma eight_mul_Lam_le {k : ℕ} : 8 * (k : ℝ) * Lam 1000 DivisionToolkitV2.divD0 k ≤ 1 / 2 := by
  have hP : (0 : ℝ) < P0 1000 k := by unfold P0; positivity
  have hP1 : (P0 1000 k)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    unfold P0; push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hle : Lam 1000 DivisionToolkitV2.divD0 k ≤ (P0 1000 k)⁻¹ := by
    unfold Lam
    exact pow_le_of_le_one (inv_nonneg.mpr hP.le) hP1 (by norm_num [DivisionToolkitV2.divD0])
  have hk : 8 * (k : ℝ) * (P0 1000 k)⁻¹ ≤ 1 / 2 := by
    unfold P0; push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hk0 : (0 : ℝ) ≤ 8 * (k : ℝ) := by positivity
  calc 8 * (k : ℝ) * Lam 1000 DivisionToolkitV2.divD0 k ≤ 8 * (k : ℝ) * (P0 1000 k)⁻¹ :=
        mul_le_mul_of_nonneg_left hle hk0
    _ ≤ 1 / 2 := hk

variable {k : ℕ} {Base : Type} [DecidableEq Base]

namespace RestartIn

variable (I : RestartIn k Base)

/-- The combined subsidy of a title (`0` off the positive titles). -/
noncomputable def csub (l : Fin k) : ℝ :=
  if h : I.R.M.symm l ∈ I.D.pos then I.aug.combinedSubsidy ⟨l, h⟩ else 0

/-- The smallest combined subsidy. -/
noncomputable def csMin : ℝ :=
  if h : (Finset.univ : Finset (PosTitle I.D I.R.M)).Nonempty then
    Finset.univ.inf' h I.aug.combinedSubsidy
  else 0

/-- The family of a buyer's primary piece (`false` off the positive buyers). -/
noncomputable def famOf (a : Fin k) : Bool :=
  if h : a ∈ I.D.pos then I.aug.fam ⟨a, h⟩ else false

/-- The child's unspent account: no refunds. -/
noncomputable def childAcct (p₀ : Fin I.R.m) :
    UnspentAccount (I.res.child (I.cidx p₀)).k_sub (I.res.child (I.cidx p₀)).bank :=
  UnspentAccount.zero _ (I.res.child (I.cidx p₀)).bank (I.res.child (I.cidx p₀)).M₀

/-- The constant rate of a title of the child, in child units. -/
noncomputable def childRate (p₀ : Fin I.R.m) (b' : Fin (I.res.child (I.cidx p₀)).k_sub) : ℝ :=
  (I.csub ((I.res.child (I.cidx p₀)).titles b') - I.csMin) / I.γ₀

/-- **The prescribed plan of the largest child** (Section B.4, lines 1817–1826): constant rates
from the combined subsidies, the two primary families as the two sides, and parameter
`Λ^{15}`. -/
noncomputable def childPlan (p₀ : Fin I.R.m) :
    RawDivisionPlan (I.res.child (I.cidx p₀)).k_sub (I.res.child (I.cidx p₀)).bank where
  f := fun b' _ => I.childRate p₀ b'
  spare := 1 - ∑ b', I.childRate p₀ b'
  beta := I.D.Λ ^ 15
  M := (I.res.child (I.cidx p₀)).M₀
  part := fun a' => some (if I.famOf ((I.res.child (I.cidx p₀)).buyers a') then 1 else 0)

end RestartIn

end ChildPlan

section ChildPlanValid

open PhysicalDivision

/-- **The advantage across families survives the change of units** (Section B.4, line 1824): since
`d > Λ η`, the advantage `g / 2` with `g = Λ d / (8 p)` is worth more than `Λ^{12} z / (32 p)` in
child units, which leaves `4 Λ^{15}` after an error of `K z`. -/
lemma adv_lead {p Λ γ₀ η d t z E K : ℝ} (hp : 0 < p) (hΛ0 : 0 < Λ)
    (hη : η = Λ ^ 10 * γ₀) (hd : Λ * η < d) (ht : 0 ≤ t) (hz0 : 0 ≤ z) (hz : z ≤ 2 * γ₀ * t)
    (hE : E ≤ K * z) (hadv : 4 * Λ ^ 15 < Λ ^ 12 / (32 * p) - 2 * K) (hK : 0 ≤ K) :
    4 * Λ ^ 15 * z ≤ Λ * d / (8 * p) / 2 * t - E := by
  have h1 : Λ ^ 12 * γ₀ / (16 * p) ≤ Λ * d / (8 * p) / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : Λ ^ 12 * γ₀ ≤ Λ * d := by
      have h := mul_le_mul_of_nonneg_left hd.le hΛ0.le
      rw [hη] at h
      nlinarith
    nlinarith
  have h2 : Λ ^ 12 / (32 * p) * z ≤ Λ ^ 12 * γ₀ / (16 * p) * t := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h12 : 0 ≤ Λ ^ 12 := by positivity
    have := mul_le_mul_of_nonneg_left hz h12
    nlinarith
  have h3 : Λ ^ 12 * γ₀ / (16 * p) * t ≤ Λ * d / (8 * p) / 2 * t :=
    mul_le_mul_of_nonneg_right h1 ht
  have h4 : 4 * Λ ^ 15 * z ≤ (Λ ^ 12 / (32 * p) - 2 * K) * z :=
    mul_le_mul_of_nonneg_right hadv.le hz0
  nlinarith

variable {k : ℕ} {Base : Type} [DecidableEq Base]

namespace RestartIn

variable (I : RestartIn k Base)

lemma csMin_le (l : PosTitle I.D I.R.M) : I.csMin ≤ I.aug.combinedSubsidy l := by
  unfold csMin
  split
  · exact Finset.inf'_le _ (Finset.mem_univ l)
  · rename_i h
    exact absurd (⟨l, Finset.mem_univ l⟩ : (Finset.univ : Finset (PosTitle I.D I.R.M)).Nonempty) h

lemma sub_csMin_le {R : ℝ}
    (hrange : ∀ l l', I.aug.combinedSubsidy l - I.aug.combinedSubsidy l' ≤ R)
    (l : PosTitle I.D I.R.M) : I.aug.combinedSubsidy l - I.csMin ≤ R := by
  unfold csMin
  split
  · rename_i h
    obtain ⟨l₀, -, hl₀⟩ := Finset.exists_mem_eq_inf' h I.aug.combinedSubsidy
    rw [hl₀]; exact hrange l l₀
  · rename_i h
    exact absurd (⟨l, Finset.mem_univ l⟩ : (Finset.univ : Finset (PosTitle I.D I.R.M)).Nonempty) h

end RestartIn

namespace RestartHyp

variable {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {I : RestartIn k Base}
  {Tgt : Fin k → Dest k I.R.m → ℝ}

/-- A buyer of the largest child, as a positive buyer. -/
noncomputable def cpos (H : RestartHyp V buyers I Tgt) (p₀ : Fin I.R.m)
    (a' : Fin (I.res.child (I.cidx p₀)).k_sub) : I.D.pos :=
  ⟨(I.res.child (I.cidx p₀)).buyers a', H.pos_of_part (child_buyer_part p₀ a')⟩

lemma title_eq (H : RestartHyp V buyers I Tgt) (p₀ : Fin I.R.m)
    (b' : Fin (I.res.child (I.cidx p₀)).k_sub) :
    (I.res.child (I.cidx p₀)).titles b' = (I.aug.augRematch (H.cpos p₀ b')).1 :=
  I.newM_pos (H.cpos p₀ b')

lemma csub_title (H : RestartHyp V buyers I Tgt) (p₀ : Fin I.R.m)
    (b' : Fin (I.res.child (I.cidx p₀)).k_sub) :
    I.csub ((I.res.child (I.cidx p₀)).titles b') =
      I.aug.combinedSubsidy (I.aug.augRematch (H.cpos p₀ b')) := by
  rw [H.title_eq]
  unfold RestartIn.csub
  split
  · rfl
  · exact absurd (I.aug.augRematch (H.cpos p₀ b')).2 ‹_›

lemma famOf_eq (H : RestartHyp V buyers I Tgt) (p₀ : Fin I.R.m)
    (a' : Fin (I.res.child (I.cidx p₀)).k_sub) :
    I.famOf ((I.res.child (I.cidx p₀)).buyers a') = I.aug.fam (H.cpos p₀ a') := by
  unfold RestartIn.famOf
  split
  · rfl
  · exact absurd (H.cpos p₀ a').2 ‹_›

lemma childRate_eq (H : RestartHyp V buyers I Tgt) (p₀ : Fin I.R.m)
    (b' : Fin (I.res.child (I.cidx p₀)).k_sub) :
    I.childRate p₀ b' =
      (I.aug.combinedSubsidy (I.aug.augRematch (H.cpos p₀ b')) - I.csMin) / I.γ₀ := by
  unfold RestartIn.childRate; rw [H.csub_title]

lemma score_eq (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀)
    {a' b' : Fin (I.res.child (I.cidx p₀)).k_sub}
    (he : (a', b') ∈ (I.res.child (I.cidx p₀)).G.edges) :
    (I.res.child (I.cidx p₀)).scores a' b' =
      I.D.tot (H.cpos p₀ a') * I.aug.finVal (H.cpos p₀ a') (I.aug.augRematch (H.cpos p₀ b')) := by
  have hbij := (H.core hC).2.1
  rw [(H.semValid hC).child_scores (I.cidx p₀) a' b' he, H.phys_finVal hbij, ← H.title_eq]
  unfold OracleDivAtoms.divScoresOf
  congr 1
  exact OracleDivOutcomes.grant_val (E := I.E) (G_div := I.G_div) (preScores := I.preScores)
    (R := I.plan) H.chartOK H.E_valid _ _

lemma within_mem (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀)
    {a' b' : Fin (I.res.child (I.cidx p₀)).k_sub}
    (he : (a', b') ∈ (I.res.child (I.cidx p₀)).G.edges) :
    (H.cpos p₀ a', I.aug.augRematch (H.cpos p₀ b')) ∈ I.aug.withinGraph.edges := by
  rw [AugmentData.mem_withinGraph_edges]
  refine ⟨mem_augG.mpr ?_, ?_⟩
  · have := (H.semValid hC).child_edges (I.cidx p₀) (a', b') he
    rw [H.title_eq] at this
    exact this
  · have h := (H.core hC).1.2 (H.cpos p₀ b')
    show I.R.part (I.R.M.symm (I.aug.augRematch (H.cpos p₀ b')).1) =
      I.R.part ((I.res.child (I.cidx p₀)).buyers a')
    have h' : I.R.part (I.R.M.symm (I.aug.augRematch (H.cpos p₀ b')).1) =
        I.R.part ((I.res.child (I.cidx p₀)).buyers b') := h
    rw [h', child_buyer_part, child_buyer_part]

/-- **The comparison of a child buyer after the change of units**: in child units, buyer `a'`
trails her own title on title `b'` by the cross-family advantage, up to the unit-change error. -/
lemma edge_key (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀)
    {a' b' : Fin (I.res.child (I.cidx p₀)).k_sub}
    (he : (a', b') ∈ (I.res.child (I.cidx p₀)).G.edges) :
    ((I.res.child (I.cidx p₀)).scores a' b' + I.childRate p₀ b' *
        (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val (I.res.child (I.cidx p₀)).bank.toSet) -
      ((I.res.child (I.cidx p₀)).scores a' a' + I.childRate p₀ a' *
        (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val
          (I.res.child (I.cidx p₀)).bank.toSet) ≤
      -((if I.famOf ((I.res.child (I.cidx p₀)).buyers b') ≠
            I.famOf ((I.res.child (I.cidx p₀)).buyers a') then I.aug.g / 2 else 0) *
          I.D.tot ((I.res.child (I.cidx p₀)).buyers a')) +
        (9 * (k : ℝ) + 6) * I.η * (I.η * I.D.tot ((I.res.child (I.cidx p₀)).buyers a')) / I.γ₀ := by
  obtain ⟨-, -, -, hsupp, hrange, -⟩ := H.core hC
  have haa : (a', a') ∈ (I.res.child (I.cidx p₀)).G.edges :=
    (H.semValid hC).child_pm (I.cidx p₀) a'
  have hs := hsupp _ _ (H.within_mem hC he)
  rw [Equiv.symm_apply_apply] at hs
  obtain ⟨-, hz2, hz1⟩ := H.child_bank_val p₀ a'
  have ht := H.tot_pos (H.cpos p₀ a').2
  rw [← H.tot_eq] at hz1 hz2
  rw [H.score_eq hC he, H.score_eq hC haa, H.childRate_eq, H.childRate_eq, H.famOf_eq,
    H.famOf_eq]
  exact unit_change H.γ_pos ht.le hs (hrange _ _) (hrange _ _) hz1 hz2

lemma childRate_bounds (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀)
    (b' : Fin (I.res.child (I.cidx p₀)).k_sub) :
    0 ≤ I.childRate p₀ b' ∧ I.childRate p₀ b' ≤ (9 * (k : ℝ) + 6) * I.D.Λ ^ 10 := by
  obtain ⟨-, -, -, -, hrange, -⟩ := H.core hC
  have hγ := H.γ_pos
  refine ⟨?_, ?_⟩
  · rw [H.childRate_eq]
    exact div_nonneg (sub_nonneg.mpr (I.csMin_le _)) hγ.le
  · rw [H.childRate_eq, div_le_iff₀ hγ, mul_assoc, ← H.η_eq]
    exact I.sub_csMin_le hrange _

/-- The rates of the prescribed plan spend less than `1/4` of the child's bank. -/
lemma childPlan_spare_ge (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀) :
    3 / 4 ≤ (I.childPlan p₀).spare := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hspend, -⟩ := H.core hC
  have hkC : (I.res.child (I.cidx p₀)).k_sub = I.D.C.card := child_k_sub hC
  have hkCk : I.D.C.card ≤ k := by simpa using Finset.card_le_univ I.D.C
  have hΛ0 := H.Λ_pos
  have hsum : ∑ b', I.childRate p₀ b' ≤ (k : ℝ) * (9 * k + 6) * I.D.Λ ^ 10 := by
    calc ∑ b', I.childRate p₀ b' ≤ ∑ _b' : Fin (I.res.child (I.cidx p₀)).k_sub,
          (9 * (k : ℝ) + 6) * I.D.Λ ^ 10 :=
          Finset.sum_le_sum fun b' _ => (H.childRate_bounds hC b').2
      _ = ((I.res.child (I.cidx p₀)).k_sub : ℝ) * ((9 * (k : ℝ) + 6) * I.D.Λ ^ 10) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((9 * (k : ℝ) + 6) * I.D.Λ ^ 10) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hkC]; exact_mod_cast hkCk
      _ = (k : ℝ) * (9 * k + 6) * I.D.Λ ^ 10 := by ring
  show 3 / 4 ≤ 1 - ∑ b', I.childRate p₀ b'
  linarith

/-- **The prescribed plan of the largest child is a proper fractional division plan** (Section B.4,
lines 1817–1826) on the child's bank, graph and scores, for the child's buyers. -/
theorem childPlan_proper (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀)
    (hk2 : 2 ≤ k) :
    (I.childPlan p₀).IsProperPlan (I.res.child (I.cidx p₀)).G (I.res.child (I.cidx p₀)).scores
      (fun a' => V (((I.res.child (I.cidx p₀)).buyers.trans buyers) a')) := by
  obtain ⟨-, -, ⟨hfamT, hfamF⟩, -, hrange, -, -, -, -, -, hunit, hadv, hspend, -⟩ := H.core hC
  have hSV := H.semValid hC
  have hB : (I.res.child (I.cidx p₀)).bank.Valid := hSV.banks_valid _
  have hγ := H.γ_pos
  have hΛ0 := H.Λ_pos
  have hΛh := H.Λ_le_half
  have hη0 := H.η_nonneg
  have hηγ := H.η_le_γ
  have hkC : (I.res.child (I.cidx p₀)).k_sub = I.D.C.card := child_k_sub hC
  have hkCk : I.D.C.card ≤ k := by simpa using Finset.card_le_univ I.D.C
  have hτ : tauParam (Fintype.card (Fin (I.res.child (I.cidx p₀)).k_sub)) = tauK I.D.C.card := by
    rw [Fintype.card_fin, hkC, tauK_eq_tauParam]
  -- the constant rates
  have hrate0 : ∀ b', 0 ≤ I.childRate p₀ b' := fun b' => by
    rw [H.childRate_eq]
    exact div_nonneg (sub_nonneg.mpr (I.csMin_le _)) hγ.le
  have hrate1 : ∀ b', I.childRate p₀ b' ≤ (9 * (k : ℝ) + 6) * I.D.Λ ^ 10 := fun b' => by
    rw [H.childRate_eq, div_le_iff₀ hγ, mul_assoc, ← H.η_eq]
    exact I.sub_csMin_le hrange _
  have hsum : ∑ b', I.childRate p₀ b' ≤ (k : ℝ) * (9 * k + 6) * I.D.Λ ^ 10 := by
    calc ∑ b', I.childRate p₀ b' ≤ ∑ _b' : Fin (I.res.child (I.cidx p₀)).k_sub,
          (9 * (k : ℝ) + 6) * I.D.Λ ^ 10 := Finset.sum_le_sum fun b' _ => hrate1 b'
      _ = ((I.res.child (I.cidx p₀)).k_sub : ℝ) * ((9 * (k : ℝ) + 6) * I.D.Λ ^ 10) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((9 * (k : ℝ) + 6) * I.D.Λ ^ 10) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hkC]; exact_mod_cast hkCk
      _ = (k : ℝ) * (9 * k + 6) * I.D.Λ ^ 10 := by ring
  -- integrals of constant rates
  have hint : ∀ (a' b' : Fin (I.res.child (I.cidx p₀)).k_sub),
      stepIntegral (I.res.child (I.cidx p₀)).bank
          (fun r => (1 : StepFn (I.res.child (I.cidx p₀)).bank) r * (I.childPlan p₀).f b' r)
          (V (((I.res.child (I.cidx p₀)).buyers.trans buyers) a')) =
        I.childRate p₀ b' * (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val
          (I.res.child (I.cidx p₀)).bank.toSet := fun a' b' => by
    show stepIntegral _ (fun r => (1 : StepFn (I.res.child (I.cidx p₀)).bank) r *
      I.childRate p₀ b') _ = _
    simp only [Pi.one_apply, one_mul]
    exact stepIntegral_const hB _ _
  have hone : ∀ a' : Fin (I.res.child (I.cidx p₀)).k_sub,
      stepIntegral (I.res.child (I.cidx p₀)).bank 1
          (V (((I.res.child (I.cidx p₀)).buyers.trans buyers) a')) =
        (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val
          (I.res.child (I.cidx p₀)).bank.toSet := fun a' => stepIntegral_one hB _
  have hM : ∀ a', (I.childPlan p₀).M a' = a' := fun a' => rfl
  have hMs : ∀ a', (I.childPlan p₀).M.symm a' = a' := fun a' => rfl
  have hpart : ∀ a' b', (I.childPlan p₀).part b' = (I.childPlan p₀).part a' ↔
      I.famOf ((I.res.child (I.cidx p₀)).buyers b') =
        I.famOf ((I.res.child (I.cidx p₀)).buyers a') := by
    intro a' b'
    simp only [RestartIn.childPlan, Option.some.injEq]
    cases I.famOf ((I.res.child (I.cidx p₀)).buyers b') <;>
      cases I.famOf ((I.res.child (I.cidx p₀)).buyers a') <;> simp
  -- the unit-change error in child units
  have herr : ∀ a' : Fin (I.res.child (I.cidx p₀)).k_sub,
      (9 * (k : ℝ) + 6) * I.η * (I.η * I.D.tot ((I.res.child (I.cidx p₀)).buyers a')) / I.γ₀ ≤
        20 * (k : ℝ) ^ 2 * I.D.Λ ^ 20 * (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val
          (I.res.child (I.cidx p₀)).bank.toSet := fun a' => by
    obtain ⟨-, hz2, -⟩ := H.child_bank_val p₀ a'
    rw [← H.tot_eq] at hz2
    exact unit_error_le hk2 hγ hΛ0.le hΛh H.η_eq (H.tot_pos (H.cpos p₀ a').2).le hz2
  refine ⟨{ f := (I.childPlan p₀).f
            spare := (I.childPlan p₀).spare
            beta := (I.childPlan p₀).beta
            M := (I.childPlan p₀).M
            part := (I.childPlan p₀).part
            f_nonneg := fun l _ => hrate0 l
            const_spare := fun _ => rfl
            beta_pos := pow_pos hΛ0 15
            beta_le_spare := ?_
            is_matching := hSV.child_pm (I.cidx p₀)
            part_none_iff := ?_
            within_shortfall := ?_
            outside_lead := ?_
            null_favorite := ?_ }, rfl, ?_⟩
  · -- `β ≤ S`: the rates spend less than `1/4`
    show I.D.Λ ^ 15 ≤ 1 - ∑ b', I.childRate p₀ b'
    have h15 : I.D.Λ ^ 15 ≤ 1 := pow_le_one₀ hΛ0.le (by linarith)
    have h15' : I.D.Λ ^ 15 ≤ 1 / 2 := by
      calc I.D.Λ ^ 15 ≤ I.D.Λ ^ 1 := pow_le_pow_of_le_one hΛ0.le (by linarith) (by norm_num)
        _ ≤ 1 / 2 := by simpa using hΛh
    linarith
  · intro a'
    rw [hone]
    constructor
    · intro h; simp [RestartIn.childPlan] at h
    · intro h; exact absurd h (H.child_bank_pos p₀ a').ne'
  · intro a' b' _ hedge hp
    rw [hMs] at hp
    have hfam := (hpart a' b').mp hp
    have hk := H.edge_key hC hedge
    rw [ite_eq_right (fun h => absurd hfam h), zero_mul, neg_zero, zero_add] at hk
    rw [hM, hint, hint, hone, hτ]
    have hz0 := (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val_nonneg
      (I.res.child (I.cidx p₀)).bank.toSet
    have h1 := herr a'
    have h2 : 20 * (k : ℝ) ^ 2 * I.D.Λ ^ 20 *
        (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val (I.res.child (I.cidx p₀)).bank.toSet ≤
        tauK I.D.C.card * I.D.Λ ^ 15 *
          (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val
            (I.res.child (I.cidx p₀)).bank.toSet :=
      mul_le_mul_of_nonneg_right hunit hz0
    show _ ≤ tauK I.D.C.card * I.D.Λ ^ 15 * _
    linarith
  · intro a' b' _ hedge hp
    rw [hMs] at hp
    have hfam : I.famOf ((I.res.child (I.cidx p₀)).buyers b') ≠
        I.famOf ((I.res.child (I.cidx p₀)).buyers a') := fun h => hp ((hpart a' b').mpr h)
    have hk := H.edge_key hC hedge
    rw [ite_eq_left_of_eq_true _ _ (eq_true hfam)] at hk
    rw [hM, hint, hint, hone]
    obtain ⟨-, -, hz1⟩ := H.child_bank_val p₀ a'
    rw [← H.tot_eq] at hz1
    have hz0 := (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val_nonneg
      (I.res.child (I.cidx p₀)).bank.toSet
    have ht : 0 ≤ I.D.tot ((I.res.child (I.cidx p₀)).buyers a') := (H.tot_pos (H.cpos p₀ a').2).le
    have hz2γ : (V (buyers ((I.res.child (I.cidx p₀)).buyers a'))).val
        (I.res.child (I.cidx p₀)).bank.toSet ≤
        2 * I.γ₀ * I.D.tot ((I.res.child (I.cidx p₀)).buyers a') := by nlinarith
    have hp0 : (0 : ℝ) < Fintype.card I.D.pos := by
      have := (H.opt_valid).card_pos
      exact_mod_cast this
    have hK : 0 ≤ 20 * (k : ℝ) ^ 2 * I.D.Λ ^ 20 := by positivity
    have hlead := adv_lead hp0 hΛ0 H.η_eq H.d_gt ht hz0 hz2γ (herr a') hadv hK
    have hg : I.aug.g = I.D.Λ * I.D.d / (8 * (Fintype.card I.D.pos : ℝ)) := rfl
    show 4 * I.D.Λ ^ 15 * _ ≤ _
    rw [hg] at hk
    linarith
  · intro a' b' h0 _
    rw [hone] at h0
    exact absurd h0 (H.child_bank_pos p₀ a').ne'
  · -- the two families both meet `C`
    have hT : ((partSet I p₀).filter (fun i => I.opt.primX i = true)).Nonempty := by
      rw [← Finset.card_pos]; omega
    have hF : ((partSet I p₀).filter (fun i => I.opt.primX i = false)).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨j₁, hj₁⟩ := hT
    obtain ⟨j₂, hj₂⟩ := hF
    have hS : ∀ j ∈ partSet I p₀, j.1 ∈ I.layout.S p₀ := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    obtain ⟨a₁, ha₁⟩ : ∃ a' : Fin (I.res.child (I.cidx p₀)).k_sub,
        (I.res.child (I.cidx p₀)).buyers a' = j₁.1 :=
      I.layout.exists_childBuyers (hS j₁ (Finset.mem_filter.mp hj₁).1)
    obtain ⟨a₂, ha₂⟩ : ∃ a' : Fin (I.res.child (I.cidx p₀)).k_sub,
        (I.res.child (I.cidx p₀)).buyers a' = j₂.1 :=
      I.layout.exists_childBuyers (hS j₂ (Finset.mem_filter.mp hj₂).1)
    refine WeightedDivisionPlan.isProper_of_ne _ (i₁ := a₁) (i₂ := a₂) ?_
    show (I.childPlan p₀).part a₁ ≠ (I.childPlan p₀).part a₂
    intro h
    have h' := (hpart a₂ a₁).mp h
    have e₁ : I.famOf ((I.res.child (I.cidx p₀)).buyers a₁) = true := by
      rw [H.famOf_eq]
      have : H.cpos p₀ a₁ = j₁ := Subtype.ext ha₁
      rw [this]; exact (Finset.mem_filter.mp hj₁).2
    have e₂ : I.famOf ((I.res.child (I.cidx p₀)).buyers a₂) = false := by
      rw [H.famOf_eq]
      have : H.cpos p₀ a₂ = j₂ := Subtype.ext ha₂
      rw [this]; exact (Finset.mem_filter.mp hj₂).2
    rw [e₁, e₂] at h'
    exact absurd h' (by decide)

end RestartHyp

end ChildPlanValid

section ChildPlanQuant

open PhysicalDivision

variable {k : ℕ} {Base : Type} [DecidableEq Base]

namespace RestartHyp

variable {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {I : RestartIn k Base}
  {Tgt : Fin k → Dest k I.R.m → ℝ}

/-- **The child's account is valid**: no refunds, and the child's matching meets the entrance
tolerance. -/
theorem childAcct_valid (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀)
    (c_r C_ref : ℕ) :
    (I.childAcct p₀).Valid c_r C_ref (I.res.child (I.cidx p₀)).G (I.res.child (I.cidx p₀)).scores
      (fun a' => V (((I.res.child (I.cidx p₀)).buyers.trans buyers) a')) := by
  have hSV := H.semValid hC
  exact UnspentAccount.zero_valid (hSV.ksub (I.cidx p₀)).1 (hSV.banks_valid (I.cidx p₀))
    (hSV.child_pm (I.cidx p₀)) (hSV.child_entry (I.cidx p₀))

/-- **The quantitative invariants of the child's plan**: no exceptional titles and constant rates
(so the rates lie in the span of the constant `1`), a single logical atom, `Λ_C^{30} ≤ β`
(`β = Λ^{15}`), and a spare of at least `8 |C| Λ_C`. -/
theorem childPlan_quant (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀) :
    (∃ exc : Finset (Fin (I.res.child (I.cidx p₀)).k_sub),
      exc.card ≤ 2 * H_levels (I.res.child (I.cidx p₀)).k_sub + 4 ∧
      (∀ b, b ∉ exc → ∀ r, (I.childAcct p₀).refund b r = 0) ∧
      ∃ basis : Fin 6 → StepFn (I.res.child (I.cidx p₀)).bank,
        (1 : StepFn (I.res.child (I.cidx p₀)).bank) ∈ Submodule.span ℝ (Set.range basis) ∧
        ∀ b, b ∉ exc → (I.childPlan p₀).f b ∈ Submodule.span ℝ (Set.range basis)) ∧
    numLogicalAtoms (I.res.child (I.cidx p₀)).bank
      (appendStepFn (I.childPlan p₀).f (I.childAcct p₀).refund) = 1 ∧
    Lam 1000 DivisionToolkitV2.divD0 (I.res.child (I.cidx p₀)).k_sub ^ 30 ≤
      (I.childPlan p₀).beta ∧
    8 * ((I.res.child (I.cidx p₀)).k_sub : ℝ) *
        Lam 1000 DivisionToolkitV2.divD0 (I.res.child (I.cidx p₀)).k_sub ≤
      (I.childPlan p₀).spare := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hLam, -⟩ := H.core hC
  refine ⟨⟨∅, by simp, fun b _ r => rfl, fun _ => 1, Submodule.subset_span ⟨0, rfl⟩,
    fun b _ => ?_⟩, ?_, ?_, ?_⟩
  · have hf : (I.childPlan p₀).f b =
        I.childRate p₀ b • (1 : StepFn (I.res.child (I.cidx p₀)).bank) := by
      funext r
      simp [RestartIn.childPlan]
    rw [hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · have hF : appendStepFn (I.childPlan p₀).f (I.childAcct p₀).refund =
        fun c (_ : Fin (I.res.child (I.cidx p₀)).bank.segs.length) =>
          if h : c.1 < (I.res.child (I.cidx p₀)).k_sub then I.childRate p₀ ⟨c.1, h⟩ else 0 := by
      funext c r
      unfold appendStepFn
      split <;> rfl
    rw [hF]
    exact numLogicalAtoms_eq_one_of_const _ _
  · show _ ≤ I.D.Λ ^ 15
    rw [child_k_sub hC, H.Λ_eq]
    exact hLam
  · have h1 := eight_mul_Lam_le (k := (I.res.child (I.cidx p₀)).k_sub)
    have h2 := H.childPlan_spare_ge hC
    linarith

end RestartHyp

end ChildPlanQuant

/-! ## Section 7: Flattening and the amortized cost (Section B.5)

A restart that succeeds with `t` designated readers costs `O(k² (1 + s) + k² t)`, where
`s = k - |C|`. The term `k² t` is not paid by the parent's budget `k² (1 + s)`: it is charged to the
prescribed division of the largest child `C` (Section B.5, "The extra work on a bank that succeeds
with `t` designated readers is `O(k² t)` and is charged to the prescribed division of its largest
child"). That division keeps more than `t / 3` buyers of `C` on each side of its plan
(`O.Des.card < 3 |C ∩ fam|`, from `child_prescribed_division`), so its own budget pays for this
inherited charge. We therefore state the recursion with an explicit inherited charge: the child's
division `res₂` must satisfy `m₂ + C_att k² t ≤ C_div (|C|² (1 + s_C) + |C| e₂)`, and the parent may
itself carry an inherited charge `X ≤ 12 C_att k² s` from its own parent (`t' < 3 s` and a parent of
size below `2k`). With `52 C_att ≤ C_div` the charges telescope. -/

section Flatten

/-- The key inequality of the telescoping: the restart's own work `C_att k² (1 + 13 s)` and the
largest child's budget `C_div |C|² (1 + b)` fit `C_div k² (1 + r)`, either when the largest final
child lies inside `C` (`r = b + s`) or when it is another part (`r ≥ |C|`). -/
lemma telescope_key {kC s b r C_att C_div : ℕ} (hs : 1 ≤ s) (hhalf : kC + s < 2 * kC)
    (hb : b ≤ kC) (hr : r = b + s ∨ kC ≤ r) (hC : 52 * C_att ≤ C_div) :
    C_att * ((kC + s) ^ 2 * (1 + 13 * s)) + C_div * (kC ^ 2 * (1 + b)) ≤
      C_div * ((kC + s) ^ 2 * (1 + r)) := by
  rcases hr with hr | hr
  · -- the largest final child lies inside `C`
    subst hr
    have h1 : C_att * (1 + 13 * s) ≤ C_div * s := by
      calc C_att * (1 + 13 * s) ≤ C_att * (52 * s) := Nat.mul_le_mul_left _ (by omega)
        _ = 52 * C_att * s := by ring
        _ ≤ C_div * s := Nat.mul_le_mul_right _ hC
    have h2 : C_att * ((kC + s) ^ 2 * (1 + 13 * s)) ≤ C_div * ((kC + s) ^ 2 * s) := by
      calc C_att * ((kC + s) ^ 2 * (1 + 13 * s)) = C_att * (1 + 13 * s) * (kC + s) ^ 2 := by ring
        _ ≤ C_div * s * (kC + s) ^ 2 := Nat.mul_le_mul_right _ h1
        _ = C_div * ((kC + s) ^ 2 * s) := by ring
    have h3 : C_div * (kC ^ 2 * (1 + b)) ≤ C_div * ((kC + s) ^ 2 * (1 + b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2))
    have h4 : C_div * ((kC + s) ^ 2 * (1 + (b + s))) =
        C_div * ((kC + s) ^ 2 * s) + C_div * ((kC + s) ^ 2 * (1 + b)) := by ring
    omega
  · -- the largest final child is another part, so `r ≥ |C|`
    have h1 : 2 * (C_att * (1 + 13 * s)) ≤ C_div * s := by
      calc 2 * (C_att * (1 + 13 * s)) ≤ C_att * (52 * s) := by
            rw [show 2 * (C_att * (1 + 13 * s)) = C_att * (2 + 26 * s) by ring]
            exact Nat.mul_le_mul_left _ (by omega)
        _ = 52 * C_att * s := by ring
        _ ≤ C_div * s := Nat.mul_le_mul_right _ hC
    have h2 : 2 * (C_att * (1 + 13 * s) * (kC + s) ^ 2) ≤
        2 * (C_div * s * (kC + s) * (1 + kC)) := by
      calc 2 * (C_att * (1 + 13 * s) * (kC + s) ^ 2)
          = 2 * (C_att * (1 + 13 * s)) * (kC + s) * (kC + s) := by ring
        _ ≤ C_div * s * (kC + s) * (kC + s) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        _ ≤ C_div * s * (kC + s) * (2 * (1 + kC)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (C_div * s * (kC + s) * (1 + kC)) := by ring
    have h3 : C_att * (1 + 13 * s) * (kC + s) ^ 2 ≤ C_div * s * (kC + s) * (1 + kC) := by
      omega
    have h4 : C_div * s * (kC + s) * (1 + kC) ≤ C_div * (2 * kC * s + s ^ 2) * (1 + kC) := by
      apply Nat.mul_le_mul_right
      calc C_div * s * (kC + s) = C_div * (s * kC + s ^ 2) := by ring
        _ ≤ C_div * (2 * kC * s + s ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
    have h5 : C_div * (kC ^ 2 * (1 + b)) ≤ C_div * (kC ^ 2 * (1 + kC)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have h6 : C_div * ((kC + s) ^ 2 * (1 + kC)) ≤ C_div * ((kC + s) ^ 2 * (1 + r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have h7 : C_div * ((kC + s) ^ 2 * (1 + kC)) =
        C_div * (2 * kC * s + s ^ 2) * (1 + kC) + C_div * (kC ^ 2 * (1 + kC)) := by ring
    have h8 : C_att * ((kC + s) ^ 2 * (1 + 13 * s)) = C_att * (1 + 13 * s) * (kC + s) ^ 2 := by
      ring
    omega

/-- **Amortized telescoping** (Section B.5): the restart's cost, the child's cost with the
inherited charge paid, and the parent's own inherited charge fit the parent's budget. -/
lemma telescope {k kC Mo MC t e₂ m₁ m₂ X C_att C_div : ℕ}
    (hkC : kC < k) (hhalf : k < 2 * kC) (hMo : Mo ≤ k - kC) (hMC : MC ≤ kC)
    (hm₁ : m₁ ≤ C_att * (k ^ 2 * (1 + (k - kC)) + k ^ 2 * t))
    (hm₂ : m₂ + C_att * (k ^ 2 * t) ≤ C_div * (kC ^ 2 * (1 + (kC - MC)) + kC * e₂))
    (hX : X ≤ 12 * C_att * (k ^ 2 * (k - kC)))
    (hC : 52 * C_att ≤ C_div) :
    m₁ + m₂ + X ≤ C_div * (k ^ 2 * (1 + (k - max Mo MC)) + k * e₂) := by
  obtain ⟨s, rfl⟩ : ∃ s, k = kC + s := ⟨k - kC, by omega⟩
  have hs : 1 ≤ s := by omega
  have e1 : kC + s - kC = s := by omega
  rw [e1] at hm₁ hX hMo
  have hkey := telescope_key (kC := kC) (s := s) (b := kC - MC) (r := kC + s - max Mo MC)
    (C_att := C_att) (C_div := C_div) hs hhalf (by omega) (by
      rcases le_total Mo MC with h | h
      · left; rw [max_eq_right h]; omega
      · right; rw [max_eq_left h]; omega) hC
  have he : C_div * (kC * e₂) ≤ C_div * ((kC + s) * e₂) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have x1 : C_att * ((kC + s) ^ 2 * (1 + s) + (kC + s) ^ 2 * t) =
      C_att * ((kC + s) ^ 2 * (1 + s)) + C_att * ((kC + s) ^ 2 * t) := by ring
  have x2 : 12 * C_att * ((kC + s) ^ 2 * s) + C_att * ((kC + s) ^ 2 * (1 + s)) =
      C_att * ((kC + s) ^ 2 * (1 + 13 * s)) := by ring
  have x3 : C_div * (kC ^ 2 * (1 + (kC - MC)) + kC * e₂) =
      C_div * (kC ^ 2 * (1 + (kC - MC))) + C_div * (kC * e₂) := by ring
  have x4 : C_div * ((kC + s) ^ 2 * (1 + (kC + s - max Mo MC)) + (kC + s) * e₂) =
      C_div * ((kC + s) ^ 2 * (1 + (kC + s - max Mo MC))) + C_div * ((kC + s) * e₂) := by ring
  rw [x4]
  rw [x1] at hm₁
  rw [x3] at hm₂
  omega

variable {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {B : Chart}
  {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}

/-- The children of a division other than `c₀` have at most `k - |c₀|` buyers. -/
lemma other_child_le {res₁ : PhysicalDivisionResult k}
    (h₁ : OracleDivAtoms.SemValid V buyers B G_div preScores res₁)
    (c₀ : Fin res₁.numChildren) :
    (Finset.univ.erase c₀).sup (fun c => (res₁.child c).k_sub) ≤ k - (res₁.child c₀).k_sub := by
  refine Finset.sup_le fun c hc => ?_
  have hne : c ≠ c₀ := Finset.ne_of_mem_erase hc
  have hdisj := h₁.buyers_disj hne
  have hdisj' : Disjoint (Finset.univ.map (res₁.child c).buyers)
      (Finset.univ.map (res₁.child c₀).buyers) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp ha'
    exact Set.disjoint_left.mp hdisj ⟨x, rfl⟩ ⟨y, hy⟩
  have := Finset.card_union_of_disjoint hdisj'
  have hle := Finset.card_le_univ (Finset.univ.map (res₁.child c).buyers ∪
    Finset.univ.map (res₁.child c₀).buyers)
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this hle
  omega

/-- **Flattening after a restart, with the amortized cost** (Sections B.4 and B.5). Let `res₁` be
the restart's division with no charged comparisons, `FlatMargin` at its largest child `c₀`
(`|c₀| > k/2`), and a restart cost `m₁ ≤ C_att (k² (1 + s) + k² t)`. Let `res₂` divide child `c₀`
and pay the restart's inherited charge `C_att k² t` within its own budget. Then the flattened
division satisfies every semantic clause, its closed edges are counted by `e₂`, and its cost, plus
an inherited charge `X ≤ 12 C_att k² s` of the parent, fits the parent's budget, provided
`52 C_att ≤ C_div`. -/
theorem restartFlatten_pay {C_att C_div e₂ t m₁ m₂ X : ℕ}
    {res₁ : PhysicalDivisionResult k} {c₀ : Fin res₁.numChildren}
    {res₂ : PhysicalDivisionResult (res₁.child c₀).k_sub}
    (h₁ : OracleDivAtoms.SemValid V buyers B G_div preScores res₁)
    (he₁ : 0 + ∑ c : Fin res₁.numChildren, (res₁.child c).G.numEdges ≤ G_div.numEdges)
    (hmargin : OracleDivAtoms.FlatMargin V buyers G_div preScores res₁ c₀)
    (hnull : ∀ a' : Fin (res₁.child c₀).k_sub,
      (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c₀).bank.toSet = 0 →
      (V (buyers ((res₁.child c₀).buyers a'))).val B.toSet = 0)
    (hhalf : k < 2 * (res₁.child c₀).k_sub)
    (hm₁ : m₁ ≤ C_att * (k ^ 2 * (1 + (k - (res₁.child c₀).k_sub)) + k ^ 2 * t))
    (h₂ : OracleDivAtoms.SemValid V ((res₁.child c₀).buyers.trans buyers) (res₁.child c₀).bank
      (res₁.child c₀).G (res₁.child c₀).scores res₂)
    (he₂ : e₂ + ∑ c' : Fin res₂.numChildren, (res₂.child c').G.numEdges ≤
      (res₁.child c₀).G.numEdges)
    (hm₂ : m₂ + C_att * (k ^ 2 * t) ≤ C_div * ((res₁.child c₀).k_sub ^ 2 *
      (1 + ((res₁.child c₀).k_sub -
        Finset.univ.sup (fun c' : Fin res₂.numChildren => (res₂.child c').k_sub))) +
      (res₁.child c₀).k_sub * e₂))
    (hX : X ≤ 12 * C_att * (k ^ 2 * (k - (res₁.child c₀).k_sub)))
    (hC : 52 * C_att ≤ C_div) :
    OracleDivAtoms.SemValid V buyers B G_div preScores
        (OracleDivAtoms.flattenChildDivision res₁ c₀ res₂) ∧
      e₂ + (∑ i : Fin (OracleDivAtoms.flattenChildDivision res₁ c₀ res₂).numChildren,
        ((OracleDivAtoms.flattenChildDivision res₁ c₀ res₂).child i).G.numEdges) ≤
        G_div.numEdges ∧
      m₁ + m₂ + X ≤ C_div * (k ^ 2 * (1 + (k - Finset.univ.sup
        (fun i : Fin (OracleDivAtoms.flattenChildDivision res₁ c₀ res₂).numChildren =>
          ((OracleDivAtoms.flattenChildDivision res₁ c₀ res₂).child i).k_sub))) + k * e₂) := by
  obtain ⟨hsem, hedges, hsup⟩ :=
    OracleDivAtoms.flattenChildDivision_valid h₁ he₁ h₂ he₂ hmargin hnull
  refine ⟨hsem, by rwa [zero_add] at hedges, ?_⟩
  rw [hsup]
  have hkC : (res₁.child c₀).k_sub < k := (h₁.ksub c₀).2
  have hMC : Finset.univ.sup (fun c' : Fin res₂.numChildren => (res₂.child c').k_sub) ≤
      (res₁.child c₀).k_sub := Finset.sup_le fun c' _ => (h₂.ksub c').2.le
  exact telescope hkC hhalf (other_child_le h₁ c₀) hMC hm₁ hm₂ hX hC

/-- **Flattening after a restart is a valid division** (`restartFlatten_pay` without an inherited
charge): `flattenChildDivision res₁ c₀ res₂` satisfies `PhysicalDivisionResult.Valid C_div` with
`m₁ + m₂` queries. -/
theorem restartFlatten_valid {C_att C_div e₂ t m₁ m₂ : ℕ}
    {res₁ : PhysicalDivisionResult k} {c₀ : Fin res₁.numChildren}
    {res₂ : PhysicalDivisionResult (res₁.child c₀).k_sub}
    (h₁ : OracleDivAtoms.SemValid V buyers B G_div preScores res₁)
    (he₁ : 0 + ∑ c : Fin res₁.numChildren, (res₁.child c).G.numEdges ≤ G_div.numEdges)
    (hmargin : OracleDivAtoms.FlatMargin V buyers G_div preScores res₁ c₀)
    (hnull : ∀ a' : Fin (res₁.child c₀).k_sub,
      (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c₀).bank.toSet = 0 →
      (V (buyers ((res₁.child c₀).buyers a'))).val B.toSet = 0)
    (hhalf : k < 2 * (res₁.child c₀).k_sub)
    (hm₁ : m₁ ≤ C_att * (k ^ 2 * (1 + (k - (res₁.child c₀).k_sub)) + k ^ 2 * t))
    (h₂ : OracleDivAtoms.SemValid V ((res₁.child c₀).buyers.trans buyers) (res₁.child c₀).bank
      (res₁.child c₀).G (res₁.child c₀).scores res₂)
    (he₂ : e₂ + ∑ c' : Fin res₂.numChildren, (res₂.child c').G.numEdges ≤
      (res₁.child c₀).G.numEdges)
    (hm₂ : m₂ + C_att * (k ^ 2 * t) ≤ C_div * ((res₁.child c₀).k_sub ^ 2 *
      (1 + ((res₁.child c₀).k_sub -
        Finset.univ.sup (fun c' : Fin res₂.numChildren => (res₂.child c').k_sub))) +
      (res₁.child c₀).k_sub * e₂))
    (hC : 52 * C_att ≤ C_div) :
    PhysicalDivisionResult.Valid C_div V buyers B G_div preScores
      (OracleDivAtoms.flattenChildDivision res₁ c₀ res₂) (m₁ + m₂) := by
  obtain ⟨hsem, hedges, hcost⟩ := restartFlatten_pay (X := 0) h₁ he₁ hmargin hnull hhalf hm₁ h₂
    he₂ hm₂ (Nat.zero_le _) hC
  exact OracleDivAtoms.valid_iff.mpr ⟨hsem, e₂, hedges, by simpa using hcost⟩

/-- **The inherited charge of a prescribed division** (Section B.5): a division whose prescribed
plan keeps more than `t / 3` of its `k` buyers on each side has its largest planned part of size
`kC ≤ k - t/3`, so a charge `C_att v² t` from a parent of size `v < 2k` is at most
`12 C_att k² (k - kC)`. -/
lemma inherited_charge_le {v k kC t C_att : ℕ} (hv : v < 2 * k) (ht : t < 3 * (k - kC)) :
    C_att * (v ^ 2 * t) ≤ 12 * C_att * (k ^ 2 * (k - kC)) := by
  have hv2 : v ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have h : v ^ 2 * t ≤ 4 * k ^ 2 * (3 * (k - kC)) := Nat.mul_le_mul hv2 ht.le
  calc C_att * (v ^ 2 * t) ≤ C_att * (4 * k ^ 2 * (3 * (k - kC))) := Nat.mul_le_mul_left _ h
    _ = 12 * C_att * (k ^ 2 * (k - kC)) := by ring

end Flatten

/-! ## Section 8: From the controller's successful restart

The controller of Section B.4 (`PhysicalDivision.divLoop`, specified by
`DivisionToolkitV2.spec_division_step`) ends with `DivPost (.rounded st s1)`. After a restart
(`st.opt = some (Q, c₀)`), its recorded chart, its options and its rounding accuracy give
`RestartHyp`, once the plan's routing has the margins of Section B.4 and the parameters are those
of Section B.4. Its query count is at most `18 σ₀ κ₀ (k² (1 + s) + k² t)`. -/

section FromController

open PhysicalDivision

variable {k : ℕ} {Base Out : Type} [DecidableEq Base]

/-- The intended values of the base destinations after a restart: the base rates after the options
are set aside, integrated over the bank. -/
noncomputable def baseTgt (W : Fin k → CakeValuation) (U : Set ℝ) (D : DivData k Base)
    (R : RoundedPlan k Base) (i : Fin k) (d : Dest k R.m) : ℝ :=
  ((D.ordB.filter (R.toDest d)).map fun b => ∫ x in U, D.f₁ b x ∂(W i).measure).sum

omit [DecidableEq Base] in
lemma order_filter_base (D : DivData k Base) (R : RoundedPlan k Base) (d : Dest k R.m)
    (o : (ℝ → ℝ) × ℝ) :
    (D.order (some o)).filter (baseToDest R d) = (D.ordB.filter (R.toDest d)).map Sum.inl := by
  unfold DivData.order
  rw [List.filter_append, List.filter_map, List.filter_map]
  have h : D.optList.filter (baseToDest R d ∘ Sum.inr) = [] :=
    List.filter_eq_nil_iff.mpr fun x _ => by simp [baseToDest]
  rw [h, List.map_nil, List.append_nil]
  rfl

omit [DecidableEq Base] in
/-- The hypotheses of an attempt run from a controller state (`DivisionToolkitV2` version). -/
lemma stepB1Hyp_of_stepDivHyp {V : Fin k → CakeValuation} {D : DivData k Base}
    {E : DivEnv k (DColor Base D.p)}
    {oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut}
    {sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
      List (ℝ → ℝ)}
    {b3 : B3In k (DColor Base D.p) → RWTree k Out} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : DivisionToolkitV2.StepDivHyp V D E oracle sel b3 Post3 ePlus Adm)
    (st : DivState k (DColor Base D.p)) (hdes : st.des ⊆ D.pos)
    (hopt : ∀ Q c₀, st.opt = some (Q, c₀) →
      (∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) ∧ c₀ ∈ Set.Icc (0 : ℝ) 1) :
    DivisionToolkitV2.StepB1Hyp V (D.attP st) (D.attX V E st) oracle (sel (D.rates st.opt)) Adm where
  nodup := D.order_nodup H.ordB_nodup st.opt
  f_nonneg := D.rates_nonneg H.f₀_nonneg H.f₁_nonneg H.Λ_nonneg hopt
  tot_eq := H.tot_eq
  tot_pos := H.tot_pos
  des_sub := hdes
  eF_nonneg := H.eF_nonneg
  eF_le := H.eF_le
  eO_pos := H.eO_pos
  Bc_le := H.Bc_le
  cost_mono := H.cost_mono
  ends_mono := H.ends_mono
  adm := H.adm
  oracle := H.oracle
  sel := H.sel st.opt hopt

/-- The runtime input of the restart layout built from the controller's successful restart. -/
def restartIn (E : Chart) (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ)
    (D : DivData k Base) (R : RoundedPlan k Base) (st : DivState k (DColor Base D.p))
    (s1 : B1State k (DColor Base D.p)) (Q : ℝ → ℝ) (cmed η δ γ₀ : ℝ) : RestartIn k Base :=
  ⟨E, G_div, preScores, D, R, s1.chart, Q, cmed, η, δ, γ₀, st.des⟩

/-- **A successful restart of the controller gives `RestartHyp`** (Section B.4, lines 1771–1816).
The parameters are those of Section B.4: `Λ = Λ(1000, D₀, k)`, `η = Λ^{10} γ₀`, `d > Λ η`, the
designated accuracy `δ` and the separation conditions of `OptionData.Valid`; each base destination
receives at most `ncol` colors, with `ncol σ e_o ≤ η` and `σ e_f ≤ δ`. -/
theorem restartHyp_of_controller {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {D : DivData k Base} {Env : DivEnv k (DColor Base D.p)}
    {oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut}
    {sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
      List (ℝ → ℝ)}
    {b3 : B3In k (DColor Base D.p) → RWTree k Out} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : DivisionToolkitV2.StepDivHyp (fun i => V (buyers i)) D Env oracle sel b3 Post3 ePlus Adm)
    {st : DivState k (DColor Base D.p)} {s1 : B1State k (DColor Base D.p)}
    (hpost : DivPost (fun i => V (buyers i)) D Env Post3 (.rounded st s1))
    {Q : ℝ → ℝ} {cmed : ℝ} (hopt : st.opt = some (Q, cmed))
    {E : Chart} (hE : E.Valid) (hU : Env.U = DivisionToolkit.unionSegIco E)
    {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
    (R : RoundedPlan k Base) {η δ γ₀ : ℝ} {ncol : ℕ}
    (hcount : ∀ d, (D.ordB.filter (R.toDest d)).length ≤ ncol) (hncol : 1 ≤ ncol)
    (hηacc : (ncol : ℝ) * ((Env.σ : ℝ) * D.eO) ≤ η) (hδacc : (Env.σ : ℝ) * D.eF ≤ δ)
    (hδ0 : 0 ≤ δ) (hδη : δ ≤ η) (hpsep : 4 * δ < 3 * D.Λ * D.d / 8)
    (hpg : D.Λ * D.d / 8 ≤ η) (hγ : 0 < γ₀) (hΛ : D.Λ = Lam 1000 DivisionToolkitV2.divD0 k)
    (hη : η = D.Λ ^ 10 * γ₀) (hd : D.Λ * η < D.d)
    (Hm : RestartMargins V buyers E G_div preScores D R
      (baseTgt (fun i => V (buyers i)) Env.U D R) γ₀ η) :
    RestartHyp V buyers (restartIn E G_div preScores D R st s1 Q cmed η δ γ₀)
      (baseTgt (fun i => V (buyers i)) Env.U D R) := by
  have hI := hpost.1
  have hw := hpost.2.1
  have hdesC := hpost.2.2.1
  have hRF := hpost.2.2.2.2.2 Q cmed hopt
  have hdes_pos : st.des ⊆ D.pos := hdesC.trans H.C_sub
  have hopt01 : ∀ Q' c₀', st.opt = some (Q', c₀') →
      (∀ y, Q' y ∈ Set.Icc (0 : ℝ) 1) ∧ c₀' ∈ Set.Icc (0 : ℝ) 1 := by
    intro Q' c₀' h
    rw [hopt] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hRF.Q01, hRF.c01⟩
  -- `v_i(U) = v_i(E)`
  obtain ⟨hrv, -, hdisjU, hunion, hrem0⟩ :=
    OracleDivOutcomes.remPts_facts (fun i => V (buyers i)) hE
  have hvalE : ∀ i, (V (buyers i)).val Env.U = (V (buyers i)).val E.toSet := by
    intro i
    rw [hU, ← hunion, (V (buyers i)).val_union_disjoint hdisjU
      (by rw [← DivisionToolkit.canonicalizeChart_toSet hrv]
          exact Chart.measurableSet_toSet _), hrem0 i, add_zero]
  have hσ : (((D.order st.opt).map Env.Bc).sum : ℝ) ≤ (Env.σ : ℝ) := by
    exact_mod_cast H.sumBc st.opt
  have hncolR : (1 : ℝ) ≤ ncol := by exact_mod_cast hncol
  have hσeO0 : 0 ≤ (Env.σ : ℝ) * D.eO := mul_nonneg (Nat.cast_nonneg _) H.eO_pos.le
  have hσeO : (((D.order st.opt).map Env.Bc).sum : ℝ) * D.eO ≤ (Env.σ : ℝ) * D.eO :=
    mul_le_mul_of_nonneg_right hσ H.eO_pos.le
  have hση : (Env.σ : ℝ) * D.eO ≤ η := by nlinarith
  have hσeF : (((D.order st.opt).map Env.Bc).sum : ℝ) * D.eF ≤ (Env.σ : ℝ) * D.eF :=
    mul_le_mul_of_nonneg_right hσ H.eF_nonneg
  have hcard : 1 ≤ Fintype.card D.pos := by
    have := hRF.many
    rw [Fintype.card_coe]
    have := Finset.card_le_card hdes_pos
    omega
  have hΛpos : 0 < D.Λ := by
    have := (Lam_small (L₀ := 1000) (D₀ := DivisionToolkitV2.divD0) (k := k) le_rfl
      (by norm_num [DivisionToolkitV2.divD0]) H.k_pos).1
    rwa [← hΛ] at this
  refine
    { E_valid := hE
      chartOK := hI.chartOK
      cover := hI.cover.trans hU
      owned := hI.doneOwned hw
      tot_eq := fun i => (H.tot_eq i).trans (hvalE i)
      opt_valid := ?_
      k_pos := H.k_pos
      γ_pos := hγ
      Λ_eq := hΛ
      η_eq := hη
      d_gt := hd
      margins := Hm
      acc := ?_ }
  · -- the recorded options are the options of `PhysicalDivision`, which are valid
    obtain ⟨q', hq', hmed', hsep', -⟩ := hRF.stat
    have hQstep : StepOn (geo s1.chart) Q := by
      have hst := hI.step (D.optColor true ⟨0, hcard⟩)
      have hst' : StepOn (geo s1.chart) (D.rates (some (Q, cmed)) (D.optColor true ⟨0, hcard⟩)) := by
        simp only [DivData.attP] at hst; rwa [hopt] at hst
      intro s hs y hy
      have h : D.optRate Q cmed true y = D.optRate Q cmed true s.lo := hst' s hs y hy
      simp only [DivData.optRate, ↓reduceIte, one_mul] at h
      have h' := mul_left_cancel₀ hΛpos.ne' h
      linarith
    have hqeq : ∀ j ∈ D.pos, DivisionToolkitV2.recStatMean s1.chart Q D.tot j = q' j := by
      intro j hj
      have h1 := DivisionToolkitV2.recStatMean_mul_tot (V := fun i => V (buyers i)) hI.chartOK
        hI.cover hQstep (H.tot_pos j hj)
      have h2 := hq' j hj
      exact mul_right_cancel₀ (H.tot_pos j hj).ne' (h1.trans h2.symm)
    have hvalid := DivisionToolkitV2.optionData_valid_step H hpost hopt hq' hmed' hsep' hδ0 hδη
      hΛpos (hσeO.trans hση) (hσeF.trans hδacc) hpsep hpg
    show (recOptionData D s1.chart (DivisionToolkitV2.recStatMean s1.chart Q D.tot) cmed η δ
      st.des).Valid
    rw [recOptionData_eq D hI.chartOK]
    have heq : D.optionData (fun i => V (buyers i)) s1
        (DivisionToolkitV2.recStatMean s1.chart Q D.tot) cmed η δ st.des =
        D.optionData (fun i => V (buyers i)) s1 q' cmed η δ st.des := by
      unfold DivData.optionData
      congr 1
      funext i
      exact hqeq i i.2
    rw [heq]
    exact hvalid
  · -- the base destinations are accurate
    have H1 := stepB1Hyp_of_stepDivHyp H st hdes_pos hopt01
    obtain ⟨hacc, -⟩ := DivisionToolkitV2.b1_done_accuracy_step H1 hI hw hσeO hσeF
    have hown_in : ∀ s ∈ geo s1.chart, ∀ c, s.own = some c → c ∈ D.order (some (Q, cmed)) := by
      intro s hs c hc
      have := (hI.own s hs c hc).1
      change c ∈ D.order st.opt at this
      rwa [hopt] at this
    intro i hi d
    have hacc_i : ∀ c ∈ D.order (some (Q, cmed)),
        |(V (buyers i)).val (ownSet (some c) (geo s1.chart)) -
            ∫ x in Env.U, D.rates (some (Q, cmed)) c x ∂(V (buyers i)).measure| ≤
          (Env.σ : ℝ) * D.eO * (V (buyers i)).val Env.U := by
      intro c hc
      have h := hacc i hi c (by change c ∈ D.order st.opt; rw [hopt]; exact hc)
      have hO : (D.attX (fun i => V (buyers i)) Env st).O i c =
          ∫ x in Env.U, D.rates (some (Q, cmed)) c x ∂(V (buyers i)).measure := by
        change ∫ x in Env.U, D.rates st.opt c x ∂(V (buyers i)).measure = _
        rw [hopt]
      rw [hO] at h
      exact h
    have h := ownedSet_acc (V (buyers i)) hI.chartOK.1 (D.order_nodup H.ordB_nodup _) hown_in
      (baseToDest R d) (fun c => ∫ x in Env.U, D.rates (some (Q, cmed)) c x ∂(V (buyers i)).measure)
      hacc_i
    have hfb := order_filter_base D R d (Q, cmed)
    rw [hfb, List.map_map, List.length_map] at h
    have hT : ((D.ordB.filter (R.toDest d)).map
        ((fun c => ∫ x in Env.U, D.rates (some (Q, cmed)) c x ∂(V (buyers i)).measure) ∘
          Sum.inl)).sum = baseTgt (fun i => V (buyers i)) Env.U D R i d := rfl
    rw [hT] at h
    have hcnt : (((D.ordB.filter (R.toDest d)).length : ℕ) : ℝ) ≤ ncol := by
      exact_mod_cast hcount d
    have hv0 := (V (buyers i)).val_nonneg Env.U
    have hb : (((D.ordB.filter (R.toDest d)).length : ℕ) : ℝ) *
        ((Env.σ : ℝ) * D.eO * (V (buyers i)).val Env.U) ≤ η * (V (buyers i)).val E.toSet := by
      rw [← hvalE]
      calc (((D.ordB.filter (R.toDest d)).length : ℕ) : ℝ) *
            ((Env.σ : ℝ) * D.eO * (V (buyers i)).val Env.U)
          ≤ (ncol : ℝ) * ((Env.σ : ℝ) * D.eO * (V (buyers i)).val Env.U) :=
            mul_le_mul_of_nonneg_right hcnt (by positivity)
        _ = ((ncol : ℝ) * ((Env.σ : ℝ) * D.eO)) * (V (buyers i)).val Env.U := by ring
        _ ≤ η * (V (buyers i)).val Env.U := mul_le_mul_of_nonneg_right hηacc hv0
    exact h.trans hb

/-- **The largest part of the controller after a restart**: the plan's routing puts `C` in part
`p₀`, and the controller's restart facts give the rest of `LargestPart`. -/
theorem largestPart_of_controller {V : Fin k → CakeValuation} {D : DivData k Base}
    {Env : DivEnv k (DColor Base D.p)} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
    {st : DivState k (DColor Base D.p)} {s1 : B1State k (DColor Base D.p)}
    (hpost : DivPost V D Env Post3 (.rounded st s1)) {Q : ℝ → ℝ} {cmed : ℝ}
    (hopt : st.opt = some (Q, cmed)) {E : Chart} {G_div : BipOpenGraph (Fin k) (Fin k)}
    {preScores : Fin k → Fin k → ℝ} {R : RoundedPlan k Base} {η δ γ₀ : ℝ} {p₀ : Fin R.m}
    (hC₀ : Finset.univ.filter (fun i => R.part i = some p₀) = D.C) :
    LargestPart (restartIn E G_div preScores D R st s1 Q cmed η δ γ₀) p₀ := by
  have hRF := hpost.2.2.2.2.2 Q cmed hopt
  exact ⟨hC₀, hRF.half, hpost.2.2.1, hRF.many⟩

omit [DecidableEq Base] in
/-- **The query count of a successful restart** (Section B.5): the first attempt and the doubled
budgets cost at most `16 σ κ (1 + s) + 6 σ κ · bud`, and `bud < 16 t / 7` for `t` designated
readers, so the count is at most `18 σ₀ κ₀ (k² (1 + s) + k² t)`. -/
theorem restart_cost {D : DivData k Base} {Env : DivEnv k (DColor Base D.p)} {ePlus : Out → ℕ}
    {st : DivState k (DColor Base D.p)} {s1 : B1State k (DColor Base D.p)}
    (hbud : 7 * st.bud < 16 * st.des.card) {σ₀ κ₀ : ℕ} (hσ : Env.σ ≤ σ₀ * k)
    (hκ : Env.κ ≤ κ₀ * k) {m : ℕ} (hm : m ≤ DivCost D Env ePlus (.rounded st s1)) :
    m ≤ 18 * σ₀ * κ₀ * (k ^ 2 * (1 + D.s) + k ^ 2 * st.des.card) := by
  have h2 : Env.σ * Env.κ ≤ σ₀ * κ₀ * k ^ 2 := by
    calc Env.σ * Env.κ ≤ (σ₀ * k) * (κ₀ * k) := Nat.mul_le_mul hσ hκ
      _ = σ₀ * κ₀ * k ^ 2 := by ring
  have h1 : min (1 + min D.p D.s) D.thr ≤ 1 + D.s :=
    (min_le_left _ _).trans (Nat.add_le_add_left (min_le_right _ _) 1)
  have hb : (if st.opt.isSome then st.bud else 0) ≤ 3 * st.des.card := by
    split <;> omega
  have hcost : DivCost D Env ePlus (.rounded st s1) =
      16 * Env.σ * Env.κ * min (1 + min D.p D.s) D.thr +
        6 * Env.σ * Env.κ * (if st.opt.isSome then st.bud else 0) := rfl
  rw [hcost] at hm
  have e1 : 16 * Env.σ * Env.κ * min (1 + min D.p D.s) D.thr ≤
      16 * (σ₀ * κ₀ * k ^ 2) * (1 + D.s) := by
    calc 16 * Env.σ * Env.κ * min (1 + min D.p D.s) D.thr
        = 16 * (Env.σ * Env.κ) * min (1 + min D.p D.s) D.thr := by ring
      _ ≤ 16 * (σ₀ * κ₀ * k ^ 2) * (1 + D.s) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h1
  have e2 : 6 * Env.σ * Env.κ * (if st.opt.isSome then st.bud else 0) ≤
      6 * (σ₀ * κ₀ * k ^ 2) * (3 * st.des.card) := by
    calc 6 * Env.σ * Env.κ * (if st.opt.isSome then st.bud else 0)
        = 6 * (Env.σ * Env.κ) * (if st.opt.isSome then st.bud else 0) := by ring
      _ ≤ 6 * (σ₀ * κ₀ * k ^ 2) * (3 * st.des.card) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) hb
  have e3 : 16 * (σ₀ * κ₀ * k ^ 2) * (1 + D.s) + 6 * (σ₀ * κ₀ * k ^ 2) * (3 * st.des.card) ≤
      18 * σ₀ * κ₀ * (k ^ 2 * (1 + D.s) + k ^ 2 * st.des.card) := by
    have : 18 * σ₀ * κ₀ * (k ^ 2 * (1 + D.s) + k ^ 2 * st.des.card) =
        16 * (σ₀ * κ₀ * k ^ 2) * (1 + D.s) + 6 * (σ₀ * κ₀ * k ^ 2) * (3 * st.des.card) +
          2 * (σ₀ * κ₀ * k ^ 2) * (1 + D.s) := by ring
    omega
  omega

end FromController

/-! ## Section 9: The restart stage

We collect the results. `restart_stage` turns a successful restart of the controller into
`res₁` with all the facts the flattening needs, the prescribed plan of its largest child with the
recursion invariant, the restart's query bound, and the bound on the child's sides that lets the
child's division pay the restart's charge `C_att k² t` (`inherited_charge_le`). -/

section Stage

open PhysicalDivision

variable {k : ℕ} {Base Out : Type} [DecidableEq Base]

namespace RestartHyp

variable {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {I : RestartIn k Base}
  {Tgt : Fin k → Dest k I.R.m → ℝ}

lemma card_fam (H : RestartHyp V buyers I Tgt) (p₀ : Fin I.R.m) (b : Bool) :
    (Finset.univ.filter fun a' : Fin (I.res.child (I.cidx p₀)).k_sub =>
        I.famOf ((I.res.child (I.cidx p₀)).buyers a') = b).card =
      ((partSet I p₀).filter (fun j => I.opt.primX j = b)).card := by
  refine Finset.card_bij (fun a' _ => H.cpos p₀ a') (fun a' ha' => ?_)
    (fun a₁ _ a₂ _ h => by
      have h' := congrArg Subtype.val h
      exact (I.res.child (I.cidx p₀)).buyers.injective h')
    (fun j hj => ?_)
  · have hf := (Finset.mem_filter.mp ha').2
    rw [H.famOf_eq] at hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      child_buyer_part (I := I) p₀ a'⟩, hf⟩
  · obtain ⟨hjS, hjb⟩ := Finset.mem_filter.mp hj
    have hS : j.1 ∈ I.layout.S p₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjS).2⟩
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (I.res.child (I.cidx p₀)).k_sub,
        (I.res.child (I.cidx p₀)).buyers a' = j.1 := I.layout.exists_childBuyers hS
    have hcp : H.cpos p₀ a' = j := Subtype.ext ha'
    refine ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hcp⟩
    rw [H.famOf_eq, hcp]
    exact hjb

/-- **Both sides of the child's plan keep more than `t / 3` buyers** (Section B.4, lines
1791–1806, and Section B.5): for every part value `x` of the prescribed plan, more than `t / 3` of
the child's buyers lie outside part `x`. Hence the child's largest planned part has size below
`|C| - t / 3`, and the restart's charge `C_att k² t` is an inherited charge of at most
`12 C_att |C|² (|C| - |C'|)` for the child (`inherited_charge_le`). -/
theorem childPlan_sides (H : RestartHyp V buyers I Tgt) {p₀ : Fin I.R.m} (hC : LargestPart I p₀)
    (x : Option ℕ) :
    I.des.card < 3 * ((I.res.child (I.cidx p₀)).k_sub -
      (Finset.univ.filter fun a' => (I.childPlan p₀).part a' = x).card) := by
  obtain ⟨-, -, ⟨hT, hF⟩, -⟩ := H.core hC
  rw [H.des_card hC] at hT hF
  have hT' := H.card_fam p₀ true
  have hF' := H.card_fam p₀ false
  have htot : (Finset.univ.filter fun a' : Fin (I.res.child (I.cidx p₀)).k_sub =>
        I.famOf ((I.res.child (I.cidx p₀)).buyers a') = true).card +
      (Finset.univ.filter fun a' : Fin (I.res.child (I.cidx p₀)).k_sub =>
        I.famOf ((I.res.child (I.cidx p₀)).buyers a') = false).card =
      (I.res.child (I.cidx p₀)).k_sub := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun a' : Fin (I.res.child (I.cidx p₀)).k_sub =>
        I.famOf ((I.res.child (I.cidx p₀)).buyers a') = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hpart : ∀ (a' : Fin (I.res.child (I.cidx p₀)).k_sub) (b : Bool),
      (I.childPlan p₀).part a' = some (if b then 1 else 0) ↔
        I.famOf ((I.res.child (I.cidx p₀)).buyers a') = b := by
    intro a' b
    simp only [RestartIn.childPlan, Option.some.injEq]
    cases I.famOf ((I.res.child (I.cidx p₀)).buyers a') <;> cases b <;> simp
  by_cases h1 : x = some 1
  · subst h1
    have : (Finset.univ.filter fun a' => (I.childPlan p₀).part a' = some 1) =
        Finset.univ.filter fun a' : Fin (I.res.child (I.cidx p₀)).k_sub =>
          I.famOf ((I.res.child (I.cidx p₀)).buyers a') = true := by
      ext a'; simpa using hpart a' true
    rw [this]
    omega
  by_cases h0 : x = some 0
  · subst h0
    have : (Finset.univ.filter fun a' => (I.childPlan p₀).part a' = some 0) =
        Finset.univ.filter fun a' : Fin (I.res.child (I.cidx p₀)).k_sub =>
          I.famOf ((I.res.child (I.cidx p₀)).buyers a') = false := by
      ext a'; simpa using hpart a' false
    rw [this]
    omega
  · have : (Finset.univ.filter fun a' => (I.childPlan p₀).part a' = x) = ∅ := by
      ext a'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      simp only [RestartIn.childPlan] at h
      split_ifs at h <;> subst h <;> simp_all
    rw [this, Finset.card_empty, Nat.sub_zero]
    omega

end RestartHyp

/-- **The restart stage of Section B.4 for `k ≥ 16`** (from the controller's successful restart).

* `res₁ := I.res` satisfies every semantic clause of `PhysicalDivisionResult.Valid` on `(E, G_div,
  preScores)`, closes no charged comparisons, and has the flattening margin and the null property
  at its largest child `c₀ := I.cidx p₀`, of size `|C| > k/2`;
* the restart used at most `18 σ₀ κ₀ (k² (1 + (k - |C|)) + k² t)` queries, where `t` is the number of
  designated readers;
* the child `c₀` receives the zero account and the prescribed plan, which satisfy the recursion
  invariant at the same `D₀`: a valid account, a proper plan, no exceptional titles and constant
  rates, a single logical atom, `Λ_{|C|}^{30} ≤ β` and `8 |C| Λ_{|C|} ≤ S`;
* both sides of the prescribed plan keep more than `t / 3` buyers of `C`. -/
theorem restart_stage {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {D : DivData k Base} {Env : DivEnv k (DColor Base D.p)}
    {oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut}
    {sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
      List (ℝ → ℝ)}
    {b3 : B3In k (DColor Base D.p) → RWTree k Out} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : DivisionToolkitV2.StepDivHyp (fun i => V (buyers i)) D Env oracle sel b3 Post3 ePlus Adm)
    {st : DivState k (DColor Base D.p)} {s1 : B1State k (DColor Base D.p)}
    (hpost : DivPost (fun i => V (buyers i)) D Env Post3 (.rounded st s1))
    {Q : ℝ → ℝ} {cmed : ℝ} (hopt : st.opt = some (Q, cmed))
    {E : Chart} (hE : E.Valid) (hU : Env.U = DivisionToolkit.unionSegIco E)
    {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
    (R : RoundedPlan k Base) {η δ γ₀ : ℝ} {ncol : ℕ}
    (hcount : ∀ d, (D.ordB.filter (R.toDest d)).length ≤ ncol) (hncol : 1 ≤ ncol)
    (hηacc : (ncol : ℝ) * ((Env.σ : ℝ) * D.eO) ≤ η) (hδacc : (Env.σ : ℝ) * D.eF ≤ δ)
    (hδ0 : 0 ≤ δ) (hδη : δ ≤ η) (hpsep : 4 * δ < 3 * D.Λ * D.d / 8)
    (hpg : D.Λ * D.d / 8 ≤ η) (hγ : 0 < γ₀) (hΛ : D.Λ = Lam 1000 DivisionToolkitV2.divD0 k)
    (hη : η = D.Λ ^ 10 * γ₀) (hd : D.Λ * η < D.d)
    (Hm : RestartMargins V buyers E G_div preScores D R
      (baseTgt (fun i => V (buyers i)) Env.U D R) γ₀ η)
    {p₀ : Fin R.m} (hC₀ : Finset.univ.filter (fun i => R.part i = some p₀) = D.C)
    (hk : 2 ≤ k) {σ₀ κ₀ : ℕ} (hσ : Env.σ ≤ σ₀ * k) (hκ : Env.κ ≤ κ₀ * k)
    {m₁ : ℕ} (hm₁ : m₁ ≤ DivCost D Env ePlus (.rounded st s1)) (c_r C_ref : ℕ) :
    let I := restartIn E G_div preScores D R st s1 Q cmed η δ γ₀
    let c₀ := I.cidx p₀
    OracleDivAtoms.SemValid V buyers E G_div preScores I.res ∧
    0 + ∑ c : Fin I.res.numChildren, (I.res.child c).G.numEdges ≤ G_div.numEdges ∧
    OracleDivAtoms.FlatMargin V buyers G_div preScores I.res c₀ ∧
    (∀ a' : Fin (I.res.child c₀).k_sub,
      (V (buyers ((I.res.child c₀).buyers a'))).val (I.res.child c₀).bank.toSet = 0 →
      (V (buyers ((I.res.child c₀).buyers a'))).val E.toSet = 0) ∧
    (I.res.child c₀).k_sub = D.C.card ∧
    k < 2 * (I.res.child c₀).k_sub ∧
    m₁ ≤ 18 * σ₀ * κ₀ * (k ^ 2 * (1 + (k - (I.res.child c₀).k_sub)) + k ^ 2 * st.des.card) ∧
    (I.childAcct p₀).Valid c_r C_ref (I.res.child c₀).G (I.res.child c₀).scores
      (fun a' => V (((I.res.child c₀).buyers.trans buyers) a')) ∧
    (I.childPlan p₀).IsProperPlan (I.res.child c₀).G (I.res.child c₀).scores
      (fun a' => V (((I.res.child c₀).buyers.trans buyers) a')) ∧
    (∃ exc : Finset (Fin (I.res.child c₀).k_sub),
      exc.card ≤ 2 * H_levels (I.res.child c₀).k_sub + 4 ∧
      (∀ b, b ∉ exc → ∀ r, (I.childAcct p₀).refund b r = 0) ∧
      ∃ basis : Fin 6 → StepFn (I.res.child c₀).bank,
        (1 : StepFn (I.res.child c₀).bank) ∈ Submodule.span ℝ (Set.range basis) ∧
        ∀ b, b ∉ exc → (I.childPlan p₀).f b ∈ Submodule.span ℝ (Set.range basis)) ∧
    numLogicalAtoms (I.res.child c₀).bank
      (appendStepFn (I.childPlan p₀).f (I.childAcct p₀).refund) = 1 ∧
    Lam 1000 DivisionToolkitV2.divD0 (I.res.child c₀).k_sub ^ 30 ≤ (I.childPlan p₀).beta ∧
    8 * ((I.res.child c₀).k_sub : ℝ) * Lam 1000 DivisionToolkitV2.divD0 (I.res.child c₀).k_sub ≤
      (I.childPlan p₀).spare ∧
    (∀ x : Option ℕ, st.des.card < 3 * ((I.res.child c₀).k_sub -
      (Finset.univ.filter fun a' => (I.childPlan p₀).part a' = x).card)) := by
  intro I c₀
  have HR := restartHyp_of_controller H hpost hopt hE hU R hcount hncol hηacc hδacc hδ0 hδη hpsep
    hpg hγ hΛ hη hd Hm
  have hC : LargestPart I p₀ := largestPart_of_controller hpost hopt hC₀
  have hkC := RestartHyp.child_k_sub (I := I) hC
  have hRF := hpost.2.2.2.2.2 Q cmed hopt
  obtain ⟨hex, hatom, hβ, hspare⟩ := HR.childPlan_quant hC
  refine ⟨HR.semValid hC, HR.edges hC, HR.flatMargin hC, HR.child_null p₀, hkC, ?_, ?_,
    HR.childAcct_valid hC c_r C_ref, HR.childPlan_proper hC hk, hex, hatom, hβ, hspare,
    HR.childPlan_sides hC⟩
  · rw [hkC]; exact hC.half
  · have h := restart_cost (hRF.bud_le) hσ hκ hm₁
    rw [hkC]
    exact h

end Stage

end LeanCubic.UpperBound.OracleDivK16Restart
