import LeanCubic.UpperBound.ProtocolDriver
import LeanCubic.UpperBound.DivisionToolkit

/-!
# Appendix B oracle, file 1 of 3: logical atoms, physical subcharts, and flattening

This module supplies three pieces for `PhysicalDivisionOracle` (`ProtocolDriver.lean`).

1. **Coalescing the bank into logical atoms** (`atomBank`, `coalesceLogicalAtoms_spec`). The
   segments of `B` are grouped into maximal runs on which `appendStepFn plan.f acct.refund` is
   constant, and each run becomes one segment of a valid chart. Under the valuations restricted to
   `B` (`restrictToChart`), the coalesced chart has at most `numLogicalAtoms` segments, its
   recorded values `atomBvals` cost no queries, and the coalesced account and plan keep
   `UnspentAccount.Valid` and `IsQuantProperPlan` (`stepIntegral_coalesce`).
2. **Reading child banks and lifting a result** (`physSubchart`, `readSubchartVals_spec`,
   `liftDivisionTree_spec`). A chart on the coalesced bank is mapped back to `B`, and a buyer's
   values of its segments are read with at most `2` queries per coalesced segment, since the
   unclipped segments of `B` are looked up in `bvals`. A division computed on the coalesced bank
   lifts to a division of `B` at `3` queries per simulated query plus `readCost`.
3. **Flattening a child's division into its parent** (`flattenChildDivision`,
   `flattenChildDivision_valid`). The semantic clauses of `PhysicalDivisionResult.Valid` (packaged
   as `SemValid`, see `valid_iff`) pass to the flattened result, the closed-edge counts add, and
   the largest child is the larger of the two families.

The flattening needs two hypotheses beyond the validity of the two divisions. Without them the
statement is false: inside child `c₀`, a buyer may still trail her new title by up to
`τ · v(bank)` (the entrance tolerance), so a comparison that `res₁` guards with a lead of exactly
one bank value can fail after flattening. `FlatMargin` asks `res₁` to lead the buyers of `c₀` by
the value of `c₀`'s bank beyond what `Valid` asks. Section B.4's margins of `18 γ₀` against banks
worth `γ₀ ± η` provide it. The second hypothesis asks that a buyer of `c₀` who values its bank at
`0` also values `B` at `0`, so that she may be frozen.
-/

namespace LeanCubic.UpperBound.OracleDivAtoms

open Set MeasureTheory
open scoped BigOperators Classical

/-! ## Section 0: The semantic clauses of `PhysicalDivisionResult.Valid` -/

/-- Buyer `a`'s score for title `b` after the grants of `res` (the `divScores` of
`PhysicalDivisionResult.Valid`). -/
noncomputable def divScoresOf {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (preScores : Fin k → Fin k → ℝ) (res : PhysicalDivisionResult k) (a b : Fin k) : ℝ :=
  preScores a b + (V (buyers a)).val (res.divGrants b).toSet

/-- All clauses of `PhysicalDivisionResult.Valid` except the final closed-edge count and query
bound, with the six child clauses listed separately. -/
structure SemValid {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (B : Chart) (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ)
    (res : PhysicalDivisionResult k) : Prop where
  one_le : 1 ≤ res.numChildren
  grants_valid : ∀ b : Fin k, (res.divGrants b).Valid
  banks_valid : ∀ c : Fin res.numChildren, (res.child c).bank.Valid
  grants_disj : Pairwise fun b₁ b₂ : Fin k =>
    Disjoint (res.divGrants b₁).toSet (res.divGrants b₂).toSet
  banks_disj : Pairwise fun c₁ c₂ : Fin res.numChildren =>
    Disjoint (res.child c₁).bank.toSet (res.child c₂).bank.toSet
  grant_bank_disj : ∀ (b : Fin k) (c : Fin res.numChildren),
    Disjoint (res.divGrants b).toSet (res.child c).bank.toSet
  cover : (⋃ b : Fin k, (res.divGrants b).toSet) ∪
    (⋃ c : Fin res.numChildren, (res.child c).bank.toSet) = B.toSet
  ksub : ∀ c : Fin res.numChildren, 1 ≤ (res.child c).k_sub ∧ (res.child c).k_sub < k
  buyers_disj : Pairwise fun c₁ c₂ : Fin res.numChildren =>
    Disjoint (Set.range (res.child c₁).buyers) (Set.range (res.child c₂).buyers)
  titles_disj : Pairwise fun c₁ c₂ : Fin res.numChildren =>
    Disjoint (Set.range (res.child c₁).titles) (Set.range (res.child c₂).titles)
  perfect : G_div.IsPerfectMatching res.M_div
  match_iff : ∀ (c : Fin res.numChildren) (a : Fin k),
    a ∈ Set.range (res.child c).buyers ↔ res.M_div a ∈ Set.range (res.child c).titles
  M₀_eq : ∀ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub),
    (res.child c).titles ((res.child c).M₀ a') = res.M_div ((res.child c).buyers a')
  child_edges : ∀ c : Fin res.numChildren, ∀ e ∈ (res.child c).G.edges,
    ((res.child c).buyers e.1, (res.child c).titles e.2) ∈ G_div.edges
  child_pm : ∀ c : Fin res.numChildren, (res.child c).G.IsPerfectMatching (res.child c).M₀
  child_vals : ∀ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub),
    (res.child c).bankVals a' =
      (res.child c).bank.segs.map
        (fun s => (V (buyers ((res.child c).buyers a'))).val (Set.Icc s.a s.b))
  child_scores : ∀ (c : Fin res.numChildren) (a' b' : Fin (res.child c).k_sub),
    (a', b') ∈ (res.child c).G.edges →
    (res.child c).scores a' b' =
      divScoresOf V buyers preScores res ((res.child c).buyers a') ((res.child c).titles b')
  child_entry : ∀ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub),
    (res.child c).G.rowShortfall (res.child c).scores (res.child c).M₀ a' ≤
      tauParam (res.child c).k_sub *
        (V (buyers ((res.child c).buyers a'))).val (res.child c).bank.toSet
  child_closed : ∀ (c : Fin res.numChildren) (a' b' : Fin (res.child c).k_sub),
    ((res.child c).buyers a', (res.child c).titles b') ∈ G_div.edges →
    (a', b') ∉ (res.child c).G.edges →
    divScoresOf V buyers preScores res ((res.child c).buyers a') ((res.child c).titles b') +
        (V (buyers ((res.child c).buyers a'))).val (res.child c).bank.toSet ≤
      divScoresOf V buyers preScores res ((res.child c).buyers a')
        ((res.child c).titles ((res.child c).M₀ a'))
  cross : ∀ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub) (b : Fin k),
    b ∉ Set.range (res.child c).titles →
    ((res.child c).buyers a', b) ∈ G_div.edges →
    (∀ c' : Fin res.numChildren, b ∈ Set.range (res.child c').titles →
      divScoresOf V buyers preScores res ((res.child c).buyers a') b +
          (V (buyers ((res.child c).buyers a'))).val (res.child c').bank.toSet ≤
        divScoresOf V buyers preScores res ((res.child c).buyers a')
          (res.M_div ((res.child c).buyers a'))) ∧
    ((∀ c' : Fin res.numChildren, b ∉ Set.range (res.child c').titles) →
      divScoresOf V buyers preScores res ((res.child c).buyers a') b ≤
        divScoresOf V buyers preScores res ((res.child c).buyers a')
          (res.M_div ((res.child c).buyers a')))
  frozen : ∀ a : Fin k,
    (∀ c : Fin res.numChildren, a ∉ Set.range (res.child c).buyers) →
    (V (buyers a)).val B.toSet = 0 ∧
    ∀ b : Fin k, (a, b) ∈ G_div.edges →
      divScoresOf V buyers preScores res a b ≤
        divScoresOf V buyers preScores res a (res.M_div a)

/-- The last clause of `PhysicalDivisionResult.Valid`: closed-edge accounting and the Section B.5
query bound. -/
def CostOK (C_div : ℕ) {k : ℕ} (G_div : BipOpenGraph (Fin k) (Fin k))
    (res : PhysicalDivisionResult k) (m_div : ℕ) : Prop :=
  ∃ e_plus : ℕ,
    e_plus + (∑ c : Fin res.numChildren, (res.child c).G.numEdges) ≤ G_div.numEdges ∧
    m_div ≤ C_div * (k ^ 2 *
      (1 + (k - Finset.univ.sup (fun c : Fin res.numChildren => (res.child c).k_sub))) +
      k * e_plus)

theorem valid_iff {C_div n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {B : Chart} {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
    {res : PhysicalDivisionResult k} {m_div : ℕ} :
    PhysicalDivisionResult.Valid C_div V buyers B G_div preScores res m_div ↔
      SemValid V buyers B G_div preScores res ∧ CostOK C_div G_div res m_div := by
  unfold PhysicalDivisionResult.Valid
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      fun c => (h14 c).1, fun c => (h14 c).2.1, fun c => (h14 c).2.2.1,
      fun c => (h14 c).2.2.2.1, fun c => (h14 c).2.2.2.2.1, fun c => (h14 c).2.2.2.2.2,
      h15, h16⟩, h17⟩
  · rintro ⟨h, h17⟩
    exact ⟨h.one_le, h.grants_valid, h.banks_valid, h.grants_disj, h.banks_disj,
      h.grant_bank_disj, h.cover, h.ksub, h.buyers_disj, h.titles_disj, h.perfect, h.match_iff,
      h.M₀_eq, fun c => ⟨h.child_edges c, h.child_pm c, h.child_vals c, h.child_scores c,
        h.child_entry c, h.child_closed c⟩, h.cross, h.frozen, h17⟩



/-- A valuation restricted to the bank `B` (the valuation profile on which a coalesced chart is
divided). -/
noncomputable def restrictToChart (v : CakeValuation) (B : Chart) : CakeValuation :=
  DivisionToolkit.restrictCakeVal v B.toSet B.measurableSet_toSet

lemma restrictToChart_val (v : CakeValuation) (B : Chart) (X : Set ℝ) :
    (restrictToChart v B).val X = v.val (X ∩ B.toSet) :=
  DivisionToolkit.restrictCakeVal_val v B.measurableSet_toSet


/-! ## Section 1: Coalescing the segments of `B` into logical atoms -/

section Runs

variable {B : Chart} {K : ℕ} (F : Fin K → StepFn B)

/-- Segments `i` and `i + 1` of `B` lie in different logical atoms of `F`. -/
def IsAtomBreak (i : ℕ) : Prop :=
  ∃ h : i + 1 < B.segs.length, ∃ c : Fin K, F c ⟨i, by omega⟩ ≠ F c ⟨i + 1, h⟩

/-- The number of atom breaks before segment `r`, i.e. the index of `r`'s logical atom. -/
noncomputable def atomIdx (r : ℕ) : ℕ := ((Finset.range r).filter (IsAtomBreak F)).card

/-- The number of logical atoms of `F` on `B`. -/
noncomputable def numAtoms : ℕ :=
  if B.segs.length = 0 then 0 else atomIdx F (B.segs.length - 1) + 1

lemma atomIdx_zero : atomIdx F 0 = 0 := by simp [atomIdx]

lemma atomIdx_succ (r : ℕ) :
    atomIdx F (r + 1) = atomIdx F r + if IsAtomBreak F r then 1 else 0 := by
  unfold atomIdx
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

lemma atomIdx_mono {r r' : ℕ} (h : r ≤ r') : atomIdx F r ≤ atomIdx F r' :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr h))

lemma atomIdx_succ_le (r : ℕ) : atomIdx F (r + 1) ≤ atomIdx F r + 1 := by
  rw [atomIdx_succ]; split_ifs <;> omega

lemma atomIdx_lt_numAtoms {r : ℕ} (hr : r < B.segs.length) : atomIdx F r < numAtoms F := by
  unfold numAtoms
  rw [ite_eq_right (by omega : ¬ B.segs.length = 0)]
  have := atomIdx_mono F (show r ≤ B.segs.length - 1 by omega)
  omega

lemma numAtoms_le : numAtoms F ≤ numLogicalAtoms B F := by
  unfold numAtoms numLogicalAtoms
  split_ifs with hL
  · omega
  · have : atomIdx F (B.segs.length - 1) ≤ (Finset.univ.filter fun i : Fin (B.segs.length - 1) =>
        ∃ b : Fin K, F b ⟨i.1, by omega⟩ ≠ F b ⟨i.1 + 1, by omega⟩).card := by
      unfold atomIdx
      calc _ ≤ ((Finset.univ.filter fun i : Fin (B.segs.length - 1) =>
              ∃ b : Fin K, F b ⟨i.1, by omega⟩ ≠ F b ⟨i.1 + 1, by omega⟩).image Fin.val).card := by
            apply Finset.card_le_card
            intro i hi
            rw [Finset.mem_filter, Finset.mem_range] at hi
            obtain ⟨hlt, _, c, hc⟩ := hi
            exact Finset.mem_image.mpr
              ⟨⟨i, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc⟩, rfl⟩
        _ ≤ _ := Finset.card_image_le
    omega

lemma atomIdx_hits : ∀ r j, j ≤ atomIdx F r → ∃ r' ≤ r, atomIdx F r' = j
  | 0, j, hj => ⟨0, le_rfl, by rw [atomIdx_zero] at hj ⊢; omega⟩
  | r + 1, j, hj => by
      by_cases h : j ≤ atomIdx F r
      · obtain ⟨r', hr', he⟩ := atomIdx_hits r j h
        exact ⟨r', by omega, he⟩
      · exact ⟨r + 1, le_rfl, by have := atomIdx_succ_le F r; omega⟩

lemma not_break_of_eq {s : ℕ} (h : atomIdx F (s + 1) = atomIdx F s) : ¬ IsAtomBreak F s := by
  intro hb
  rw [atomIdx_succ] at h
  simp only [hb, ↓reduceIte] at h
  omega

lemma const_of_atomIdx_eq : ∀ (d r : ℕ) (hrd : r + d < B.segs.length),
    atomIdx F r = atomIdx F (r + d) → ∀ c, F c ⟨r, by omega⟩ = F c ⟨r + d, hrd⟩
  | 0, _, _, _, _ => rfl
  | d + 1, r, hrd, he, c => by
      have h1 := atomIdx_mono F (show r ≤ r + d by omega)
      have h2 := atomIdx_mono F (show r + d ≤ r + d + 1 by omega)
      have he' : atomIdx F r = atomIdx F (r + d + 1) := he
      have hd : atomIdx F (r + d) = atomIdx F r := by omega
      have ih := const_of_atomIdx_eq d r (by omega) hd.symm c
      have hnb := not_break_of_eq F (s := r + d) (by omega)
      have hstep : F c ⟨r + d, by omega⟩ = F c ⟨r + d + 1, by omega⟩ := by
        by_contra hne
        exact hnb ⟨by omega, c, hne⟩
      exact ih.trans hstep

/-- The logical atom containing segment `r`. -/
noncomputable def runOf (r : Fin B.segs.length) : Fin (numAtoms F) :=
  ⟨atomIdx F r, atomIdx_lt_numAtoms F r.2⟩

lemma runOf_le_runOf {r r' : Fin B.segs.length} (h : r ≤ r') : runOf F r ≤ runOf F r' :=
  atomIdx_mono F h

/-- `F` is constant on every logical atom. -/
lemma constOnRuns (c : Fin K) {r r' : Fin B.segs.length} (h : runOf F r = runOf F r') :
    F c r = F c r' := by
  have he : atomIdx F r = atomIdx F r' := congrArg Fin.val h
  rcases le_total r r' with hle | hle
  · have := const_of_atomIdx_eq F (r'.1 - r.1) r.1 (by omega)
      (by rw [he]; congr 1; omega) c
    convert this using 2
    ext; simp; omega
  · have := const_of_atomIdx_eq F (r.1 - r'.1) r'.1 (by omega)
      (by rw [← he]; congr 1; omega) c
    convert this.symm using 2
    ext; simp; omega

lemma runOf_surj (j : Fin (numAtoms F)) : ∃ r, runOf F r = j := by
  have hj2 := j.2
  have hL : B.segs.length ≠ 0 := by
    intro h
    simp [numAtoms, h] at hj2
  have hnum : numAtoms F = atomIdx F (B.segs.length - 1) + 1 := ite_eq_right hL
  have hj : j.1 ≤ atomIdx F (B.segs.length - 1) := by omega
  obtain ⟨r', hr', he⟩ := atomIdx_hits F _ _ hj
  exact ⟨⟨r', by omega⟩, Fin.ext he⟩

/-- The segments of `B` in the logical atom `j`. -/
noncomputable def runSet (j : Fin (numAtoms F)) : Finset (Fin B.segs.length) :=
  Finset.univ.filter fun r => runOf F r = j

lemma runSet_nonempty (j : Fin (numAtoms F)) : (runSet F j).Nonempty := by
  obtain ⟨r, hr⟩ := runOf_surj F j
  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩

/-- The first segment of the logical atom `j`. -/
noncomputable def runFst (j : Fin (numAtoms F)) : Fin B.segs.length :=
  (runSet F j).min' (runSet_nonempty F j)

/-- The last segment of the logical atom `j`. -/
noncomputable def runLst (j : Fin (numAtoms F)) : Fin B.segs.length :=
  (runSet F j).max' (runSet_nonempty F j)

lemma runOf_fst (j : Fin (numAtoms F)) : runOf F (runFst F j) = j := by
  have h := Finset.min'_mem (runSet F j) (runSet_nonempty F j)
  unfold runSet at h
  exact (Finset.mem_filter.mp h).2

lemma runOf_lst (j : Fin (numAtoms F)) : runOf F (runLst F j) = j := by
  have h := Finset.max'_mem (runSet F j) (runSet_nonempty F j)
  unfold runSet at h
  exact (Finset.mem_filter.mp h).2

lemma mem_run_iff (j : Fin (numAtoms F)) (r : Fin B.segs.length) :
    runOf F r = j ↔ runFst F j ≤ r ∧ r ≤ runLst F j := by
  constructor
  · intro h
    have hr : r ∈ runSet F j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    exact ⟨Finset.min'_le _ _ hr, Finset.le_max' _ _ hr⟩
  · rintro ⟨h1, h2⟩
    have a1 := runOf_le_runOf F h1
    have a2 := runOf_le_runOf F h2
    rw [runOf_fst] at a1
    rw [runOf_lst] at a2
    exact le_antisymm a2 a1

lemma fst_le_lst (j : Fin (numAtoms F)) : runFst F j ≤ runLst F j :=
  ((mem_run_iff F j _).mp (runOf_fst F j)).2

lemma lst_lt_fst {j j' : Fin (numAtoms F)} (h : j < j') : runLst F j < runFst F j' := by
  by_contra hle
  push Not at hle
  have := runOf_le_runOf F hle
  rw [runOf_fst, runOf_lst] at this
  exact absurd h (not_lt.mpr this)

end Runs

section AtomChart

variable {B : Chart} {K : ℕ} (F : Fin K → StepFn B)

/-- The segment spanning the logical atom `j`: from the start of its first segment of `B` to the
end of its last one. -/
noncomputable def atomSeg (j : Fin (numAtoms F)) : ChartSeg :=
  ⟨(B.segs.get (runFst F j)).a, (B.segs.get (runLst F j)).b, (B.segs.get (runLst F j)).rc⟩

/-- **The coalesced chart**: one segment per logical atom of `F`. -/
noncomputable def atomChart : Chart := ⟨List.ofFn (atomSeg F)⟩

lemma atomChart_length : (atomChart F).segs.length = numAtoms F := List.length_ofFn

lemma atomChart_get (j' : Fin (atomChart F).segs.length) :
    (atomChart F).segs.get j' = atomSeg F (Fin.cast (atomChart_length F) j') :=
  List.get_ofFn _ _

lemma mem_toSet_iff' (s : ChartSeg) (y : ℝ) :
    y ∈ s.toSet ↔ s.a ≤ y ∧ (if s.rc then y ≤ s.b else y < s.b) := by
  unfold ChartSeg.toSet
  split_ifs <;> simp [Set.mem_Icc, Set.mem_Ico]

lemma lt_a_of_precedes {s₁ s₂ : ChartSeg} (hp : ChartSeg.Precedes s₁ s₂) {x : ℝ}
    (hx : x ∈ s₁.toSet) : x < s₂.a := by
  have hb := ChartSeg.mem_toSet_bounds hx
  rcases hp with hlt | ⟨heq, hrc⟩
  · linarith
  · rw [← heq]
    exact ChartSeg.mem_toSet_lt_of_rc_false hrc hx

variable {F}

lemma seg_precedes (hB : B.Valid) {p q : Fin B.segs.length} (h : p < q) :
    ChartSeg.Precedes (B.segs.get p) (B.segs.get q) :=
  List.pairwise_iff_get.mp hB.2 p q h

lemma seg_a_le (hB : B.Valid) {p q : Fin B.segs.length} (h : p ≤ q) :
    (B.segs.get p).a ≤ (B.segs.get q).a := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact ((hB.1 _ (List.get_mem _ _)).2.1).trans (seg_precedes hB hlt).b_le_a

lemma seg_b_le (hB : B.Valid) {p q : Fin B.segs.length} (h : p ≤ q) :
    (B.segs.get p).b ≤ (B.segs.get q).b := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (seg_precedes hB hlt).b_le_a.trans (hB.1 _ (List.get_mem _ _)).2.1

lemma atomChart_valid (hB : B.Valid) : (atomChart F).Valid := by
  refine ⟨fun s hs => ?_, List.pairwise_ofFn.mpr fun i j hij => ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    have h1 := hB.1 _ (List.get_mem B.segs (runFst F j))
    have h2 := hB.1 _ (List.get_mem B.segs (runLst F j))
    exact ⟨h1.1, h1.2.1.trans (seg_b_le hB (fst_le_lst F j)), h2.2.2⟩
  · exact seg_precedes hB (lst_lt_fst F hij)

lemma seg_sub_atom (hB : B.Valid) (r : Fin B.segs.length) :
    (B.segs.get r).toSet ⊆ (atomSeg F (runOf F r)).toSet := by
  intro x hx
  obtain ⟨h1, h2⟩ := (mem_run_iff F (runOf F r) r).mp rfl
  have hxa := (ChartSeg.mem_toSet_bounds hx).1
  rw [mem_toSet_iff']
  refine ⟨(seg_a_le hB h1).trans hxa, ?_⟩
  rcases eq_or_lt_of_le h2 with heq | hlt
  · have hx' := (mem_toSet_iff' _ x).mp hx
    unfold atomSeg
    rw [← heq]
    exact hx'.2
  · have hlt' := lt_a_of_precedes (seg_precedes hB hlt) hx
    have hab := (hB.1 _ (List.get_mem B.segs (runLst F (runOf F r)))).2.1
    unfold atomSeg
    split_ifs <;> linarith

lemma B_sub_atomChart (hB : B.Valid) : B.toSet ⊆ (atomChart F).toSet := by
  intro x hx
  unfold Chart.toSet at hx
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hs
  unfold Chart.toSet
  exact Set.mem_iUnion₂.mpr ⟨atomSeg F (runOf F r), List.mem_ofFn.mpr ⟨_, rfl⟩,
    seg_sub_atom hB r hxs⟩

/-- **The physical content of a coalesced segment**: `B` meets the segment of atom `j` exactly in
the segments of `B` that make up the atom. -/
lemma atom_inter (hB : B.Valid) (j : Fin (numAtoms F)) :
    B.toSet ∩ (atomSeg F j).toSet = ⋃ r ∈ runSet F j, (B.segs.get r).toSet := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hxB, hxA⟩
    unfold Chart.toSet at hxB
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hxB
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hs
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hxs⟩
    rcases lt_trichotomy (runOf F r) j with hlt | heq | hgt
    · exfalso
      have hrf : r < runFst F j := by
        by_contra hle
        push Not at hle
        have := runOf_le_runOf F hle
        rw [runOf_fst] at this
        exact absurd hlt (not_lt.mpr this)
      have h1 := lt_a_of_precedes (seg_precedes hB hrf) hxs
      have h2 := ((mem_toSet_iff' _ x).mp hxA).1
      unfold atomSeg at h2
      linarith
    · exact heq
    · exfalso
      have hlr : runLst F j < r := by
        by_contra hle
        push Not at hle
        have := runOf_le_runOf F hle
        rw [runOf_lst] at this
        exact absurd hgt (not_lt.mpr this)
      have hxr := (ChartSeg.mem_toSet_bounds hxs).1
      have hup := ((mem_toSet_iff' _ x).mp hxA).2
      unfold atomSeg at hup
      rcases seg_precedes hB hlr with hlt' | ⟨heq', hrc⟩
      · split_ifs at hup <;> linarith
      · rw [hrc] at hup
        simp only [Bool.false_eq_true, ↓reduceIte] at hup
        linarith
  · rintro ⟨r, hr, hxr⟩
    have hrj : runOf F r = j := (Finset.mem_filter.mp hr).2
    refine ⟨?_, hrj ▸ seg_sub_atom hB r hxr⟩
    unfold Chart.toSet
    exact Set.mem_iUnion₂.mpr ⟨_, List.get_mem _ _, hxr⟩

/-- The value of a coalesced segment under the valuation restricted to `B` is the sum of the
values of the segments of `B` in the atom. -/
lemma atom_val (hB : B.Valid) (v : CakeValuation) (j : Fin (numAtoms F)) :
    (restrictToChart v B).val (atomSeg F j).toSet =
      ∑ r ∈ runSet F j, v.val (B.segs.get r).toSet := by
  rw [restrictToChart_val, Set.inter_comm, atom_inter hB]
  refine measureReal_biUnion_finset (fun r _ r' _ hne => ?_) (fun r _ => ChartSeg.measurableSet_toSet _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (seg_precedes hB hlt).disjoint
  · exact (seg_precedes hB hgt).disjoint.symm

variable (F) in
/-- A step function on `B` read on the coalesced chart, at the first segment of each atom. -/
noncomputable def coalesceFn (g : StepFn B) : StepFn (atomChart F) :=
  fun j' => g (runFst F (Fin.cast (atomChart_length F) j'))

variable (F) in
/-- `coalesceFn` as a linear map. -/
noncomputable def coalesceLin : StepFn B →ₗ[ℝ] StepFn (atomChart F) where
  toFun := coalesceFn F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Integrals are preserved by coalescing**, for every step function constant on the logical
atoms of `F`. -/
theorem stepIntegral_coalesce (hB : B.Valid) (v : CakeValuation) {g : StepFn B}
    (hg : ∀ r r', runOf F r = runOf F r' → g r = g r') :
    stepIntegral (atomChart F) (coalesceFn F g) (restrictToChart v B) = stepIntegral B g v := by
  unfold stepIntegral
  have hre : ∑ j' : Fin (atomChart F).segs.length,
      coalesceFn F g j' * (restrictToChart v B).val ((atomChart F).segs.get j').toSet =
      ∑ j : Fin (numAtoms F), g (runFst F j) * (restrictToChart v B).val (atomSeg F j).toSet :=
    Fintype.sum_equiv (finCongr (atomChart_length F)) _ _ fun j' => by
      rw [atomChart_get]
      rfl
  rw [hre]
  simp_rw [atom_val hB, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (runOf F) (fun r => g r * v.val (B.segs.get r).toSet)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => ?_
  have hrj : runOf F r = j := (Finset.mem_filter.mp hr).2
  rw [hg (runFst F j) r (by rw [runOf_fst, hrj])]

variable (F) in
/-- Recorded values of the coalesced segments, read off the recorded values of the segments of
`B` with no queries. -/
noncomputable def atomVals (w : List ℝ) : List ℝ :=
  List.ofFn fun j : Fin (numAtoms F) => ∑ r ∈ runSet F j, listAtZero w r.1

theorem atomVals_spec (hB : B.Valid) (v : CakeValuation) {w : List ℝ}
    (hw : w = B.segs.map (fun s => v.val (Set.Icc s.a s.b))) :
    atomVals F w = (atomChart F).segs.map
      (fun s => (restrictToChart v B).val (Set.Icc s.a s.b)) := by
  unfold atomVals atomChart
  rw [List.map_ofFn]
  congr 1
  funext j
  have hval := (atomChart_valid (F := F) hB).1 (atomSeg F j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  simp only [Function.comp_apply]
  rw [← ChartSeg.val_toSet _ hval.2.1, atom_val hB]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hw, listAtZero_map_get]
  exact ((B.segs.get r).val_toSet v (hB.1 _ (List.get_mem _ _)).2.1).symm

end AtomChart

section CoalesceAccountPlan

variable {k : ℕ} {B : Chart} (acct : UnspentAccount k B) (plan : RawDivisionPlan k B)

/-- The step functions whose logical atoms are coalesced: the plan's rates and the refunds. -/
def acctPlanFns : Fin (k + k) → StepFn B := appendStepFn plan.f acct.refund

/-- **The coalesced bank**: one segment per logical atom of `(plan.f, acct.refund)`. -/
noncomputable def atomBank : Chart := atomChart (acctPlanFns acct plan)

/-- The unspent account on the coalesced bank. -/
noncomputable def atomAcct : UnspentAccount k (atomBank acct plan) where
  M_acct := acct.M_acct
  refund := fun b => coalesceFn (acctPlanFns acct plan) (acct.refund b)
  w_star := acct.w_star

/-- The division plan on the coalesced bank. -/
noncomputable def atomPlan : RawDivisionPlan k (atomBank acct plan) where
  f := fun l => coalesceFn (acctPlanFns acct plan) (plan.f l)
  spare := plan.spare
  beta := plan.beta
  M := plan.M
  part := plan.part

/-- Recorded segment values of the coalesced bank, computed from `bvals` with no queries. -/
noncomputable def atomBvals (bvals : Fin k → List ℝ) (a : Fin k) : List ℝ :=
  atomVals (acctPlanFns acct plan) (bvals a)

lemma acctPlanFns_left (l : Fin k) :
    acctPlanFns acct plan ⟨l.1, by omega⟩ = plan.f l := by
  unfold acctPlanFns appendStepFn
  simp

lemma acctPlanFns_right (b : Fin k) :
    acctPlanFns acct plan ⟨k + b.1, by omega⟩ = acct.refund b := by
  unfold acctPlanFns appendStepFn
  simp

lemma planF_const (l : Fin k) {r r' : Fin B.segs.length}
    (h : runOf (acctPlanFns acct plan) r = runOf (acctPlanFns acct plan) r') :
    plan.f l r = plan.f l r' := by
  rw [← acctPlanFns_left acct plan l]
  exact constOnRuns _ _ h

lemma refund_const (b : Fin k) {r r' : Fin B.segs.length}
    (h : runOf (acctPlanFns acct plan) r = runOf (acctPlanFns acct plan) r') :
    acct.refund b r = acct.refund b r' := by
  rw [← acctPlanFns_right acct plan b]
  exact constOnRuns _ _ h

lemma atomBank_length_le :
    (atomBank acct plan).segs.length ≤ numLogicalAtoms B (appendStepFn plan.f acct.refund) := by
  unfold atomBank
  rw [atomChart_length]
  exact numAtoms_le _

variable {acct plan}

theorem atomAcct_valid (hB : B.Valid) {c_r C_ref n : ℕ} {V : Fin n → CakeValuation}
    {buyers : Fin k ↪ Fin n} {G_div : BipOpenGraph (Fin k) (Fin k)}
    {preScores : Fin k → Fin k → ℝ}
    (h : acct.Valid c_r C_ref G_div preScores (fun a => V (buyers a))) :
    (atomAcct acct plan).Valid c_r C_ref G_div preScores
      (fun a => restrictToChart (V (buyers a)) B) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun b j => h1 b _, h2, fun j => h3 _, ?_, h5, fun a => ?_⟩
  · refine le_trans (Finset.card_le_card fun b hb => ?_) h4
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    obtain ⟨j, hj⟩ := hb
    exact ⟨_, hj⟩
  · have e1 : (fun a' b' => preScores a' b' + stepIntegral (atomBank acct plan)
        ((atomAcct acct plan).refund b') (restrictToChart (V (buyers a')) B)) =
        (fun a' b' => preScores a' b' + stepIntegral B (acct.refund b') (V (buyers a'))) := by
      funext a' b'
      have := stepIntegral_coalesce (F := acctPlanFns acct plan) hB (V (buyers a'))
        (g := acct.refund b') (fun r r' h => refund_const acct plan b' h)
      exact congrArg (preScores a' b' + ·) this
    have e2 : stepIntegral (atomBank acct plan)
        (fun j => 1 - ∑ b : Fin k, (atomAcct acct plan).refund b j)
        (restrictToChart (V (buyers a)) B) =
        stepIntegral B (fun r => 1 - ∑ b : Fin k, acct.refund b r) (V (buyers a)) := by
      show stepIntegral (atomChart (acctPlanFns acct plan))
        (coalesceFn _ (fun r => 1 - ∑ b : Fin k, acct.refund b r)) _ = _
      refine stepIntegral_coalesce hB _ fun r r' h => ?_
      simp only [refund_const acct plan _ h]
    rw [e1, e2]
    exact h6 a

theorem atomPlan_quant (hB : B.Valid) {b_0 C_ref C_atom n : ℕ} {V : Fin n → CakeValuation}
    {buyers : Fin k ↪ Fin n} {G_div : BipOpenGraph (Fin k) (Fin k)}
    {preScores : Fin k → Fin k → ℝ}
    (h : plan.IsQuantProperPlan b_0 C_ref C_atom acct.refund G_div preScores
      (fun a => V (buyers a))) :
    (atomPlan acct plan).IsQuantProperPlan b_0 C_ref C_atom (atomAcct acct plan).refund G_div
      preScores (fun a => restrictToChart (V (buyers a)) B) := by
  obtain ⟨⟨P, hP, hprop⟩, hβ, ⟨exc, hexc, hzero, basis, h1, hspan⟩, hatoms⟩ := h
  subst hP
  set F := acctPlanFns acct (RawDivisionPlan.ofFractional P)
  have hP_const : ∀ l {r r' : Fin B.segs.length}, runOf F r = runOf F r' → P.f l r = P.f l r' :=
    fun l r r' h => planF_const acct (RawDivisionPlan.ofFractional P) l h
  have hint1 : ∀ i, stepIntegral (atomBank acct (RawDivisionPlan.ofFractional P)) 1
      (restrictToChart (V (buyers i)) B) = stepIntegral B 1 (V (buyers i)) := fun i =>
    stepIntegral_coalesce (F := F) hB _ (g := 1) fun _ _ _ => rfl
  have hintf : ∀ l i, stepIntegral (atomBank acct (RawDivisionPlan.ofFractional P))
      (fun j => (1 : StepFn (atomBank acct (RawDivisionPlan.ofFractional P))) j *
        coalesceFn F (P.f l) j) (restrictToChart (V (buyers i)) B) =
      stepIntegral B (fun r => (1 : StepFn B) r * P.f l r) (V (buyers i)) := fun l i =>
    stepIntegral_coalesce (F := F) hB _ (g := fun r => (1 : StepFn B) r * P.f l r)
      fun r r' h => by simp only [Pi.one_apply, hP_const l h]
  let P' : FractionalDivisionPlan (atomBank acct (RawDivisionPlan.ofFractional P)) G_div preScores
      (fun a => restrictToChart (V (buyers a)) B) :=
    { f := fun l => coalesceFn F (P.f l)
      spare := P.spare
      beta := P.beta
      M := P.M
      part := P.part
      f_nonneg := fun l _ => P.f_nonneg l _
      const_spare := fun _ => P.const_spare _
      beta_pos := P.beta_pos
      beta_le_spare := P.beta_le_spare
      is_matching := P.is_matching
      part_none_iff := fun i => by rw [hint1 i]; exact P.part_none_iff i
      within_shortfall := fun i l hpos hedge hpart => by
        rw [hint1 i] at hpos ⊢
        rw [hintf l i, hintf (P.M i) i]
        exact P.within_shortfall i l hpos hedge hpart
      outside_lead := fun i l hpos hedge hpart => by
        rw [hint1 i] at hpos ⊢
        rw [hintf l i, hintf (P.M i) i]
        exact P.outside_lead i l hpos hedge hpart
      null_favorite := fun i l hnull hedge => by
        rw [hint1 i] at hnull
        rw [hintf l i, hintf (P.M i) i]
        exact P.null_favorite i l hnull hedge }
  refine ⟨⟨P', rfl, hprop⟩, hβ, ⟨exc, hexc, fun b hb j => hzero b hb _,
    fun i => coalesceLin F (basis i), ?_, fun b hb => ?_⟩, ?_⟩
  · have hmem := Submodule.mem_map_of_mem (f := coalesceLin F) h1
    rw [← Submodule.span_image, ← Set.range_comp] at hmem
    exact hmem
  · have hmem := Submodule.mem_map_of_mem (f := coalesceLin F) (hspan b hb)
    rw [← Submodule.span_image, ← Set.range_comp] at hmem
    exact hmem
  · calc numLogicalAtoms (atomBank acct (RawDivisionPlan.ofFractional P))
          (appendStepFn (atomPlan acct (RawDivisionPlan.ofFractional P)).f
            (atomAcct acct (RawDivisionPlan.ofFractional P)).refund)
        ≤ max 1 (atomBank acct (RawDivisionPlan.ofFractional P)).segs.length :=
          numLogicalAtoms_le_max_length _ _
      _ ≤ numLogicalAtoms B F := max_le (one_le_numLogicalAtoms _ _)
          (atomBank_length_le acct (RawDivisionPlan.ofFractional P))
      _ ≤ _ := hatoms

/-- **Logical-atom chart coalescing** (all guarantees). On the coalesced bank `atomBank acct plan`,
with valuations restricted to `B`: the chart is valid, has at most as many segments as `(plan.f,
acct.refund)` has logical atoms, covers `B`, meets `B` in each atom exactly in that atom's segments
of `B`, has recorded values `atomBvals` (computed with no queries), and carries an unspent account
and a plan with the same validity and quantitative bounds. -/
theorem coalesceLogicalAtoms_spec (hB : B.Valid) {c_r b_0 C_ref C_atom n : ℕ}
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {bvals : Fin k → List ℝ}
    {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
    (hbvals : ∀ a, bvals a = B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hacct : acct.Valid c_r C_ref G_div preScores (fun a => V (buyers a)))
    (hplan : plan.IsQuantProperPlan b_0 C_ref C_atom acct.refund G_div preScores
      (fun a => V (buyers a))) :
    (atomBank acct plan).Valid ∧
    (atomBank acct plan).segs.length ≤ numLogicalAtoms B (appendStepFn plan.f acct.refund) ∧
    B.toSet ⊆ (atomBank acct plan).toSet ∧
    (∀ j : Fin (numAtoms (acctPlanFns acct plan)),
      B.toSet ∩ (atomSeg (acctPlanFns acct plan) j).toSet =
        ⋃ r ∈ runSet (acctPlanFns acct plan) j, (B.segs.get r).toSet) ∧
    (∀ a, atomBvals acct plan bvals a = (atomBank acct plan).segs.map
      (fun s => (restrictToChart (V (buyers a)) B).val (Set.Icc s.a s.b))) ∧
    (atomAcct acct plan).Valid c_r C_ref G_div preScores
      (fun a => restrictToChart (V (buyers a)) B) ∧
    (atomPlan acct plan).IsQuantProperPlan b_0 C_ref C_atom (atomAcct acct plan).refund G_div
      preScores (fun a => restrictToChart (V (buyers a)) B) :=
  ⟨atomChart_valid hB, atomBank_length_le acct plan, B_sub_atomChart hB, atom_inter hB,
    fun a => atomVals_spec hB _ (hbvals a), atomAcct_valid hB hacct, atomPlan_quant hB hplan⟩

end CoalesceAccountPlan

/-! ## Section 2: Physical subcharts, child bank readings, and lifting a coalesced result -/

section Subcharts

/-- The physical part of `B` covered by the chart `C`: each segment of `C` is intersected with the
segments of `B`. -/
noncomputable def physSubchart (B C : Chart) : Chart :=
  ⟨C.segs.flatMap fun s => (B.restrict s).segs⟩

lemma physSubchart_toSet (B C : Chart) : (physSubchart B C).toSet = B.toSet ∩ C.toSet := by
  have h : (physSubchart B C).toSet = ⋃ s ∈ C.segs, (B.restrict s).toSet := by
    ext x
    simp only [physSubchart, Chart.toSet, Set.mem_iUnion, List.mem_flatMap, exists_prop]
    constructor
    · rintro ⟨t, ⟨s, hs, ht⟩, hx⟩
      exact ⟨s, hs, t, ht, hx⟩
    · rintro ⟨s, hs, t, ht, hx⟩
      exact ⟨t, ⟨s, hs, ht⟩, hx⟩
  rw [h]
  simp only [Chart.restrict_toSet]
  rw [← Set.inter_iUnion₂]
  rfl

lemma interOpt_box_bounds {s box s' : ChartSeg} (h : s.interOpt box = some s') :
    box.a ≤ s'.a ∧ s'.b ≤ box.b ∧ (s'.b = box.b → s'.rc = true → box.rc = true) := by
  rcases (ChartSeg.interOpt_some_iff.mp h) with ⟨_, rfl⟩
  refine ⟨le_max_right _ _, min_le_right _ _, ?_⟩
  intro heq hrc
  dsimp only at heq hrc
  unfold ChartSeg.interRC at hrc
  rw [heq] at hrc
  simp only [lt_self_iff_false, ↓reduceIte, Bool.and_eq_true] at hrc
  exact hrc.2

lemma physSubchart_valid {B C : Chart} (hB : B.Valid) (hC : C.Valid) :
    (physSubchart B C).Valid := by
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨s, _, hts⟩ := List.mem_flatMap.mp ht
    exact (B.restrict_valid hB s).1 t hts
  · refine List.pairwise_flatMap.mpr ⟨fun s _ => (B.restrict_valid hB s).2, ?_⟩
    refine hC.2.imp ?_
    intro s₁ s₂ hp t₁ ht₁ t₂ ht₂
    obtain ⟨u₁, _, hu₁⟩ := List.mem_filterMap.mp ht₁
    obtain ⟨u₂, _, hu₂⟩ := List.mem_filterMap.mp ht₂
    have hb₁ := interOpt_box_bounds hu₁
    have hb₂ := interOpt_box_bounds hu₂
    exact (hp.mono_left hb₁.2.1 hb₁.2.2).mono_right hb₂.1

/-- Read buyer `j`'s values of the segments of `physSubchart B ⟨segs⟩`, looking up unclipped
segments of `B` in `wvals` and evaluating only the clipped ends. -/
noncomputable def readSubchartVals {n : ℕ} (B : Chart) (j : Fin n) (wvals : List ℝ) :
    List ChartSeg → RWTree n (List ℝ)
  | [] => .pure []
  | s :: ss => (evalChartIntervalWithSegs B s j wvals).bind fun r =>
      (readSubchartVals B j wvals ss).map fun rest => r.2 ++ rest

lemma spec_map' {n : ℕ} {V : Fin n → CakeValuation} {α β : Type} {P : α → Prop} {Q : β → Prop}
    {q : ℕ} {t : RWTree n α} {f : α → β} (ht : RWTree.Spec V P q t)
    (hf : ∀ x, P x → Q (f x)) : RWTree.Spec V Q q (t.map f) := by
  unfold RWTree.map
  simpa using ht.bind (q₂ := 0) fun x hx => .pure (hf x hx)

/-- **Zero-waste child bank reader**: at most `2` evaluation queries per segment of the coalesced
subchart, and the exact values of every segment of `physSubchart B ⟨segs⟩`. -/
theorem readSubchartVals_spec {n : ℕ} (V : Fin n → CakeValuation) {B : Chart} (hB : B.Valid)
    (j : Fin n) {wvals : List ℝ}
    (hw : wvals = B.segs.map (fun s => (V j).val (Set.Icc s.a s.b))) :
    ∀ segs : List ChartSeg,
      RWTree.Spec V
        (fun L => L = (physSubchart B ⟨segs⟩).segs.map (fun u => (V j).val (Set.Icc u.a u.b)))
        (2 * segs.length) (readSubchartVals B j wvals segs)
  | [] => .pure rfl
  | s :: ss => by
      have h1 := evalChartIntervalWithSegs_spec V B s j wvals hB hw
      have h2 := readSubchartVals_spec V hB j hw ss
      refine (h1.bind (fun r hr => spec_map' h2 (Q := fun L =>
        L = (physSubchart B ⟨s :: ss⟩).segs.map (fun u => (V j).val (Set.Icc u.a u.b)))
        fun rest hrest => ?_)).mono_budget (by simp; omega)
      rw [hr.2, hrest]
      simp only [physSubchart, List.flatMap_cons, List.map_append]
      congr 1
      refine List.map_congr_left fun u hu => ?_
      exact u.val_toSet (V j) ((B.restrict_valid hB s).1 u hu).2.1

end Subcharts

section LiftResult

/-- Specification-preserving conversions between `PhysicalDivision.SpecN` and `SpecDep`. -/
lemma specDep_of_specN {n : ℕ} {V : Fin n → CakeValuation} {α : Type} {P : α → ℕ → Prop}
    {t : RWTree n α} (h : PhysicalDivision.SpecN V P t) : SpecDep V P t := by
  induction h with
  | pure hp => exact .pure hp
  | eval ha hab hb _ ih => exact .eval ha hab hb ih
  | cut ha ha1 ht ht1 _ ih => exact .cut ha ha1 ht ht1 fun b h1 h2 h3 => ih b h1 h2 h3

lemma specN_of_specDep {n : ℕ} {V : Fin n → CakeValuation} {α : Type} {P : α → ℕ → Prop}
    {t : RWTree n α} (h : SpecDep V P t) : PhysicalDivision.SpecN V P t := by
  induction h with
  | pure hp => exact .pure hp
  | eval ha hab hb _ ih => exact .eval ha hab hb ih
  | cut ha ha1 ht ht1 _ ih => exact .cut ha ha1 ht ht1 fun b h1 h2 h3 => ih b h1 h2 h3

/-- A result computed on a coalesced bank, with its grants and banks intersected with `B` and the
child bank readings `vals`. -/
noncomputable def liftResultWith {k : ℕ} (B : Chart) (res : PhysicalDivisionResult k)
    (vals : ∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ) :
    PhysicalDivisionResult k where
  divGrants := fun b => physSubchart B (res.divGrants b)
  numChildren := res.numChildren
  child := fun c =>
    { res.child c with
      bank := physSubchart B (res.child c).bank
      bankVals := vals c }
  M_div := res.M_div

/-- Read every child buyer's values of the segments of her physical child bank. -/
noncomputable def readBankVals {n k : ℕ} (B : Chart) (buyers : Fin k ↪ Fin n)
    (bvals : Fin k → List ℝ) (res : PhysicalDivisionResult k) :
    RWTree n (∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ) :=
  seqFinDep fun c => seqFinDep fun a' =>
    readSubchartVals B (buyers ((res.child c).buyers a')) (bvals ((res.child c).buyers a'))
      (res.child c).bank.segs

/-- Lift a result computed on a coalesced bank to the physical bank `B`. -/
noncomputable def liftResultTree {n k : ℕ} (B : Chart) (buyers : Fin k ↪ Fin n)
    (bvals : Fin k → List ℝ) (res : PhysicalDivisionResult k) :
    RWTree n (PhysicalDivisionResult k) :=
  (readBankVals B buyers bvals res).map (liftResultWith B res)

/-- Query count of `readBankVals`. -/
def readCost {k : ℕ} (res : PhysicalDivisionResult k) : ℕ :=
  ∑ c : Fin res.numChildren, 2 * ((res.child c).k_sub * (res.child c).bank.segs.length)

lemma readCost_le {k : ℕ} (res : PhysicalDivisionResult k)
    (hk : ∀ c : Fin res.numChildren, (res.child c).k_sub ≤ k) :
    readCost res ≤ 2 * k * ∑ c : Fin res.numChildren, (res.child c).bank.segs.length := by
  unfold readCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have := Nat.mul_le_mul_right (res.child c).bank.segs.length (hk c)
  nlinarith

theorem readBankVals_spec {n k : ℕ} (V : Fin n → CakeValuation) {B : Chart} (hB : B.Valid)
    (buyers : Fin k ↪ Fin n) {bvals : Fin k → List ℝ}
    (hbvals : ∀ a, bvals a = B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (res : PhysicalDivisionResult k) :
    SpecDep V
      (fun vals q =>
        (∀ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub),
          vals c a' = (physSubchart B (res.child c).bank).segs.map
            (fun s => (V (buyers ((res.child c).buyers a'))).val (Set.Icc s.a s.b))) ∧
        q ≤ readCost res)
      (readBankVals B buyers bvals res) := by
  have hinner : ∀ c : Fin res.numChildren, SpecDep V
      (fun xs q => (∀ a' : Fin (res.child c).k_sub,
          xs a' = (physSubchart B (res.child c).bank).segs.map
            (fun s => (V (buyers ((res.child c).buyers a'))).val (Set.Icc s.a s.b))) ∧
        q ≤ 2 * ((res.child c).k_sub * (res.child c).bank.segs.length))
      (seqFinDep fun a' => readSubchartVals B (buyers ((res.child c).buyers a'))
        (bvals ((res.child c).buyers a')) (res.child c).bank.segs) := by
    intro c
    refine (seqFinDep_specDep fun a' => SpecDep.of_spec
      (readSubchartVals_spec V hB (buyers ((res.child c).buyers a'))
        (hbvals ((res.child c).buyers a')) (res.child c).bank.segs)).mono ?_
    rintro xs q ⟨qs, rfl, hqs⟩
    refine ⟨fun a' => (hqs a').1, ?_⟩
    calc ∑ a', qs a' ≤ ∑ _a' : Fin (res.child c).k_sub, 2 * (res.child c).bank.segs.length :=
          Finset.sum_le_sum fun a' _ => (hqs a').2
      _ = 2 * ((res.child c).k_sub * (res.child c).bank.segs.length) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  refine (seqFinDep_specDep hinner).mono ?_
  rintro vals q ⟨qs, rfl, hqs⟩
  exact ⟨fun c => (hqs c).1, Finset.sum_le_sum fun c _ => (hqs c).2⟩

variable {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {B B_atom : Chart}
  {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}

lemma val_restrict_eq_phys (v : CakeValuation) (B X : Chart) :
    (restrictToChart v B).val X.toSet = v.val (physSubchart B X).toSet := by
  rw [restrictToChart_val, physSubchart_toSet, Set.inter_comm]

lemma liftResultWith_sum_numEdges (res : PhysicalDivisionResult k)
    (vals : ∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ) :
    ∑ c : Fin (liftResultWith B res vals).numChildren,
        ((liftResultWith B res vals).child c).G.numEdges =
      ∑ c : Fin res.numChildren, (res.child c).G.numEdges := rfl

lemma liftResultWith_sup (res : PhysicalDivisionResult k)
    (vals : ∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ) :
    Finset.univ.sup (fun c : Fin (liftResultWith B res vals).numChildren =>
        ((liftResultWith B res vals).child c).k_sub) =
      Finset.univ.sup (fun c : Fin res.numChildren => (res.child c).k_sub) := rfl

lemma divScoresOf_lift (res : PhysicalDivisionResult k)
    (vals : ∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ) (a b : Fin k) :
    divScoresOf (fun a => restrictToChart (V (buyers a)) B) (Function.Embedding.refl (Fin k))
        preScores res a b =
      divScoresOf V buyers preScores (liftResultWith B res vals) a b := by
  unfold divScoresOf
  rw [Function.Embedding.refl_apply, val_restrict_eq_phys]
  rfl

/-- **Lifting the semantic clauses** from the coalesced bank `B_atom` (valuations restricted to
`B`) to the physical bank `B`. -/
theorem semValid_lift (hB : B.Valid) (hsub : B.toSet ⊆ B_atom.toSet)
    {res : PhysicalDivisionResult k}
    (h : SemValid (fun a => restrictToChart (V (buyers a)) B) (Function.Embedding.refl (Fin k))
      B_atom G_div preScores res)
    {vals : ∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ}
    (hvals : ∀ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub),
      vals c a' = (physSubchart B (res.child c).bank).segs.map
        (fun s => (V (buyers ((res.child c).buyers a'))).val (Set.Icc s.a s.b))) :
    SemValid V buyers B G_div preScores (liftResultWith B res vals) := by
  have hv := fun a (X : Chart) => val_restrict_eq_phys (V (buyers a)) B X
  have hd := divScoresOf_lift (V := V) (buyers := buyers) (B := B) (preScores := preScores) res vals
  refine
    { one_le := h.one_le
      grants_valid := fun b => physSubchart_valid hB (h.grants_valid b)
      banks_valid := fun c => physSubchart_valid hB (h.banks_valid c)
      grants_disj := fun b₁ b₂ hne => ?_
      banks_disj := fun c₁ c₂ hne => ?_
      grant_bank_disj := fun b c => ?_
      cover := ?_
      ksub := h.ksub
      buyers_disj := h.buyers_disj
      titles_disj := h.titles_disj
      perfect := h.perfect
      match_iff := h.match_iff
      M₀_eq := h.M₀_eq
      child_edges := h.child_edges
      child_pm := h.child_pm
      child_vals := hvals
      child_scores := fun c a' b' he => ?_
      child_entry := fun c a' => ?_
      child_closed := fun c a' b' hG hnot => ?_
      cross := fun c a' b hb hG => ?_
      frozen := fun a ha => ?_ }
  · show Disjoint (physSubchart B _).toSet (physSubchart B _).toSet
    rw [physSubchart_toSet, physSubchart_toSet]
    exact (h.grants_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  · show Disjoint (physSubchart B _).toSet (physSubchart B _).toSet
    rw [physSubchart_toSet, physSubchart_toSet]
    exact (h.banks_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  · show Disjoint (physSubchart B _).toSet (physSubchart B _).toSet
    rw [physSubchart_toSet, physSubchart_toSet]
    exact (h.grant_bank_disj b c).mono Set.inter_subset_right Set.inter_subset_right
  · show (⋃ b, (physSubchart B (res.divGrants b)).toSet) ∪
      (⋃ c, (physSubchart B (res.child c).bank).toSet) = B.toSet
    simp only [physSubchart_toSet]
    rw [← Set.inter_iUnion, ← Set.inter_iUnion, ← Set.inter_union_distrib_left, h.cover]
    exact Set.inter_eq_left.mpr hsub
  · rw [← hd]
    exact h.child_scores c a' b' he
  · have := h.child_entry c a'
    rw [hv] at this
    exact this
  · have := h.child_closed c a' b' hG hnot
    rw [hd, hd, hv] at this
    exact this
  · obtain ⟨hA, hB'⟩ := h.cross c a' b hb hG
    refine ⟨fun c' hc' => ?_, fun hn => ?_⟩
    · have := hA c' hc'
      rw [hd, hd, hv] at this
      exact this
    · have := hB' hn
      rw [hd, hd] at this
      exact this
  · obtain ⟨h0, hg⟩ := h.frozen a ha
    refine ⟨?_, fun b hb => ?_⟩
    · rw [restrictToChart_val, Set.inter_eq_right.mpr hsub] at h0
      exact h0
    · have := hg b hb
      rw [hd, hd] at this
      exact this

/-- **Lifting a division computed on a coalesced bank**: run the tree `t` on the valuations
restricted to `B` (`3` physical queries per simulated query), then read every child bank (at most
`readCost` further queries). -/
noncomputable def liftDivisionTree (B : Chart) (buyers : Fin k ↪ Fin n) (bvals : Fin k → List ℝ)
    (t : RWTree k (PhysicalDivisionResult k)) : RWTree n (PhysicalDivisionResult k) :=
  (DivisionToolkit.simulateTreeOnChart B buyers bvals t).bind (liftResultTree B buyers bvals)

theorem liftDivisionTree_spec (hB : B.Valid) (hsub : B.toSet ⊆ B_atom.toSet)
    {bvals : Fin k → List ℝ}
    (hbvals : ∀ a, bvals a = B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    {P : PhysicalDivisionResult k → ℕ → Prop} {t : RWTree k (PhysicalDivisionResult k)}
    (ht : SpecDep (fun a => restrictToChart (V (buyers a)) B)
      (fun res m => SemValid (fun a => restrictToChart (V (buyers a)) B)
        (Function.Embedding.refl (Fin k)) B_atom G_div preScores res ∧ P res m) t) :
    SpecDep V
      (fun res' m' => ∃ (res : PhysicalDivisionResult k) (m : ℕ)
          (vals : ∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ),
        P res m ∧ res' = liftResultWith B res vals ∧
        SemValid V buyers B G_div preScores res' ∧ m' ≤ 3 * m + readCost res)
      (liftDivisionTree B buyers bvals t) := by
  have hsim := specDep_of_specN (DivisionToolkit.simulateTreeOnChart_specN V B hB buyers bvals
    hbvals (specN_of_specDep ht))
  refine hsim.bind fun res m₁ ⟨m₀, ⟨hsem, hP⟩, hm₁⟩ => ?_
  unfold liftResultTree
  refine (readBankVals_spec V hB buyers hbvals res).map fun vals q ⟨hvals, hq⟩ =>
    ⟨res, m₀, vals, hP, rfl, semValid_lift hB hsub hsem hvals, by omega⟩

end LiftResult

/-! ## Section 3: Flattening a child's division into the parent's result -/

section FlattenDefs

/-- Partial inverse of an embedding `e : Fin m ↪ Fin k`. -/
noncomputable def preimg {m k : ℕ} (e : Fin m ↪ Fin k) (b : Fin k) : Option (Fin m) :=
  if h : b ∈ Set.range e then some h.choose else none

lemma preimg_apply {m k : ℕ} (e : Fin m ↪ Fin k) (b' : Fin m) : preimg e (e b') = some b' := by
  have h : e b' ∈ Set.range e := ⟨b', rfl⟩
  unfold preimg
  rw [dite_eq_left h]
  exact congrArg some (e.injective h.choose_spec)

lemma preimg_of_not_mem {m k : ℕ} (e : Fin m ↪ Fin k) {b : Fin k} (hb : b ∉ Set.range e) :
    preimg e b = none := by
  unfold preimg
  rw [dite_eq_right hb]

/-- Union of two disjoint valid charts, as a valid chart. -/
noncomputable def chartUnion (C₁ C₂ : Chart) : Chart :=
  DivisionToolkit.canonicalizeChart (C₁.segs ++ C₂.segs)

lemma chartUnion_toSet {C₁ C₂ : Chart} (h₁ : C₁.Valid) (h₂ : C₂.Valid) :
    (chartUnion C₁ C₂).toSet = C₁.toSet ∪ C₂.toSet := by
  have hv : ∀ s ∈ C₁.segs ++ C₂.segs, s.Valid := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact h₁.1 s h
    · exact h₂.1 s h
  unfold chartUnion
  rw [DivisionToolkit.canonicalizeChart_toSet hv, DivisionToolkit.segListSet_append]
  rfl

lemma chartUnion_valid {C₁ C₂ : Chart} (h₁ : C₁.Valid) (h₂ : C₂.Valid)
    (hd : Disjoint C₁.toSet C₂.toSet) : (chartUnion C₁ C₂).Valid := by
  have hv : ∀ s ∈ C₁.segs ++ C₂.segs, s.Valid := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact h₁.1 s h
    · exact h₂.1 s h
  refine DivisionToolkit.canonicalizeChart_valid hv (List.pairwise_append.mpr ⟨?_, ?_, ?_⟩)
  · exact h₁.2.imp fun hp => hp.disjoint
  · exact h₂.2.imp fun hp => hp.disjoint
  · intro s₁ hs₁ s₂ hs₂
    refine hd.mono ?_ ?_
    · intro x hx
      unfold Chart.toSet
      exact Set.mem_iUnion₂.mpr ⟨s₁, hs₁, hx⟩
    · intro x hx
      unfold Chart.toSet
      exact Set.mem_iUnion₂.mpr ⟨s₂, hs₂, hx⟩

/-- A child of a child, seen as a child of the grandparent. -/
def liftChild {k : ℕ} (K : DivisionChild k) (d : DivisionChild K.k_sub) : DivisionChild k where
  k_sub := d.k_sub
  buyers := d.buyers.trans K.buyers
  titles := d.titles.trans K.titles
  G := d.G
  bank := d.bank
  bankVals := d.bankVals
  scores := d.scores
  M₀ := d.M₀

/-- The `j`-th index of `Fin m` other than `c₀`. -/
def skipIdx {m : ℕ} (c₀ : Fin m) (j : Fin (m - 1)) : Fin m :=
  if j.1 < c₀.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩

lemma skipIdx_ne {m : ℕ} (c₀ : Fin m) (j : Fin (m - 1)) : skipIdx c₀ j ≠ c₀ := by
  unfold skipIdx
  split_ifs with h
  · intro he; have := congrArg Fin.val he; simp at this; omega
  · intro he; have := congrArg Fin.val he; simp at this; omega

lemma skipIdx_injective {m : ℕ} (c₀ : Fin m) : Function.Injective (skipIdx c₀) := by
  intro j₁ j₂ h
  have h' := congrArg Fin.val h
  unfold skipIdx at h'
  apply Fin.ext
  split_ifs at h' <;> simp at h' <;> omega

lemma exists_skipIdx {m : ℕ} (c₀ : Fin m) {c : Fin m} (hc : c ≠ c₀) :
    ∃ j, skipIdx c₀ j = c := by
  have hne : c.1 ≠ c₀.1 := fun h => hc (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨⟨c.1, by omega⟩, ?_⟩
    unfold skipIdx
    rw [ite_eq_left hlt]
  · refine ⟨⟨c.1 - 1, by omega⟩, ?_⟩
    unfold skipIdx
    rw [ite_eq_right (by simp; omega)]
    apply Fin.ext
    simp
    omega

lemma sum_skipIdx {m : ℕ} {M : Type*} [AddCommMonoid M] (c₀ : Fin m) (g : Fin m → M) :
    ∑ c : Fin m, g c = g c₀ + ∑ j : Fin (m - 1), g (skipIdx c₀ j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
  congr 1
  symm
  refine Finset.sum_bij (fun j _ => skipIdx c₀ j) (fun j _ => ?_) (fun j₁ _ j₂ _ h =>
    skipIdx_injective c₀ h) (fun c hc => ?_) (fun _ _ => rfl)
  · exact Finset.mem_erase.mpr ⟨skipIdx_ne c₀ j, Finset.mem_univ _⟩
  · obtain ⟨j, hj⟩ := exists_skipIdx c₀ (Finset.ne_of_mem_erase hc)
    exact ⟨j, Finset.mem_univ _, hj⟩

lemma sup_skipIdx {m : ℕ} (c₀ : Fin m) (g : Fin m → ℕ) :
    Finset.univ.sup (fun j : Fin (m - 1) => g (skipIdx c₀ j)) =
      (Finset.univ.erase c₀).sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun j _ =>
      Finset.le_sup (f := g) (Finset.mem_erase.mpr ⟨skipIdx_ne c₀ j, Finset.mem_univ _⟩)
  · refine Finset.sup_le fun c hc => ?_
    obtain ⟨j, rfl⟩ := exists_skipIdx c₀ (Finset.ne_of_mem_erase hc)
    exact Finset.le_sup (f := fun j : Fin (m - 1) => g (skipIdx c₀ j)) (Finset.mem_univ j)

variable {k : ℕ} (res₁ : PhysicalDivisionResult k) (c₀ : Fin res₁.numChildren)
  (res₂ : PhysicalDivisionResult (res₁.child c₀).k_sub)

/-- Title `b`'s grant after flattening: its parent grant, plus its grant inside child `c₀`. -/
noncomputable def flatGrant (b : Fin k) : Chart :=
  match preimg (res₁.child c₀).titles b with
  | some b' => chartUnion (res₁.divGrants b) (res₂.divGrants b')
  | none => res₁.divGrants b

/-- The flattened matching as a function: `res₂.M_div` on the buyers of child `c₀`, and
`res₁.M_div` elsewhere. -/
noncomputable def flatMatchFun (a : Fin k) : Fin k :=
  match preimg (res₁.child c₀).buyers a with
  | some a' => (res₁.child c₀).titles (res₂.M_div a')
  | none => res₁.M_div a

/-- The flattened matching (it is `flatMatchFun` whenever that function is injective). -/
noncomputable def flatMatch : Fin k ≃ Fin k :=
  if h : Function.Injective (flatMatchFun res₁ c₀ res₂) then
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h)
  else res₁.M_div

/-- The children after flattening: the children of `res₁` other than `c₀`, then the children of
`res₂`. -/
noncomputable def flatChildOf :
    Fin (res₁.numChildren - 1) ⊕ Fin res₂.numChildren → DivisionChild k :=
  Sum.elim (fun j => res₁.child (skipIdx c₀ j)) (fun j => liftChild (res₁.child c₀) (res₂.child j))

/-- **Flattened composition** of a division `res₁` with a division `res₂` of its child `c₀`. -/
noncomputable def flattenChildDivision : PhysicalDivisionResult k where
  divGrants := flatGrant res₁ c₀ res₂
  numChildren := (res₁.numChildren - 1) + res₂.numChildren
  child := fun i => flatChildOf res₁ c₀ res₂ (finSumFinEquiv.symm i)
  M_div := flatMatch res₁ c₀ res₂

lemma flat_forall {P : DivisionChild k → Prop} :
    (∀ i, P ((flattenChildDivision res₁ c₀ res₂).child i)) ↔
      (∀ j, P (res₁.child (skipIdx c₀ j))) ∧
        (∀ j, P (liftChild (res₁.child c₀) (res₂.child j))) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have := h (finSumFinEquiv (Sum.inl j))
      simpa [flattenChildDivision, flatChildOf] using this
    · have := h (finSumFinEquiv (Sum.inr j))
      simpa [flattenChildDivision, flatChildOf] using this
  · rintro ⟨h₁, h₂⟩ i
    show P (flatChildOf res₁ c₀ res₂ (finSumFinEquiv.symm i))
    rcases finSumFinEquiv.symm i with j | j
    · exact h₁ j
    · exact h₂ j

lemma flat_exists {P : DivisionChild k → Prop} :
    (∃ i, P ((flattenChildDivision res₁ c₀ res₂).child i)) ↔
      (∃ j, P (res₁.child (skipIdx c₀ j))) ∨
        (∃ j, P (liftChild (res₁.child c₀) (res₂.child j))) := by
  have h := flat_forall res₁ c₀ res₂ (P := fun d => ¬ P d)
  constructor
  · intro hex
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hex
    exact h.mpr ⟨hcon.1, hcon.2⟩ i hi
  · intro hor
    by_contra hcon
    push Not at hcon
    rcases hor with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact (h.mp hcon).1 j hj
    · exact (h.mp hcon).2 j hj

lemma flat_pairwise {R : DivisionChild k → DivisionChild k → Prop} :
    (Pairwise fun i₁ i₂ => R ((flattenChildDivision res₁ c₀ res₂).child i₁)
        ((flattenChildDivision res₁ c₀ res₂).child i₂)) ↔
      ∀ x₁ x₂ : Fin (res₁.numChildren - 1) ⊕ Fin res₂.numChildren, x₁ ≠ x₂ →
        R (flatChildOf res₁ c₀ res₂ x₁) (flatChildOf res₁ c₀ res₂ x₂) := by
  constructor
  · intro h x₁ x₂ hne
    have := h (i := finSumFinEquiv x₁) (j := finSumFinEquiv x₂)
      (fun he => hne (finSumFinEquiv.injective he))
    simpa [flattenChildDivision] using this
  · intro h i₁ i₂ hne
    exact h _ _ (fun he => hne (finSumFinEquiv.symm.injective he))

lemma flat_sum {M : Type*} [AddCommMonoid M] (g : DivisionChild k → M) :
    ∑ i, g ((flattenChildDivision res₁ c₀ res₂).child i) =
      ∑ j : Fin (res₁.numChildren - 1), g (res₁.child (skipIdx c₀ j)) +
        ∑ j : Fin res₂.numChildren, g (liftChild (res₁.child c₀) (res₂.child j)) := by
  show ∑ i, g (flatChildOf res₁ c₀ res₂ (finSumFinEquiv.symm i)) = _
  rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun x => g (flatChildOf res₁ c₀ res₂ x))
    (fun _ => rfl), Fintype.sum_sum_type]
  rfl

lemma flat_sup (g : DivisionChild k → ℕ) :
    Finset.univ.sup (fun i => g ((flattenChildDivision res₁ c₀ res₂).child i)) =
      max ((Finset.univ.erase c₀).sup (fun c => g (res₁.child c)))
        (Finset.univ.sup (fun j : Fin res₂.numChildren =>
          g (liftChild (res₁.child c₀) (res₂.child j)))) := by
  rw [← sup_skipIdx c₀ (fun c => g (res₁.child c))]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    show g (flatChildOf res₁ c₀ res₂ (finSumFinEquiv.symm i)) ≤ _
    rcases finSumFinEquiv.symm i with j | j
    · exact le_max_of_le_left (Finset.le_sup (f := fun j => g (res₁.child (skipIdx c₀ j)))
        (Finset.mem_univ j))
    · exact le_max_of_le_right (Finset.le_sup
        (f := fun j => g (liftChild (res₁.child c₀) (res₂.child j))) (Finset.mem_univ j))
  · refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun j _ => ?_)
    · refine Finset.le_sup_of_le (b := finSumFinEquiv (Sum.inl j)) (Finset.mem_univ _) ?_
      simp [flattenChildDivision, flatChildOf]
    · refine Finset.le_sup_of_le (b := finSumFinEquiv (Sum.inr j)) (Finset.mem_univ _) ?_
      simp [flattenChildDivision, flatChildOf]

end FlattenDefs

section FlattenSpec

variable {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {B : Chart}
  {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
  {res₁ : PhysicalDivisionResult k} {c₀ : Fin res₁.numChildren}
  {res₂ : PhysicalDivisionResult (res₁.child c₀).k_sub}


lemma tauParam_le_one {m : ℕ} (hm : 1 ≤ m) : tauParam m ≤ 1 := by
  unfold tauParam
  have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2 : (1 : ℝ) ≤ (1000 * (m : ℝ)) ^ 12 := one_le_pow₀ (by linarith)
  exact inv_le_one_of_one_le₀ h2

lemma preimg_spec {m k' : ℕ} {e : Fin m ↪ Fin k'} {b : Fin k'} {b' : Fin m}
    (h : preimg e b = some b') : e b' = b := by
  unfold preimg at h
  split_ifs at h with hb
  · cases h
    exact hb.choose_spec

lemma flatGrant_titles (b' : Fin (res₁.child c₀).k_sub) :
    flatGrant res₁ c₀ res₂ ((res₁.child c₀).titles b') =
      chartUnion (res₁.divGrants ((res₁.child c₀).titles b')) (res₂.divGrants b') := by
  unfold flatGrant
  rw [preimg_apply]

lemma flatGrant_of_not_mem {b : Fin k} (hb : b ∉ Set.range (res₁.child c₀).titles) :
    flatGrant res₁ c₀ res₂ b = res₁.divGrants b := by
  unfold flatGrant
  rw [preimg_of_not_mem _ hb]

lemma flatMatchFun_buyers (a' : Fin (res₁.child c₀).k_sub) :
    flatMatchFun res₁ c₀ res₂ ((res₁.child c₀).buyers a') =
      (res₁.child c₀).titles (res₂.M_div a') := by
  unfold flatMatchFun
  rw [preimg_apply]

lemma flatMatchFun_of_not_mem {a : Fin k} (ha : a ∉ Set.range (res₁.child c₀).buyers) :
    flatMatchFun res₁ c₀ res₂ a = res₁.M_div a := by
  unfold flatMatchFun
  rw [preimg_of_not_mem _ ha]

variable (h₁ : SemValid V buyers B G_div preScores res₁)
  (h₂ : SemValid V ((res₁.child c₀).buyers.trans buyers) (res₁.child c₀).bank (res₁.child c₀).G (res₁.child c₀).scores res₂)

include h₁ in
lemma flatMatchFun_injective : Function.Injective (flatMatchFun res₁ c₀ res₂) := by
  intro x y hxy
  by_cases hx : x ∈ Set.range (res₁.child c₀).buyers <;> by_cases hy : y ∈ Set.range (res₁.child c₀).buyers
  · obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    rw [flatMatchFun_buyers, flatMatchFun_buyers] at hxy
    rw [res₂.M_div.injective ((res₁.child c₀).titles.injective hxy)]
  · obtain ⟨x', rfl⟩ := hx
    rw [flatMatchFun_buyers, flatMatchFun_of_not_mem hy] at hxy
    exact absurd ((h₁.match_iff c₀ y).mpr ⟨_, hxy⟩) hy
  · obtain ⟨y', rfl⟩ := hy
    rw [flatMatchFun_buyers, flatMatchFun_of_not_mem hx] at hxy
    exact absurd ((h₁.match_iff c₀ x).mpr ⟨_, hxy.symm⟩) hx
  · rw [flatMatchFun_of_not_mem hx, flatMatchFun_of_not_mem hy] at hxy
    exact res₁.M_div.injective hxy

include h₁ in
lemma flatMatch_apply (a : Fin k) :
    flatMatch res₁ c₀ res₂ a = flatMatchFun res₁ c₀ res₂ a := by
  unfold flatMatch
  rw [dite_eq_left (flatMatchFun_injective h₁)]
  rfl

include h₁ in
lemma flatMatch_buyers (a' : Fin (res₁.child c₀).k_sub) :
    flatMatch res₁ c₀ res₂ ((res₁.child c₀).buyers a') =
      (res₁.child c₀).titles (res₂.M_div a') := by
  rw [flatMatch_apply h₁, flatMatchFun_buyers]

include h₁ in
lemma flatMatch_of_not_mem {a : Fin k} (ha : a ∉ Set.range (res₁.child c₀).buyers) :
    flatMatch res₁ c₀ res₂ a = res₁.M_div a := by
  rw [flatMatch_apply h₁, flatMatchFun_of_not_mem ha]

include h₂ in
lemma grant₂_sub (b' : Fin (res₁.child c₀).k_sub) :
    (res₂.divGrants b').toSet ⊆ (res₁.child c₀).bank.toSet := by
  rw [← h₂.cover]
  exact Set.subset_union_of_subset_left (Set.subset_iUnion (fun b => (res₂.divGrants b).toSet) b') _

include h₂ in
lemma bank₂_sub (c' : Fin res₂.numChildren) :
    (res₂.child c').bank.toSet ⊆ (res₁.child c₀).bank.toSet := by
  rw [← h₂.cover]
  exact Set.subset_union_of_subset_right
    (Set.subset_iUnion (fun c => (res₂.child c).bank.toSet) c') _

include h₁ h₂ in
lemma flatGrant_titles_toSet (b' : Fin (res₁.child c₀).k_sub) :
    (flatGrant res₁ c₀ res₂ ((res₁.child c₀).titles b')).toSet =
      (res₁.divGrants ((res₁.child c₀).titles b')).toSet ∪ (res₂.divGrants b').toSet := by
  rw [flatGrant_titles, chartUnion_toSet (h₁.grants_valid _) (h₂.grants_valid b')]

include h₁ h₂ in
lemma grant₁_disj_grant₂ (b : Fin k) (b' : Fin (res₁.child c₀).k_sub) :
    Disjoint (res₁.divGrants b).toSet (res₂.divGrants b').toSet :=
  (h₁.grant_bank_disj b c₀).mono_right (grant₂_sub h₂ b')

include h₁ h₂ in
lemma val_flatGrant_titles (v : CakeValuation) (b' : Fin (res₁.child c₀).k_sub) :
    v.val (flatGrant res₁ c₀ res₂ ((res₁.child c₀).titles b')).toSet =
      v.val (res₁.divGrants ((res₁.child c₀).titles b')).toSet +
        v.val (res₂.divGrants b').toSet := by
  rw [flatGrant_titles_toSet h₁ h₂,
    v.val_union_disjoint (grant₁_disj_grant₂ h₁ h₂ _ b') (Chart.measurableSet_toSet _)]

include h₁ h₂ in
lemma dF_titles (a : Fin k) (b' : Fin (res₁.child c₀).k_sub) :
    divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) a ((res₁.child c₀).titles b') =
      divScoresOf V buyers preScores res₁ a ((res₁.child c₀).titles b') +
        (V (buyers a)).val (res₂.divGrants b').toSet := by
  unfold divScoresOf
  show preScores a _ + (V (buyers a)).val (flatGrant res₁ c₀ res₂ _).toSet = _
  rw [val_flatGrant_titles h₁ h₂]
  ring

lemma dF_of_not_mem (a : Fin k) {b : Fin k} (hb : b ∉ Set.range (res₁.child c₀).titles) :
    divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) a b = divScoresOf V buyers preScores res₁ a b := by
  unfold divScoresOf
  show preScores a b + (V (buyers a)).val (flatGrant res₁ c₀ res₂ b).toSet = _
  rw [flatGrant_of_not_mem hb]

include h₁ h₂ in
/-- On the comparisons of child `c₀`, the child's scores after `res₂` are the flattened scores. -/
lemma d₂_eq {a' b' : Fin (res₁.child c₀).k_sub} (h : (a', b') ∈ (res₁.child c₀).G.edges) :
    divScoresOf V ((res₁.child c₀).buyers.trans buyers) (res₁.child c₀).scores res₂ a' b' =
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) ((res₁.child c₀).buyers a')
        ((res₁.child c₀).titles b') := by
  rw [dF_titles h₁ h₂]
  unfold divScoresOf
  rw [h₁.child_scores c₀ a' b' h]
  unfold divScoresOf
  rfl

include h₂ in
lemma val_grant₂_add_bank₂ (v : CakeValuation) (b' : Fin (res₁.child c₀).k_sub)
    (c' : Fin res₂.numChildren) :
    v.val (res₂.divGrants b').toSet + v.val (res₂.child c').bank.toSet ≤
      v.val (res₁.child c₀).bank.toSet := by
  rw [← v.val_union_disjoint (h₂.grant_bank_disj b' c') (Chart.measurableSet_toSet _)]
  exact v.val_mono (Set.union_subset (grant₂_sub h₂ b') (bank₂_sub h₂ c'))

include h₂ in
/-- Inside child `c₀`, buyer `a'` loses at most the value of `c₀`'s bank by moving to its title
under `res₂`. -/
lemma res₂_guard {a' b' : Fin (res₁.child c₀).k_sub} (hedge : (a', b') ∈ (res₁.child c₀).G.edges) :
    divScoresOf V ((res₁.child c₀).buyers.trans buyers) (res₁.child c₀).scores res₂ a' b' ≤
      divScoresOf V ((res₁.child c₀).buyers.trans buyers) (res₁.child c₀).scores res₂ a' (res₂.M_div a') +
        (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c₀).bank.toSet := by
  have hK0 := (V (buyers ((res₁.child c₀).buyers a'))).val_nonneg (res₁.child c₀).bank.toSet
  by_cases hin : ∃ c', a' ∈ Set.range (res₂.child c').buyers
  · obtain ⟨c', a'', rfl⟩ := hin
    have hbank := (V (buyers ((res₁.child c₀).buyers ((res₂.child c').buyers a'')))).val_mono
      (bank₂_sub h₂ c')
    have hbank0 := (V (buyers ((res₁.child c₀).buyers ((res₂.child c').buyers a'')))).val_nonneg
      (res₂.child c').bank.toSet
    have hM := h₂.M₀_eq c' a''
    by_cases hb' : b' ∈ Set.range (res₂.child c').titles
    · obtain ⟨b'', rfl⟩ := hb'
      by_cases hin' : (a'', b'') ∈ (res₂.child c').G.edges
      · have hent := h₂.child_entry c' a''
        have hsub := (res₂.child c').G.sub_le_rowShortfall (res₂.child c').scores
          (res₂.child c').M₀ hin'
        rw [h₂.child_scores c' a'' b'' hin',
          h₂.child_scores c' a'' _ (h₂.child_pm c' a''), hM] at hsub
        have htau := tauParam_le_one (h₂.ksub c').1
        have htau0 : 0 ≤ tauParam (res₂.child c').k_sub := by unfold tauParam; positivity
        have : tauParam (res₂.child c').k_sub *
            (V (buyers ((res₁.child c₀).buyers ((res₂.child c').buyers a'')))).val
              (res₂.child c').bank.toSet ≤
            (V (buyers ((res₁.child c₀).buyers ((res₂.child c').buyers a'')))).val
              (res₂.child c').bank.toSet := by nlinarith
        change _ ≤ tauParam (res₂.child c').k_sub *
          (V (buyers ((res₁.child c₀).buyers ((res₂.child c').buyers a'')))).val
            (res₂.child c').bank.toSet at hent
        linarith
      · have hcl := h₂.child_closed c' a'' b'' hedge hin'
        rw [hM] at hcl
        simp only [Function.Embedding.trans_apply] at hcl
        linarith
    · have hcr := h₂.cross c' a'' b' hb' hedge
      by_cases hex : ∃ c'', b' ∈ Set.range (res₂.child c'').titles
      · obtain ⟨c'', hc''⟩ := hex
        have h := hcr.1 c'' hc''
        have := (V (buyers ((res₁.child c₀).buyers ((res₂.child c').buyers a'')))).val_nonneg
          (res₂.child c'').bank.toSet
        simp only [Function.Embedding.trans_apply] at h
        linarith
      · push Not at hex
        have h := hcr.2 hex
        change _ ≤ _ at h
        linarith
  · push Not at hin
    have h := (h₂.frozen a' hin).2 b' hedge
    change _ ≤ _ at h
    linarith

include h₁ h₂ in
/-- **Key bound**: a buyer of child `c₀` loses at most the value of `c₀`'s bank in moving from
her title under `res₁` to her title after flattening. -/
lemma key_bound (a' : Fin (res₁.child c₀).k_sub) :
    divScoresOf V buyers preScores res₁ ((res₁.child c₀).buyers a')
        (res₁.M_div ((res₁.child c₀).buyers a')) ≤
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) ((res₁.child c₀).buyers a')
          (flatMatch res₁ c₀ res₂ ((res₁.child c₀).buyers a')) +
        (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c₀).bank.toSet := by
  have hpm := h₁.child_pm c₀ a'
  rw [← h₁.M₀_eq c₀ a', flatMatch_buyers h₁, ← d₂_eq h₁ h₂ (h₂.perfect a')]
  have hg := res₂_guard h₂ hpm
  have hs := h₁.child_scores c₀ a' _ hpm
  have h0 := (V (buyers ((res₁.child c₀).buyers a'))).val_nonneg
    (res₂.divGrants ((res₁.child c₀).M₀ a')).toSet
  have hd₂ : divScoresOf V ((res₁.child c₀).buyers.trans buyers) (res₁.child c₀).scores res₂ a' ((res₁.child c₀).M₀ a') =
      (res₁.child c₀).scores a' ((res₁.child c₀).M₀ a') +
        (V (buyers ((res₁.child c₀).buyers a'))).val
          (res₂.divGrants ((res₁.child c₀).M₀ a')).toSet := rfl
  rw [← hs]
  linarith

end FlattenSpec

/-- The extra margin the flattening needs from `res₁` at the buyers of child `c₀`: every
comparison of such a buyer that `c₀`'s graph closes or leaves outside still leads by the value
of `c₀`'s bank beyond what `PhysicalDivisionResult.Valid` asks. -/
def FlatMargin {n k : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ)
    (res₁ : PhysicalDivisionResult k) (c₀ : Fin res₁.numChildren) : Prop :=
  ∀ (a' : Fin (res₁.child c₀).k_sub) (b : Fin k),
    ((res₁.child c₀).buyers a', b) ∈ G_div.edges →
    (∀ b', (res₁.child c₀).titles b' = b → (a', b') ∉ (res₁.child c₀).G.edges) →
    (∀ c, b ∈ Set.range (res₁.child c).titles →
      divScoresOf V buyers preScores res₁ ((res₁.child c₀).buyers a') b +
          (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c₀).bank.toSet +
          (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c).bank.toSet ≤
        divScoresOf V buyers preScores res₁ ((res₁.child c₀).buyers a')
          (res₁.M_div ((res₁.child c₀).buyers a'))) ∧
    ((∀ c, b ∉ Set.range (res₁.child c).titles) →
      divScoresOf V buyers preScores res₁ ((res₁.child c₀).buyers a') b +
          (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c₀).bank.toSet ≤
        divScoresOf V buyers preScores res₁ ((res₁.child c₀).buyers a')
          (res₁.M_div ((res₁.child c₀).buyers a')))

section FlattenValid

variable {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {B : Chart}
  {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
  {res₁ : PhysicalDivisionResult k} {c₀ : Fin res₁.numChildren}
  {res₂ : PhysicalDivisionResult (res₁.child c₀).k_sub}

lemma mem_range_trans_apply {m₁ m₂ m₃ : ℕ} (f : Fin m₁ ↪ Fin m₂) (e : Fin m₂ ↪ Fin m₃)
    (y : Fin m₂) : e y ∈ Set.range (f.trans e) ↔ y ∈ Set.range f := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, e.injective hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

lemma range_trans_subset {m₁ m₂ m₃ : ℕ} (f : Fin m₁ ↪ Fin m₂) (e : Fin m₂ ↪ Fin m₃) :
    Set.range (f.trans e) ⊆ Set.range e := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, rfl⟩

lemma disjoint_range_trans {m₁ m₁' m₂ m₃ : ℕ} {f : Fin m₁ ↪ Fin m₂} {g : Fin m₁' ↪ Fin m₂}
    (e : Fin m₂ ↪ Fin m₃) (h : Disjoint (Set.range f) (Set.range g)) :
    Disjoint (Set.range (f.trans e)) (Set.range (g.trans e)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact Set.disjoint_left.mp h ⟨x, rfl⟩ ⟨y, e.injective hy⟩

lemma not_mem_of_disj {α : Type*} {s t : Set α} {x : α} (h : Disjoint s t) (hx : x ∈ s) :
    x ∉ t := fun ht => Set.disjoint_left.mp h hx ht

variable (h₁ : SemValid V buyers B G_div preScores res₁)
  (h₂ : SemValid V ((res₁.child c₀).buyers.trans buyers) (res₁.child c₀).bank
    (res₁.child c₀).G (res₁.child c₀).scores res₂)

include h₁ in
lemma skip_titles_not_mem {j : Fin (res₁.numChildren - 1)} {b : Fin k}
    (hb : b ∈ Set.range (res₁.child (skipIdx c₀ j)).titles) :
    b ∉ Set.range (res₁.child c₀).titles :=
  not_mem_of_disj (h₁.titles_disj (skipIdx_ne c₀ j)) hb

include h₁ in
lemma skip_buyers_not_mem {j : Fin (res₁.numChildren - 1)} {a : Fin k}
    (ha : a ∈ Set.range (res₁.child (skipIdx c₀ j)).buyers) :
    a ∉ Set.range (res₁.child c₀).buyers :=
  not_mem_of_disj (h₁.buyers_disj (skipIdx_ne c₀ j)) ha

include h₁ h₂ in
lemma flatGrant_toSet_subset (b : Fin k) :
    (flatGrant res₁ c₀ res₂ b).toSet ⊆ (res₁.divGrants b).toSet ∪
      ⋃ (b' : Fin (res₁.child c₀).k_sub) (_ : (res₁.child c₀).titles b' = b),
        (res₂.divGrants b').toSet := by
  by_cases hb : b ∈ Set.range (res₁.child c₀).titles
  · obtain ⟨b', rfl⟩ := hb
    rw [flatGrant_titles_toSet h₁ h₂]
    exact Set.union_subset_union_right _
      (Set.subset_iUnion₂ (s := fun b'' (_ : (res₁.child c₀).titles b'' =
        (res₁.child c₀).titles b') => (res₂.divGrants b'').toSet) b' rfl)
  · rw [flatGrant_of_not_mem hb]
    exact Set.subset_union_left

include h₁ h₂ in
lemma grant₁_subset_flatGrant (b : Fin k) :
    (res₁.divGrants b).toSet ⊆ (flatGrant res₁ c₀ res₂ b).toSet := by
  by_cases hb : b ∈ Set.range (res₁.child c₀).titles
  · obtain ⟨b', rfl⟩ := hb
    rw [flatGrant_titles_toSet h₁ h₂]
    exact Set.subset_union_left
  · rw [flatGrant_of_not_mem hb]

include h₁ h₂ in
lemma dF_eq_of_null {a : Fin k} (hnull : (V (buyers a)).val (res₁.child c₀).bank.toSet = 0)
    (b : Fin k) :
    divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) a b =
      divScoresOf V buyers preScores res₁ a b := by
  by_cases hb : b ∈ Set.range (res₁.child c₀).titles
  · obtain ⟨b', rfl⟩ := hb
    rw [dF_titles h₁ h₂]
    have h0 := (V (buyers a)).val_nonneg (res₂.divGrants b').toSet
    have hle := (V (buyers a)).val_mono (grant₂_sub h₂ b')
    linarith
  · exact dF_of_not_mem a hb

include h₁ h₂ in
lemma flat_grants_valid (b : Fin k) : (flatGrant res₁ c₀ res₂ b).Valid := by
  by_cases hb : b ∈ Set.range (res₁.child c₀).titles
  · obtain ⟨b', rfl⟩ := hb
    rw [flatGrant_titles]
    exact chartUnion_valid (h₁.grants_valid _) (h₂.grants_valid b') (grant₁_disj_grant₂ h₁ h₂ _ b')
  · rw [flatGrant_of_not_mem hb]
    exact h₁.grants_valid b

include h₁ h₂ in
lemma flat_grants_disj : Pairwise fun b₁ b₂ : Fin k =>
    Disjoint (flatGrant res₁ c₀ res₂ b₁).toSet (flatGrant res₁ c₀ res₂ b₂).toSet := by
  intro b₁ b₂ hne
  refine Disjoint.mono (flatGrant_toSet_subset h₁ h₂ b₁) (flatGrant_toSet_subset h₁ h₂ b₂) ?_
  rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
  refine ⟨⟨h₁.grants_disj hne, ?_⟩, ?_, ?_⟩
  · rw [Set.disjoint_iUnion₂_right]
    intro b' _
    exact grant₁_disj_grant₂ h₁ h₂ b₁ b'
  · rw [Set.disjoint_iUnion₂_left]
    intro b' _
    exact (grant₁_disj_grant₂ h₁ h₂ b₂ b').symm
  · rw [Set.disjoint_iUnion₂_left]
    intro b₁' hb₁'
    rw [Set.disjoint_iUnion₂_right]
    intro b₂' hb₂'
    refine h₂.grants_disj fun he => hne ?_
    rw [← hb₁', ← hb₂', he]

include h₁ h₂ in
lemma flat_grant_bank_disj (b : Fin k) (i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren) :
    Disjoint (flatGrant res₁ c₀ res₂ b).toSet
      ((flattenChildDivision res₁ c₀ res₂).child i).bank.toSet := by
  revert i
  refine (flat_forall res₁ c₀ res₂
    (P := fun d => Disjoint (flatGrant res₁ c₀ res₂ b).toSet d.bank.toSet)).mpr ⟨?_, ?_⟩
  · intro j
    refine Disjoint.mono_left (flatGrant_toSet_subset h₁ h₂ b) ?_
    rw [Set.disjoint_union_left]
    refine ⟨h₁.grant_bank_disj b _, ?_⟩
    rw [Set.disjoint_iUnion₂_left]
    intro b' _
    exact ((h₁.banks_disj (skipIdx_ne c₀ j)).symm.mono_left (grant₂_sub h₂ b'))
  · intro j
    refine Disjoint.mono_left (flatGrant_toSet_subset h₁ h₂ b) ?_
    rw [Set.disjoint_union_left]
    refine ⟨(h₁.grant_bank_disj b c₀).mono_right (bank₂_sub h₂ j), ?_⟩
    rw [Set.disjoint_iUnion₂_left]
    intro b' _
    exact h₂.grant_bank_disj b' j

include h₁ h₂ in
lemma flat_banks_disj : Pairwise fun i₁ i₂ : Fin (flattenChildDivision res₁ c₀ res₂).numChildren =>
    Disjoint ((flattenChildDivision res₁ c₀ res₂).child i₁).bank.toSet
      ((flattenChildDivision res₁ c₀ res₂).child i₂).bank.toSet := by
  refine (flat_pairwise res₁ c₀ res₂
    (R := fun d₁ d₂ => Disjoint d₁.bank.toSet d₂.bank.toSet)).mpr ?_
  rintro (j₁ | j₁) (j₂ | j₂) hne
  · exact h₁.banks_disj fun he => hne (congrArg Sum.inl (skipIdx_injective c₀ he))
  · exact (h₁.banks_disj (skipIdx_ne c₀ j₁)).mono_right (bank₂_sub h₂ j₂)
  · exact ((h₁.banks_disj (skipIdx_ne c₀ j₂)).mono_right (bank₂_sub h₂ j₁)).symm
  · exact h₂.banks_disj fun he => hne (congrArg Sum.inr he)

include h₁ h₂ in
lemma flat_cover :
    (⋃ b : Fin k, (flatGrant res₁ c₀ res₂ b).toSet) ∪
      (⋃ i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren,
        ((flattenChildDivision res₁ c₀ res₂).child i).bank.toSet) = B.toSet := by
  rw [← h₁.cover]
  have hK := h₂.cover
  ext x
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨b, hx⟩ | ⟨i, hx⟩)
    · rcases flatGrant_toSet_subset h₁ h₂ b hx with hx | hx
      · exact Or.inl ⟨b, hx⟩
      · simp only [Set.mem_iUnion] at hx
        obtain ⟨b', _, hx⟩ := hx
        exact Or.inr ⟨c₀, grant₂_sub h₂ b' hx⟩
    · revert hx
      revert i
      refine (flat_forall res₁ c₀ res₂ (P := fun d => x ∈ d.bank.toSet →
        (∃ b, x ∈ (res₁.divGrants b).toSet) ∨ ∃ c, x ∈ (res₁.child c).bank.toSet)).mpr
        ⟨fun j hx => Or.inr ⟨_, hx⟩, fun j hx => Or.inr ⟨c₀, bank₂_sub h₂ j hx⟩⟩
  · rintro (⟨b, hx⟩ | ⟨c, hx⟩)
    · exact Or.inl ⟨b, grant₁_subset_flatGrant h₁ h₂ b hx⟩
    · by_cases hc : c = c₀
      · subst hc
        rw [← hK] at hx
        simp only [Set.mem_union, Set.mem_iUnion] at hx
        rcases hx with ⟨b', hx⟩ | ⟨c', hx⟩
        · refine Or.inl ⟨(res₁.child c).titles b', ?_⟩
          rw [flatGrant_titles_toSet h₁ h₂]
          exact Or.inr hx
        · refine Or.inr ⟨finSumFinEquiv (Sum.inr c'), ?_⟩
          simpa [flattenChildDivision, flatChildOf, liftChild] using hx
      · obtain ⟨j, rfl⟩ := exists_skipIdx c₀ hc
        refine Or.inr ⟨finSumFinEquiv (Sum.inl j), ?_⟩
        simpa [flattenChildDivision, flatChildOf] using hx

end FlattenValid

section FlattenValid2

variable {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {B : Chart}
  {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
  {res₁ : PhysicalDivisionResult k} {c₀ : Fin res₁.numChildren}
  {res₂ : PhysicalDivisionResult (res₁.child c₀).k_sub}
  (h₁ : SemValid V buyers B G_div preScores res₁)
  (h₂ : SemValid V ((res₁.child c₀).buyers.trans buyers) (res₁.child c₀).bank
    (res₁.child c₀).G (res₁.child c₀).scores res₂)

include h₁ h₂ in
lemma flat_ksub (i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren) :
    1 ≤ ((flattenChildDivision res₁ c₀ res₂).child i).k_sub ∧
      ((flattenChildDivision res₁ c₀ res₂).child i).k_sub < k := by
  revert i
  refine (flat_forall res₁ c₀ res₂ (P := fun d => 1 ≤ d.k_sub ∧ d.k_sub < k)).mpr
    ⟨fun j => h₁.ksub _, fun j => ⟨(h₂.ksub j).1, ?_⟩⟩
  exact (h₂.ksub j).2.trans (h₁.ksub c₀).2

include h₁ h₂ in
lemma flat_buyers_disj : Pairwise fun i₁ i₂ : Fin (flattenChildDivision res₁ c₀ res₂).numChildren =>
    Disjoint (Set.range ((flattenChildDivision res₁ c₀ res₂).child i₁).buyers)
      (Set.range ((flattenChildDivision res₁ c₀ res₂).child i₂).buyers) := by
  refine (flat_pairwise res₁ c₀ res₂
    (R := fun d₁ d₂ => Disjoint (Set.range d₁.buyers) (Set.range d₂.buyers))).mpr ?_
  rintro (j₁ | j₁) (j₂ | j₂) hne
  · exact h₁.buyers_disj fun he => hne (congrArg Sum.inl (skipIdx_injective c₀ he))
  · exact (h₁.buyers_disj (skipIdx_ne c₀ j₁)).mono_right (range_trans_subset _ _)
  · exact ((h₁.buyers_disj (skipIdx_ne c₀ j₂)).mono_right (range_trans_subset _ _)).symm
  · exact disjoint_range_trans _ (h₂.buyers_disj fun he => hne (congrArg Sum.inr he))

include h₁ h₂ in
lemma flat_titles_disj : Pairwise fun i₁ i₂ : Fin (flattenChildDivision res₁ c₀ res₂).numChildren =>
    Disjoint (Set.range ((flattenChildDivision res₁ c₀ res₂).child i₁).titles)
      (Set.range ((flattenChildDivision res₁ c₀ res₂).child i₂).titles) := by
  refine (flat_pairwise res₁ c₀ res₂
    (R := fun d₁ d₂ => Disjoint (Set.range d₁.titles) (Set.range d₂.titles))).mpr ?_
  rintro (j₁ | j₁) (j₂ | j₂) hne
  · exact h₁.titles_disj fun he => hne (congrArg Sum.inl (skipIdx_injective c₀ he))
  · exact (h₁.titles_disj (skipIdx_ne c₀ j₁)).mono_right (range_trans_subset _ _)
  · exact ((h₁.titles_disj (skipIdx_ne c₀ j₂)).mono_right (range_trans_subset _ _)).symm
  · exact disjoint_range_trans _ (h₂.titles_disj fun he => hne (congrArg Sum.inr he))

include h₁ h₂ in
lemma flat_perfect : G_div.IsPerfectMatching (flatMatch res₁ c₀ res₂) := by
  intro a
  by_cases ha : a ∈ Set.range (res₁.child c₀).buyers
  · obtain ⟨a', rfl⟩ := ha
    rw [flatMatch_buyers h₁]
    exact h₁.child_edges c₀ (a', res₂.M_div a') (h₂.perfect a')
  · rw [flatMatch_of_not_mem h₁ ha]
    exact h₁.perfect a

include h₁ h₂ in
lemma flat_match_iff (i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren) (a : Fin k) :
    a ∈ Set.range ((flattenChildDivision res₁ c₀ res₂).child i).buyers ↔
      flatMatch res₁ c₀ res₂ a ∈ Set.range ((flattenChildDivision res₁ c₀ res₂).child i).titles := by
  revert i
  refine (flat_forall res₁ c₀ res₂ (P := fun d => a ∈ Set.range d.buyers ↔
    flatMatch res₁ c₀ res₂ a ∈ Set.range d.titles)).mpr ⟨fun j => ?_, fun j => ?_⟩
  · by_cases ha : a ∈ Set.range (res₁.child c₀).buyers
    · obtain ⟨a', rfl⟩ := ha
      rw [flatMatch_buyers h₁]
      exact iff_of_false (not_mem_of_disj (h₁.buyers_disj (skipIdx_ne c₀ j).symm) ⟨a', rfl⟩)
        (not_mem_of_disj (h₁.titles_disj (skipIdx_ne c₀ j).symm) ⟨_, rfl⟩)
    · rw [flatMatch_of_not_mem h₁ ha]
      exact h₁.match_iff _ a
  · by_cases ha : a ∈ Set.range (res₁.child c₀).buyers
    · obtain ⟨a', rfl⟩ := ha
      rw [flatMatch_buyers h₁]
      show _ ∈ Set.range ((res₂.child j).buyers.trans (res₁.child c₀).buyers) ↔
        _ ∈ Set.range ((res₂.child j).titles.trans (res₁.child c₀).titles)
      rw [mem_range_trans_apply, mem_range_trans_apply]
      exact h₂.match_iff j a'
    · rw [flatMatch_of_not_mem h₁ ha]
      have hM : res₁.M_div a ∉ Set.range (res₁.child c₀).titles :=
        fun h => ha ((h₁.match_iff c₀ a).mpr h)
      exact iff_of_false (fun h => ha (range_trans_subset _ _ h))
        (fun h => hM (range_trans_subset _ _ h))

include h₁ h₂ in
lemma flat_M₀_eq (i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren)
    (a' : Fin ((flattenChildDivision res₁ c₀ res₂).child i).k_sub) :
    ((flattenChildDivision res₁ c₀ res₂).child i).titles
        (((flattenChildDivision res₁ c₀ res₂).child i).M₀ a') =
      flatMatch res₁ c₀ res₂ (((flattenChildDivision res₁ c₀ res₂).child i).buyers a') := by
  revert a'
  revert i
  refine (flat_forall res₁ c₀ res₂ (P := fun d => ∀ a' : Fin d.k_sub,
    d.titles (d.M₀ a') = flatMatch res₁ c₀ res₂ (d.buyers a'))).mpr ⟨fun j a' => ?_, fun j a' => ?_⟩
  · rw [flatMatch_of_not_mem h₁ (skip_buyers_not_mem h₁ ⟨a', rfl⟩)]
    exact h₁.M₀_eq _ a'
  · show (res₁.child c₀).titles ((res₂.child j).titles ((res₂.child j).M₀ a')) =
      flatMatch res₁ c₀ res₂ ((res₁.child c₀).buyers ((res₂.child j).buyers a'))
    rw [flatMatch_buyers h₁, h₂.M₀_eq j a']

include h₁ h₂ in
lemma flat_child_edges (i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren) :
    ∀ e ∈ ((flattenChildDivision res₁ c₀ res₂).child i).G.edges,
      (((flattenChildDivision res₁ c₀ res₂).child i).buyers e.1,
        ((flattenChildDivision res₁ c₀ res₂).child i).titles e.2) ∈ G_div.edges := by
  revert i
  refine (flat_forall res₁ c₀ res₂ (P := fun d => ∀ e ∈ d.G.edges,
    (d.buyers e.1, d.titles e.2) ∈ G_div.edges)).mpr
    ⟨fun j => h₁.child_edges _, fun j e he => ?_⟩
  exact h₁.child_edges c₀ _ (h₂.child_edges j e he)

include h₁ h₂ in
lemma flat_child_pm (i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren) :
    ((flattenChildDivision res₁ c₀ res₂).child i).G.IsPerfectMatching
      ((flattenChildDivision res₁ c₀ res₂).child i).M₀ := by
  revert i
  exact (flat_forall res₁ c₀ res₂ (P := fun d => d.G.IsPerfectMatching d.M₀)).mpr
    ⟨fun j => h₁.child_pm _, fun j => h₂.child_pm j⟩

include h₁ h₂ in
lemma flat_child_vals (i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren)
    (a' : Fin ((flattenChildDivision res₁ c₀ res₂).child i).k_sub) :
    ((flattenChildDivision res₁ c₀ res₂).child i).bankVals a' =
      ((flattenChildDivision res₁ c₀ res₂).child i).bank.segs.map
        (fun s => (V (buyers (((flattenChildDivision res₁ c₀ res₂).child i).buyers a'))).val
          (Set.Icc s.a s.b)) := by
  revert a'
  revert i
  exact (flat_forall res₁ c₀ res₂ (P := fun d => ∀ a' : Fin d.k_sub, d.bankVals a' =
    d.bank.segs.map (fun s => (V (buyers (d.buyers a'))).val (Set.Icc s.a s.b)))).mpr
    ⟨fun j => h₁.child_vals _, fun j => h₂.child_vals j⟩

include h₁ h₂ in
lemma flat_child_scores (i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren)
    (a' b' : Fin ((flattenChildDivision res₁ c₀ res₂).child i).k_sub)
    (h : (a', b') ∈ ((flattenChildDivision res₁ c₀ res₂).child i).G.edges) :
    ((flattenChildDivision res₁ c₀ res₂).child i).scores a' b' =
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂)
        (((flattenChildDivision res₁ c₀ res₂).child i).buyers a')
        (((flattenChildDivision res₁ c₀ res₂).child i).titles b') := by
  revert h a' b'
  revert i
  refine (flat_forall res₁ c₀ res₂ (P := fun d => ∀ a' b' : Fin d.k_sub, (a', b') ∈ d.G.edges →
    d.scores a' b' = divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂)
      (d.buyers a') (d.titles b'))).mpr ⟨fun j a' b' h => ?_, fun j a' b' h => ?_⟩
  · rw [dF_of_not_mem _ (skip_titles_not_mem h₁ ⟨b', rfl⟩)]
    exact h₁.child_scores _ a' b' h
  · show (res₂.child j).scores a' b' = divScoresOf V buyers preScores
      (flattenChildDivision res₁ c₀ res₂) ((res₁.child c₀).buyers ((res₂.child j).buyers a'))
      ((res₁.child c₀).titles ((res₂.child j).titles b'))
    rw [← d₂_eq h₁ h₂ (h₂.child_edges j _ h)]
    exact h₂.child_scores j a' b' h

include h₁ h₂ in
lemma flat_child_entry (i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren)
    (a' : Fin ((flattenChildDivision res₁ c₀ res₂).child i).k_sub) :
    ((flattenChildDivision res₁ c₀ res₂).child i).G.rowShortfall
        ((flattenChildDivision res₁ c₀ res₂).child i).scores
        ((flattenChildDivision res₁ c₀ res₂).child i).M₀ a' ≤
      tauParam ((flattenChildDivision res₁ c₀ res₂).child i).k_sub *
        (V (buyers (((flattenChildDivision res₁ c₀ res₂).child i).buyers a'))).val
          ((flattenChildDivision res₁ c₀ res₂).child i).bank.toSet := by
  revert a'
  revert i
  exact (flat_forall res₁ c₀ res₂ (P := fun d => ∀ a' : Fin d.k_sub,
    d.G.rowShortfall d.scores d.M₀ a' ≤
      tauParam d.k_sub * (V (buyers (d.buyers a'))).val d.bank.toSet)).mpr
    ⟨fun j => h₁.child_entry _, fun j => h₂.child_entry j⟩

end FlattenValid2

section FlattenValid3

variable {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {B : Chart}
  {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
  {res₁ : PhysicalDivisionResult k} {c₀ : Fin res₁.numChildren}
  {res₂ : PhysicalDivisionResult (res₁.child c₀).k_sub}
  (h₁ : SemValid V buyers B G_div preScores res₁)
  (h₂ : SemValid V ((res₁.child c₀).buyers.trans buyers) (res₁.child c₀).bank
    (res₁.child c₀).G (res₁.child c₀).scores res₂)
  (hmargin : FlatMargin V buyers G_div preScores res₁ c₀)

include h₁ h₂ hmargin in
lemma flat_child_closed (i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren)
    (a' b' : Fin ((flattenChildDivision res₁ c₀ res₂).child i).k_sub)
    (hG : (((flattenChildDivision res₁ c₀ res₂).child i).buyers a',
      ((flattenChildDivision res₁ c₀ res₂).child i).titles b') ∈ G_div.edges)
    (hnot : (a', b') ∉ ((flattenChildDivision res₁ c₀ res₂).child i).G.edges) :
    divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂)
        (((flattenChildDivision res₁ c₀ res₂).child i).buyers a')
        (((flattenChildDivision res₁ c₀ res₂).child i).titles b') +
      (V (buyers (((flattenChildDivision res₁ c₀ res₂).child i).buyers a'))).val
        ((flattenChildDivision res₁ c₀ res₂).child i).bank.toSet ≤
    divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂)
        (((flattenChildDivision res₁ c₀ res₂).child i).buyers a')
        (((flattenChildDivision res₁ c₀ res₂).child i).titles
          (((flattenChildDivision res₁ c₀ res₂).child i).M₀ a')) := by
  revert hG hnot a' b'
  revert i
  refine (flat_forall res₁ c₀ res₂ (P := fun d => ∀ a' b' : Fin d.k_sub,
    (d.buyers a', d.titles b') ∈ G_div.edges → (a', b') ∉ d.G.edges →
    divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) (d.buyers a') (d.titles b') +
        (V (buyers (d.buyers a'))).val d.bank.toSet ≤
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) (d.buyers a')
        (d.titles (d.M₀ a')))).mpr ⟨fun j a' b' hG hnot => ?_, fun j a' b' hG hnot => ?_⟩
  · rw [dF_of_not_mem _ (skip_titles_not_mem h₁ ⟨b', rfl⟩),
      dF_of_not_mem _ (skip_titles_not_mem h₁ ⟨_, rfl⟩)]
    exact h₁.child_closed _ a' b' hG hnot
  · show divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂)
        ((res₁.child c₀).buyers ((res₂.child j).buyers a')) ((res₁.child c₀).titles ((res₂.child j).titles b')) +
      (V (buyers ((res₁.child c₀).buyers ((res₂.child j).buyers a')))).val (res₂.child j).bank.toSet ≤
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂)
        ((res₁.child c₀).buyers ((res₂.child j).buyers a')) ((res₁.child c₀).titles ((res₂.child j).titles ((res₂.child j).M₀ a')))
    have hpmK : ((res₂.child j).buyers a', (res₂.child j).titles ((res₂.child j).M₀ a')) ∈ (res₁.child c₀).G.edges :=
      h₂.child_edges j _ (h₂.child_pm j a')
    by_cases hE : ((res₂.child j).buyers a', (res₂.child j).titles b') ∈ (res₁.child c₀).G.edges
    · have hcl := h₂.child_closed j a' b' hE hnot
      rw [d₂_eq h₁ h₂ hE, d₂_eq h₁ h₂ hpmK] at hcl
      exact hcl
    · have hm := (hmargin ((res₂.child j).buyers a') _ hG (fun b'' hb'' => by
        rw [(res₁.child c₀).titles.injective hb'']; exact hE)).1 c₀ ⟨_, rfl⟩
      change divScoresOf V buyers preScores res₁ ((res₁.child c₀).buyers ((res₂.child j).buyers a'))
        ((res₁.child c₀).titles ((res₂.child j).titles b')) + _ + _ ≤ _ at hm
      have hkey := key_bound h₁ h₂ ((res₂.child j).buyers a')
      rw [flatMatch_buyers h₁, ← h₂.M₀_eq j a'] at hkey
      rw [dF_titles h₁ h₂]
      have hsum := val_grant₂_add_bank₂ h₂ (V (buyers ((res₁.child c₀).buyers ((res₂.child j).buyers a'))))
        ((res₂.child j).titles b') j
      linarith

lemma flat_cases (i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren) :
    (∃ j, (flattenChildDivision res₁ c₀ res₂).child i = res₁.child (skipIdx c₀ j)) ∨
      (∃ j, (flattenChildDivision res₁ c₀ res₂).child i =
        liftChild (res₁.child c₀) (res₂.child j)) := by
  show (∃ j, flatChildOf res₁ c₀ res₂ (finSumFinEquiv.symm i) = _) ∨
    (∃ j, flatChildOf res₁ c₀ res₂ (finSumFinEquiv.symm i) = _)
  rcases finSumFinEquiv.symm i with j | j
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr ⟨j, rfl⟩

lemma flat_child_inl (j : Fin (res₁.numChildren - 1)) :
    (flattenChildDivision res₁ c₀ res₂).child (finSumFinEquiv (Sum.inl j)) =
      res₁.child (skipIdx c₀ j) := by
  simp [flattenChildDivision, flatChildOf]

lemma flat_child_inr (j : Fin res₂.numChildren) :
    (flattenChildDivision res₁ c₀ res₂).child (finSumFinEquiv (Sum.inr j)) =
      liftChild (res₁.child c₀) (res₂.child j) := by
  simp [flattenChildDivision, flatChildOf]

include h₁ h₂ hmargin in
lemma flat_cross (i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren)
    (a' : Fin ((flattenChildDivision res₁ c₀ res₂).child i).k_sub) (b : Fin k)
    (hb : b ∉ Set.range ((flattenChildDivision res₁ c₀ res₂).child i).titles)
    (hG : (((flattenChildDivision res₁ c₀ res₂).child i).buyers a', b) ∈ G_div.edges) :
    (∀ i' : Fin (flattenChildDivision res₁ c₀ res₂).numChildren,
      b ∈ Set.range ((flattenChildDivision res₁ c₀ res₂).child i').titles →
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂)
          (((flattenChildDivision res₁ c₀ res₂).child i).buyers a') b +
        (V (buyers (((flattenChildDivision res₁ c₀ res₂).child i).buyers a'))).val
          ((flattenChildDivision res₁ c₀ res₂).child i').bank.toSet ≤
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂)
          (((flattenChildDivision res₁ c₀ res₂).child i).buyers a')
          (flatMatch res₁ c₀ res₂ (((flattenChildDivision res₁ c₀ res₂).child i).buyers a'))) ∧
    ((∀ i' : Fin (flattenChildDivision res₁ c₀ res₂).numChildren,
        b ∉ Set.range ((flattenChildDivision res₁ c₀ res₂).child i').titles) →
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂)
          (((flattenChildDivision res₁ c₀ res₂).child i).buyers a') b ≤
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂)
          (((flattenChildDivision res₁ c₀ res₂).child i).buyers a')
          (flatMatch res₁ c₀ res₂ (((flattenChildDivision res₁ c₀ res₂).child i).buyers a'))) := by
  revert hb hG a'
  revert i
  refine (flat_forall res₁ c₀ res₂ (P := fun d => ∀ a' : Fin d.k_sub, b ∉ Set.range d.titles →
    (d.buyers a', b) ∈ G_div.edges →
    (∀ i' : Fin (flattenChildDivision res₁ c₀ res₂).numChildren,
      b ∈ Set.range ((flattenChildDivision res₁ c₀ res₂).child i').titles →
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) (d.buyers a') b +
        (V (buyers (d.buyers a'))).val ((flattenChildDivision res₁ c₀ res₂).child i').bank.toSet ≤
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) (d.buyers a')
          (flatMatch res₁ c₀ res₂ (d.buyers a'))) ∧
    ((∀ i' : Fin (flattenChildDivision res₁ c₀ res₂).numChildren,
        b ∉ Set.range ((flattenChildDivision res₁ c₀ res₂).child i').titles) →
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) (d.buyers a') b ≤
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) (d.buyers a')
          (flatMatch res₁ c₀ res₂ (d.buyers a'))))).mpr ⟨fun j a' hb hG => ?_, fun j a' hb hG => ?_⟩
  · -- a buyer of a child of `res₁` other than `c₀`
    have ha : (res₁.child (skipIdx c₀ j)).buyers a' ∉ Set.range (res₁.child c₀).buyers :=
      skip_buyers_not_mem h₁ ⟨a', rfl⟩
    have hMc : res₁.M_div ((res₁.child (skipIdx c₀ j)).buyers a') ∈
        Set.range (res₁.child (skipIdx c₀ j)).titles :=
      (h₁.match_iff _ _).mp ⟨a', rfl⟩
    rw [flatMatch_of_not_mem h₁ ha, dF_of_not_mem _ (skip_titles_not_mem h₁ hMc)]
    obtain ⟨hA, hB⟩ := h₁.cross (skipIdx c₀ j) a' b hb hG
    refine ⟨fun i' hi' => ?_, fun hnone => ?_⟩
    · rcases flat_cases i' with ⟨j', hc⟩ | ⟨j', hc⟩ <;> rw [hc] at hi' ⊢
      · rw [dF_of_not_mem _ (skip_titles_not_mem h₁ hi')]
        exact hA _ hi'
      · obtain ⟨x, rfl⟩ := hi'
        have h := hA c₀ ⟨(res₂.child j').titles x, rfl⟩
        change divScoresOf V buyers preScores res₁ _
          ((res₁.child c₀).titles ((res₂.child j').titles x)) + _ ≤ _ at h
        change divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) _
            ((res₁.child c₀).titles ((res₂.child j').titles x)) +
          (V (buyers ((res₁.child (skipIdx c₀ j)).buyers a'))).val (res₂.child j').bank.toSet ≤ _
        rw [dF_titles h₁ h₂]
        have hsum := val_grant₂_add_bank₂ h₂ (V (buyers ((res₁.child (skipIdx c₀ j)).buyers a')))
          ((res₂.child j').titles x) j'
        linarith
    · by_cases hbK : b ∈ Set.range (res₁.child c₀).titles
      · obtain ⟨b', rfl⟩ := hbK
        have h := hA c₀ ⟨b', rfl⟩
        rw [dF_titles h₁ h₂]
        have hle := (V (buyers ((res₁.child (skipIdx c₀ j)).buyers a'))).val_mono
          (grant₂_sub h₂ b')
        linarith
      · rw [dF_of_not_mem _ hbK]
        refine hB fun c' => ?_
        by_cases hc' : c' = c₀
        · rw [hc']; exact hbK
        · obtain ⟨j'', rfl⟩ := exists_skipIdx c₀ hc'
          have := hnone (finSumFinEquiv (Sum.inl j''))
          rwa [flat_child_inl] at this
  · -- a buyer of a child of `res₂`
    have hkey := key_bound h₁ h₂ ((res₂.child j).buyers a')
    rw [flatMatch_buyers h₁] at hkey
    have e : (liftChild (res₁.child c₀) (res₂.child j)).buyers a' =
        (res₁.child c₀).buyers ((res₂.child j).buyers a') := rfl
    rw [e] at hG ⊢
    have hMa : flatMatch res₁ c₀ res₂ ((res₁.child c₀).buyers ((res₂.child j).buyers a')) =
        (res₁.child c₀).titles (res₂.M_div ((res₂.child j).buyers a')) :=
      flatMatch_buyers h₁ _
    rw [hMa]
    by_cases hbK : b ∈ Set.range (res₁.child c₀).titles
    · obtain ⟨b', rfl⟩ := hbK
      have hb' : b' ∉ Set.range (res₂.child j).titles :=
        fun h => hb ((mem_range_trans_apply _ _ _).mpr h)
      by_cases hE : ((res₂.child j).buyers a', b') ∈ (res₁.child c₀).G.edges
      · obtain ⟨hA₂, hB₂⟩ := h₂.cross j a' b' hb' hE
        have hpmK : ((res₂.child j).buyers a', res₂.M_div ((res₂.child j).buyers a')) ∈
            (res₁.child c₀).G.edges := h₂.perfect _
        rw [d₂_eq h₁ h₂ hE, d₂_eq h₁ h₂ hpmK] at hB₂
        refine ⟨fun i' hi' => ?_, fun hnone => ?_⟩
        · rcases flat_cases i' with ⟨j', hc⟩ | ⟨j', hc⟩ <;> rw [hc] at hi' ⊢
          · exact absurd ⟨b', rfl⟩ (skip_titles_not_mem h₁ hi')
          · have h := hA₂ j' ((mem_range_trans_apply _ _ _).mp hi')
            rw [d₂_eq h₁ h₂ hE, d₂_eq h₁ h₂ hpmK] at h
            exact h
        · refine hB₂ fun j' hj' => ?_
          have := hnone (finSumFinEquiv (Sum.inr j'))
          rw [flat_child_inr] at this
          exact this ((mem_range_trans_apply _ _ _).mpr hj')
      · have hm := (hmargin ((res₂.child j).buyers a') _ hG (fun b'' hb'' => by
          rw [(res₁.child c₀).titles.injective hb'']; exact hE)).1 c₀ ⟨_, rfl⟩
        rw [dF_titles h₁ h₂]
        refine ⟨fun i' hi' => ?_, fun _ => ?_⟩
        · rcases flat_cases i' with ⟨j', hc⟩ | ⟨j', hc⟩ <;> rw [hc] at hi' ⊢
          · exact absurd ⟨b', rfl⟩ (skip_titles_not_mem h₁ hi')
          · have hsum := val_grant₂_add_bank₂ h₂
              (V (buyers ((res₁.child c₀).buyers ((res₂.child j).buyers a')))) b' j'
            change _ + _ + (V (buyers ((res₁.child c₀).buyers ((res₂.child j).buyers a')))).val
              (res₂.child j').bank.toSet ≤ _
            linarith
        · have hle := (V (buyers ((res₁.child c₀).buyers ((res₂.child j).buyers a')))).val_mono
            (grant₂_sub h₂ b')
          linarith
    · rw [dF_of_not_mem _ hbK]
      have hmar := hmargin ((res₂.child j).buyers a') b hG
        (fun b'' hb'' => absurd ⟨b'', hb''⟩ hbK)
      have hK0 := (V (buyers ((res₁.child c₀).buyers ((res₂.child j).buyers a')))).val_nonneg
        (res₁.child c₀).bank.toSet
      refine ⟨fun i' hi' => ?_, fun hnone => ?_⟩
      · rcases flat_cases i' with ⟨j', hc⟩ | ⟨j', hc⟩ <;> rw [hc] at hi' ⊢
        · have h := hmar.1 _ hi'
          linarith
        · exact absurd (range_trans_subset _ _ hi') hbK
      · have h := hmar.2 fun c' => by
          by_cases hc' : c' = c₀
          · rw [hc']; exact hbK
          · obtain ⟨j'', rfl⟩ := exists_skipIdx c₀ hc'
            have := hnone (finSumFinEquiv (Sum.inl j''))
            rwa [flat_child_inl] at this
        linarith

include h₁ h₂ hmargin in
lemma flat_frozen
    (hnull : ∀ a' : Fin (res₁.child c₀).k_sub,
      (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c₀).bank.toSet = 0 →
      (V (buyers ((res₁.child c₀).buyers a'))).val B.toSet = 0)
    (a : Fin k)
    (ha : ∀ i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren,
      a ∉ Set.range ((flattenChildDivision res₁ c₀ res₂).child i).buyers) :
    (V (buyers a)).val B.toSet = 0 ∧
    ∀ b : Fin k, (a, b) ∈ G_div.edges →
      divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) a b ≤
        divScoresOf V buyers preScores (flattenChildDivision res₁ c₀ res₂) a
          (flatMatch res₁ c₀ res₂ a) := by
  obtain ⟨hn₁, hn₂⟩ := (flat_forall res₁ c₀ res₂ (P := fun d => a ∉ Set.range d.buyers)).mp ha
  by_cases haK : a ∈ Set.range (res₁.child c₀).buyers
  · obtain ⟨a', rfl⟩ := haK
    have hfr := h₂.frozen a' fun j h => hn₂ j ((mem_range_trans_apply _ _ _).mpr h)
    have hK0 : (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c₀).bank.toSet = 0 :=
      hfr.1
    refine ⟨hnull a' hK0, fun b hG => ?_⟩
    have hkey := key_bound h₁ h₂ a'
    rw [hK0, add_zero] at hkey
    rw [dF_eq_of_null h₁ h₂ hK0 b]
    by_cases hE : ∃ b', (res₁.child c₀).titles b' = b ∧ (a', b') ∈ (res₁.child c₀).G.edges
    · obtain ⟨b', rfl, hE⟩ := hE
      have hg := hfr.2 b' hE
      rw [d₂_eq h₁ h₂ hE, d₂_eq h₁ h₂ (h₂.perfect a'), ← flatMatch_buyers h₁] at hg
      rw [← dF_eq_of_null h₁ h₂ hK0]
      exact hg
    · push Not at hE
      have hmar := hmargin a' b hG hE
      have hle : divScoresOf V buyers preScores res₁ ((res₁.child c₀).buyers a') b ≤
          divScoresOf V buyers preScores res₁ ((res₁.child c₀).buyers a')
            (res₁.M_div ((res₁.child c₀).buyers a')) := by
        by_cases hex : ∃ c, b ∈ Set.range (res₁.child c).titles
        · obtain ⟨c, hc⟩ := hex
          have h := hmar.1 c hc
          have h0 := (V (buyers ((res₁.child c₀).buyers a'))).val_nonneg
            (res₁.child c).bank.toSet
          rw [hK0] at h
          linarith
        · push Not at hex
          have h := hmar.2 hex
          rw [hK0] at h
          linarith
      linarith
  · have hfr := h₁.frozen a fun c => by
      by_cases hc : c = c₀
      · rw [hc]; exact haK
      · obtain ⟨j, rfl⟩ := exists_skipIdx c₀ hc
        exact hn₁ j
    have hK0 : (V (buyers a)).val (res₁.child c₀).bank.toSet = 0 := by
      have hsub : (res₁.child c₀).bank.toSet ⊆ B.toSet := by
        rw [← h₁.cover]
        exact Set.subset_union_of_subset_right
          (Set.subset_iUnion (fun c => (res₁.child c).bank.toSet) c₀) _
      exact le_antisymm (((V (buyers a)).val_mono hsub).trans_eq hfr.1) ((V (buyers a)).val_nonneg _)
    refine ⟨hfr.1, fun b hG => ?_⟩
    rw [dF_eq_of_null h₁ h₂ hK0, dF_eq_of_null h₁ h₂ hK0, flatMatch_of_not_mem h₁ haK]
    exact hfr.2 b hG

end FlattenValid3

section FlattenMain

variable {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {B : Chart}
  {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}

/-- **Flattened composition theorem** (semantic clauses). If `res₁` is a division of
`(B, G_div, preScores)`, `res₂` a division of its child `c₀`, the buyers of `c₀` who value its bank
at `0` value `B` at `0`, and `res₁` leads the buyers of `c₀` by the value of `c₀`'s bank beyond what
`Valid` asks (`FlatMargin`), then the flattened result satisfies every semantic clause of
`PhysicalDivisionResult.Valid` on `(B, G_div, preScores)`. -/
theorem flattenChildDivision_semValid
    {res₁ : PhysicalDivisionResult k} {c₀ : Fin res₁.numChildren}
    {res₂ : PhysicalDivisionResult (res₁.child c₀).k_sub}
    (h₁ : SemValid V buyers B G_div preScores res₁)
    (h₂ : SemValid V ((res₁.child c₀).buyers.trans buyers) (res₁.child c₀).bank
      (res₁.child c₀).G (res₁.child c₀).scores res₂)
    (hmargin : FlatMargin V buyers G_div preScores res₁ c₀)
    (hnull : ∀ a' : Fin (res₁.child c₀).k_sub,
      (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c₀).bank.toSet = 0 →
      (V (buyers ((res₁.child c₀).buyers a'))).val B.toSet = 0) :
    SemValid V buyers B G_div preScores (flattenChildDivision res₁ c₀ res₂) where
  one_le := by
    show 1 ≤ (res₁.numChildren - 1) + res₂.numChildren
    have := h₂.one_le
    omega
  grants_valid := flat_grants_valid h₁ h₂
  banks_valid := (flat_forall res₁ c₀ res₂ (P := fun d => d.bank.Valid)).mpr
    ⟨fun _ => h₁.banks_valid _, fun j => h₂.banks_valid j⟩
  grants_disj := flat_grants_disj h₁ h₂
  banks_disj := flat_banks_disj h₁ h₂
  grant_bank_disj := flat_grant_bank_disj h₁ h₂
  cover := flat_cover h₁ h₂
  ksub := flat_ksub h₁ h₂
  buyers_disj := flat_buyers_disj h₁ h₂
  titles_disj := flat_titles_disj h₁ h₂
  perfect := flat_perfect h₁ h₂
  match_iff := flat_match_iff h₁ h₂
  M₀_eq := flat_M₀_eq h₁ h₂
  child_edges := flat_child_edges h₁ h₂
  child_pm := flat_child_pm h₁ h₂
  child_vals := flat_child_vals h₁ h₂
  child_scores := flat_child_scores h₁ h₂
  child_entry := flat_child_entry h₁ h₂
  child_closed := flat_child_closed h₁ h₂ hmargin
  cross := flat_cross h₁ h₂ hmargin
  frozen := flat_frozen h₁ h₂ hmargin hnull

/-- **Flattened closed-edge count**: the closed edges of the two divisions add up. -/
theorem flattenChildDivision_edges
    {res₁ : PhysicalDivisionResult k} {c₀ : Fin res₁.numChildren}
    {res₂ : PhysicalDivisionResult (res₁.child c₀).k_sub} {e₁ e₂ : ℕ}
    (he₁ : e₁ + (∑ c : Fin res₁.numChildren, (res₁.child c).G.numEdges) ≤ G_div.numEdges)
    (he₂ : e₂ + (∑ c' : Fin res₂.numChildren, (res₂.child c').G.numEdges) ≤
      (res₁.child c₀).G.numEdges) :
    (e₁ + e₂) + (∑ i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren,
      ((flattenChildDivision res₁ c₀ res₂).child i).G.numEdges) ≤ G_div.numEdges := by
  rw [flat_sum res₁ c₀ res₂ (fun d => d.G.numEdges)]
  rw [sum_skipIdx c₀ (fun c => (res₁.child c).G.numEdges)] at he₁
  have hlift : ∑ j : Fin res₂.numChildren, (liftChild (res₁.child c₀) (res₂.child j)).G.numEdges =
      ∑ j : Fin res₂.numChildren, (res₂.child j).G.numEdges := rfl
  rw [hlift]
  omega

/-- **Largest child after flattening**: the largest child among the children of `res₁` other
than `c₀` and the children of `res₂`. -/
theorem flattenChildDivision_sup (res₁ : PhysicalDivisionResult k) (c₀ : Fin res₁.numChildren)
    (res₂ : PhysicalDivisionResult (res₁.child c₀).k_sub) :
    Finset.univ.sup (fun i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren =>
        ((flattenChildDivision res₁ c₀ res₂).child i).k_sub) =
      max ((Finset.univ.erase c₀).sup (fun c => (res₁.child c).k_sub))
        (Finset.univ.sup (fun c' : Fin res₂.numChildren => (res₂.child c').k_sub)) :=
  flat_sup res₁ c₀ res₂ (fun d => d.k_sub)

/-- **Flattened composition theorem** (all guarantees at once): the semantic clauses, the
closed-edge count `(e₁ + e₂) + ∑ |G_c| ≤ |G_div|`, and the largest child. -/
theorem flattenChildDivision_valid
    {res₁ : PhysicalDivisionResult k} {c₀ : Fin res₁.numChildren}
    {res₂ : PhysicalDivisionResult (res₁.child c₀).k_sub} {e₁ e₂ : ℕ}
    (h₁ : SemValid V buyers B G_div preScores res₁)
    (he₁ : e₁ + (∑ c : Fin res₁.numChildren, (res₁.child c).G.numEdges) ≤ G_div.numEdges)
    (h₂ : SemValid V ((res₁.child c₀).buyers.trans buyers) (res₁.child c₀).bank
      (res₁.child c₀).G (res₁.child c₀).scores res₂)
    (he₂ : e₂ + (∑ c' : Fin res₂.numChildren, (res₂.child c').G.numEdges) ≤
      (res₁.child c₀).G.numEdges)
    (hmargin : FlatMargin V buyers G_div preScores res₁ c₀)
    (hnull : ∀ a' : Fin (res₁.child c₀).k_sub,
      (V (buyers ((res₁.child c₀).buyers a'))).val (res₁.child c₀).bank.toSet = 0 →
      (V (buyers ((res₁.child c₀).buyers a'))).val B.toSet = 0) :
    SemValid V buyers B G_div preScores (flattenChildDivision res₁ c₀ res₂) ∧
    (e₁ + e₂) + (∑ i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren,
      ((flattenChildDivision res₁ c₀ res₂).child i).G.numEdges) ≤ G_div.numEdges ∧
    Finset.univ.sup (fun i : Fin (flattenChildDivision res₁ c₀ res₂).numChildren =>
        ((flattenChildDivision res₁ c₀ res₂).child i).k_sub) =
      max ((Finset.univ.erase c₀).sup (fun c => (res₁.child c).k_sub))
        (Finset.univ.sup (fun c' : Fin res₂.numChildren => (res₂.child c').k_sub)) :=
  ⟨flattenChildDivision_semValid h₁ h₂ hmargin hnull, flattenChildDivision_edges he₁ he₂,
    flattenChildDivision_sup res₁ c₀ res₂⟩

end FlattenMain

end LeanCubic.UpperBound.OracleDivAtoms
