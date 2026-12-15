import LeanCubic.LowerBound.Avoidance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# Combinatorial and Algebraic Core of Sections 2.3 and 2.4

This module formalizes the standalone combinatorial and algebraic core of Sections 2.3 and 2.4
("Recovering the uniform length" and "Two estimates of the same shortfall", pp. 4–6,
lines 158–225) of *Optimal Query Complexity of Exact Envy-Free Cake Cutting*:

1. **Group balance conservation and Eq. (7)** (`lb:valuation`, Section 2.3, lines 165–171):
   evolving cell balances under `GroupSplit` transfers, label-filtered balance sums in terms of
   `chi`, reduction to effective transfers (`label τ.recip ≠ label τ.donor`), and group member
   valuation formula Eq. (7).
2. **Abstract Lemma 2.4** (`lb:color`, Section 2.3, lines 173–179):
   bounding colors adjacent to `G_g \ P_{g-1}` by `2 * k n`, recovering cell-union lengths on
   `P_{g-1}` for uncorrupted colors, tracking color lengths across at most `Q n` splits with at
   most one exceptional effective split, and proving `|L - ℓ| ≤ Q n * z`.
3. **Section 2.4 shortfall estimates and final contradiction** (lines 181–225):
   * Step 2.4a: Group 1 makes at least 2 effective transfers, hence `2 ≤ k n`.
   * Step 2.4b: Decreasing-amount thresholds `0 < H' < H` in a group `1 ≤ i < k n` and retained
     transfer set `T`.
   * Step 2.4c (Lemma 2.5, `lb:sum`): envy-freeness and twin-tie estimate
     `|X - S| ≤ 2 * n * Q * H / D` with `S = ∑_{τ ∈ T} c_τ h_τ`, `c_τ ∈ {1, 2}`.
   * Step 2.4d (Lemma 2.6, `lb:grid`) and final contradiction: grid estimate
     `|X - y| ≤ 2 * n * Q * H / D` for `y ∈ X(P_i)` and contradiction at the chronologically
     last transfer `τ* ∈ T`.
-/

namespace LeanCubic.LowerBound

open scoped BigOperators

/-! ### 1. Group Balance Conservation and Eq. (7) (Section 2.3, lines 165–171) -/

/-- A single cell-split / balance-transfer event within a group:
the cell bearing name `donor` is split, creating a new cell with fresh name `recip`,
length `newLen`, and balance transfer `amount` from `donor` to `recip`. -/
structure GroupSplit where
  donor : ℕ
  recip : ℕ
  amount : ℝ
  newLen : ℝ

/-- Initial zero balance assignment on cell names. -/
def initBal : ℕ → ℝ := fun _ => 0

@[simp]
lemma initBal_apply (c : ℕ) : initBal c = 0 := rfl

namespace GroupSplit

/-- Additive one-step balance update for a split `τ`:
adds `+ τ.amount` at `τ.recip`, `- τ.amount` at `τ.donor`, and leaves all other names unchanged. -/
def stepBal (τ : GroupSplit) (bal : ℕ → ℝ) (c : ℕ) : ℝ :=
  bal c + (if c = τ.recip then τ.amount else 0) - (if c = τ.donor then τ.amount else 0)

/-- Overwrite-form one-step balance update for a valid split `τ` (where `τ.recip` is fresh):
sets `τ.recip` to `τ.amount`, updates `τ.donor` to `bal τ.donor - τ.amount`, and leaves all
other names unchanged. -/
def stepBalFresh (τ : GroupSplit) (bal : ℕ → ℝ) (c : ℕ) : ℝ :=
  if c = τ.recip then τ.amount
  else if c = τ.donor then bal c - τ.amount
  else bal c

@[simp]
lemma stepBal_recip_of_ne (τ : GroupSplit) (bal : ℕ → ℝ) (hne : τ.recip ≠ τ.donor) :
    τ.stepBal bal τ.recip = bal τ.recip + τ.amount := by
  simp [stepBal, hne]

@[simp]
lemma stepBal_donor_of_ne (τ : GroupSplit) (bal : ℕ → ℝ) (hne : τ.recip ≠ τ.donor) :
    τ.stepBal bal τ.donor = bal τ.donor - τ.amount := by
  have hne' : τ.donor ≠ τ.recip := hne.symm
  simp [stepBal, hne']

@[simp]
lemma stepBal_other (τ : GroupSplit) (bal : ℕ → ℝ) {c : ℕ}
    (hr : c ≠ τ.recip) (hd : c ≠ τ.donor) :
    τ.stepBal bal c = bal c := by
  simp [stepBal, hr, hd]

lemma stepBalFresh_eq_stepBal (τ : GroupSplit) (bal : ℕ → ℝ)
    (hne : τ.recip ≠ τ.donor) (hfresh : bal τ.recip = 0) :
    τ.stepBalFresh bal = τ.stepBal bal := by
  funext c
  by_cases hr : c = τ.recip
  · subst hr
    simp [stepBalFresh, stepBal, hne, hfresh]
  · by_cases hd : c = τ.donor
    · subst hd
      simp [stepBalFresh, stepBal, hr]
    · simp [stepBalFresh, stepBal, hr, hd]

/-- Final label `r_τ^+` of the recipient cell name. -/
def rPlus {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit) : Option (Fin n) :=
  label τ.recip

/-- Final label `r_τ^-` of the donor cell name. -/
def rMinus {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit) : Option (Fin n) :=
  label τ.donor

/-- A split `τ` is effective under `label` if its recipient and donor have distinct labels. -/
def isEffective {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit) : Prop :=
  label τ.recip ≠ label τ.donor

instance instDecidableIsEffective {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit) :
    Decidable (τ.isEffective label) :=
  inferInstanceAs (Decidable (label τ.recip ≠ label τ.donor))

/-- Label net-incidence indicator `χ_τ(target) = 1_{target = r_τ^+} - 1_{target = r_τ^-}`. -/
def chi {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit) (target : Option (Fin n)) : ℝ :=
  (if target = label τ.recip then 1 else 0) - (if target = label τ.donor then 1 else 0)

lemma chi_eq_zero_of_not_effective {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit)
    (h : label τ.recip = label τ.donor) (target : Option (Fin n)) :
    τ.chi label target = 0 := by
  simp [chi, h]

lemma chi_eq_zero_of_notMem {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit)
    {target : Option (Fin n)}
    (h : target ∉ ({label τ.recip, label τ.donor} : Finset (Option (Fin n)))) :
    τ.chi label target = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  simp [chi, h.1, h.2]

lemma abs_chi_le_one {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit)
    (target : Option (Fin n)) :
    |τ.chi label target| ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

end GroupSplit

/-- Final balance function obtained by applying `splits` in chronological order to `initBal`. -/
def finalBal (splits : List GroupSplit) : ℕ → ℝ :=
  splits.foldl (fun bal τ => τ.stepBal bal) initBal

/-- Final balance function obtained by applying `stepBalFresh` in chronological order to `initBal`. -/
def finalBalFresh (splits : List GroupSplit) : ℕ → ℝ :=
  splits.foldl (fun bal τ => τ.stepBalFresh bal) initBal

@[simp]
lemma finalBal_nil : finalBal [] = initBal := rfl

@[simp]
lemma finalBal_append_singleton (splits : List GroupSplit) (τ : GroupSplit) :
    finalBal (splits ++ [τ]) = τ.stepBal (finalBal splits) := by
  simp [finalBal]

/-- Active cell names after applying `splits` starting from `initActive`. -/
def activeNamesAfter (initActive : Finset ℕ) (splits : List GroupSplit) : Finset ℕ :=
  splits.foldl (fun act τ => insert τ.recip (insert τ.donor act)) initActive

/-- Validity of a chronological sequence of group splits starting from `active` names:
at each split, `recip ≠ donor` and `recip` is fresh (`recip ∉ active`). -/
inductive ValidGroupSplits : Finset ℕ → List GroupSplit → Prop
  | nil (active : Finset ℕ) : ValidGroupSplits active []
  | cons {active : Finset ℕ} {τ : GroupSplit} {rest : List GroupSplit} :
      τ.recip ≠ τ.donor →
      τ.recip ∉ active →
      ValidGroupSplits (insert τ.recip (insert τ.donor active)) rest →
      ValidGroupSplits active (τ :: rest)

lemma ValidGroupSplits.cons_of_donor_mem {active : Finset ℕ} {τ : GroupSplit}
    {rest : List GroupSplit} (hd : τ.donor ∈ active) (hr : τ.recip ∉ active)
    (hrest : ValidGroupSplits (insert τ.recip active) rest) :
    ValidGroupSplits active (τ :: rest) := by
  have hne : τ.recip ≠ τ.donor := fun heq => hr (heq ▸ hd)
  have hins : insert τ.donor active = active := Finset.insert_eq_of_mem hd
  refine ValidGroupSplits.cons hne hr ?_
  rwa [hins]

lemma ValidGroupSplits.splits_mem_activeNamesAfter {active : Finset ℕ} {splits : List GroupSplit} :
    ∀ τ ∈ splits, τ.donor ∈ activeNamesAfter active splits ∧
      τ.recip ∈ activeNamesAfter active splits := by
  induction splits generalizing active with
  | nil => intro τ hτ; cases hτ
  | cons σ rest ih =>
      intro τ hτ
      simp only [activeNamesAfter, List.foldl_cons]
      have hsub : ∀ {s : Finset ℕ} {l : List GroupSplit}, s ⊆ activeNamesAfter s l := by
        intro s l
        induction l generalizing s with
        | nil => exact Finset.Subset.refl s
        | cons x xs ih_sub =>
            intro c hc
            apply ih_sub
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
               hsub (Finset.mem_insert_self _ _)⟩
      · exact ih τ hmem

private lemma foldl_stepBalFresh_eq_foldl_stepBal
    {active : Finset ℕ} {splits : List GroupSplit} (hv : ValidGroupSplits active splits)
    (bal : ℕ → ℝ) (hzero : ∀ c ∉ active, bal c = 0) :
    splits.foldl (fun b τ => τ.stepBalFresh b) bal =
      splits.foldl (fun b τ => τ.stepBal b) bal := by
  induction hv generalizing bal with
  | nil _ => rfl
  | @cons act τ rest hne hfresh _ ih =>
      simp only [List.foldl_cons]
      rw [τ.stepBalFresh_eq_stepBal bal hne (hzero τ.recip hfresh)]
      refine ih (τ.stepBal bal) ?_
      intro c hc
      simp only [Finset.mem_insert, not_or] at hc
      rw [τ.stepBal_other bal hc.1 hc.2.1]
      exact hzero c hc.2.2

/-- On any valid split sequence, the fresh-overwrite balance update coincides with `finalBal`. -/
lemma finalBalFresh_eq_finalBal {initActive : Finset ℕ} {splits : List GroupSplit}
    (hv : ValidGroupSplits initActive splits) :
    finalBalFresh splits = finalBal splits :=
  foldl_stepBalFresh_eq_foldl_stepBal hv initBal (fun _ _ => rfl)

/-- Sublist of effective splits (`label τ.recip ≠ label τ.donor`). -/
def effectiveSplits {n : ℕ} (label : ℕ → Option (Fin n)) (splits : List GroupSplit) :
    List GroupSplit :=
  splits.filter (fun τ => decide (label τ.recip ≠ label τ.donor))

lemma sum_stepBal_filter_label {n : ℕ} (label : ℕ → Option (Fin n))
    (τ : GroupSplit) (bal : ℕ → ℝ) (active : Finset ℕ)
    (hd : τ.donor ∈ active) (hr : τ.recip ∈ active) (target : Option (Fin n)) :
    (∑ c ∈ active with label c = target, τ.stepBal bal c) =
      (∑ c ∈ active with label c = target, bal c) + τ.amount * τ.chi label target := by
  have hsplit :
      (∑ c ∈ active with label c = target, τ.stepBal bal c) =
        (∑ c ∈ active with label c = target, bal c) +
        (∑ c ∈ active with label c = target, (if c = τ.recip then τ.amount else 0)) -
        (∑ c ∈ active with label c = target, (if c = τ.donor then τ.amount else 0)) := by
    simp only [GroupSplit.stepBal, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hrecip :
      (∑ c ∈ active with label c = target, (if c = τ.recip then τ.amount else 0)) =
        if target = label τ.recip then τ.amount else 0 := by
    by_cases htr : label τ.recip = target
    · rw [Finset.sum_eq_single τ.recip]
      · simp [htr]
      · intro c _ hne; simp [hne]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hr, htr⟩)
    · have htr' : target ≠ label τ.recip := fun h => htr h.symm
      simp only [htr', ↓reduceIte]
      refine Finset.sum_eq_zero ?_
      intro c hc
      rw [Finset.mem_filter] at hc
      by_cases hcr : c = τ.recip
      · subst hcr; exact False.elim (htr hc.2)
      · simp [hcr]
  have hdonor :
      (∑ c ∈ active with label c = target, (if c = τ.donor then τ.amount else 0)) =
        if target = label τ.donor then τ.amount else 0 := by
    by_cases htd : label τ.donor = target
    · rw [Finset.sum_eq_single τ.donor]
      · simp [htd]
      · intro c _ hne; simp [hne]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hd, htd⟩)
    · have htd' : target ≠ label τ.donor := fun h => htd h.symm
      simp only [htd', ↓reduceIte]
      refine Finset.sum_eq_zero ?_
      intro c hc
      rw [Finset.mem_filter] at hc
      by_cases hcd : c = τ.donor
      · subst hcd; exact False.elim (htd hc.2)
      · simp [hcd]
  rw [hsplit, hrecip, hdonor]
  unfold GroupSplit.chi
  split_ifs <;> ring

private lemma sum_foldl_stepBal_filter_label {n : ℕ} (label : ℕ → Option (Fin n))
    (splits : List GroupSplit) (bal : ℕ → ℝ) (active : Finset ℕ)
    (hmem : ∀ τ ∈ splits, τ.donor ∈ active ∧ τ.recip ∈ active)
    (target : Option (Fin n)) :
    (∑ c ∈ active with label c = target,
        splits.foldl (fun b τ => τ.stepBal b) bal c) =
      (∑ c ∈ active with label c = target, bal c) +
        (splits.map (fun τ => τ.amount * τ.chi label target)).sum := by
  induction splits generalizing bal with
  | nil => simp
  | cons τ rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hτ := hmem τ List.mem_cons_self
      have hrest : ∀ σ ∈ rest, σ.donor ∈ active ∧ σ.recip ∈ active :=
        fun σ hσ => hmem σ (List.mem_cons_of_mem τ hσ)
      rw [ih (τ.stepBal bal) hrest, sum_stepBal_filter_label label τ bal active hτ.1 hτ.2 target]
      ring

/-- **Label-filtered balance conservation**: for any `target : Option (Fin n)` and any finite
set `active : Finset ℕ` containing all donor and recipient names of `splits`,
`∑_{c ∈ active, label c = target} finalBal splits c = ∑_{τ ← splits} τ.amount * χ_τ(target)`. -/
lemma sum_finalBal_filter_label {n : ℕ} (label : ℕ → Option (Fin n))
    (splits : List GroupSplit) (active : Finset ℕ)
    (hmem : ∀ τ ∈ splits, τ.donor ∈ active ∧ τ.recip ∈ active)
    (target : Option (Fin n)) :
    (∑ c ∈ active with label c = target, finalBal splits c) =
      (splits.map (fun τ => τ.amount * τ.chi label target)).sum := by
  unfold finalBal
  rw [sum_foldl_stepBal_filter_label label splits initBal active hmem target]
  simp [initBal]

/-- Ineffective transfers (`label τ.recip = label τ.donor`) vanish from the `chi`-weighted sum,
so restricting to `effectiveSplits label splits` preserves the sum. -/
lemma sum_effectiveSplits_eq {n : ℕ} (label : ℕ → Option (Fin n))
    (splits : List GroupSplit) (target : Option (Fin n)) :
    ((effectiveSplits label splits).map (fun τ => τ.amount * τ.chi label target)).sum =
      (splits.map (fun τ => τ.amount * τ.chi label target)).sum := by
  induction splits with
  | nil => simp [effectiveSplits]
  | cons τ rest ih =>
      unfold effectiveSplits at ih ⊢
      rw [List.filter_cons]
      by_cases heff : label τ.recip ≠ label τ.donor
      · have hdec : decide (label τ.recip ≠ label τ.donor) = true := decide_eq_true heff
        rw [hdec]
        simp only [↓reduceIte, List.map_cons, List.sum_cons, ih]
      · have hdec : decide (label τ.recip ≠ label τ.donor) = false := decide_eq_false heff
        push Not at heff
        have hchi : τ.chi label target = 0 := τ.chi_eq_zero_of_not_effective label heff target
        rw [hdec]
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hchi,
          mul_zero, zero_add, ih]

/-- Label-filtered balance sum restricted to **effective** transfers. -/
lemma sum_finalBal_filter_label_eq_effective {n : ℕ} (label : ℕ → Option (Fin n))
    (splits : List GroupSplit) (active : Finset ℕ)
    (hmem : ∀ τ ∈ splits, τ.donor ∈ active ∧ τ.recip ∈ active)
    (target : Option (Fin n)) :
    (∑ c ∈ active with label c = target, finalBal splits c) =
      ((effectiveSplits label splits).map (fun τ => τ.amount * τ.chi label target)).sum := by
  rw [sum_finalBal_filter_label label splits active hmem target,
    sum_effectiveSplits_eq label splits target]

/-- Valid-split version of label-filtered balance conservation (for both `finalBal` and
`finalBalFresh`). -/
lemma sum_validGroupSplits_bal_eq_effective {n : ℕ} (label : ℕ → Option (Fin n))
    {initActive active : Finset ℕ} {splits : List GroupSplit}
    (_hv : ValidGroupSplits initActive splits)
    (hsub : activeNamesAfter initActive splits ⊆ active)
    (target : Option (Fin n)) :
    (∑ c ∈ active with label c = target, finalBal splits c) =
      (splits.map (fun τ => τ.amount * τ.chi label target)).sum ∧
    (∑ c ∈ active with label c = target, finalBal splits c) =
      ((effectiveSplits label splits).map (fun τ => τ.amount * τ.chi label target)).sum := by
  have hmem : ∀ τ ∈ splits, τ.donor ∈ active ∧ τ.recip ∈ active := by
    intro τ hτ
    have h := ValidGroupSplits.splits_mem_activeNamesAfter (active := initActive) τ hτ
    exact ⟨hsub h.1, hsub h.2⟩
  exact ⟨sum_finalBal_filter_label label splits active hmem target,
    sum_finalBal_filter_label_eq_effective label splits active hmem target⟩

/-- Total balance across all active cell names is conserved at `0`. -/
lemma sum_finalBal_eq_zero (splits : List GroupSplit) (active : Finset ℕ)
    (hmem : ∀ τ ∈ splits, τ.donor ∈ active ∧ τ.recip ∈ active) :
    ∑ c ∈ active, finalBal splits c = 0 := by
  have hconst :=
    sum_finalBal_filter_label (n := 0) (fun _ => (none : Option (Fin 0)))
      splits active hmem none
  have hfilt : active.filter (fun _ => (none : Option (Fin 0)) = none) = active :=
    Finset.filter_true_of_mem (fun _ _ => rfl)
  rw [hfilt] at hconst
  rw [hconst]
  refine List.sum_eq_zero ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨τ, _, rfl⟩
  simp [GroupSplit.chi]

/-- **Eq. (7) (`lb:valuation`, Section 2.3, line 169)** on active cell names:
if buyer `a` of sign `σ_a` values each final active cell name `c` at
`cellLen c + σ_a * finalBal splits c`, and piece `A_r` consists of the active cells with
`label c = some r` of total length `pieceLen_r`, then
`val_a(A_r) = pieceLen_r + σ_a * ∑_{τ ← effectiveSplits} τ.amount * χ_τ(some r)`. -/
lemma eq_seven_valuation_on_names {n : ℕ} (label : ℕ → Option (Fin n))
    (splits : List GroupSplit) (active : Finset ℕ)
    (hmem : ∀ τ ∈ splits, τ.donor ∈ active ∧ τ.recip ∈ active)
    (cellLen : ℕ → ℝ) (σ_a : ℝ) (r : Fin n)
    {pieceLen_r val_a_Ar : ℝ}
    (hlen : pieceLen_r = ∑ c ∈ active with label c = some r, cellLen c)
    (hval : val_a_Ar =
      ∑ c ∈ active with label c = some r, (cellLen c + σ_a * finalBal splits c)) :
    val_a_Ar = pieceLen_r +
      σ_a * ((effectiveSplits label splits).map (fun τ => τ.amount * τ.chi label (some r))).sum := by
  rw [hval, Finset.sum_add_distrib, ← hlen, ← Finset.mul_sum,
    sum_finalBal_filter_label_eq_effective label splits active hmem (some r)]

/-- **Eq. (7) (`lb:valuation`, Section 2.3, line 169)** on arbitrary indexed final cells `cells`:
if `cellName : ι → ℕ` is injective on `cells` and `cells.image cellName` contains all donor/recip
names of `splits`, then buyer `a`'s value on `A_r` satisfies Eq. (7). -/
lemma eq_seven_valuation_on_cells {n : ℕ} {ι : Type*} [DecidableEq ι]
    (label : ℕ → Option (Fin n)) (splits : List GroupSplit)
    (cells : Finset ι) (cellName : ι → ℕ)
    (hinj : Set.InjOn cellName (cells : Set ι))
    (hmem : ∀ τ ∈ splits,
      τ.donor ∈ cells.image cellName ∧ τ.recip ∈ cells.image cellName)
    (cellLen : ι → ℝ) (σ_a : ℝ) (r : Fin n)
    {pieceLen_r val_a_Ar : ℝ}
    (hlen : pieceLen_r = ∑ C ∈ cells with label (cellName C) = some r, cellLen C)
    (hval : val_a_Ar =
      ∑ C ∈ cells with label (cellName C) = some r,
        (cellLen C + σ_a * finalBal splits (cellName C))) :
    val_a_Ar = pieceLen_r +
      σ_a * ((effectiveSplits label splits).map (fun τ => τ.amount * τ.chi label (some r))).sum := by
  rw [hval, Finset.sum_add_distrib, ← hlen, ← Finset.mul_sum]
  have himg_filter :
      (cells.image cellName).filter (fun name => label name = some r) =
        (cells.filter (fun C => label (cellName C) = some r)).image cellName := by
    ext name
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨C, hC, rfl⟩, hlab⟩
      exact ⟨C, ⟨hC, hlab⟩, rfl⟩
    · rintro ⟨C, ⟨hC, hlab⟩, rfl⟩
      exact ⟨⟨C, hC, rfl⟩, hlab⟩
  have hinj_sub :
      Set.InjOn cellName ((cells.filter (fun C => label (cellName C) = some r)) : Set ι) :=
    hinj.mono (by intro C hC; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hC)).1)
  have hsum_bal :
      (∑ C ∈ cells with label (cellName C) = some r, finalBal splits (cellName C)) =
        ∑ name ∈ cells.image cellName with label name = some r, finalBal splits name := by
    rw [himg_filter, Finset.sum_image hinj_sub]
  rw [hsum_bal,
    sum_finalBal_filter_label_eq_effective label splits (cells.image cellName) hmem (some r)]

/-! ### 2. Abstract Lemma 2.4 (`lb:color`, Section 2.3, lines 173–179) -/

/-- Sorted list of points of a finite grid `P : Finset ℝ` in increasing order. -/
noncomputable def sortedGridPts (P : Finset ℝ) : List ℝ :=
  open scoped Classical in P.sort (· ≤ ·)

section SortedListHelpers

private lemma list_getD_eq_getElem (l : List ℝ) (d : ℝ) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

private lemma getElem_lt_of_pairwise_lt {l : List ℝ} (hl : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i] < l[j] :=
  List.pairwise_iff_getElem.mp hl i j hi hj hij

private lemma getElem_le_of_pairwise_lt {l : List ℝ} (hl : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i] ≤ l[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (getElem_lt_of_pairwise_lt hl hi hj hlt)

private lemma getElem_lt_iff_of_pairwise_lt {l : List ℝ} (hl : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) :
    l[i] < l[j] ↔ i < j := by
  constructor
  · intro hlt
    by_contra hnot
    have hji : j ≤ i := by omega
    have hle := getElem_le_of_pairwise_lt hl hj hi hji
    linarith
  · exact getElem_lt_of_pairwise_lt hl hi hj

private lemma getElem_eq_iff_of_pairwise_lt {l : List ℝ} (hl : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) :
    l[i] = l[j] ↔ i = j := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := getElem_lt_of_pairwise_lt hl hi hj hlt; linarith
    · have := getElem_lt_of_pairwise_lt hl hj hi hgt; linarith
  · intro h; subst h; rfl

lemma sortedGridPts_length (P : Finset ℝ) :
    (sortedGridPts P).length = P.card := by
  classical
  exact Finset.length_sort (· ≤ ·)

lemma mem_sortedGridPts {P : Finset ℝ} {x : ℝ} :
    x ∈ sortedGridPts P ↔ x ∈ P := by
  classical
  exact Finset.mem_sort (· ≤ ·)

lemma sortedGridPts_pairwise_lt (P : Finset ℝ) :
    (sortedGridPts P).Pairwise (· < ·) := by
  classical
  unfold sortedGridPts
  have hle : (P.sort (· ≤ ·)).Pairwise (· ≤ ·) := P.pairwise_sort (· ≤ ·)
  have hnd : (P.sort (· ≤ ·)).Nodup := P.sort_nodup (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have h1 : (P.sort (· ≤ ·))[i] ≤ (P.sort (· ≤ ·))[j] := hle i j hi hj hij
  have h2 : (P.sort (· ≤ ·))[i] ≠ (P.sort (· ≤ ·))[j] :=
    List.pairwise_iff_getElem.mp hnd i j hi hj hij
  exact lt_of_le_of_ne h1 h2

end SortedListHelpers

/-- The set of initial cell colors adjacent to interior points `ptsG[r] ∉ P_prev` (`1 ≤ r < m`). -/
noncomputable def badInitColors {n m : ℕ} (_hm : 1 ≤ m) (ptsG : List ℝ)
    (hlenG : ptsG.length = m + 1) (P_prev : Finset ℝ)
    (initCol : Fin m → Option (Fin n)) : Finset (Option (Fin n)) :=
  open scoped Classical in
  ((Finset.univ : Finset (Fin (m + 1))).filter
    (fun r => 1 ≤ r.1 ∧ r.1 < m ∧ ptsG[r.1]'(by omega) ∉ P_prev)).biUnion
    (fun r =>
      {initCol ⟨min (r.1 - 1) (m - 1), by omega⟩,
       initCol ⟨min r.1 (m - 1), by omega⟩})

/-- At most `2 * k n` colors are adjacent to interior points of `ptsG` outside `P_prev`. -/
lemma badInitColors_card_le {n m : ℕ} (hm : 1 ≤ m) {ptsG : List ℝ}
    (hlenG : ptsG.length = m + 1) (hG_sorted : ptsG.Pairwise (· < ·))
    {P_prev : Finset ℝ} (hP_diff : (ptsG.toFinset \ P_prev).card ≤ k n)
    (initCol : Fin m → Option (Fin n)) :
    (badInitColors hm ptsG hlenG P_prev initCol).card ≤ 2 * k n := by
  classical
  unfold badInitColors
  set B := (Finset.univ : Finset (Fin (m + 1))).filter
    (fun r => 1 ≤ r.1 ∧ r.1 < m ∧ ptsG[r.1]'(by omega) ∉ P_prev)
  have hB_card : B.card ≤ (ptsG.toFinset \ P_prev).card := by
    refine Finset.card_le_card_of_injOn
      (fun r : Fin (m + 1) => ptsG[r.1]'(by omega)) ?_ ?_
    · intro r hr
      have hr' := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
      rw [Finset.mem_coe, Finset.mem_sdiff, List.mem_toFinset]
      exact ⟨List.getElem_mem (by omega), hr'.2.2⟩
    · intro r₁ _ r₂ _ heq
      apply Fin.ext
      exact (getElem_eq_iff_of_pairwise_lt hG_sorted (by omega) (by omega)).mp heq
  have hbi :
      (B.biUnion (fun r =>
        ({initCol ⟨min (r.1 - 1) (m - 1), by omega⟩,
          initCol ⟨min r.1 (m - 1), by omega⟩} : Finset (Option (Fin n))))).card ≤
      ∑ _r ∈ B, 2 := by
    refine le_trans Finset.card_biUnion_le ?_
    refine Finset.sum_le_sum ?_
    intro r _
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  rw [Finset.sum_const, smul_eq_mul] at hbi
  have hB_le_k : B.card ≤ k n := le_trans hB_card hP_diff
  omega

/-- Total initial length of cells of color `c` on the sorted initial grid `ptsG`. -/
def initColorLen {n m : ℕ} (ptsG : List ℝ) (hlenG : ptsG.length = m + 1)
    (initCol : Fin m → Option (Fin n)) (c : Option (Fin n)) : ℝ :=
  ∑ idx : Fin m with initCol idx = c,
    (ptsG[idx.1 + 1]'(by omega) - ptsG[idx.1]'(by omega))

/-- If `c ∉ badInitColors`, every cell of color `c` in `ptsG` has both endpoints in `P_prev`
(and no points of `P_prev` in its interior), so `initColorLen` equals a sum of consecutive
interval lengths of `ptsP := sortedGridPts P_prev` (indexed over `Fin (ptsP.length - 1)`). -/
lemma exists_fin_subset_prev_grid_of_notMem_badInitColors {n m : ℕ} (hm : 1 ≤ m)
    {ptsG : List ℝ} (hlenG : ptsG.length = m + 1)
    (hG_sorted : ptsG.Pairwise (· < ·))
    (hG_zero : ptsG[0]'(by omega) = 0) (hG_one : ptsG[m]'(by omega) = 1)
    {P_prev : Finset ℝ} (h0P : (0 : ℝ) ∈ P_prev) (h1P : (1 : ℝ) ∈ P_prev)
    (hP_sub : P_prev ⊆ ptsG.toFinset)
    (initCol : Fin m → Option (Fin n)) {c : Option (Fin n)}
    (hc : c ∉ badInitColors hm ptsG hlenG P_prev initCol) :
    ∃ S : Finset (Fin ((sortedGridPts P_prev).length - 1)),
      initColorLen ptsG hlenG initCol c =
        ∑ j ∈ S,
          ((sortedGridPts P_prev)[j.1 + 1]'(by omega) -
           (sortedGridPts P_prev)[j.1]'(by omega)) := by
  classical
  have hP_sorted : (sortedGridPts P_prev).Pairwise (· < ·) := sortedGridPts_pairwise_lt P_prev
  have hlenP_ge2 : 2 ≤ (sortedGridPts P_prev).length := by
    rw [sortedGridPts_length]
    have hsub2 : ({0, 1} : Finset ℝ) ⊆ P_prev := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0P
      · exact h1P
    have hcard2 : ({0, 1} : Finset ℝ).card = 2 := by norm_num
    rw [← hcard2]
    exact Finset.card_le_card hsub2
  have hleft_mem : ∀ idx : Fin m, initCol idx = c → ptsG[idx.1]'(by omega) ∈ P_prev := by
    intro idx hcol
    rcases Nat.eq_zero_or_pos idx.1 with h0 | hpos
    · simp only [h0, hG_zero]; exact h0P
    · by_contra hnot
      apply hc
      unfold badInitColors
      rw [Finset.mem_biUnion]
      refine ⟨⟨idx.1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, idx.2, hnot⟩
      · have hmin : min idx.1 (m - 1) = idx.1 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        right
        rw [← hcol]
        congr 1
        apply Fin.ext
        exact hmin.symm
  have hright_mem : ∀ idx : Fin m, initCol idx = c → ptsG[idx.1 + 1]'(by omega) ∈ P_prev := by
    intro idx hcol
    by_cases hlast : idx.1 + 1 = m
    · simp only [hlast, hG_one]; exact h1P
    · by_contra hnot
      apply hc
      unfold badInitColors
      rw [Finset.mem_biUnion]
      refine ⟨⟨idx.1 + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega, hnot⟩
      · have hmin : min ((idx.1 + 1) - 1) (m - 1) = idx.1 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        left
        rw [← hcol]
        congr 1
        apply Fin.ext
        exact hmin.symm
  set C := (Finset.univ : Finset (Fin m)).filter (fun idx => initCol idx = c)
  have hex_j : ∀ idx ∈ C,
      ∃ j : Fin ((sortedGridPts P_prev).length - 1),
        (sortedGridPts P_prev)[j.1]'(by omega) = ptsG[idx.1]'(by omega) ∧
        (sortedGridPts P_prev)[j.1 + 1]'(by omega) = ptsG[idx.1 + 1]'(by omega) := by
    intro idx hidx
    have hcol : initCol idx = c := (Finset.mem_filter.mp hidx).2
    have hlP : ptsG[idx.1]'(by omega) ∈ sortedGridPts P_prev :=
      mem_sortedGridPts.mpr (hleft_mem idx hcol)
    have hrP : ptsG[idx.1 + 1]'(by omega) ∈ sortedGridPts P_prev :=
      mem_sortedGridPts.mpr (hright_mem idx hcol)
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hlP
    obtain ⟨j', hj'_lt, hj'_eq⟩ := List.mem_iff_getElem.mp hrP
    have hG_step : ptsG[idx.1]'(by omega) < ptsG[idx.1 + 1]'(by omega) :=
      getElem_lt_of_pairwise_lt hG_sorted (by omega) (by omega) (by omega)
    have hjj'_val : (sortedGridPts P_prev)[j] < (sortedGridPts P_prev)[j'] := by linarith
    have hjj' : j < j' :=
      (getElem_lt_iff_of_pairwise_lt hP_sorted hj_lt hj'_lt).mp hjj'_val
    have hj_plus1_lt : j + 1 < (sortedGridPts P_prev).length := by omega
    have hP_in_G : (sortedGridPts P_prev)[j + 1]'hj_plus1_lt ∈ ptsG := by
      rw [← List.mem_toFinset]
      exact hP_sub (mem_sortedGridPts.mp (List.getElem_mem hj_plus1_lt))
    obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hP_in_G
    have hP_step : (sortedGridPts P_prev)[j] < (sortedGridPts P_prev)[j + 1] :=
      getElem_lt_of_pairwise_lt hP_sorted hj_lt hj_plus1_lt (by omega)
    have hidx_r_val : ptsG[idx.1]'(by omega) < ptsG[r] := by linarith
    have hidx_r : idx.1 < r :=
      (getElem_lt_iff_of_pairwise_lt hG_sorted (by omega) hr_lt).mp hidx_r_val
    have hidx1_le_r : idx.1 + 1 ≤ r := by omega
    have hG_le : ptsG[idx.1 + 1]'(by omega) ≤ ptsG[r] :=
      getElem_le_of_pairwise_lt hG_sorted (by omega) hr_lt hidx1_le_r
    have hj'_le_j1 : j' ≤ j + 1 := by
      by_contra hnot
      have hlt : j + 1 < j' := by omega
      have hP_lt := getElem_lt_of_pairwise_lt hP_sorted hj_plus1_lt hj'_lt hlt
      linarith
    have hj'_eq_j1 : j' = j + 1 := by omega
    refine ⟨⟨j, by omega⟩, hj_eq, ?_⟩
    simpa [hj'_eq_j1] using hj'_eq
  let φ : {idx // idx ∈ C} → Fin ((sortedGridPts P_prev).length - 1) :=
    fun x => (hex_j x.1 x.2).choose
  have hφ_spec : ∀ x : {idx // idx ∈ C},
      (sortedGridPts P_prev)[(φ x).1]'(by omega) = ptsG[x.1.1]'(by omega) ∧
      (sortedGridPts P_prev)[(φ x).1 + 1]'(by omega) = ptsG[x.1.1 + 1]'(by omega) :=
    fun x => (hex_j x.1 x.2).choose_spec
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ heq
    ext1
    apply Fin.ext
    have h1 := (hφ_spec x₁).1
    have h2 := (hφ_spec x₂).1
    simp only [heq] at h1
    have hG_eq : ptsG[x₁.1.1]'(by omega) = ptsG[x₂.1.1]'(by omega) := h1.symm.trans h2
    exact (getElem_eq_iff_of_pairwise_lt hG_sorted (by omega) (by omega)).mp hG_eq
  refine ⟨C.attach.image φ, ?_⟩
  rw [Finset.sum_image (fun x _ y _ h => hφ_inj h)]
  unfold initColorLen
  rw [← Finset.sum_attach C]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [(hφ_spec x).1, (hφ_spec x).2]

/-- Range-subset form (`S ⊆ Finset.range ((sortedGridPts P_prev).length - 1)`) of
`exists_fin_subset_prev_grid_of_notMem_badInitColors`. -/
lemma exists_range_subset_prev_grid_of_notMem_badInitColors {n m : ℕ} (hm : 1 ≤ m)
    {ptsG : List ℝ} (hlenG : ptsG.length = m + 1)
    (hG_sorted : ptsG.Pairwise (· < ·))
    (hG_zero : ptsG[0]'(by omega) = 0) (hG_one : ptsG[m]'(by omega) = 1)
    {P_prev : Finset ℝ} (h0P : (0 : ℝ) ∈ P_prev) (h1P : (1 : ℝ) ∈ P_prev)
    (hP_sub : P_prev ⊆ ptsG.toFinset)
    (initCol : Fin m → Option (Fin n)) {c : Option (Fin n)}
    (hc : c ∉ badInitColors hm ptsG hlenG P_prev initCol) :
    ∃ S ⊆ Finset.range ((sortedGridPts P_prev).length - 1),
      initColorLen ptsG hlenG initCol c =
        ∑ j ∈ S,
          ((sortedGridPts P_prev).getD (j + 1) 0 -
           (sortedGridPts P_prev).getD j 0) := by
  obtain ⟨S_fin, hS_fin⟩ :=
    exists_fin_subset_prev_grid_of_notMem_badInitColors hm hlenG hG_sorted hG_zero hG_one
      h0P h1P hP_sub initCol hc
  refine ⟨S_fin.image Fin.val, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨jf, _, rfl⟩
    exact Finset.mem_range.mpr jf.2
  · rw [Finset.sum_image (fun a _ b _ h => Fin.ext h), hS_fin]
    refine Finset.sum_congr rfl ?_
    intro jf _
    have hlt1 : jf.1 + 1 < (sortedGridPts P_prev).length := by have := jf.2; omega
    have hlt0 : jf.1 < (sortedGridPts P_prev).length := by have := jf.2; omega
    rw [list_getD_eq_getElem _ 0 hlt1, list_getD_eq_getElem _ 0 hlt0]

/-! #### Evolution of `colorLen` across splits and proof of Lemma 2.4 -/

namespace GroupSplit

/-- One-step evolution of total cell length of color `c` under split `τ`:
replacing a cell of color `label τ.donor` and length `d` by a cell of color `label τ.recip`
of length `τ.newLen` and a cell of color `label τ.donor` of length `d - τ.newLen` changes
`colLen c` by `τ.newLen * τ.chi label c`. -/
def stepColorLen {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit)
    (colLen : Option (Fin n) → ℝ) (c : Option (Fin n)) : ℝ :=
  colLen c + τ.newLen * τ.chi label c

/-- Equivalence between explicit cell replacement (removing length `d` from `label τ.donor`,
adding `τ.newLen` to `label τ.recip` and `d - τ.newLen` to `label τ.donor`) and `stepColorLen`. -/
lemma stepColorLen_eq_replace {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit)
    (colLen : Option (Fin n) → ℝ) (d : ℝ) (c : Option (Fin n)) :
    colLen c - (if c = label τ.donor then d else 0)
      + (if c = label τ.recip then τ.newLen else 0)
      + (if c = label τ.donor then d - τ.newLen else 0) =
    τ.stepColorLen label colLen c := by
  unfold stepColorLen chi
  split_ifs <;> ring

/-- If `label τ.recip = label τ.donor` (ineffective split), `colorLen c` is unchanged for all `c`. -/
lemma stepColorLen_of_not_effective {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit)
    (colLen : Option (Fin n) → ℝ) (h : label τ.recip = label τ.donor)
    (c : Option (Fin n)) :
    τ.stepColorLen label colLen c = colLen c := by
  simp [stepColorLen, τ.chi_eq_zero_of_not_effective label h c]

/-- If `c ∉ {label τ.recip, label τ.donor}`, `colorLen c` is unchanged. -/
lemma stepColorLen_of_notMem {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit)
    (colLen : Option (Fin n) → ℝ) {c : Option (Fin n)}
    (hc : c ∉ ({label τ.recip, label τ.donor} : Finset (Option (Fin n)))) :
    τ.stepColorLen label colLen c = colLen c := by
  simp [stepColorLen, τ.chi_eq_zero_of_notMem label hc]

/-- For every split with `0 ≤ τ.newLen` (`0 ≤ τ.newLen ≤ d`), `|colorLen' c - colorLen c| ≤ τ.newLen`. -/
lemma abs_stepColorLen_sub_le {n : ℕ} (label : ℕ → Option (Fin n)) (τ : GroupSplit)
    (colLen : Option (Fin n) → ℝ) (h0 : 0 ≤ τ.newLen) (c : Option (Fin n)) :
    |τ.stepColorLen label colLen c - colLen c| ≤ τ.newLen := by
  unfold stepColorLen
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg h0]
  calc τ.newLen * |τ.chi label c| ≤ τ.newLen * 1 :=
        mul_le_mul_of_nonneg_left (τ.abs_chi_le_one label c) h0
    _ = τ.newLen := mul_one _

end GroupSplit

/-- Final color-length function after applying `splits` in chronological order to `initColLen`. -/
def finalColorLen {n : ℕ} (label : ℕ → Option (Fin n))
    (initColLen : Option (Fin n) → ℝ) (splits : List GroupSplit) : Option (Fin n) → ℝ :=
  splits.foldl (fun colLen τ => τ.stepColorLen label colLen) initColLen

@[simp]
lemma finalColorLen_nil {n : ℕ} (label : ℕ → Option (Fin n))
    (initColLen : Option (Fin n) → ℝ) :
    finalColorLen label initColLen [] = initColLen := rfl

@[simp]
lemma finalColorLen_append_singleton {n : ℕ} (label : ℕ → Option (Fin n))
    (initColLen : Option (Fin n) → ℝ) (splits : List GroupSplit) (τ : GroupSplit) :
    finalColorLen label initColLen (splits ++ [τ]) =
      τ.stepColorLen label (finalColorLen label initColLen splits) := by
  simp [finalColorLen]

private lemma abs_finalColorLen_sub_le_of_step_bound {n : ℕ}
    (label : ℕ → Option (Fin n)) (splits : List GroupSplit)
    (colLen : Option (Fin n) → ℝ) (c : Option (Fin n)) {z : ℝ} (_hz : 0 ≤ z)
    (hstep : ∀ τ ∈ splits, ∀ cl : Option (Fin n) → ℝ,
      |τ.stepColorLen label cl c - cl c| ≤ z) :
    |finalColorLen label colLen splits c - colLen c| ≤ (splits.length : ℝ) * z := by
  induction splits generalizing colLen with
  | nil => simp
  | cons τ rest ih =>
      have hfold :
          finalColorLen label colLen (τ :: rest) c =
            finalColorLen label (τ.stepColorLen label colLen) rest c := rfl
      rw [hfold, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 : |finalColorLen label (τ.stepColorLen label colLen) rest c -
          τ.stepColorLen label colLen c| ≤ (rest.length : ℝ) * z :=
        ih (τ.stepColorLen label colLen)
          (fun σ hσ cl => hstep σ (List.mem_cons_of_mem τ hσ) cl)
      have h2 : |τ.stepColorLen label colLen c - colLen c| ≤ z :=
        hstep τ List.mem_cons_self colLen
      have htri :
          |finalColorLen label (τ.stepColorLen label colLen) rest c - colLen c| ≤
            |finalColorLen label (τ.stepColorLen label colLen) rest c -
              τ.stepColorLen label colLen c| +
            |τ.stepColorLen label colLen c - colLen c| := by
        simpa [sub_add_sub_cancel] using
          abs_add_le
            (finalColorLen label (τ.stepColorLen label colLen) rest c -
              τ.stepColorLen label colLen c)
            (τ.stepColorLen label colLen c - colLen c)
      have hring : ((rest.length : ℝ) + 1) * z = (rest.length : ℝ) * z + z := by ring
      linarith

private lemma excColors_card_le_two {n : ℕ} (label : ℕ → Option (Fin n))
    (badSplits : List GroupSplit) (hlen : badSplits.length ≤ 1) :
    (badSplits.foldr (fun τ acc => insert (label τ.recip) (insert (label τ.donor) acc))
      (∅ : Finset (Option (Fin n)))).card ≤ 2 := by
  cases badSplits with
  | nil => simp
  | cons τ rest =>
      cases rest with
      | nil =>
          simp only [List.foldr]
          exact le_trans (Finset.card_insert_le _ _) (by simp)
      | cons σ tail =>
          simp only [List.length_cons] at hlen
          omega

private lemma mem_excColors_of_mem {n : ℕ} (label : ℕ → Option (Fin n))
    (l : List GroupSplit) {τ : GroupSplit} (hτ : τ ∈ l) :
    label τ.recip ∈
      l.foldr (fun σ acc => insert (label σ.recip) (insert (label σ.donor) acc))
        (∅ : Finset (Option (Fin n))) ∧
    label τ.donor ∈
      l.foldr (fun σ acc => insert (label σ.recip) (insert (label σ.donor) acc))
        (∅ : Finset (Option (Fin n))) := by
  induction l with
  | nil => cases hτ
  | cons σ rest ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact ⟨Finset.mem_insert_self _ _,
               Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · obtain ⟨h1, h2⟩ := ih hmem
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1),
               Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2)⟩

/-- **Abstract Lemma 2.4 (`lb:color`, Section 2.3, lines 173–179)** (`Fin`-indexed subset form):
if `10 ≤ n`, `6 * k n ≤ U.card`, every `u ∈ U` has final color length `L`, and all but at most
one effective split in `splits` (`splits.length ≤ Q n`) have `τ.newLen ≤ z` (`0 ≤ z`), then
there exist `u ∈ U` and a subset `S : Finset (Fin ((sortedGridPts P_prev).length - 1))` of cells
of `sortedGridPts P_prev` whose lengths sum to `ℓ` with `|L - ℓ| ≤ Q n * z`. -/
lemma lemma_2_4_color_fin {n m : ℕ} (hn : 10 ≤ n) (hm : 1 ≤ m)
    {ptsG : List ℝ} (hlenG : ptsG.length = m + 1)
    (hG_sorted : ptsG.Pairwise (· < ·))
    (hG_zero : ptsG[0]'(by omega) = 0) (hG_one : ptsG[m]'(by omega) = 1)
    {P_prev : Finset ℝ} (h0P : (0 : ℝ) ∈ P_prev) (h1P : (1 : ℝ) ∈ P_prev)
    (hP_sub : P_prev ⊆ ptsG.toFinset)
    (hP_diff : (ptsG.toFinset \ P_prev).card ≤ k n)
    (initCol : Fin m → Option (Fin n))
    (label : ℕ → Option (Fin n))
    {splits : List GroupSplit} (hsplits_len : splits.length ≤ Q n)
    (hnewLen_nn : ∀ τ ∈ splits, 0 ≤ τ.newLen)
    {U : Finset (Fin n)} (hU : 6 * k n ≤ U.card)
    {L z : ℝ} (hz : 0 ≤ z)
    (hfinal_U : ∀ u ∈ U,
      finalColorLen label (initColorLen ptsG hlenG initCol) splits (some u) = L)
    (hexc : ((effectiveSplits label splits).filter (fun τ => decide (z < τ.newLen))).length ≤ 1) :
    ∃ u ∈ U, ∃ S : Finset (Fin ((sortedGridPts P_prev).length - 1)),
      |L - ∑ j ∈ S,
        ((sortedGridPts P_prev)[j.1 + 1]'(by omega) -
         (sortedGridPts P_prev)[j.1]'(by omega))| ≤
        (Q n : ℝ) * z := by
  classical
  set badInit := badInitColors hm ptsG hlenG P_prev initCol
  set badSplits := (effectiveSplits label splits).filter (fun τ => decide (z < τ.newLen))
  set excCols : Finset (Option (Fin n)) :=
    badSplits.foldr (fun τ acc => insert (label τ.recip) (insert (label τ.donor) acc)) ∅
  set forbidden : Finset (Option (Fin n)) := badInit ∪ excCols
  have hbadInit_card : badInit.card ≤ 2 * k n :=
    badInitColors_card_le hm hlenG hG_sorted hP_diff initCol
  have hexc_card : excCols.card ≤ 2 := excColors_card_le_two label badSplits hexc
  have hforb_card : forbidden.card < U.card := by
    have h1 : forbidden.card ≤ badInit.card + excCols.card := Finset.card_union_le _ _
    have h2 : 2 * k n + 2 < 6 * k n := two_mul_k_add_two_lt_six_mul_k hn
    omega
  have hU_img_card : (U.image Option.some).card = U.card :=
    Finset.card_image_of_injective U (Option.some_injective (Fin n))
  have hcard_lt : forbidden.card < (U.image Option.some).card := by
    rwa [hU_img_card]
  obtain ⟨c, hc_mem, hc_not_forb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hc_mem
  have hu_not_badInit : some u ∉ badInit :=
    fun h => hc_not_forb (Finset.mem_union_left _ h)
  have hu_not_exc : some u ∉ excCols :=
    fun h => hc_not_forb (Finset.mem_union_right _ h)
  obtain ⟨S, hS_eq⟩ :=
    exists_fin_subset_prev_grid_of_notMem_badInitColors hm hlenG hG_sorted hG_zero hG_one
      h0P h1P hP_sub initCol hu_not_badInit
  have hstep : ∀ τ ∈ splits, ∀ cl : Option (Fin n) → ℝ,
      |τ.stepColorLen label cl (some u) - cl (some u)| ≤ z := by
    intro τ hτ cl
    by_cases heff : label τ.recip ≠ label τ.donor
    · by_cases hgt : z < τ.newLen
      · have hτ_bad : τ ∈ badSplits := by
          simp only [badSplits, effectiveSplits, List.mem_filter, decide_eq_true_eq]
          exact ⟨⟨hτ, heff⟩, hgt⟩
        have hcols := mem_excColors_of_mem label badSplits hτ_bad
        have hnotMem : some u ∉ ({label τ.recip, label τ.donor} : Finset (Option (Fin n))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hu_not_exc (h ▸ hcols.1), fun h => hu_not_exc (h ▸ hcols.2)⟩
        rw [τ.stepColorLen_of_notMem label cl hnotMem, sub_self, abs_zero]
        exact hz
      · push Not at hgt
        exact le_trans (τ.abs_stepColorLen_sub_le label cl (hnewLen_nn τ hτ) (some u)) hgt
    · push Not at heff
      rw [τ.stepColorLen_of_not_effective label cl heff (some u), sub_self, abs_zero]
      exact hz
  have hdiff :=
    abs_finalColorLen_sub_le_of_step_bound label splits
      (initColorLen ptsG hlenG initCol) (some u) hz hstep
  rw [hfinal_U u huU, hS_eq] at hdiff
  refine ⟨u, huU, S, le_trans hdiff ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsplits_len) hz

/-- **Abstract Lemma 2.4 (`lb:color`, Section 2.3, lines 173–179)** (`Finset.range`-subset form):
gives `u ∈ U` and `S ⊆ Finset.range ((sortedGridPts P_prev).length - 1)` such that
`|L - ℓ| ≤ Q n * z`. -/
lemma lemma_2_4_color {n m : ℕ} (hn : 10 ≤ n) (hm : 1 ≤ m)
    {ptsG : List ℝ} (hlenG : ptsG.length = m + 1)
    (hG_sorted : ptsG.Pairwise (· < ·))
    (hG_zero : ptsG[0]'(by omega) = 0) (hG_one : ptsG[m]'(by omega) = 1)
    {P_prev : Finset ℝ} (h0P : (0 : ℝ) ∈ P_prev) (h1P : (1 : ℝ) ∈ P_prev)
    (hP_sub : P_prev ⊆ ptsG.toFinset)
    (hP_diff : (ptsG.toFinset \ P_prev).card ≤ k n)
    (initCol : Fin m → Option (Fin n))
    (label : ℕ → Option (Fin n))
    {splits : List GroupSplit} (hsplits_len : splits.length ≤ Q n)
    (hnewLen_nn : ∀ τ ∈ splits, 0 ≤ τ.newLen)
    {U : Finset (Fin n)} (hU : 6 * k n ≤ U.card)
    {L z : ℝ} (hz : 0 ≤ z)
    (hfinal_U : ∀ u ∈ U,
      finalColorLen label (initColorLen ptsG hlenG initCol) splits (some u) = L)
    (hexc : ((effectiveSplits label splits).filter (fun τ => decide (z < τ.newLen))).length ≤ 1) :
    ∃ u ∈ U, ∃ S ⊆ Finset.range ((sortedGridPts P_prev).length - 1),
      |L - ∑ j ∈ S,
        ((sortedGridPts P_prev).getD (j + 1) 0 -
         (sortedGridPts P_prev).getD j 0)| ≤
        (Q n : ℝ) * z := by
  obtain ⟨u, huU, S_fin, hS_fin⟩ :=
    lemma_2_4_color_fin hn hm hlenG hG_sorted hG_zero hG_one h0P h1P hP_sub hP_diff
      initCol label hsplits_len hnewLen_nn hU hz hfinal_U hexc
  refine ⟨u, huU, S_fin.image Fin.val, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨jf, _, rfl⟩
    exact Finset.mem_range.mpr jf.2
  · have hsum_eq :
        (∑ j ∈ S_fin.image Fin.val,
          ((sortedGridPts P_prev).getD (j + 1) 0 -
           (sortedGridPts P_prev).getD j 0)) =
        ∑ jf ∈ S_fin,
          ((sortedGridPts P_prev)[jf.1 + 1]'(by have := jf.2; omega) -
           (sortedGridPts P_prev)[jf.1]'(by have := jf.2; omega)) := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
      refine Finset.sum_congr rfl ?_
      intro jf _
      have hlt1 : jf.1 + 1 < (sortedGridPts P_prev).length := by have := jf.2; omega
      have hlt0 : jf.1 < (sortedGridPts P_prev).length := by have := jf.2; omega
      rw [list_getD_eq_getElem _ 0 hlt1, list_getD_eq_getElem _ 0 hlt0]
    rwa [hsum_eq]

/-! ### 3. Section 2.4 Shortfall Estimates and Final Contradiction (lines 181–225) -/

/-- Record of a single global balance transfer `τ` occurring during a run of at most `Q n`
prefix queries. -/
structure GlobalTransfer (n : ℕ) where
  /-- 1-indexed query step (`1 ≤ time ≤ Q n`) at which the transfer occurred. -/
  time : ℕ
  /-- 1-indexed group (`1 ≤ group < k n`) in which the transfer occurred. -/
  group : ℕ
  /-- Positive balance transfer amount `h_τ > 0`. -/
  amount : ℝ
  /-- Length `|J|` of the newly created cell (`0 ≤ newLen ≤ 2 * amount / α n group`). -/
  newLen : ℝ
  /-- Final label `r_τ^+` of the recipient cell name (`some r` or `none` for `*`). -/
  rPlus : Option (Fin n)
  /-- Final label `r_τ^-` of the donor cell name (`some r` or `none` for `*`). -/
  rMinus : Option (Fin n)

namespace GlobalTransfer

/-- A global transfer `τ` is effective if `τ.rPlus ≠ τ.rMinus`. -/
def isEffective {n : ℕ} (τ : GlobalTransfer n) : Prop :=
  τ.rPlus ≠ τ.rMinus

instance instDecidableIsEffective {n : ℕ} (τ : GlobalTransfer n) :
    Decidable τ.isEffective :=
  inferInstanceAs (Decidable (τ.rPlus ≠ τ.rMinus))

/-- Label net-incidence indicator `χ_τ(target) = 1_{target = r_τ^+} - 1_{target = r_τ^-}`. -/
def chi {n : ℕ} (τ : GlobalTransfer n) (target : Option (Fin n)) : ℝ :=
  (if target = τ.rPlus then 1 else 0) - (if target = τ.rMinus then 1 else 0)

lemma abs_chi_le_one {n : ℕ} (τ : GlobalTransfer n) (target : Option (Fin n)) :
    |τ.chi target| ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

lemma chi_eq_zero_of_ne {n : ℕ} (τ : GlobalTransfer n) {target : Option (Fin n)}
    (hp : target ≠ τ.rPlus) (hm : target ≠ τ.rMinus) :
    τ.chi target = 0 := by
  simp [chi, hp, hm]

lemma chi_eq_one_of_eq_rPlus {n : ℕ} (τ : GlobalTransfer n) {target : Option (Fin n)}
    (hp : target = τ.rPlus) (hm : target ≠ τ.rMinus) :
    τ.chi target = 1 := by
  have hne : τ.rPlus ≠ τ.rMinus := hp ▸ hm
  simp only [chi, hp, ↓reduceIte, hne, sub_zero]

lemma chi_eq_neg_one_of_eq_rMinus {n : ℕ} (τ : GlobalTransfer n) {target : Option (Fin n)}
    (hp : target ≠ τ.rPlus) (hm : target = τ.rMinus) :
    τ.chi target = -1 := by
  have hne : τ.rMinus ≠ τ.rPlus := hm ▸ hp
  simp only [chi, hm, ↓reduceIte, hne, zero_sub]

/-- The set of buyers holding either endpoint (`rPlus` or `rMinus`) of `τ`. -/
def holders {n : ℕ} (τ : GlobalTransfer n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun a => some a = τ.rPlus ∨ some a = τ.rMinus)

lemma mem_holders_iff {n : ℕ} (τ : GlobalTransfer n) (a : Fin n) :
    a ∈ τ.holders ↔ some a = τ.rPlus ∨ some a = τ.rMinus := by
  simp [holders]

lemma holders_card_one_or_two {n : ℕ} (τ : GlobalTransfer n) (heff : τ.rPlus ≠ τ.rMinus) :
    τ.holders.card = 1 ∨ τ.holders.card = 2 := by
  cases hp : τ.rPlus with
  | none =>
      cases hm : τ.rMinus with
      | none => exact False.elim (heff (hp.trans hm.symm))
      | some r₂ =>
          left
          have hEq : τ.holders = {r₂} := by
            ext a
            simp [holders, hp, hm]
          rw [hEq, Finset.card_singleton]
  | some r₁ =>
      cases hm : τ.rMinus with
      | none =>
          left
          have hEq : τ.holders = {r₁} := by
            ext a
            simp [holders, hp, hm]
          rw [hEq, Finset.card_singleton]
      | some r₂ =>
          right
          have hne : r₁ ≠ r₂ := by
            intro h
            apply heff
            rw [hp, hm, h]
          have hEq : τ.holders = {r₁, r₂} := by
            ext a
            simp [holders, hp, hm]
          rw [hEq, Finset.card_pair hne]

end GlobalTransfer

/-- Global transfer system across a run of at most `Q n` prefix queries, equipped with the
Section 2.2 log-interval avoidance witnesses (`Avoidance.lean`). -/
structure GlobalTransferSystem (n : ℕ) where
  /-- Finite set of all transfers occurring during the run. -/
  transfers : Finset (GlobalTransfer n)
  /-- Every transfer occurs at a query step `1 ≤ time ≤ Q n`. -/
  time_bounds : ∀ τ ∈ transfers, 1 ≤ τ.time ∧ τ.time ≤ Q n
  /-- At most one transfer occurs at each query step (`time` is injective on `transfers`). -/
  time_inj : Set.InjOn GlobalTransfer.time (transfers : Set (GlobalTransfer n))
  /-- Every transfer occurs in some group `1 ≤ group < k n` (group `k n` is selected after
  query `Q n` and makes 0 transfers). -/
  group_bounds : ∀ τ ∈ transfers, 1 ≤ τ.group ∧ τ.group < k n
  /-- Every transfer in group `g` occurs strictly after block `g` (`g * (k n)^2 < time`). -/
  time_gt_block : ∀ τ ∈ transfers, τ.group * (k n) ^ 2 < τ.time
  /-- Eq. (5) cell-length bounds `0 ≤ newLen ≤ 2 * amount / α n group`. -/
  newLen_nonneg : ∀ τ ∈ transfers, 0 ≤ τ.newLen
  newLen_le : ∀ τ ∈ transfers, τ.newLen ≤ 2 * τ.amount / α n τ.group
  /-- Positive scale `s_τ > 0` at transfer `τ`. -/
  scale : GlobalTransfer n → ℝ
  scale_pos : ∀ τ ∈ transfers, 0 < scale τ
  /-- Grid target set `X(P)` strictly before transfer `τ`. -/
  X_before : GlobalTransfer n → Finset ℝ
  X_before_card : ∀ τ ∈ transfers, (X_before τ).card ≤ 2 ^ (Q n + 1)
  /-- List of earlier transfer amounts strictly before transfer `τ`. -/
  amounts_before : GlobalTransfer n → List ℝ
  amounts_before_len : ∀ τ ∈ transfers, (amounts_before τ).length ≤ Q n
  amounts_before_mem : ∀ τ ∈ transfers, ∀ τ' ∈ transfers,
    τ'.time < τ.time → τ'.amount ∈ amounts_before τ
  /-- Each transfer amount is selected by `chooseTransfer` avoiding `distanceSet`. -/
  amount_eq : ∀ τ ∈ transfers,
    τ.amount = chooseTransfer n τ.group (scale τ)
      (distanceSet (X_before τ) (amounts_before τ))

namespace GlobalTransferSystem

/-- The subset `E` of all effective global transfers (`rPlus ≠ rMinus`). -/
def effectiveTransfers {n : ℕ} (sys : GlobalTransferSystem n) : Finset (GlobalTransfer n) :=
  sys.transfers.filter (fun τ => decide (τ.rPlus ≠ τ.rMinus))

lemma effectiveTransfers_subset {n : ℕ} (sys : GlobalTransferSystem n) :
    sys.effectiveTransfers ⊆ sys.transfers :=
  Finset.filter_subset _ _

lemma transfers_card_le_Q {n : ℕ} (sys : GlobalTransferSystem n) :
    sys.transfers.card ≤ Q n := by
  have hcard : sys.transfers.card ≤ (Finset.Icc 1 (Q n)).card := by
    refine Finset.card_le_card_of_injOn GlobalTransfer.time ?_ sys.time_inj
    intro τ hτ
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact sys.time_bounds τ (Finset.mem_coe.mp hτ)
  rw [Nat.card_Icc] at hcard
  omega

lemma effectiveTransfers_card_le_Q {n : ℕ} (sys : GlobalTransferSystem n) :
    sys.effectiveTransfers.card ≤ Q n :=
  le_trans (Finset.card_le_card sys.effectiveTransfers_subset) sys.transfers_card_le_Q

lemma amount_pos {n : ℕ} (sys : GlobalTransferSystem n) (hn : 10 ≤ n)
    {τ : GlobalTransfer n} (hτ : τ ∈ sys.transfers) :
    0 < τ.amount := by
  rw [sys.amount_eq τ hτ]
  exact chooseTransfer_pos hn τ.group (sys.scale_pos τ hτ) _

/-- Any two distinct transfers in `sys.transfers` differ in ratio by more than `D n`. -/
lemma ratio_gt_D {n : ℕ} (sys : GlobalTransferSystem n) (hn : 10 ≤ n)
    {τ₁ τ₂ : GlobalTransfer n} (h₁ : τ₁ ∈ sys.transfers) (h₂ : τ₂ ∈ sys.transfers)
    (hne : τ₁ ≠ τ₂) :
    D n < τ₁.amount / τ₂.amount ∨ D n < τ₂.amount / τ₁.amount := by
  have htime_ne : τ₁.time ≠ τ₂.time := fun h => hne (sys.time_inj h₁ h₂ h)
  rcases lt_or_gt_of_ne htime_ne with hlt | hgt
  · have hmem : τ₁.amount ∈ sys.amounts_before τ₂ := sys.amounts_before_mem τ₂ h₂ τ₁ h₁ hlt
    have hsep := earlier_transfer_ratio_gt_D hn τ₂.group (sys.scale_pos τ₂ h₂)
      (sys.X_before_card τ₂ h₂) (sys.amounts_before_len τ₂ h₂) hmem (sys.amount_pos hn h₁)
    rw [← sys.amount_eq τ₂ h₂] at hsep
    exact hsep.symm
  · have hmem : τ₂.amount ∈ sys.amounts_before τ₁ := sys.amounts_before_mem τ₁ h₁ τ₂ h₂ hgt
    have hsep := earlier_transfer_ratio_gt_D hn τ₁.group (sys.scale_pos τ₁ h₁)
      (sys.X_before_card τ₁ h₁) (sys.amounts_before_len τ₁ h₁) hmem (sys.amount_pos hn h₂)
    rw [← sys.amount_eq τ₁ h₁] at hsep
    exact hsep

/-- All transfer amounts in `sys.transfers` are pairwise distinct. -/
lemma amount_inj {n : ℕ} (sys : GlobalTransferSystem n) (hn : 10 ≤ n) :
    Set.InjOn GlobalTransfer.amount (sys.transfers : Set (GlobalTransfer n)) := by
  intro τ₁ h₁ τ₂ h₂ heq
  by_contra hne
  have hsep := sys.ratio_gt_D hn h₁ h₂ hne
  have hpos : 0 < τ₂.amount := sys.amount_pos hn h₂
  have hdiv : τ₂.amount / τ₂.amount = 1 := div_self (ne_of_gt hpos)
  have hD1 : 1 < D n := one_lt_D hn
  rcases hsep with h | h <;> rw [heq, hdiv] at h <;> linarith

/-- Any two distinct transfers in the same group `g` differ in ratio by more than `R n g`. -/
lemma same_group_ratio_gt_R {n : ℕ} (sys : GlobalTransferSystem n) (hn : 10 ≤ n)
    {τ₁ τ₂ : GlobalTransfer n} (h₁ : τ₁ ∈ sys.transfers) (h₂ : τ₂ ∈ sys.transfers)
    (hne : τ₁ ≠ τ₂) (hgrp : τ₁.group = τ₂.group) :
    R n τ₁.group < τ₁.amount / τ₂.amount ∨ R n τ₁.group < τ₂.amount / τ₁.amount := by
  have htime_ne : τ₁.time ≠ τ₂.time := fun h => hne (sys.time_inj h₁ h₂ h)
  rcases lt_or_gt_of_ne htime_ne with hlt | hgt
  · have hmem : τ₁.amount ∈ sys.amounts_before τ₂ := sys.amounts_before_mem τ₂ h₂ τ₁ h₁ hlt
    have hsep := earlier_transfer_ratio_gt_R hn τ₂.group (sys.scale_pos τ₂ h₂)
      (sys.X_before_card τ₂ h₂) (sys.amounts_before_len τ₂ h₂) hmem (sys.amount_pos hn h₁)
    rw [← sys.amount_eq τ₂ h₂, ← hgrp] at hsep
    exact hsep.symm
  · have hmem : τ₂.amount ∈ sys.amounts_before τ₁ := sys.amounts_before_mem τ₁ h₁ τ₂ h₂ hgt
    have hsep := earlier_transfer_ratio_gt_R hn τ₁.group (sys.scale_pos τ₁ h₁)
      (sys.X_before_card τ₁ h₁) (sys.amounts_before_len τ₁ h₁) hmem (sys.amount_pos hn h₂)
    rw [← sys.amount_eq τ₁ h₁] at hsep
    exact hsep

end GlobalTransferSystem

/-! #### Step 2.4a: Group 1 makes at least 2 effective transfers, hence `2 ≤ k n` (lines 183–184) -/

/-- Grid and split witness for a single group `g`, packaging the hypotheses of Lemma 2.4
against `P_prev` together with the correspondence from `effectiveSplits` into `E`. -/
structure GroupGridWitness (n : ℕ) (U : Finset (Fin n)) (L : ℝ)
    (E : Finset (GlobalTransfer n)) (P_prev : Finset ℝ) (g : ℕ) where
  m : ℕ
  hm : 1 ≤ m
  ptsG : List ℝ
  hlenG : ptsG.length = m + 1
  hG_sorted : ptsG.Pairwise (· < ·)
  hG_zero : ptsG[0]'(by omega) = 0
  hG_one : ptsG[m]'(by omega) = 1
  h0P : (0 : ℝ) ∈ P_prev
  h1P : (1 : ℝ) ∈ P_prev
  hP_sub : P_prev ⊆ ptsG.toFinset
  hP_diff : (ptsG.toFinset \ P_prev).card ≤ k n
  initCol : Fin m → Option (Fin n)
  label : ℕ → Option (Fin n)
  splits : List GroupSplit
  hsplits_len : splits.length ≤ Q n
  hnewLen_nn : ∀ s ∈ splits, 0 ≤ s.newLen
  hfinal_U : ∀ u ∈ U,
    finalColorLen label (initColorLen ptsG hlenG initCol) splits (some u) = L
  toGlobal : Fin (effectiveSplits label splits).length → GlobalTransfer n
  toGlobal_inj : Function.Injective toGlobal
  toGlobal_mem : ∀ idx, toGlobal idx ∈ E
  toGlobal_group : ∀ idx, (toGlobal idx).group = g
  toGlobal_newLen : ∀ idx,
    ((effectiveSplits label splits)[idx.1]'idx.2).newLen ≤ (toGlobal idx).newLen

/-- Every cell-union length on the initial grid `P_0 = {0, 1}` equals `0` or `1`. -/
lemma subset_sum_zero_one_eq_zero_or_one
    (S : Finset (Fin ((sortedGridPts ({0, 1} : Finset ℝ)).length - 1))) :
    (∑ j ∈ S,
      ((sortedGridPts ({0, 1} : Finset ℝ))[j.1 + 1]'(by omega) -
       (sortedGridPts ({0, 1} : Finset ℝ))[j.1]'(by omega))) = 0 ∨
    (∑ j ∈ S,
      ((sortedGridPts ({0, 1} : Finset ℝ))[j.1 + 1]'(by omega) -
       (sortedGridPts ({0, 1} : Finset ℝ))[j.1]'(by omega))) = 1 := by
  classical
  have hcard : ({0, 1} : Finset ℝ).card = 2 := by norm_num
  have hlen : (sortedGridPts ({0, 1} : Finset ℝ)).length = 2 := by
    rw [sortedGridPts_length, hcard]
  have hsorted : (sortedGridPts ({0, 1} : Finset ℝ)).Pairwise (· < ·) :=
    sortedGridPts_pairwise_lt ({0, 1} : Finset ℝ)
  have h0_lt : 0 < (sortedGridPts ({0, 1} : Finset ℝ)).length := by omega
  have h1_lt : 1 < (sortedGridPts ({0, 1} : Finset ℝ)).length := by omega
  have h01 : (sortedGridPts ({0, 1} : Finset ℝ))[0]'h0_lt <
      (sortedGridPts ({0, 1} : Finset ℝ))[1]'h1_lt :=
    getElem_lt_of_pairwise_lt hsorted h0_lt h1_lt (by omega)
  have hm0 : (sortedGridPts ({0, 1} : Finset ℝ))[0]'h0_lt = 0 ∨
      (sortedGridPts ({0, 1} : Finset ℝ))[0]'h0_lt = 1 := by
    have hm := mem_sortedGridPts.mp (List.getElem_mem h0_lt)
    simpa using hm
  have hm1 : (sortedGridPts ({0, 1} : Finset ℝ))[1]'h1_lt = 0 ∨
      (sortedGridPts ({0, 1} : Finset ℝ))[1]'h1_lt = 1 := by
    have hm := mem_sortedGridPts.mp (List.getElem_mem h1_lt)
    simpa using hm
  have hp0 : (sortedGridPts ({0, 1} : Finset ℝ))[0]'h0_lt = 0 := by
    rcases hm0 with h | h <;> rcases hm1 with h' | h' <;> linarith
  have hp1 : (sortedGridPts ({0, 1} : Finset ℝ))[1]'h1_lt = 1 := by
    rcases hm0 with h | h <;> rcases hm1 with h' | h' <;> linarith
  have hsum :
      (∑ j ∈ S,
        ((sortedGridPts ({0, 1} : Finset ℝ))[j.1 + 1]'(by omega) -
         (sortedGridPts ({0, 1} : Finset ℝ))[j.1]'(by omega))) = (S.card : ℝ) := by
    have hcongr :
        (∑ j ∈ S,
          ((sortedGridPts ({0, 1} : Finset ℝ))[j.1 + 1]'(by omega) -
           (sortedGridPts ({0, 1} : Finset ℝ))[j.1]'(by omega))) = ∑ _j ∈ S, (1 : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      have hj0 : j.1 = 0 := by have := j.2; omega
      have hdiff :
          (sortedGridPts ({0, 1} : Finset ℝ))[j.1 + 1]'(by omega) -
            (sortedGridPts ({0, 1} : Finset ℝ))[j.1]'(by omega) =
          (sortedGridPts ({0, 1} : Finset ℝ))[1]'h1_lt -
            (sortedGridPts ({0, 1} : Finset ℝ))[0]'h0_lt := by
        simp only [hj0]
      rw [hdiff, hp1, hp0, sub_zero]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hScard : S.card ≤ 1 := by
    have hle : S.card ≤ Fintype.card (Fin ((sortedGridPts ({0, 1} : Finset ℝ)).length - 1)) :=
      Finset.card_le_univ S
    rw [Fintype.card_fin] at hle
    omega
  rw [hsum]
  have hcases : S.card = 0 ∨ S.card = 1 := by omega
  rcases hcases with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

/-- **Step 2.4a (part 1)**: if `10 ≤ n`, `6 * k n ≤ U.card`, `1 / n ≤ L ≤ 1 / U.card`, and
`P_0 = {0, 1}`, then Group 1 must make at least `2` effective splits. -/
lemma group_one_two_le_effectiveSplits {n m : ℕ} (hn : 10 ≤ n) (hm : 1 ≤ m)
    {ptsG : List ℝ} (hlenG : ptsG.length = m + 1)
    (hG_sorted : ptsG.Pairwise (· < ·))
    (hG_zero : ptsG[0]'(by omega) = 0) (hG_one : ptsG[m]'(by omega) = 1)
    (hP_sub : ({0, 1} : Finset ℝ) ⊆ ptsG.toFinset)
    (hP_diff : (ptsG.toFinset \ ({0, 1} : Finset ℝ)).card ≤ k n)
    (initCol : Fin m → Option (Fin n))
    (label : ℕ → Option (Fin n))
    {splits : List GroupSplit} (hsplits_len : splits.length ≤ Q n)
    (hnewLen_nn : ∀ τ ∈ splits, 0 ≤ τ.newLen)
    {U : Finset (Fin n)} (hU : 6 * k n ≤ U.card)
    {L : ℝ} (hL_lo : (1 : ℝ) / (n : ℝ) ≤ L) (hL_hi : L ≤ (1 : ℝ) / (U.card : ℝ))
    (hfinal_U : ∀ u ∈ U,
      finalColorLen label (initColorLen ptsG hlenG initCol) splits (some u) = L) :
    2 ≤ (effectiveSplits label splits).length := by
  by_contra hlt2
  have hle1 : (effectiveSplits label splits).length ≤ 1 := by omega
  have hexc :
      ((effectiveSplits label splits).filter (fun τ => decide ((0 : ℝ) < τ.newLen))).length ≤ 1 :=
    le_trans (List.length_filter_le _ _) hle1
  obtain ⟨_u, _huU, S, hdiff⟩ :=
    lemma_2_4_color_fin hn hm hlenG hG_sorted hG_zero hG_one
      (by simp : (0 : ℝ) ∈ ({0, 1} : Finset ℝ))
      (by simp : (1 : ℝ) ∈ ({0, 1} : Finset ℝ))
      hP_sub hP_diff initCol label hsplits_len hnewLen_nn hU le_rfl hfinal_U hexc
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at hdiff
  have hL_pos : 0 < L := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact lt_of_lt_of_le (one_div_pos.mpr hn_pos) hL_lo
  have hL_lt_one : L < 1 := by
    have hk1 : 1 ≤ k n := one_le_k hn
    have hU6 : (6 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (by omega : 6 ≤ U.card)
    have hdiv : (1 : ℝ) / (U.card : ℝ) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) hU6
    linarith
  rcases subset_sum_zero_one_eq_zero_or_one S with h0 | h1 <;> linarith

/-- **Step 2.4a (part 2)**: via a `GroupGridWitness` for Group 1 against `P_0 = {0, 1}`,
Group 1 contributes at least `2` effective transfers to `E`, and when `E = sys.effectiveTransfers`
this forces `2 ≤ k n`. -/
lemma group_one_card_and_two_le_k {n : ℕ} (hn : 10 ≤ n)
    (sys : GlobalTransferSystem n)
    {U : Finset (Fin n)} (hU : 6 * k n ≤ U.card)
    {L : ℝ} (hL_lo : (1 : ℝ) / (n : ℝ) ≤ L) (hL_hi : L ≤ (1 : ℝ) / (U.card : ℝ))
    (w1 : GroupGridWitness n U L sys.effectiveTransfers ({0, 1} : Finset ℝ) 1) :
    2 ≤ (sys.effectiveTransfers.filter (fun τ => τ.group = 1)).card ∧ 2 ≤ k n := by
  classical
  have hlen2 : 2 ≤ (effectiveSplits w1.label w1.splits).length :=
    group_one_two_le_effectiveSplits hn w1.hm w1.hlenG w1.hG_sorted w1.hG_zero w1.hG_one
      w1.hP_sub w1.hP_diff w1.initCol w1.label w1.hsplits_len w1.hnewLen_nn hU hL_lo hL_hi
      w1.hfinal_U
  set E1 := sys.effectiveTransfers.filter (fun τ => τ.group = 1)
  have hcard : (effectiveSplits w1.label w1.splits).length ≤ E1.card := by
    have hfin : (Finset.univ : Finset (Fin (effectiveSplits w1.label w1.splits).length)).card =
        (effectiveSplits w1.label w1.splits).length := by simp
    rw [← hfin]
    refine Finset.card_le_card_of_injOn w1.toGlobal ?_ (fun a _ b _ h => w1.toGlobal_inj h)
    intro idx _
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨w1.toGlobal_mem idx, w1.toGlobal_group idx⟩
  have h2_E1 : 2 ≤ E1.card := le_trans hlen2 hcard
  let idx0 : Fin (effectiveSplits w1.label w1.splits).length := ⟨0, by omega⟩
  have hmem_tr : w1.toGlobal idx0 ∈ sys.transfers :=
    sys.effectiveTransfers_subset (w1.toGlobal_mem idx0)
  have hgb := sys.group_bounds (w1.toGlobal idx0) hmem_tr
  have hgrp1 : (w1.toGlobal idx0).group = 1 := w1.toGlobal_group idx0
  exact ⟨h2_E1, by omega⟩

/-! #### Step 2.4b: Decreasing-Amount Thresholds `0 < H' < H` and Retained Set `T` (lines 185–186) -/

/-- **Step 2.4b (lines 185–186)**: ordering all effective transfers `E = sys.effectiveTransfers`
by decreasing amount and stopping at the first repeated group yields a group `1 ≤ i < k n` and
two effective transfers `τ_H, τ_H' ∈ E` of group `i` with amounts `0 < H' < H` such that:
* `i * (k n)^2 < τ_H.time` and `R n i < H / H' ∨ R n i < H' / H`;
* every group `g` has at most one effective transfer in `E` with `amount > H'`;
* for the retained set `T := E.filter (fun τ => H ≤ τ.amount)`:
  - `τ_H ∈ T` (so `T.Nonempty`),
  - every group `g` has at most one transfer in `T`,
  - every discarded effective transfer `τ ∈ E \ T` satisfies `τ.amount < H / D n`,
  - in every group `g`, the discarded effective transfers in `E \ T` sum to at most `Q n * H / D n`. -/
lemma exists_decreasing_transfer_thresholds {n : ℕ} (hn : 10 ≤ n)
    (sys : GlobalTransferSystem n)
    (hG1 : 2 ≤ (sys.effectiveTransfers.filter (fun τ => τ.group = 1)).card) :
    let E := sys.effectiveTransfers
    ∃ (i : ℕ) (H H' : ℝ) (τ_H τ_H' : GlobalTransfer n),
      (1 ≤ i ∧ i < k n) ∧
      (0 < H' ∧ H' < H) ∧
      (τ_H ∈ E ∧ τ_H.group = i ∧ τ_H.amount = H ∧ i * (k n) ^ 2 < τ_H.time) ∧
      (τ_H' ∈ E ∧ τ_H'.group = i ∧ τ_H'.amount = H') ∧
      (R n i < H / H' ∨ R n i < H' / H) ∧
      (∀ g : ℕ, (open scoped Classical in
        (E.filter (fun τ => τ.group = g ∧ H' < τ.amount)).card) ≤ 1) ∧
      (let T := open scoped Classical in E.filter (fun τ => H ≤ τ.amount)
       τ_H ∈ T ∧
       (∀ g : ℕ, (T.filter (fun τ => τ.group = g)).card ≤ 1) ∧
       (∀ τ ∈ open scoped Classical in E \ T, τ.amount < H / D n) ∧
       (∀ g : ℕ,
         (∑ τ ∈ open scoped Classical in (E \ T).filter (fun τ => τ.group = g), τ.amount) ≤
           (Q n : ℝ) * H / D n)) := by
  classical
  set E := sys.effectiveTransfers
  set Pairs := (E ×ˢ E).filter (fun p => p.1.group = p.2.group ∧ p.2.amount < p.1.amount)
  have hPairs_ne : Pairs.Nonempty := by
    have h1 : 1 < (E.filter (fun τ => τ.group = 1)).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
    rw [Finset.mem_filter] at ha hb
    have hne_amt : a.amount ≠ b.amount := fun heq =>
      hab (sys.amount_inj hn (sys.effectiveTransfers_subset ha.1)
        (sys.effectiveTransfers_subset hb.1) heq)
    rcases lt_or_gt_of_ne hne_amt with hlt | hgt
    · refine ⟨(b, a), ?_⟩
      simp only [Pairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hb.1, ha.1⟩, hb.2.trans ha.2.symm, hlt⟩
    · refine ⟨(a, b), ?_⟩
      simp only [Pairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha.1, hb.1⟩, ha.2.trans hb.2.symm, hgt⟩
  obtain ⟨p, hp_mem, hp_max⟩ :=
    Finset.exists_max_image Pairs (fun q => q.2.amount) hPairs_ne
  rcases p with ⟨τ_H, τ_H'⟩
  simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hp_mem
  rcases hp_mem with ⟨⟨hτH_E, hτH'_E⟩, hgrp_eq, hH'ltH⟩
  have hτH_tr : τ_H ∈ sys.transfers := sys.effectiveTransfers_subset hτH_E
  have hτH'_tr : τ_H' ∈ sys.transfers := sys.effectiveTransfers_subset hτH'_E
  set i := τ_H.group
  set H := τ_H.amount
  set H' := τ_H'.amount
  have hi_bounds : 1 ≤ i ∧ i < k n := sys.group_bounds τ_H hτH_tr
  have hH'_pos : 0 < H' := sys.amount_pos hn hτH'_tr
  have hH_pos : 0 < H := lt_trans hH'_pos hH'ltH
  have htime_gt : i * (k n) ^ 2 < τ_H.time := sys.time_gt_block τ_H hτH_tr
  have hne_pair : τ_H ≠ τ_H' := fun heq => by
    have : H = H' := congrArg GlobalTransfer.amount heq
    linarith
  have hsep_R : R n i < H / H' ∨ R n i < H' / H :=
    sys.same_group_ratio_gt_R hn hτH_tr hτH'_tr hne_pair hgrp_eq
  have h_atMostOne_H' : ∀ g : ℕ, (E.filter (fun τ => τ.group = g ∧ H' < τ.amount)).card ≤ 1 := by
    intro g
    rw [Finset.card_le_one]
    intro σ₁ hσ₁ σ₂ hσ₂
    by_contra hne
    rw [Finset.mem_filter] at hσ₁ hσ₂
    have hne_amt : σ₁.amount ≠ σ₂.amount := fun heq =>
      hne (sys.amount_inj hn (sys.effectiveTransfers_subset hσ₁.1)
        (sys.effectiveTransfers_subset hσ₂.1) heq)
    rcases lt_or_gt_of_ne hne_amt with hlt | hgt
    · have hmemP : (σ₂, σ₁) ∈ Pairs := by
        simp only [Pairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hσ₂.1, hσ₁.1⟩, hσ₂.2.1.trans hσ₁.2.1.symm, hlt⟩
      have hle := hp_max (σ₂, σ₁) hmemP
      linarith [hσ₁.2.2]
    · have hmemP : (σ₁, σ₂) ∈ Pairs := by
        simp only [Pairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hσ₁.1, hσ₂.1⟩, hσ₁.2.1.trans hσ₂.2.1.symm, hgt⟩
      have hle := hp_max (σ₁, σ₂) hmemP
      linarith [hσ₂.2.2]
  set T := E.filter (fun τ => H ≤ τ.amount)
  have hτH_T : τ_H ∈ T := Finset.mem_filter.mpr ⟨hτH_E, le_rfl⟩
  have h_atMostOne_T : ∀ g : ℕ, (T.filter (fun τ => τ.group = g)).card ≤ 1 := by
    intro g
    refine le_trans (Finset.card_le_card ?_) (h_atMostOne_H' g)
    intro σ hσ
    simp only [T, Finset.mem_filter] at hσ ⊢
    exact ⟨hσ.1.1, hσ.2, lt_of_lt_of_le hH'ltH hσ.1.2⟩
  have h_disc_lt : ∀ τ ∈ E \ T, τ.amount < H / D n := by
    intro τ hτ
    rw [Finset.mem_sdiff, Finset.mem_filter] at hτ
    have hτ_E : τ ∈ E := hτ.1
    have hτ_lt_H : τ.amount < H := by
      have : ¬ (H ≤ τ.amount) := fun hle => hτ.2 ⟨hτ_E, hle⟩
      linarith
    have hτ_tr : τ ∈ sys.transfers := sys.effectiveTransfers_subset hτ_E
    have hτ_pos : 0 < τ.amount := sys.amount_pos hn hτ_tr
    have hτ_ne : τ ≠ τ_H := fun heq => by
      have : τ.amount = H := congrArg GlobalTransfer.amount heq
      linarith
    have hD1 : 1 < D n := one_lt_D hn
    have hD_pos : 0 < D n := D_pos hn
    rcases sys.ratio_gt_D hn hτ_tr hτH_tr hτ_ne with h1 | h2
    · exfalso
      have : τ.amount / H < 1 := (div_lt_one hH_pos).mpr hτ_lt_H
      linarith
    · rw [lt_div_iff₀ hτ_pos] at h2
      rw [lt_div_iff₀ hD_pos]
      linarith
  have h_disc_sum : ∀ g : ℕ,
      (∑ τ ∈ (E \ T).filter (fun τ => τ.group = g), τ.amount) ≤
        (Q n : ℝ) * H / D n := by
    intro g
    set Dg := (E \ T).filter (fun τ => τ.group = g)
    have hD_pos : 0 < D n := D_pos hn
    have hHD_nn : 0 ≤ H / D n := div_nonneg (le_of_lt hH_pos) (le_of_lt hD_pos)
    have hcard_le : Dg.card ≤ Q n := by
      have hsub : Dg ⊆ E :=
        Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
      exact le_trans (Finset.card_le_card hsub) sys.effectiveTransfers_card_le_Q
    calc (∑ τ ∈ Dg, τ.amount)
        ≤ ∑ _τ ∈ Dg, (H / D n) := by
          refine Finset.sum_le_sum ?_
          intro τ hτ
          exact le_of_lt (h_disc_lt τ (Finset.mem_filter.mp hτ).1)
      _ = (Dg.card : ℝ) * (H / D n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q n : ℝ) * (H / D n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hHD_nn
      _ = (Q n : ℝ) * H / D n := (mul_div_assoc _ _ _).symm
  exact ⟨i, H, H', τ_H, τ_H', hi_bounds, ⟨hH'_pos, hH'ltH⟩,
    ⟨hτH_E, rfl, rfl, htime_gt⟩,
    ⟨hτH'_E, hgrp_eq.symm, rfl⟩,
    hsep_R, h_atMostOne_H', hτH_T, h_atMostOne_T, h_disc_lt, h_disc_sum⟩

/-! #### Step 2.4c: Lemma 2.5 (`lb:sum`, lines 189–203) -/

/-- Partition of the `n` buyers into uniform buyers `U` (`6 * k n ≤ U.card`) and, for each
group `g ∈ {1, ..., k n}`, four distinct signed buyers `p1 g, p2 g` (sign `+1` twins) and
`m1 g, m2 g` (sign `-1` twins), together with output piece lengths and valuations satisfying
envy-freeness and Eq. (7). -/
structure SignedGroupAllocation (n : ℕ) (E : Finset (GlobalTransfer n)) where
  /-- Length `|A_a|` of each buyer's output piece. -/
  pieceLen : Fin n → ℝ
  /-- Common piece length `L` of uniform buyers in `U`. -/
  L : ℝ
  /-- Every piece has nonnegative length at most `L`. -/
  pieceLen_bounds : ∀ a : Fin n, 0 ≤ pieceLen a ∧ pieceLen a ≤ L
  /-- Eq. (6) (`lb:deficit`): `X = n * L - 1 = ∑_a (L - |A_a|)`. -/
  shortfall_eq : (n : ℝ) * L - 1 = ∑ a : Fin n, (L - pieceLen a)
  /-- Uniform buyers `U` (observers and unselected buyers). -/
  U : Finset (Fin n)
  U_card : 6 * k n ≤ U.card
  U_pieceLen : ∀ u ∈ U, pieceLen u = L
  /-- Four signed buyers per group `g ∈ {1, ..., k n}`: `+1` twins `p1 g, p2 g` and `-1` twins
  `m1 g, m2 g`. -/
  p1 : ℕ → Fin n
  p2 : ℕ → Fin n
  m1 : ℕ → Fin n
  m2 : ℕ → Fin n
  group_nodup : ∀ g ∈ Finset.Icc 1 (k n),
    ([p1 g, p2 g, m1 g, m2 g] : List (Fin n)).Nodup
  disjoint_U : ∀ g ∈ Finset.Icc 1 (k n),
    Disjoint ({p1 g, p2 g, m1 g, m2 g} : Finset (Fin n)) U
  disjoint_groups : ∀ g₁ ∈ Finset.Icc 1 (k n), ∀ g₂ ∈ Finset.Icc 1 (k n), g₁ ≠ g₂ →
    Disjoint ({p1 g₁, p2 g₁, m1 g₁, m2 g₁} : Finset (Fin n))
             ({p1 g₂, p2 g₂, m1 g₂, m2 g₂} : Finset (Fin n))
  cover_univ :
    U ∪ (Finset.Icc 1 (k n)).biUnion (fun g => ({p1 g, p2 g, m1 g, m2 g} : Finset (Fin n))) =
      Finset.univ
  /-- Every `some r` occurring as `rPlus` or `rMinus` of a transfer `τ ∈ E` lies in
  `{p1 τ.group, p2 τ.group, m1 τ.group, m2 τ.group} ∪ U`. -/
  rPlus_mem : ∀ τ ∈ E, ∀ r : Fin n, τ.rPlus = some r →
    r ∈ ({p1 τ.group, p2 τ.group, m1 τ.group, m2 τ.group} : Finset (Fin n)) ∪ U
  rMinus_mem : ∀ τ ∈ E, ∀ r : Fin n, τ.rMinus = some r →
    r ∈ ({p1 τ.group, p2 τ.group, m1 τ.group, m2 τ.group} : Finset (Fin n)) ∪ U
  /-- Buyer valuations `val a b = V_a(A_b)` on output pieces. -/
  val : Fin n → Fin n → ℝ
  envyFree : ∀ a b : Fin n, val a b ≤ val a a
  twin_pos : ∀ g ∈ Finset.Icc 1 (k n), ∀ b : Fin n, val (p1 g) b = val (p2 g) b
  twin_neg : ∀ g ∈ Finset.Icc 1 (k n), ∀ b : Fin n, val (m1 g) b = val (m2 g) b
  /-- Eq. (7) for `+1` twins `a ∈ {p1 g, p2 g}` and `r ∈ signed_g ∪ U`. -/
  val_pos_eq : ∀ g ∈ Finset.Icc 1 (k n),
    ∀ a ∈ ({p1 g, p2 g} : Finset (Fin n)),
    ∀ r ∈ ({p1 g, p2 g, m1 g, m2 g} : Finset (Fin n)) ∪ U,
      val a r = pieceLen r +
        ∑ τ ∈ E.filter (fun τ => τ.group = g), τ.amount * τ.chi (some r)
  /-- Eq. (7) for `-1` twins `a ∈ {m1 g, m2 g}` and `r ∈ signed_g ∪ U`. -/
  val_neg_eq : ∀ g ∈ Finset.Icc 1 (k n),
    ∀ a ∈ ({m1 g, m2 g} : Finset (Fin n)),
    ∀ r ∈ ({p1 g, p2 g, m1 g, m2 g} : Finset (Fin n)) ∪ U,
      val a r = pieceLen r -
        ∑ τ ∈ E.filter (fun τ => τ.group = g), τ.amount * τ.chi (some r)

namespace SignedGroupAllocation

/-- The four signed members `{p1 g, p2 g, m1 g, m2 g}` of group `g`. -/
def signedOfGroup {n : ℕ} {E : Finset (GlobalTransfer n)}
    (alloc : SignedGroupAllocation n E) (g : ℕ) : Finset (Fin n) :=
  {alloc.p1 g, alloc.p2 g, alloc.m1 g, alloc.m2 g}

/-- Eq. (1) lower bound `1 / n ≤ L` derived from `shortfall_eq` and `pieceLen_bounds`. -/
lemma one_div_n_le_L {n : ℕ} {E : Finset (GlobalTransfer n)}
    (alloc : SignedGroupAllocation n E) (hn : 10 ≤ n) :
    (1 : ℝ) / (n : ℝ) ≤ alloc.L := by
  have hsum_nn : 0 ≤ ∑ a : Fin n, (alloc.L - alloc.pieceLen a) := by
    refine Finset.sum_nonneg ?_
    intro a _
    linarith [(alloc.pieceLen_bounds a).2]
  rw [← alloc.shortfall_eq] at hsum_nn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ hn_pos]
  linarith

/-- Eq. (1) upper bound `L ≤ 1 / U.card` derived from `shortfall_eq`, `pieceLen_bounds`, and `U_pieceLen`. -/
lemma L_le_one_div_card_U {n : ℕ} {E : Finset (GlobalTransfer n)}
    (alloc : SignedGroupAllocation n E) (hn : 10 ≤ n) :
    alloc.L ≤ (1 : ℝ) / (alloc.U.card : ℝ) := by
  have htot : ∑ a : Fin n, alloc.pieceLen a = 1 := by
    have h1 := alloc.shortfall_eq
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    linarith
  have hU_sum : (alloc.U.card : ℝ) * alloc.L ≤ ∑ a : Fin n, alloc.pieceLen a := by
    have heq : (alloc.U.card : ℝ) * alloc.L = ∑ u ∈ alloc.U, alloc.pieceLen u := by
      have : ∑ u ∈ alloc.U, alloc.pieceLen u = ∑ _u ∈ alloc.U, alloc.L :=
        Finset.sum_congr rfl (fun u hu => alloc.U_pieceLen u hu)
      rw [this, Finset.sum_const, nsmul_eq_mul]
    rw [heq]
    exact Finset.sum_le_univ_sum_of_nonneg (fun a => (alloc.pieceLen_bounds a).1)
  have hk1 : 1 ≤ k n := one_le_k hn
  have hU_pos : (0 : ℝ) < (alloc.U.card : ℝ) := by
    have : 0 < alloc.U.card := by have := alloc.U_card; omega
    exact_mod_cast this
  rw [le_div_iff₀ hU_pos]
  linarith

lemma twin_pos_tie {n : ℕ} {E : Finset (GlobalTransfer n)}
    (alloc : SignedGroupAllocation n E) {g : ℕ} (hg : g ∈ Finset.Icc 1 (k n)) :
    alloc.val (alloc.p1 g) (alloc.p1 g) = alloc.val (alloc.p2 g) (alloc.p2 g) := by
  have h1 : alloc.val (alloc.p2 g) (alloc.p2 g) ≤ alloc.val (alloc.p1 g) (alloc.p1 g) := by
    rw [← alloc.twin_pos g hg (alloc.p2 g)]
    exact alloc.envyFree (alloc.p1 g) (alloc.p2 g)
  have h2 : alloc.val (alloc.p1 g) (alloc.p1 g) ≤ alloc.val (alloc.p2 g) (alloc.p2 g) := by
    rw [alloc.twin_pos g hg (alloc.p1 g)]
    exact alloc.envyFree (alloc.p2 g) (alloc.p1 g)
  linarith

lemma twin_neg_tie {n : ℕ} {E : Finset (GlobalTransfer n)}
    (alloc : SignedGroupAllocation n E) {g : ℕ} (hg : g ∈ Finset.Icc 1 (k n)) :
    alloc.val (alloc.m1 g) (alloc.m1 g) = alloc.val (alloc.m2 g) (alloc.m2 g) := by
  have h1 : alloc.val (alloc.m2 g) (alloc.m2 g) ≤ alloc.val (alloc.m1 g) (alloc.m1 g) := by
    rw [← alloc.twin_neg g hg (alloc.m2 g)]
    exact alloc.envyFree (alloc.m1 g) (alloc.m2 g)
  have h2 : alloc.val (alloc.m1 g) (alloc.m1 g) ≤ alloc.val (alloc.m2 g) (alloc.m2 g) := by
    rw [alloc.twin_neg g hg (alloc.m1 g)]
    exact alloc.envyFree (alloc.m2 g) (alloc.m1 g)
  linarith

end SignedGroupAllocation

/-- **Lemma 2.5 (`lb:sum`, Section 2.4, lines 189–203)**:
given effective transfers `E`, retained subset `T ⊆ E` with `0 < H`, `∀ τ ∈ T, H ≤ τ.amount`,
at most one retained transfer per group, and per-group discarded sum `≤ Q n * H / D n`,
there exist coefficients `c : GlobalTransfer n → ℕ` with `∀ τ ∈ T, c τ = 1 ∨ c τ = 2`
(and `c τ = 0` for `τ ∉ T`) such that for `X := (n : ℝ) * alloc.L - 1` and
`S := ∑ τ ∈ T, (c τ : ℝ) * τ.amount`,
`|X - S| ≤ 2 * (n : ℝ) * (Q n : ℝ) * H / D n`. -/
lemma lemma_2_5_shortfall_sum {n : ℕ} (hn : 10 ≤ n)
    {E T : Finset (GlobalTransfer n)}
    (hT_sub : T ⊆ E)
    (hE_eff : ∀ τ ∈ E, τ.rPlus ≠ τ.rMinus)
    (hE_grp : ∀ τ ∈ E, τ.group ∈ Finset.Icc 1 (k n))
    (hE_pos : ∀ τ ∈ E, 0 < τ.amount)
    {H : ℝ} (hH_pos : 0 < H)
    (hT_ge : ∀ τ ∈ T, H ≤ τ.amount)
    (hT_one : ∀ g : ℕ, (T.filter (fun τ => τ.group = g)).card ≤ 1)
    (hD_sum : ∀ g : ℕ,
      (∑ τ ∈ open scoped Classical in (E \ T).filter (fun τ => τ.group = g), τ.amount) ≤
        (Q n : ℝ) * H / D n)
    (alloc : SignedGroupAllocation n E) :
    ∃ c : GlobalTransfer n → ℕ,
      (∀ τ ∈ T, c τ = 1 ∨ c τ = 2) ∧
      (∀ τ, τ ∉ T → c τ = 0) ∧
      |((n : ℝ) * alloc.L - 1) - ∑ τ ∈ T, (c τ : ℝ) * τ.amount| ≤
        2 * (n : ℝ) * (Q n : ℝ) * H / D n := by
  classical
  set t : ℝ := (Q n : ℝ) * H / D n
  have hD_pos : 0 < D n := D_pos hn
  have ht_nn : 0 ≤ t := by
    unfold t
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hH_pos)) (le_of_lt hD_pos)
  have h2t_lt_H : 2 * t < H := by
    have hlt1 : 2 * (Q n : ℝ) / D n < 1 := two_mul_Q_div_D_lt_one hn
    have heq : 2 * t = (2 * (Q n : ℝ) / D n) * H := by unfold t; ring
    rw [heq]
    nlinarith
  have hU_card6 : 6 ≤ alloc.U.card := by
    have hk1 := one_le_k hn
    have hU := alloc.U_card
    omega
  -- Per-group discarded error `err g r = ∑_{τ ∈ (E \ T)_g} τ.amount * τ.chi (some r)` has `|err g r| ≤ t`.
  let err : ℕ → Fin n → ℝ := fun g r =>
    ∑ τ ∈ (E \ T).filter (fun τ => τ.group = g), τ.amount * τ.chi (some r)
  have herr_le : ∀ g r, |err g r| ≤ t := by
    intro g r
    calc |err g r|
        ≤ ∑ τ ∈ (E \ T).filter (fun τ => τ.group = g), |τ.amount * τ.chi (some r)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ τ ∈ (E \ T).filter (fun τ => τ.group = g), τ.amount := by
          refine Finset.sum_le_sum ?_
          intro τ hτ
          have hτE : τ ∈ E := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hτ).1).1
          have hnn : 0 ≤ τ.amount := le_of_lt (hE_pos τ hτE)
          rw [abs_mul, abs_of_nonneg hnn]
          calc τ.amount * |τ.chi (some r)| ≤ τ.amount * 1 :=
                mul_le_mul_of_nonneg_left (τ.abs_chi_le_one (some r)) hnn
            _ = τ.amount := mul_one _
      _ ≤ t := hD_sum g
  have hsplit_Eg : ∀ g (r : Fin n),
      (∑ τ ∈ E.filter (fun τ => τ.group = g), τ.amount * τ.chi (some r)) =
        (∑ τ ∈ T.filter (fun τ => τ.group = g), τ.amount * τ.chi (some r)) + err g r := by
    intro g r
    set Eg := E.filter (fun τ => τ.group = g)
    have hTg : T.filter (fun τ => τ.group = g) = Eg.filter (fun τ => τ ∈ T) := by
      ext τ
      simp only [Eg, Finset.mem_filter]
      exact ⟨fun ⟨hT, hg⟩ => ⟨⟨hT_sub hT, hg⟩, hT⟩, fun ⟨⟨_, hg⟩, hT⟩ => ⟨hT, hg⟩⟩
    have hDg : (E \ T).filter (fun τ => τ.group = g) = Eg.filter (fun τ => τ ∉ T) := by
      ext τ
      simp only [Eg, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    unfold err
    rw [hTg, hDg, Finset.sum_filter_add_sum_filter_not]
  -- Core group-level analysis:
  -- 1) For every `g ∈ Icc 1 (k n)` and `a ∈ signedOfGroup g`, `|alloc.L - alloc.val a a| ≤ t`.
  -- 2) For every `τ₀ ∈ T` (with `g = τ₀.group`), `rPlus` can only be `some a` with `a ∈ {p1 g, p2 g}`,
  --    and `rMinus` can only be `some a` with `a ∈ {m1 g, m2 g}` (in particular neither is in `U`,
  --    and `τ₀.holders ⊆ signedOfGroup g`).
  have hgroup_bounds : ∀ g ∈ Finset.Icc 1 (k n),
      (∀ a ∈ alloc.signedOfGroup g,
        alloc.L - t ≤ alloc.val a a ∧ alloc.val a a ≤ alloc.L + t) ∧
      (∀ τ₀ ∈ T.filter (fun τ => τ.group = g),
        (∀ r : Fin n, τ₀.rPlus = some r → r ∈ ({alloc.p1 g, alloc.p2 g} : Finset (Fin n))) ∧
        (∀ r : Fin n, τ₀.rMinus = some r → r ∈ ({alloc.m1 g, alloc.m2 g} : Finset (Fin n)))) := by
    intro g hg
    have hnd := alloc.group_nodup g hg
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    have hp12_ne : alloc.p1 g ≠ alloc.p2 g := hnd.1.1
    have hm12_ne : alloc.m1 g ≠ alloc.m2 g := hnd.2.2.1
    have hcard_Tg : (T.filter (fun τ => τ.group = g)).card ≤ 1 := hT_one g
    rcases Finset.eq_empty_or_nonempty (T.filter (fun τ => τ.group = g)) with h_emp | ⟨τ₀, hτ₀_Tg⟩
    · -- Case 1: `T_g = ∅`
      refine ⟨?_, fun τ₀ hτ₀ => by rw [h_emp] at hτ₀; exact False.elim (Finset.notMem_empty _ hτ₀)⟩
      obtain ⟨u₀, hu₀⟩ : alloc.U.Nonempty := Finset.card_pos.mp (by omega)
      have hu₀_mem : u₀ ∈ alloc.signedOfGroup g ∪ alloc.U := Finset.mem_union_right _ hu₀
      intro a ha
      have ha_mem : a ∈ alloc.signedOfGroup g ∪ alloc.U := Finset.mem_union_left _ ha
      simp only [SignedGroupAllocation.signedOfGroup, Finset.mem_insert,
        Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · have hva := alloc.val_pos_eq g hg (alloc.p1 g) (by simp) (alloc.p1 g) ha_mem
        have hvu := alloc.val_pos_eq g hg (alloc.p1 g) (by simp) u₀ hu₀_mem
        rw [hsplit_Eg, h_emp, Finset.sum_empty, zero_add] at hva hvu
        have hef := alloc.envyFree (alloc.p1 g) u₀
        have he1 := abs_le.mp (herr_le g (alloc.p1 g))
        have he2 := abs_le.mp (herr_le g u₀)
        have hplen := (alloc.pieceLen_bounds (alloc.p1 g)).2
        have hulen := alloc.U_pieceLen u₀ hu₀
        constructor <;> linarith
      · have hva := alloc.val_pos_eq g hg (alloc.p2 g) (by simp) (alloc.p2 g) ha_mem
        have hvu := alloc.val_pos_eq g hg (alloc.p2 g) (by simp) u₀ hu₀_mem
        rw [hsplit_Eg, h_emp, Finset.sum_empty, zero_add] at hva hvu
        have hef := alloc.envyFree (alloc.p2 g) u₀
        have he1 := abs_le.mp (herr_le g (alloc.p2 g))
        have he2 := abs_le.mp (herr_le g u₀)
        have hplen := (alloc.pieceLen_bounds (alloc.p2 g)).2
        have hulen := alloc.U_pieceLen u₀ hu₀
        constructor <;> linarith
      · have hva := alloc.val_neg_eq g hg (alloc.m1 g) (by simp) (alloc.m1 g) ha_mem
        have hvu := alloc.val_neg_eq g hg (alloc.m1 g) (by simp) u₀ hu₀_mem
        rw [hsplit_Eg, h_emp, Finset.sum_empty, zero_add] at hva hvu
        have hef := alloc.envyFree (alloc.m1 g) u₀
        have he1 := abs_le.mp (herr_le g (alloc.m1 g))
        have he2 := abs_le.mp (herr_le g u₀)
        have hplen := (alloc.pieceLen_bounds (alloc.m1 g)).2
        have hulen := alloc.U_pieceLen u₀ hu₀
        constructor <;> linarith
      · have hva := alloc.val_neg_eq g hg (alloc.m2 g) (by simp) (alloc.m2 g) ha_mem
        have hvu := alloc.val_neg_eq g hg (alloc.m2 g) (by simp) u₀ hu₀_mem
        rw [hsplit_Eg, h_emp, Finset.sum_empty, zero_add] at hva hvu
        have hef := alloc.envyFree (alloc.m2 g) u₀
        have he1 := abs_le.mp (herr_le g (alloc.m2 g))
        have he2 := abs_le.mp (herr_le g u₀)
        have hplen := (alloc.pieceLen_bounds (alloc.m2 g)).2
        have hulen := alloc.U_pieceLen u₀ hu₀
        constructor <;> linarith
    · -- Case 2: `T_g = {τ₀}`
      have hTg_eq : T.filter (fun τ => τ.group = g) = {τ₀} := by
        ext σ
        rw [Finset.mem_singleton]
        exact ⟨fun hσ => Finset.card_le_one.mp hcard_Tg σ hσ τ₀ hτ₀_Tg, fun h => h ▸ hτ₀_Tg⟩
      have hτ₀_T : τ₀ ∈ T := (Finset.mem_filter.mp hτ₀_Tg).1
      have hτ₀_grp : τ₀.group = g := (Finset.mem_filter.mp hτ₀_Tg).2
      have hτ₀_E : τ₀ ∈ E := hT_sub hτ₀_T
      have hτ₀_eff : τ₀.rPlus ≠ τ₀.rMinus := hE_eff τ₀ hτ₀_E
      set μ := τ₀.amount
      have hH_le_μ : H ≤ μ := hT_ge τ₀ hτ₀_T
      have h2t_lt_μ : 2 * t < μ := lt_of_lt_of_le h2t_lt_H hH_le_μ
      have hμ_pos : 0 < μ := lt_of_lt_of_le hH_pos hH_le_μ
      have hEg_one : ∀ r : Fin n,
          (∑ τ ∈ E.filter (fun τ => τ.group = g), τ.amount * τ.chi (some r)) =
            μ * τ₀.chi (some r) + err g r := by
        intro r
        rw [hsplit_Eg, hTg_eq, Finset.sum_singleton]
      -- Upper bound `val a a ≤ L + t` for `+1` twins via twin tie:
      have hpos_ub : alloc.val (alloc.p1 g) (alloc.p1 g) ≤ alloc.L + t ∧
          alloc.val (alloc.p2 g) (alloc.p2 g) ≤ alloc.L + t := by
        have htie := alloc.twin_pos_tie hg
        by_cases hp1 : some (alloc.p1 g) = τ₀.rPlus
        · have hp2 : some (alloc.p2 g) ≠ τ₀.rPlus := by
            intro h
            exact hp12_ne (Option.some_injective _ (hp1.trans h.symm))
          have hchi_le : τ₀.chi (some (alloc.p2 g)) ≤ 0 := by
            unfold GlobalTransfer.chi
            simp only [hp2, ↓reduceIte]
            split_ifs <;> norm_num
          have hv2 := alloc.val_pos_eq g hg (alloc.p2 g) (by simp) (alloc.p2 g)
            (Finset.mem_union_left _ (by simp))
          rw [hEg_one] at hv2
          have he2 := (abs_le.mp (herr_le g (alloc.p2 g))).2
          have hplen := (alloc.pieceLen_bounds (alloc.p2 g)).2
          have hmul_le : μ * τ₀.chi (some (alloc.p2 g)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hμ_pos) hchi_le
          have hub2 : alloc.val (alloc.p2 g) (alloc.p2 g) ≤ alloc.L + t := by linarith
          exact ⟨by linarith, hub2⟩
        · have hchi_le : τ₀.chi (some (alloc.p1 g)) ≤ 0 := by
            unfold GlobalTransfer.chi
            simp only [hp1, ↓reduceIte]
            split_ifs <;> norm_num
          have hv1 := alloc.val_pos_eq g hg (alloc.p1 g) (by simp) (alloc.p1 g)
            (Finset.mem_union_left _ (by simp))
          rw [hEg_one] at hv1
          have he1 := (abs_le.mp (herr_le g (alloc.p1 g))).2
          have hplen := (alloc.pieceLen_bounds (alloc.p1 g)).2
          have hmul_le : μ * τ₀.chi (some (alloc.p1 g)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hμ_pos) hchi_le
          have hub1 : alloc.val (alloc.p1 g) (alloc.p1 g) ≤ alloc.L + t := by linarith
          exact ⟨hub1, by linarith⟩
      -- Upper bound `val a a ≤ L + t` for `-1` twins via twin tie:
      have hneg_ub : alloc.val (alloc.m1 g) (alloc.m1 g) ≤ alloc.L + t ∧
          alloc.val (alloc.m2 g) (alloc.m2 g) ≤ alloc.L + t := by
        have htie := alloc.twin_neg_tie hg
        by_cases hm1 : some (alloc.m1 g) = τ₀.rMinus
        · have hm2 : some (alloc.m2 g) ≠ τ₀.rMinus := by
            intro h
            exact hm12_ne (Option.some_injective _ (hm1.trans h.symm))
          have hchi_ge : 0 ≤ τ₀.chi (some (alloc.m2 g)) := by
            unfold GlobalTransfer.chi
            simp only [hm2, ↓reduceIte]
            split_ifs <;> norm_num
          have hv2 := alloc.val_neg_eq g hg (alloc.m2 g) (by simp) (alloc.m2 g)
            (Finset.mem_union_left _ (by simp))
          rw [hEg_one] at hv2
          have he2 := (abs_le.mp (herr_le g (alloc.m2 g))).1
          have hplen := (alloc.pieceLen_bounds (alloc.m2 g)).2
          have hmul_ge : 0 ≤ μ * τ₀.chi (some (alloc.m2 g)) :=
            mul_nonneg (le_of_lt hμ_pos) hchi_ge
          have hub2 : alloc.val (alloc.m2 g) (alloc.m2 g) ≤ alloc.L + t := by linarith
          exact ⟨by linarith, hub2⟩
        · have hchi_ge : 0 ≤ τ₀.chi (some (alloc.m1 g)) := by
            unfold GlobalTransfer.chi
            simp only [hm1, ↓reduceIte]
            split_ifs <;> norm_num
          have hv1 := alloc.val_neg_eq g hg (alloc.m1 g) (by simp) (alloc.m1 g)
            (Finset.mem_union_left _ (by simp))
          rw [hEg_one] at hv1
          have he1 := (abs_le.mp (herr_le g (alloc.m1 g))).1
          have hplen := (alloc.pieceLen_bounds (alloc.m1 g)).2
          have hmul_ge : 0 ≤ μ * τ₀.chi (some (alloc.m1 g)) :=
            mul_nonneg (le_of_lt hμ_pos) hchi_ge
          have hub1 : alloc.val (alloc.m1 g) (alloc.m1 g) ≤ alloc.L + t := by linarith
          exact ⟨hub1, by linarith⟩
      -- Lower bound `L - t ≤ val a a` using a uniform buyer `u₀ ∈ U` avoiding `{rPlus, rMinus}`:
      have hex_u0 : ∃ u₀ ∈ alloc.U, some u₀ ≠ τ₀.rPlus ∧ some u₀ ≠ τ₀.rMinus := by
        set ends : Finset (Option (Fin n)) := {τ₀.rPlus, τ₀.rMinus}
        have hends_le : ends.card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        have hU_img : (alloc.U.image Option.some).card = alloc.U.card :=
          Finset.card_image_of_injective alloc.U (Option.some_injective (Fin n))
        have hlt_card : ends.card < (alloc.U.image Option.some).card := by
          rw [hU_img]; omega
        obtain ⟨c, hc_mem, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
        obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hc_mem
        simp only [ends, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
        exact ⟨u₀, hu₀, hc_not.1, hc_not.2⟩
      obtain ⟨u₀, hu₀_U, hu₀_np, hu₀_nm⟩ := hex_u0
      have hchi_u0 : τ₀.chi (some u₀) = 0 := τ₀.chi_eq_zero_of_ne hu₀_np hu₀_nm
      have hu₀_mem : u₀ ∈ alloc.signedOfGroup g ∪ alloc.U := Finset.mem_union_right _ hu₀_U
      have hval_bounds : ∀ a ∈ alloc.signedOfGroup g,
          alloc.L - t ≤ alloc.val a a ∧ alloc.val a a ≤ alloc.L + t := by
        intro a ha
        simp only [SignedGroupAllocation.signedOfGroup, Finset.mem_insert,
          Finset.mem_singleton] at ha
        have he_u0 := abs_le.mp (herr_le g u₀)
        have hulen := alloc.U_pieceLen u₀ hu₀_U
        rcases ha with rfl | rfl | rfl | rfl
        · have hvu := alloc.val_pos_eq g hg (alloc.p1 g) (by simp) u₀ hu₀_mem
          rw [hEg_one, hchi_u0, mul_zero, zero_add, hulen] at hvu
          have hef := alloc.envyFree (alloc.p1 g) u₀
          exact ⟨by linarith, hpos_ub.1⟩
        · have hvu := alloc.val_pos_eq g hg (alloc.p2 g) (by simp) u₀ hu₀_mem
          rw [hEg_one, hchi_u0, mul_zero, zero_add, hulen] at hvu
          have hef := alloc.envyFree (alloc.p2 g) u₀
          exact ⟨by linarith, hpos_ub.2⟩
        · have hvu := alloc.val_neg_eq g hg (alloc.m1 g) (by simp) u₀ hu₀_mem
          rw [hEg_one, hchi_u0, mul_zero, zero_add, hulen] at hvu
          have hef := alloc.envyFree (alloc.m1 g) u₀
          exact ⟨by linarith, hneg_ub.1⟩
        · have hvu := alloc.val_neg_eq g hg (alloc.m2 g) (by simp) u₀ hu₀_mem
          rw [hEg_one, hchi_u0, mul_zero, zero_add, hulen] at hvu
          have hef := alloc.envyFree (alloc.m2 g) u₀
          exact ⟨by linarith, hneg_ub.2⟩
      refine ⟨hval_bounds, ?_⟩
      intro σ hσ
      rw [hTg_eq, Finset.mem_singleton] at hσ
      subst σ
      constructor
      · -- `τ₀.rPlus = some r → r ∈ {p1 g, p2 g}`
        intro r hrp
        have hrm_ne : some r ≠ τ₀.rMinus := hrp ▸ hτ₀_eff
        have hchi_r : τ₀.chi (some r) = 1 := τ₀.chi_eq_one_of_eq_rPlus hrp.symm hrm_ne
        have hr_mem : r ∈ alloc.signedOfGroup g ∪ alloc.U := by
          have h := alloc.rPlus_mem τ₀ hτ₀_E r hrp
          simpa [SignedGroupAllocation.signedOfGroup, hτ₀_grp] using h
        -- `r` cannot be in `U`, else `p1 g` envies `r`
        have hr_not_U : r ∉ alloc.U := by
          intro hrU
          have hvr := alloc.val_pos_eq g hg (alloc.p1 g) (by simp) r hr_mem
          rw [hEg_one, hchi_r, mul_one, alloc.U_pieceLen r hrU] at hvr
          have hef := alloc.envyFree (alloc.p1 g) r
          have her := (abs_le.mp (herr_le g r)).1
          linarith [hpos_ub.1]
        have hr_signed : r ∈ alloc.signedOfGroup g := by
          rcases Finset.mem_union.mp hr_mem with hs | hu
          · exact hs
          · exact False.elim (hr_not_U hu)
        -- `r` cannot be `m1 g` or `m2 g`, else `val r r ≤ L - μ + t < L - t`
        simp only [SignedGroupAllocation.signedOfGroup, Finset.mem_insert,
          Finset.mem_singleton] at hr_signed ⊢
        rcases hr_signed with hr_eq | hr_eq | hr_eq | hr_eq
        · exact Or.inl hr_eq
        · exact Or.inr hr_eq
        · exfalso
          have hv := alloc.val_neg_eq g hg r (by simp [hr_eq]) r hr_mem
          rw [hEg_one, hchi_r, mul_one] at hv
          have her := (abs_le.mp (herr_le g r)).1
          have hplen := (alloc.pieceLen_bounds r).2
          have hlb := (hval_bounds r (by simp [SignedGroupAllocation.signedOfGroup, hr_eq])).1
          linarith
        · exfalso
          have hv := alloc.val_neg_eq g hg r (by simp [hr_eq]) r hr_mem
          rw [hEg_one, hchi_r, mul_one] at hv
          have her := (abs_le.mp (herr_le g r)).1
          have hplen := (alloc.pieceLen_bounds r).2
          have hlb := (hval_bounds r (by simp [SignedGroupAllocation.signedOfGroup, hr_eq])).1
          linarith
      · -- `τ₀.rMinus = some r → r ∈ {m1 g, m2 g}`
        intro r hrm
        have hrp_ne : some r ≠ τ₀.rPlus := fun h => hτ₀_eff (h.symm.trans hrm.symm)
        have hchi_r : τ₀.chi (some r) = -1 := τ₀.chi_eq_neg_one_of_eq_rMinus hrp_ne hrm.symm
        have hr_mem : r ∈ alloc.signedOfGroup g ∪ alloc.U := by
          have h := alloc.rMinus_mem τ₀ hτ₀_E r hrm
          simpa [SignedGroupAllocation.signedOfGroup, hτ₀_grp] using h
        -- `r` cannot be in `U`, else `m1 g` envies `r`
        have hr_not_U : r ∉ alloc.U := by
          intro hrU
          have hvr := alloc.val_neg_eq g hg (alloc.m1 g) (by simp) r hr_mem
          rw [hEg_one, hchi_r, alloc.U_pieceLen r hrU] at hvr
          have hef := alloc.envyFree (alloc.m1 g) r
          have her := (abs_le.mp (herr_le g r)).2
          linarith [hneg_ub.1]
        have hr_signed : r ∈ alloc.signedOfGroup g := by
          rcases Finset.mem_union.mp hr_mem with hs | hu
          · exact hs
          · exact False.elim (hr_not_U hu)
        -- `r` cannot be `p1 g` or `p2 g`, else `val r r ≤ L - μ + t < L - t`
        simp only [SignedGroupAllocation.signedOfGroup, Finset.mem_insert,
          Finset.mem_singleton] at hr_signed ⊢
        rcases hr_signed with hr_eq | hr_eq | hr_eq | hr_eq
        · exfalso
          have hv := alloc.val_pos_eq g hg r (by simp [hr_eq]) r hr_mem
          rw [hEg_one, hchi_r] at hv
          have her := (abs_le.mp (herr_le g r)).2
          have hplen := (alloc.pieceLen_bounds r).2
          have hlb := (hval_bounds r (by simp [SignedGroupAllocation.signedOfGroup, hr_eq])).1
          linarith
        · exfalso
          have hv := alloc.val_pos_eq g hg r (by simp [hr_eq]) r hr_mem
          rw [hEg_one, hchi_r] at hv
          have her := (abs_le.mp (herr_le g r)).2
          have hplen := (alloc.pieceLen_bounds r).2
          have hlb := (hval_bounds r (by simp [SignedGroupAllocation.signedOfGroup, hr_eq])).1
          linarith
        · exact Or.inl hr_eq
        · exact Or.inr hr_eq
  -- Define `b a := ∑_{τ ∈ T} (if a ∈ τ.holders then τ.amount else 0)` and `c τ`.
  let b : Fin n → ℝ := fun a =>
    ∑ τ ∈ T, if a ∈ τ.holders then τ.amount else 0
  let c : GlobalTransfer n → ℕ := fun τ =>
    if τ ∈ T then τ.holders.card else 0
  -- Every holder of `τ ∈ T` belongs to `alloc.signedOfGroup τ.group`.
  have hholder_in_group : ∀ τ ∈ T, ∀ a ∈ τ.holders, a ∈ alloc.signedOfGroup τ.group := by
    intro τ hτ a ha
    have hg : τ.group ∈ Finset.Icc 1 (k n) := hE_grp τ (hT_sub hτ)
    have hτ_Tg : τ ∈ T.filter (fun σ => σ.group = τ.group) :=
      Finset.mem_filter.mpr ⟨hτ, rfl⟩
    have hends := (hgroup_bounds τ.group hg).2 τ hτ_Tg
    rw [GlobalTransfer.mem_holders_iff] at ha
    rcases ha with hp | hm
    · have hm_pos := hends.1 a hp.symm
      simp only [SignedGroupAllocation.signedOfGroup, Finset.mem_insert,
        Finset.mem_singleton] at hm_pos ⊢
      rcases hm_pos with rfl | rfl <;> tauto
    · have hm_neg := hends.2 a hm.symm
      simp only [SignedGroupAllocation.signedOfGroup, Finset.mem_insert,
        Finset.mem_singleton] at hm_neg ⊢
      rcases hm_neg with rfl | rfl <;> tauto
  -- Prove `|alloc.L - alloc.pieceLen a - b a| ≤ 2 * t` for every buyer `a : Fin n`.
  have hbuyer_err : ∀ a : Fin n, |alloc.L - alloc.pieceLen a - b a| ≤ 2 * t := by
    intro a
    have hmem_univ : a ∈ alloc.U ∪ (Finset.Icc 1 (k n)).biUnion alloc.signedOfGroup := by
      unfold SignedGroupAllocation.signedOfGroup
      rw [alloc.cover_univ]
      exact Finset.mem_univ a
    rcases Finset.mem_union.mp hmem_univ with haU | haSigned
    · -- Uniform buyer `a ∈ U`: `b a = 0` and `pieceLen a = L`, so error is `0 ≤ 2 * t`.
      have hba : b a = 0 := by
        refine Finset.sum_eq_zero ?_
        intro τ hτ
        have hg : τ.group ∈ Finset.Icc 1 (k n) := hE_grp τ (hT_sub hτ)
        have hnot : a ∉ τ.holders := fun hh =>
          Finset.disjoint_left.mp (alloc.disjoint_U τ.group hg)
            (hholder_in_group τ hτ a hh) haU
        simp [hnot]
      rw [hba, alloc.U_pieceLen a haU, sub_self, sub_zero, abs_zero]
      linarith
    · -- Signed buyer `a ∈ signedOfGroup g` for some `g ∈ Icc 1 (k n)`.
      obtain ⟨g, hg, ha_g⟩ := Finset.mem_biUnion.mp haSigned
      -- `b a` reduces to `T_g := T.filter (fun τ => τ.group = g)`.
      have hba_eq :
          b a = ∑ τ ∈ T.filter (fun τ => τ.group = g),
            if a ∈ τ.holders then τ.amount else 0 := by
        unfold b
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro τ hτ
        by_cases hgrp : τ.group = g
        · simp [hgrp]
        · have hnot : a ∉ τ.holders := by
            intro hh
            have hτ_grp : τ.group ∈ Finset.Icc 1 (k n) := hE_grp τ (hT_sub hτ)
            have hin : a ∈ alloc.signedOfGroup τ.group := hholder_in_group τ hτ a hh
            exact Finset.disjoint_left.mp (alloc.disjoint_groups τ.group hτ_grp g hg hgrp)
              hin ha_g
          simp [hgrp, hnot]
      have hval_bd := (hgroup_bounds g hg).1 a ha_g
      have ha_union : a ∈ alloc.signedOfGroup g ∪ alloc.U := Finset.mem_union_left _ ha_g
      -- Show `|alloc.val a a - (alloc.pieceLen a + b a)| ≤ t`:
      have hval_diff : |alloc.val a a - (alloc.pieceLen a + b a)| ≤ t := by
        -- Compare `b a` with the `T_g` term of `Eq. (7)` for `a`:
        have hTg_pos : a ∈ ({alloc.p1 g, alloc.p2 g} : Finset (Fin n)) →
            b a = ∑ τ ∈ T.filter (fun τ => τ.group = g), τ.amount * τ.chi (some a) := by
          intro hap
          rw [hba_eq]
          refine Finset.sum_congr rfl ?_
          intro τ hτ
          have hends := (hgroup_bounds g hg).2 τ hτ
          have hnd := alloc.group_nodup g hg
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at hnd
          have ha_not_neg : a ∉ ({alloc.m1 g, alloc.m2 g} : Finset (Fin n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hap ⊢
            rcases hap with rfl | rfl <;> simp [hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2]
          have hnot_rm : some a ≠ τ.rMinus :=
            fun h => ha_not_neg (hends.2 a h.symm)
          by_cases hrp : some a = τ.rPlus
          · have hh : a ∈ τ.holders := (τ.mem_holders_iff a).mpr (Or.inl hrp)
            have hchi : τ.chi (some a) = 1 := τ.chi_eq_one_of_eq_rPlus hrp hnot_rm
            simp [hh, hchi]
          · have hh : a ∉ τ.holders := by
              rw [τ.mem_holders_iff, not_or]
              exact ⟨hrp, hnot_rm⟩
            have hchi : τ.chi (some a) = 0 := τ.chi_eq_zero_of_ne hrp hnot_rm
            simp [hh, hchi]
        have hTg_neg : a ∈ ({alloc.m1 g, alloc.m2 g} : Finset (Fin n)) →
            b a = - ∑ τ ∈ T.filter (fun τ => τ.group = g), τ.amount * τ.chi (some a) := by
          intro han
          rw [hba_eq, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl ?_
          intro τ hτ
          have hends := (hgroup_bounds g hg).2 τ hτ
          have hnd := alloc.group_nodup g hg
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at hnd
          have ha_not_pos : a ∉ ({alloc.p1 g, alloc.p2 g} : Finset (Fin n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at han ⊢
            rcases han with rfl | rfl <;>
              simp [Ne.symm hnd.1.2.1, Ne.symm hnd.1.2.2, Ne.symm hnd.2.1.1, Ne.symm hnd.2.1.2]
          have hnot_rp : some a ≠ τ.rPlus :=
            fun h => ha_not_pos (hends.1 a h.symm)
          by_cases hrm : some a = τ.rMinus
          · have hh : a ∈ τ.holders := (τ.mem_holders_iff a).mpr (Or.inr hrm)
            have hchi : τ.chi (some a) = -1 := τ.chi_eq_neg_one_of_eq_rMinus hnot_rp hrm
            simp [hh, hchi]
          · have hh : a ∉ τ.holders := by
              rw [τ.mem_holders_iff, not_or]
              exact ⟨hnot_rp, hrm⟩
            have hchi : τ.chi (some a) = 0 := τ.chi_eq_zero_of_ne hnot_rp hrm
            simp [hh, hchi]
        simp only [SignedGroupAllocation.signedOfGroup, Finset.mem_insert,
          Finset.mem_singleton] at ha_g
        rcases ha_g with rfl | rfl | rfl | rfl
        · have hv := alloc.val_pos_eq g hg (alloc.p1 g) (by simp) (alloc.p1 g) ha_union
          rw [hsplit_Eg, ← hTg_pos (by simp)] at hv
          have heq : alloc.val (alloc.p1 g) (alloc.p1 g) -
              (alloc.pieceLen (alloc.p1 g) + b (alloc.p1 g)) = err g (alloc.p1 g) := by linarith
          rw [heq]; exact herr_le g (alloc.p1 g)
        · have hv := alloc.val_pos_eq g hg (alloc.p2 g) (by simp) (alloc.p2 g) ha_union
          rw [hsplit_Eg, ← hTg_pos (by simp)] at hv
          have heq : alloc.val (alloc.p2 g) (alloc.p2 g) -
              (alloc.pieceLen (alloc.p2 g) + b (alloc.p2 g)) = err g (alloc.p2 g) := by linarith
          rw [heq]; exact herr_le g (alloc.p2 g)
        · have hv := alloc.val_neg_eq g hg (alloc.m1 g) (by simp) (alloc.m1 g) ha_union
          rw [hsplit_Eg] at hv
          have hbn := hTg_neg (by simp)
          have heq : alloc.val (alloc.m1 g) (alloc.m1 g) -
              (alloc.pieceLen (alloc.m1 g) + b (alloc.m1 g)) = - err g (alloc.m1 g) := by linarith
          rw [heq, abs_neg]; exact herr_le g (alloc.m1 g)
        · have hv := alloc.val_neg_eq g hg (alloc.m2 g) (by simp) (alloc.m2 g) ha_union
          rw [hsplit_Eg] at hv
          have hbn := hTg_neg (by simp)
          have heq : alloc.val (alloc.m2 g) (alloc.m2 g) -
              (alloc.pieceLen (alloc.m2 g) + b (alloc.m2 g)) = - err g (alloc.m2 g) := by linarith
          rw [heq, abs_neg]; exact herr_le g (alloc.m2 g)
      have hv_abs : |alloc.L - alloc.val a a| ≤ t :=
        abs_le.mpr ⟨by linarith [hval_bd.2], by linarith [hval_bd.1]⟩
      calc |alloc.L - alloc.pieceLen a - b a|
          = |(alloc.L - alloc.val a a) + (alloc.val a a - (alloc.pieceLen a + b a))| := by
            congr 1; ring
        _ ≤ |alloc.L - alloc.val a a| + |alloc.val a a - (alloc.pieceLen a + b a)| :=
            abs_add_le _ _
        _ ≤ t + t := add_le_add hv_abs hval_diff
        _ = 2 * t := by ring
  -- Swap double sum to equate `∑_a b a` with `∑_{τ ∈ T} c τ * τ.amount`:
  have hsum_b : (∑ a : Fin n, b a) = ∑ τ ∈ T, (c τ : ℝ) * τ.amount := by
    unfold b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro τ hτ
    have hcτ : c τ = τ.holders.card := by simp only [c, hτ, ↓reduceIte]
    rw [hcτ, ← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun a => a ∈ τ.holders) = τ.holders := by
      ext a; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro τ hτ
    simp only [c, hτ, ↓reduceIte]
    exact τ.holders_card_one_or_two (hE_eff τ (hT_sub hτ))
  · intro τ hτ
    simp [c, hτ]
  · rw [alloc.shortfall_eq, ← hsum_b, ← Finset.sum_sub_distrib]
    calc |∑ a : Fin n, (alloc.L - alloc.pieceLen a - b a)|
        ≤ ∑ a : Fin n, |alloc.L - alloc.pieceLen a - b a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin n, (2 * t) := Finset.sum_le_sum (fun a _ => hbuyer_err a)
      _ = (n : ℝ) * (2 * t) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * (n : ℝ) * (Q n : ℝ) * H / D n := by unfold t; ring

/-! #### Step 2.4d: Lemma 2.6 (`lb:grid`, lines 205–215) and Final Contradiction (lines 217–225) -/

private lemma length_filter_le_one_of_unique_getElem {α : Type*} (l : List α) (q : α → Bool)
    (huniq : ∀ (i j : Fin l.length), q (l[i.1]'i.2) = true → q (l[j.1]'j.2) = true → i = j) :
    (l.filter q).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      rw [List.filter_cons]
      by_cases ha : q a = true
      · simp only [ha, ↓reduceIte, List.length_cons]
        have hnil : rest.filter q = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hqx
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
          have heq := huniq ⟨0, by simp⟩ ⟨idx + 1, by simp [hidx]⟩ ha hqx
          have hval : (0 : ℕ) = idx + 1 := congrArg Fin.val heq
          omega
        simp [hnil]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        refine ih ?_
        intro i j hi hj
        have heq := huniq ⟨i.1 + 1, by simp [i.2]⟩ ⟨j.1 + 1, by simp [j.2]⟩ hi hj
        have hval : i.1 + 1 = j.1 + 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)

/-- **Lemma 2.6 (`lb:grid`, Section 2.4, lines 205–215)**:
in group `i + 1`, all but at most one effective transfer have `amount ≤ H'`, so by Eq. (5) and
`two_mul_div_α_succ_lt_two_mul_div_D` their created cells have length `< 2 * H / D n`.
Applying Lemma 2.4 to group `i + 1` gives `y = n * ℓ - 1 ∈ X_grid i` with
`|(n * L - 1) - y| ≤ 2 * n * Q * H / D`. -/
lemma lemma_2_6_shortfall_grid {n i : ℕ} (hn : 10 ≤ n)
    (sys : GlobalTransferSystem n)
    {U : Finset (Fin n)} (hU : 6 * k n ≤ U.card)
    {L H H' : ℝ} (hH'_pos : 0 < H') (hH'lt : H' < H)
    (hsep_R : R n i < H / H' ∨ R n i < H' / H)
    (h_atMostOne_H' :
      (open scoped Classical in
        (sys.effectiveTransfers.filter (fun τ => τ.group = i + 1 ∧ H' < τ.amount)).card) ≤ 1)
    {P_i X_i : Finset ℝ}
    (w_next : GroupGridWitness n U L sys.effectiveTransfers P_i (i + 1))
    (hX_i_mem :
      ∀ S : Finset (Fin ((sortedGridPts P_i).length - 1)),
        (n : ℝ) *
          (∑ j ∈ S,
            ((sortedGridPts P_i)[j.1 + 1]'(by omega) -
             (sortedGridPts P_i)[j.1]'(by omega))) - 1 ∈ X_i) :
    ∃ y ∈ X_i,
      |((n : ℝ) * L - 1) - y| ≤ 2 * (n : ℝ) * (Q n : ℝ) * H / D n := by
  classical
  set z : ℝ := 2 * H / D n
  have hH_pos : 0 < H := lt_trans hH'_pos hH'lt
  have hD_pos : 0 < D n := D_pos hn
  have hz_nn : 0 ≤ z := div_nonneg (by linarith) (le_of_lt hD_pos)
  have hz_gt : 2 * H' / α n (i + 1) < z :=
    two_mul_div_α_succ_lt_two_mul_div_D hn i hH'_pos hH'lt hsep_R
  set eff := effectiveSplits w_next.label w_next.splits
  -- At most one effective split in `eff` has `z < s.newLen`.
  have hexc : (eff.filter (fun s => decide (z < s.newLen))).length ≤ 1 := by
    refine length_filter_le_one_of_unique_getElem eff (fun s => decide (z < s.newLen)) ?_
    intro idx₁ idx₂ h₁ h₂
    have hmem_big : ∀ idx : Fin eff.length, decide (z < (eff[idx.1]'idx.2).newLen) = true →
        w_next.toGlobal idx ∈
          sys.effectiveTransfers.filter (fun τ => τ.group = i + 1 ∧ H' < τ.amount) := by
      intro idx hdec
      have hz_lt : z < (eff[idx.1]'idx.2).newLen := of_decide_eq_true hdec
      set τ := w_next.toGlobal idx
      have hτ_E : τ ∈ sys.effectiveTransfers := w_next.toGlobal_mem idx
      have hτ_tr : τ ∈ sys.transfers := sys.effectiveTransfers_subset hτ_E
      have hτ_grp : τ.group = i + 1 := w_next.toGlobal_group idx
      have hnew_le : (eff[idx.1]'idx.2).newLen ≤ 2 * τ.amount / α n (i + 1) := by
        calc (eff[idx.1]'idx.2).newLen ≤ τ.newLen := w_next.toGlobal_newLen idx
          _ ≤ 2 * τ.amount / α n τ.group := sys.newLen_le τ hτ_tr
          _ = 2 * τ.amount / α n (i + 1) := by rw [hτ_grp]
      have hdiv_lt : 2 * H' / α n (i + 1) < 2 * τ.amount / α n (i + 1) := by linarith
      have hα_pos : 0 < α n (i + 1) := α_succ_pos hn i
      rw [div_lt_div_iff_of_pos_right hα_pos] at hdiv_lt
      rw [Finset.mem_filter]
      exact ⟨hτ_E, hτ_grp, by linarith⟩
    have hm₁ := hmem_big idx₁ h₁
    have hm₂ := hmem_big idx₂ h₂
    have heq_glob : w_next.toGlobal idx₁ = w_next.toGlobal idx₂ :=
      Finset.card_le_one.mp h_atMostOne_H' _ hm₁ _ hm₂
    exact w_next.toGlobal_inj heq_glob
  obtain ⟨_u, _huU, S, hdiff⟩ :=
    lemma_2_4_color_fin hn w_next.hm w_next.hlenG w_next.hG_sorted w_next.hG_zero w_next.hG_one
      w_next.h0P w_next.h1P w_next.hP_sub w_next.hP_diff w_next.initCol w_next.label
      w_next.hsplits_len w_next.hnewLen_nn hU hz_nn w_next.hfinal_U hexc
  set ℓ := ∑ j ∈ S,
    ((sortedGridPts P_i)[j.1 + 1]'(by omega) - (sortedGridPts P_i)[j.1]'(by omega))
  refine ⟨(n : ℝ) * ℓ - 1, hX_i_mem S, ?_⟩
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc |((n : ℝ) * L - 1) - ((n : ℝ) * ℓ - 1)|
      = |(n : ℝ) * (L - ℓ)| := by congr 1; ring
    _ = (n : ℝ) * |L - ℓ| := by rw [abs_mul, abs_of_nonneg hn_nn]
    _ ≤ (n : ℝ) * ((Q n : ℝ) * z) := mul_le_mul_of_nonneg_left hdiff hn_nn
    _ = 2 * (n : ℝ) * (Q n : ℝ) * H / D n := by unfold z; ring

/-- **Final Proof of Contradiction (Section 2.4, lines 217–225)**:
combining Step 2.4a, Step 2.4b, Lemma 2.5, and Lemma 2.6 with log-interval avoidance at the
chronologically last retained transfer `τ* ∈ T` derives `False`. -/
theorem section_2_4_contradiction {n : ℕ} (hn : 10 ≤ n)
    (sys : GlobalTransferSystem n)
    (alloc : SignedGroupAllocation n sys.effectiveTransfers)
    (P_grid X_grid : ℕ → Finset ℝ)
    (hP0 : P_grid 0 = ({0, 1} : Finset ℝ))
    (witness : ∀ g ∈ Finset.Icc 1 (k n),
      GroupGridWitness n alloc.U alloc.L sys.effectiveTransfers (P_grid (g - 1)) g)
    (hX_grid_mem : ∀ i : ℕ, 1 ≤ i → i < k n →
      ∀ S : Finset (Fin ((sortedGridPts (P_grid i)).length - 1)),
        (n : ℝ) *
          (∑ j ∈ S,
            ((sortedGridPts (P_grid i))[j.1 + 1]'(by omega) -
             (sortedGridPts (P_grid i))[j.1]'(by omega))) - 1 ∈ X_grid i)
    (hX_before_sub : ∀ i : ℕ, 1 ≤ i → i < k n →
      ∀ τ ∈ sys.transfers, i * (k n) ^ 2 < τ.time → X_grid i ⊆ sys.X_before τ) :
    False := by
  classical
  -- Step 2.4a: Group 1 has at least 2 effective transfers in `E = sys.effectiveTransfers`.
  have hg1_mem : 1 ∈ Finset.Icc 1 (k n) := Finset.mem_Icc.mpr ⟨le_rfl, one_le_k hn⟩
  have w1 : GroupGridWitness n alloc.U alloc.L sys.effectiveTransfers ({0, 1} : Finset ℝ) 1 := by
    have w := witness 1 hg1_mem
    simpa [hP0] using w
  obtain ⟨hG1_card, _hk2⟩ :=
    group_one_card_and_two_le_k hn sys alloc.U_card
      (alloc.one_div_n_le_L hn) (alloc.L_le_one_div_card_U hn) w1
  -- Step 2.4b: Decreasing-transfer thresholds `0 < H' < H` in group `1 ≤ i < k n`.
  obtain ⟨i, H, H', τ_H, _τ_H', ⟨hi1, hik⟩, ⟨hH'_pos, hH'ltH⟩,
      ⟨_hτH_E, _hτH_grp, hτH_amt, hτH_time⟩, _hτH'_spec,
      hsep_R, h_atMostOne_H', hτH_T, h_atMostOne_T, _h_disc_lt, h_disc_sum⟩ :=
    exists_decreasing_transfer_thresholds hn sys hG1_card
  set T := sys.effectiveTransfers.filter (fun τ => H ≤ τ.amount)
  have hH_pos : 0 < H := lt_trans hH'_pos hH'ltH
  -- Step 2.4c (Lemma 2.5): shortfall sum `S = ∑_{τ ∈ T} c_τ h_τ` within `2 n Q H / D` of `X`.
  have hT_sub : T ⊆ sys.effectiveTransfers := Finset.filter_subset _ _
  have hE_eff : ∀ τ ∈ sys.effectiveTransfers, τ.rPlus ≠ τ.rMinus := by
    intro τ hτ
    exact of_decide_eq_true (Finset.mem_filter.mp hτ).2
  have hE_grp : ∀ τ ∈ sys.effectiveTransfers, τ.group ∈ Finset.Icc 1 (k n) := by
    intro τ hτ
    have hgb := sys.group_bounds τ (sys.effectiveTransfers_subset hτ)
    exact Finset.mem_Icc.mpr ⟨hgb.1, le_of_lt hgb.2⟩
  have hE_pos : ∀ τ ∈ sys.effectiveTransfers, 0 < τ.amount :=
    fun τ hτ => sys.amount_pos hn (sys.effectiveTransfers_subset hτ)
  have hT_ge : ∀ τ ∈ T, H ≤ τ.amount :=
    fun τ hτ => (Finset.mem_filter.mp hτ).2
  obtain ⟨c, hc_12, _hc_zero, hX_S⟩ :=
    lemma_2_5_shortfall_sum hn hT_sub hE_eff hE_grp hE_pos hH_pos hT_ge
      h_atMostOne_T h_disc_sum alloc
  set S : ℝ := ∑ τ ∈ T, (c τ : ℝ) * τ.amount
  -- Step 2.4d (Lemma 2.6): grid target `y ∈ X_grid i` within `2 n Q H / D` of `X`.
  have hi_next_mem : i + 1 ∈ Finset.Icc 1 (k n) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have w_next : GroupGridWitness n alloc.U alloc.L sys.effectiveTransfers (P_grid i) (i + 1) := by
    have w := witness (i + 1) hi_next_mem
    simpa using w
  obtain ⟨y, hy_Xi, hX_y⟩ :=
    lemma_2_6_shortfall_grid hn sys alloc.U_card hH'_pos hH'ltH hsep_R
      (h_atMostOne_H' (i + 1)) w_next (hX_grid_mem i hi1 hik)
  -- Return to chronological query order: pick `τ* ∈ T` maximizing `τ.time`.
  have hT_ne : T.Nonempty := ⟨τ_H, hτH_T⟩
  obtain ⟨τ_star, hτ_star_T, hτ_star_max⟩ :=
    Finset.exists_max_image T GlobalTransfer.time hT_ne
  have hτ_star_tr : τ_star ∈ sys.transfers :=
    sys.effectiveTransfers_subset (hT_sub hτ_star_T)
  have htime_star : i * (k n) ^ 2 < τ_star.time :=
    lt_of_lt_of_le hτH_time (hτ_star_max τ_H hτH_T)
  have hy_Xbef : y ∈ sys.X_before τ_star :=
    hX_before_sub i hi1 hik τ_star hτ_star_tr htime_star hy_Xi
  have hy_ins : y ∈ insert (0 : ℝ) (sys.X_before τ_star) :=
    Finset.mem_insert_of_mem hy_Xbef
  -- Show `f := |y - (S - c(τ*) * τ*.amount)| ∈ distanceSet (X_before τ*) (amounts_before τ*)`.
  set hs := sys.amounts_before τ_star
  set F := distanceSet (sys.X_before τ_star) hs
  have hF_card : F.card < M n :=
    distanceSet_card_lt_M (sys.X_before_card τ_star hτ_star_tr)
      (sys.amounts_before_len τ_star hτ_star_tr)
  have hex_idx : ∀ x : {τ // τ ∈ T.erase τ_star},
      ∃ r : Fin hs.length, hs[r.1]'r.2 = x.1.amount := by
    intro x
    have hx_ne : x.1 ≠ τ_star := (Finset.mem_erase.mp x.2).1
    have hx_T : x.1 ∈ T := (Finset.mem_erase.mp x.2).2
    have hx_tr : x.1 ∈ sys.transfers := sys.effectiveTransfers_subset (hT_sub hx_T)
    have hle : x.1.time ≤ τ_star.time := hτ_star_max x.1 hx_T
    have hne_time : x.1.time ≠ τ_star.time :=
      fun heq => hx_ne (sys.time_inj hx_tr hτ_star_tr heq)
    have hlt_time : x.1.time < τ_star.time := lt_of_le_of_ne hle hne_time
    have hmem_hs : x.1.amount ∈ hs :=
      sys.amounts_before_mem τ_star hτ_star_tr x.1 hx_tr hlt_time
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem_hs
    exact ⟨⟨idx, hidx⟩, heq⟩
  let φ : {τ // τ ∈ T.erase τ_star} → Fin hs.length := fun x => (hex_idx x).choose
  have hφ_spec : ∀ x : {τ // τ ∈ T.erase τ_star}, hs[(φ x).1]'(φ x).2 = x.1.amount :=
    fun x => (hex_idx x).choose_spec
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ heq
    ext1
    have h1 := hφ_spec x₁
    have h2 := hφ_spec x₂
    simp only [heq] at h1
    have hamt : x₁.1.amount = x₂.1.amount := h1.symm.trans h2
    exact sys.amount_inj hn
      (sys.effectiveTransfers_subset (hT_sub (Finset.mem_erase.mp x₁.2).2))
      (sys.effectiveTransfers_subset (hT_sub (Finset.mem_erase.mp x₂.2).2))
      hamt
  let c_list : Fin hs.length → ℕ := fun r =>
    if h : ∃ x : {τ // τ ∈ T.erase τ_star}, φ x = r then c (h.choose.1) else 0
  have hc_list_le : ∀ r : Fin hs.length, c_list r ≤ 2 := by
    intro r
    unfold c_list
    split_ifs with h
    · have hT_mem : h.choose.1 ∈ T := (Finset.mem_erase.mp h.choose.2).2
      rcases hc_12 h.choose.1 hT_mem with h1 | h2 <;> omega
    · omega
  have hsum_earlier :
      (∑ r : Fin hs.length, (c_list r : ℝ) * hs[r.1]'r.2) =
        S - (c τ_star : ℝ) * τ_star.amount := by
    set img := (Finset.univ : Finset {τ // τ ∈ T.erase τ_star}).image φ
    have hsup :
        (∑ r : Fin hs.length, (c_list r : ℝ) * hs[r.1]'r.2) =
          ∑ r ∈ img, (c_list r : ℝ) * hs[r.1]'r.2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro r _ hr_not
      have hno : ¬ ∃ x : {τ // τ ∈ T.erase τ_star}, φ x = r := by
        rintro ⟨x, rfl⟩
        exact hr_not (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
      simp only [c_list, hno, ↓reduceDIte, Nat.cast_zero, zero_mul]
    rw [hsup, Finset.sum_image (fun x _ y _ h => hφ_inj h)]
    have hcongr :
        (∑ x : {τ // τ ∈ T.erase τ_star}, (c_list (φ x) : ℝ) * hs[(φ x).1]'(φ x).2) =
          ∑ x ∈ (T.erase τ_star).attach, (c x.1 : ℝ) * x.1.amount := by
      rw [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl ?_
      intro x _
      have hex : ∃ x' : {τ // τ ∈ T.erase τ_star}, φ x' = φ x := ⟨x, rfl⟩
      have hchoose : hex.choose = x := hφ_inj hex.choose_spec
      have hcl : c_list (φ x) = c x.1 := by
        simp only [c_list, hex, ↓reduceDIte, hchoose]
      rw [hcl, hφ_spec x]
    rw [hcongr, Finset.sum_attach (T.erase τ_star) (fun τ => (c τ : ℝ) * τ.amount)]
    have herase := Finset.sum_erase_add T (fun τ => (c τ : ℝ) * τ.amount) hτ_star_T
    linarith
  set f : ℝ := |y - (S - (c τ_star : ℝ) * τ_star.amount)|
  have hf_mem : f ∈ F := by
    unfold f
    rw [← hsum_earlier]
    exact abs_sub_sum_nat_mem_distanceSet hy_ins c_list hc_list_le
  -- Estimate `|f - c(τ*) * τ*.amount| ≤ |y - S| ≤ 4 n Q H / D < τ*.amount / 2`:
  have hc_star : ((c τ_star : ℕ) : ℝ) = 1 ∨ ((c τ_star : ℕ) : ℝ) = 2 := by
    rcases hc_12 τ_star hτ_star_T with h1 | h2
    · left; exact_mod_cast h1
    · right; exact_mod_cast h2
  have hch_nn : 0 ≤ (c τ_star : ℝ) * τ_star.amount :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt (sys.amount_pos hn hτ_star_tr))
  have hf_sub_le : |f - (c τ_star : ℝ) * τ_star.amount| ≤ |y - S| := by
    have hrev := abs_abs_sub_abs_le_abs_sub
      (y - (S - (c τ_star : ℝ) * τ_star.amount))
      ((c τ_star : ℝ) * τ_star.amount)
    rw [abs_of_nonneg hch_nn] at hrev
    have hring : y - (S - (c τ_star : ℝ) * τ_star.amount) -
        (c τ_star : ℝ) * τ_star.amount = y - S := by ring
    rwa [hring] at hrev
  have hy_S_le : |y - S| ≤ 4 * (n : ℝ) * (Q n : ℝ) * H / D n := by
    set X := (n : ℝ) * alloc.L - 1
    calc |y - S| = |(X - S) - (X - y)| := by congr 1; ring
      _ ≤ |X - S| + |X - y| := abs_sub _ _
      _ ≤ 2 * (n : ℝ) * (Q n : ℝ) * H / D n + 2 * (n : ℝ) * (Q n : ℝ) * H / D n :=
          add_le_add hX_S hX_y
      _ = 4 * (n : ℝ) * (Q n : ℝ) * H / D n := by ring
  have hlt_half : 4 * (n : ℝ) * (Q n : ℝ) * H / D n < τ_star.amount / 2 := by
    have hfrac : 4 * (n : ℝ) * (Q n : ℝ) / D n < 1 / 2 :=
      four_mul_n_mul_Q_div_D_lt_half hn
    have hH_le_star : H ≤ τ_star.amount := hT_ge τ_star hτ_star_T
    have heq : 4 * (n : ℝ) * (Q n : ℝ) * H / D n =
        (4 * (n : ℝ) * (Q n : ℝ) / D n) * H := by ring
    rw [heq]
    nlinarith
  have habs_lt : |f - (c τ_star : ℝ) * τ_star.amount| < τ_star.amount / 2 :=
    lt_of_le_of_lt (le_trans hf_sub_le hy_S_le) hlt_half
  rw [sys.amount_eq τ_star hτ_star_tr] at habs_lt
  exact not_abs_sub_coeff_mul_lt_half hn τ_star.group
    (sys.scale_pos τ_star hτ_star_tr) hF_card hf_mem hc_star habs_lt

end LeanCubic.LowerBound
