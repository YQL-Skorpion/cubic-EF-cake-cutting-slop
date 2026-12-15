import Mathlib

/-!
# Section 4.1: Splitting the group or paying the slacks

This file formalizes the numerical content of Section 4.1 of `good_docs/near_cubic.tex`
(lines 458–499, PDF pp. 8–9).

* `gapMid_spec`: cutting the values of a recorded part `T` at the midpoint of a largest gap
  gives two nonempty sides, each value at distance at least `d/(2(k-1))` from the midpoint.
* `MeasuredSplit`: the input that Section 2 requires of a fractional plan.
* `splitRate_nonneg`, `splitRate_sum`, `splitRate_planned`, `split_within`, `split_across`,
  `split_gain_ge`, `split_beta` and `measuredSplit_of_gap`: the two-cell plan is a measured split
  with `S = 3s/4` and `β = s d/(1000 k^2)` whenever `E ≤ τ_k β`.
* `measuredSplit_null`: with null buyers, the credits alone give a measured split with `β = s/2`.
* `payRefs_spec`, `matched_not_marked`, `grant_discrepancy_split` and `payTheSlacks_retire`:
  paying the slacks, with its two branches.
* `entry_credits`, `measuredSplit_on_entry` and `measuredSplit_sink`: a non-elementary open graph
  splits off a sink component with `β = N^{-5}`, and a split on a part of `U` has `s ≥ 3/4`
  and `E = 0`.

Physical cutting is abstracted away. A piece enters only through the values `v_i` of the buyers,
in units of the bank being divided. The bound `p_j ≤ k τ_k` on the supporting credits of a
maximum-weight matching, which Section 1 derives from the entry shortfall `τ_k`, is a hypothesis.
-/

namespace LeanAlmostCubic.Section4

/-- The scale `N = 1000k` of Section 4. -/
def N_scale (k : ℕ) : ℕ := 1000 * k

/-- The entry shortfall bound `τ_k = (1000k)^{-12}`. -/
noncomputable def tau (k : ℕ) : ℝ := ((1000 * (k : ℝ)))⁻¹ ^ 12

variable {k : ℕ}

/-! ### The midpoint of a largest gap -/

/-- The smallest value of `vT` above `x`, or `x` itself if there is none. -/
noncomputable def nextAbove (vT : Fin k → ℝ) (x : ℝ) : ℝ :=
  if h : ((Finset.univ.image vT).filter (x < ·)).Nonempty then
    ((Finset.univ.image vT).filter (x < ·)).min' h
  else x

/-- The gap between a value `x` and the next value above it. -/
noncomputable def gapAbove (vT : Fin k → ℝ) (x : ℝ) : ℝ := nextAbove vT x - x

/-- The values of `vT` below the top value, i.e., the lower ends of the consecutive gaps. -/
noncomputable def lowerVals (vT : Fin k → ℝ) : Finset ℝ :=
  (Finset.univ.image vT).filter (fun x => ∃ i, x < vT i)

/-- The length of a largest consecutive gap of the sorted values. -/
noncomputable def largestGap (vT : Fin k → ℝ) : ℝ :=
  if h : (lowerVals vT).Nonempty then (lowerVals vT).sup' h (gapAbove vT) else 0

/-- The lower end of the lowest largest gap. -/
noncomputable def gapLow (vT : Fin k → ℝ) : ℝ :=
  if h : ((lowerVals vT).filter (fun x => gapAbove vT x = largestGap vT)).Nonempty then
    ((lowerVals vT).filter (fun x => gapAbove vT x = largestGap vT)).min' h
  else 0

/-- The midpoint `m` of the lowest largest gap. -/
noncomputable def gapMid (vT : Fin k → ℝ) : ℝ := (gapLow vT + nextAbove vT (gapLow vT)) / 2

/-- The high side `H` of the cut at the midpoint `m`. -/
noncomputable def highSide (vT : Fin k → ℝ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => gapMid vT < vT i)

lemma nextAbove_spec (vT : Fin k → ℝ) {x : ℝ} (hx : x ∈ lowerVals vT) :
    (∃ i, nextAbove vT x = vT i) ∧ x < nextAbove vT x ∧
      ∀ i, x < vT i → nextAbove vT x ≤ vT i := by
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hx).2
  have hne : ((Finset.univ.image vT).filter (x < ·)).Nonempty :=
    ⟨vT j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hj⟩⟩
  have hdef : nextAbove vT x = ((Finset.univ.image vT).filter (x < ·)).min' hne := by
    unfold nextAbove; rw [dite_eq_left hne]
  have hmem := Finset.min'_mem _ hne
  rw [← hdef] at hmem
  obtain ⟨hmem1, hmem2⟩ := Finset.mem_filter.mp hmem
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem1
  refine ⟨⟨i, hi.symm⟩, hmem2, fun l hl => ?_⟩
  rw [hdef]
  exact Finset.min'_le _ _
    (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hl⟩)

lemma gapAbove_pos (vT : Fin k → ℝ) {x : ℝ} (hx : x ∈ lowerVals vT) : 0 < gapAbove vT x := by
  have := (nextAbove_spec vT hx).2.1
  unfold gapAbove; linarith

lemma lowerVals_nonempty (vT : Fin k → ℝ) {a b : Fin k} (hab : vT a < vT b) :
    (lowerVals vT).Nonempty :=
  ⟨vT a, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), b, hab⟩⟩

lemma gapAbove_le_largestGap (vT : Fin k → ℝ) {x : ℝ} (hx : x ∈ lowerVals vT) :
    gapAbove vT x ≤ largestGap vT := by
  unfold largestGap
  rw [dite_eq_left ⟨x, hx⟩]
  exact Finset.le_sup' _ hx

lemma gapLow_spec (vT : Fin k → ℝ) (hne : (lowerVals vT).Nonempty) :
    gapLow vT ∈ lowerVals vT ∧ gapAbove vT (gapLow vT) = largestGap vT := by
  have hne' : ((lowerVals vT).filter (fun x => gapAbove vT x = largestGap vT)).Nonempty := by
    obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup' hne (gapAbove vT)
    refine ⟨y, Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
    unfold largestGap; rw [dite_eq_left hne]; exact hyeq.symm
  have hdef : gapLow vT =
      ((lowerVals vT).filter (fun x => gapAbove vT x = largestGap vT)).min' hne' := by
    unfold gapLow; rw [dite_eq_left hne']
  have hmem := Finset.min'_mem _ hne'
  rw [← hdef] at hmem
  exact Finset.mem_filter.mp hmem

/-- The values of `vT` in `[lo, w)`. -/
noncomputable def valsBetween (vT : Fin k → ℝ) (lo w : ℝ) : Finset ℝ :=
  (Finset.univ.image vT).filter (fun v => lo ≤ v ∧ v < w)

/-- Climbing from `lo` to a value `w`, each consecutive gap is at most the largest gap. -/
lemma climb_le (vT : Fin k → ℝ) (lo : ℝ) (hlo : ∃ a, vT a = lo) (g : ℝ)
    (hg : ∀ x ∈ lowerVals vT, gapAbove vT x ≤ g) (hg0 : 0 ≤ g) :
    ∀ n : ℕ, ∀ b : Fin k, lo ≤ vT b → (valsBetween vT lo (vT b)).card ≤ n →
      vT b - lo ≤ (valsBetween vT lo (vT b)).card * g := by
  obtain ⟨a, rfl⟩ := hlo
  intro n
  induction n with
  | zero =>
    intro b hab hcard
    rcases hab.lt_or_eq with hlt | heq
    · have : vT a ∈ valsBetween vT (vT a) (vT b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), le_rfl, hlt⟩
      have := Finset.card_pos.mpr ⟨_, this⟩
      omega
    · rw [heq, sub_self]; positivity
  | succ n ih =>
    intro b hab hcard
    rcases hab.lt_or_eq with hlt | heq
    swap
    · rw [heq, sub_self]; positivity
    -- the largest value below `vT b`
    set below := (Finset.univ.image vT).filter (· < vT b) with hbelow
    have hbne : below.Nonempty :=
      ⟨vT a, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hlt⟩⟩
    set u := below.max' hbne with hu
    have humem : u ∈ below := Finset.max'_mem _ _
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp humem
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hu1
    have hau : vT a ≤ u :=
      Finset.le_max' below (vT a) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hlt⟩)
    have hulow : u ∈ lowerVals vT := Finset.mem_filter.mpr ⟨hu1, b, hu2⟩
    obtain ⟨⟨i, hi⟩, hxlt, hxle⟩ := nextAbove_spec vT hulow
    -- the next value above `u` is `vT b`
    have hnext : nextAbove vT u = vT b := by
      apply le_antisymm (hxle b hu2)
      by_contra hcon
      push Not at hcon
      have : vT i ≤ u := Finset.le_max' below (vT i)
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hi ▸ hcon⟩)
      linarith
    have hgap : vT b - u ≤ g := by
      have := hg u hulow; unfold gapAbove at this; rw [hnext] at this; exact this
    -- counting
    have hsub : valsBetween vT (vT a) u ⊆ (valsBetween vT (vT a) (vT b)).erase u := by
      intro v hv
      obtain ⟨hv1, hv2, hv3⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_erase.mpr ⟨hv3.ne, Finset.mem_filter.mpr ⟨hv1, hv2, hv3.trans hu2⟩⟩
    have humem2 : u ∈ valsBetween vT (vT a) (vT b) := Finset.mem_filter.mpr ⟨hu1, hau, hu2⟩
    have hcardlt : (valsBetween vT (vT a) u).card + 1 ≤ (valsBetween vT (vT a) (vT b)).card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem humem2] at h1
      have h2 := Finset.card_pos.mpr ⟨_, humem2⟩
      omega
    have ih' := ih c (hc ▸ hau) (by rw [hc]; omega)
    rw [hc] at ih'
    have hcast : ((valsBetween vT (vT a) u).card : ℝ) + 1 ≤
        ((valsBetween vT (vT a) (vT b)).card : ℝ) := by exact_mod_cast hcardlt
    nlinarith

/-- A largest consecutive gap is at least `d / (k - 1)` when two values differ by `d`. -/
lemma largestGap_ge (vT : Fin k → ℝ) {a b : Fin k} {d : ℝ} (hd : 0 < d) (hab : d ≤ vT b - vT a) :
    d ≤ ((k : ℝ) - 1) * largestGap vT := by
  have hlt : vT a < vT b := by linarith
  have hne := lowerVals_nonempty vT hlt
  have hg0 : 0 ≤ largestGap vT := by
    obtain ⟨x, hx⟩ := hne
    exact (gapAbove_pos vT hx).le.trans (gapAbove_le_largestGap vT hx)
  have hclimb := climb_le vT (vT a) ⟨a, rfl⟩ (largestGap vT)
    (fun x hx => gapAbove_le_largestGap vT hx) hg0 _ b hlt.le le_rfl
  have hcard : (valsBetween vT (vT a) (vT b)).card + 1 ≤ k := by
    have hsub : valsBetween vT (vT a) (vT b) ⊆ (Finset.univ.image vT).erase (vT b) := by
      intro v hv
      obtain ⟨hv1, -, hv3⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_erase.mpr ⟨hv3.ne, hv1⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))] at h1
    have h2 : (Finset.univ.image vT).card ≤ k := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := vT)
    have h3 := Finset.card_pos.mpr ⟨vT b, Finset.mem_image_of_mem vT (Finset.mem_univ b)⟩
    omega
  have hcast : ((valsBetween vT (vT a) (vT b)).card : ℝ) ≤ (k : ℝ) - 1 := by
    have : ((valsBetween vT (vT a) (vT b)).card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hcard
    linarith
  nlinarith

/-- **Largest-gap midpoint.** If two values of `vT` differ by at least `d > 0`, cutting at the
midpoint `m` of a largest gap gives two nonempty sides, and every value lies at least
`d / (2(k - 1))` away from `m`. -/
theorem gapMid_spec (vT : Fin k → ℝ) (hv : ∀ i, 0 ≤ vT i ∧ vT i ≤ 1) {d : ℝ} (hd : 0 < d)
    (hab : ∃ a b, d ≤ vT b - vT a) :
    (0 ≤ gapMid vT ∧ gapMid vT ≤ 1) ∧
    (0 < (highSide vT).card ∧ (highSide vT).card < k) ∧
    (∀ i ∈ highSide vT, d / (2 * ((k : ℝ) - 1)) ≤ vT i - gapMid vT) ∧
    (∀ i ∉ highSide vT, d / (2 * ((k : ℝ) - 1)) ≤ gapMid vT - vT i) := by
  obtain ⟨a, b, hab⟩ := hab
  have hlt : vT a < vT b := by linarith
  have hne := lowerVals_nonempty vT hlt
  obtain ⟨hlow, hgapeq⟩ := gapLow_spec vT hne
  obtain ⟨⟨j, hj⟩, hxlt, hxle⟩ := nextAbove_spec vT hlow
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hlow).1
  have hg := largestGap_ge vT hd hab
  have hk1 : (1 : ℝ) < k := by
    by_contra hcon
    push Not at hcon
    have : ((k : ℝ) - 1) * largestGap vT ≤ 0 := by
      have := (gapAbove_pos vT hlow); rw [hgapeq] at this
      nlinarith
    linarith
  have hhalf : d / (2 * ((k : ℝ) - 1)) ≤ largestGap vT / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hmid_up : nextAbove vT (gapLow vT) - gapMid vT = largestGap vT / 2 := by
    rw [← hgapeq]; unfold gapMid gapAbove; ring
  have hmid_lo : gapMid vT - gapLow vT = largestGap vT / 2 := by
    rw [← hgapeq]; unfold gapMid gapAbove; ring
  have hgpos : 0 < largestGap vT := by
    have := gapAbove_pos vT hlow; rwa [hgapeq] at this
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have := (hv i₀).1; have := (hv j).1; unfold gapMid; rw [hj, ← hi₀]; linarith
  · have := (hv i₀).2; have := (hv j).2; unfold gapMid; rw [hj, ← hi₀]; linarith
  · refine Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    linarith
  · have hi₀n : i₀ ∉ highSide vT := by
      intro h; have := (Finset.mem_filter.mp h).2; rw [hi₀] at this; linarith
    calc (highSide vT).card < (Finset.univ : Finset (Fin k)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun h => hi₀n (h ▸ Finset.mem_univ _)⟩)
      _ = k := by simp
  · intro i hi
    have hmi := (Finset.mem_filter.mp hi).2
    have := hxle i (by linarith)
    linarith
  · intro i hi
    have hmi : vT i ≤ gapMid vT := by
      by_contra hcon; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
    have hle : vT i ≤ gapLow vT := by
      by_contra hcon; push Not at hcon; have := hxle i hcon; linarith
    linarith


/-! ### Fractional plans and measured splits (Section 2) -/

/-- Buyer `i`'s planned value of label `j`: her value `pre i j` before the division plus the
planned addition `∑_c w i c * rate c j`, where `w i c` is her value of cell `c` in bank units. -/
noncomputable def plannedVal {n : ℕ} (pre : Fin k → Fin k → ℝ) (w : Fin k → Fin n → ℝ)
    (rate : Fin n → Fin k → ℝ) (i j : Fin k) : ℝ :=
  pre i j + ∑ c, w i c * rate c j

/-- The input of a division in Section 2, a **measured split**. The bank is split into `n`
recorded cells, and positive buyer `i` values cell `c` at `w i c` in bank units. The plan
gives label `ℓ` rate `rate c ℓ` on cell `c` and leaves the constant rate `S ≥ β > 0`
unspent. Label `j` belongs to the group `grp (M.symm j)` of its matched buyer. Each positive
buyer has planned shortfall at most `τ_k β` inside her group and advantage at least `4β`
over every open outside label. A null buyer (outside `pos`) holds an actual open favorite,
where `pre i` records her actual values. After separating the null buyers there are at
least two groups. -/
structure MeasuredSplit {n : ℕ} {ι : Type*} (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k))
    (pos : Finset (Fin k)) (grp : Fin k → ι) (pre : Fin k → Fin k → ℝ)
    (w : Fin k → Fin n → ℝ) (rate : Fin n → Fin k → ℝ) (S β : ℝ) : Prop where
  cell_nonneg : ∀ i ∈ pos, ∀ c, 0 ≤ w i c
  cell_sum : ∀ i ∈ pos, ∑ c, w i c = 1
  rate_nonneg : ∀ c ℓ, 0 ≤ rate c ℓ
  unspent : ∀ c, ∑ ℓ, rate c ℓ = 1 - S
  beta_pos : 0 < β
  beta_le : β ≤ S
  within : ∀ i ∈ pos, ∀ j, G i j → grp (M.symm j) = grp i →
    plannedVal pre w rate i j - plannedVal pre w rate i (M i) ≤ tau k * β
  across : ∀ i ∈ pos, ∀ j, G i j → grp (M.symm j) ≠ grp i →
    4 * β ≤ plannedVal pre w rate i (M i) - plannedVal pre w rate i j
  null_fav : ∀ i ∉ pos, ∀ j, G i j → pre i j ≤ pre i (M i)
  two_groups : ∃ i ∈ pos, ∃ i', i' ∉ pos ∨ (i' ∈ pos ∧ grp i' ≠ grp i)

/-- The supported slack `s_T(i, j)` of a table `T` at the matching `M` with credits `p`. -/
def supportedSlack (T : Fin k → Fin k → ℝ) (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ)
    (i j : Fin k) : ℝ :=
  T i (M i) + p (M i) - p j - T i j

/-! ### Splitting the group at a largest gap -/

/-- The rate of label `ℓ` in the measured split, on a cell where the indicator of `T` is `x`
(`x = 1` on `T` and `x = 0` on `U \ T`). The label `ℓ = M i` belongs to buyer `i = M⁻¹ ℓ`. -/
noncomputable def splitRate (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (s m : ℝ)
    (H : Finset (Fin k)) (x : ℝ) (ℓ : Fin k) : ℝ :=
  p ℓ + s / (4 * k) + s / (8 * k) * ((if M.symm ℓ ∈ H then 1 else 0) - (H.card : ℝ) / k) * (x - m)

/-- The rate on the recorded part `T`. -/
noncomputable def rateOnT (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (s m : ℝ)
    (H : Finset (Fin k)) : Fin k → ℝ :=
  splitRate M p s m H 1

/-- The rate on the rest `U \ T` of the bank. -/
noncomputable def rateOffT (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (s m : ℝ)
    (H : Finset (Fin k)) : Fin k → ℝ :=
  splitRate M p s m H 0

/-- The two cells `T` and `U \ T`: buyer `i` values them at `vT i` and `1 - vT i`. -/
def splitW (vT : Fin k → ℝ) : Fin k → Fin 2 → ℝ := fun i => ![vT i, 1 - vT i]

/-- The rates of the measured split on the two cells. -/
noncomputable def splitRates (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (s m : ℝ)
    (H : Finset (Fin k)) : Fin 2 → Fin k → ℝ :=
  ![rateOnT M p s m H, rateOffT M p s m H]

lemma splitRate_apply (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (s m : ℝ) (H : Finset (Fin k))
    (x : ℝ) (i : Fin k) :
    splitRate M p s m H x (M i) =
      p (M i) + s / (4 * k) + s / (8 * k) * ((if i ∈ H then 1 else 0) - (H.card : ℝ) / k) * (x - m) := by
  unfold splitRate; rw [Equiv.symm_apply_apply]

/-- **Item 1.** The rates are nonnegative. -/
theorem splitRate_nonneg (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j)
    {s m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m ∧ m ≤ 1) (H : Finset (Fin k)) {x : ℝ}
    (hx : x = 0 ∨ x = 1) (ℓ : Fin k) : 0 ≤ splitRate M p s m H x ℓ := by
  unfold splitRate
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ℓ.elim0
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hH : (H.card : ℝ) ≤ k := by
    have := Finset.card_le_univ H; simp only [Fintype.card_fin] at this; exact_mod_cast this
  have hHk0 : 0 ≤ (H.card : ℝ) / k := by positivity
  have hHk1 : (H.card : ℝ) / k ≤ 1 := by rw [div_le_one hkr]; exact hH
  have hind : |(if M.symm ℓ ∈ H then (1 : ℝ) else 0) - (H.card : ℝ) / k| ≤ 1 := by
    rw [abs_le]; split_ifs <;> constructor <;> linarith
  have hxm : |x - m| ≤ 1 := by
    rw [abs_le]; rcases hx with rfl | rfl <;> constructor <;> linarith
  have hprod : |((if M.symm ℓ ∈ H then (1 : ℝ) else 0) - (H.card : ℝ) / k) * (x - m)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg ((if M.symm ℓ ∈ H then (1 : ℝ) else 0) - (H.card : ℝ) / k),
      abs_nonneg (x - m)]
  have h8 : 0 ≤ s / (8 * k) := by positivity
  have hlow := neg_abs_le (((if M.symm ℓ ∈ H then (1 : ℝ) else 0) - (H.card : ℝ) / k) * (x - m))
  have : s / (8 * k) * (-1) ≤
      s / (8 * k) * (((if M.symm ℓ ∈ H then (1 : ℝ) else 0) - (H.card : ℝ) / k) * (x - m)) :=
    mul_le_mul_of_nonneg_left (by linarith) h8
  have h48 : s / (4 * k) = 2 * (s / (8 * k)) := by field_simp; ring
  have := hp ℓ
  nlinarith

/-- **Item 2.** On every cell the rates sum to `1 - 3s/4`, so they leave the constant rate
`3s/4` unspent. -/
theorem splitRate_sum (M : Equiv.Perm (Fin k)) (hk : 0 < k) (p : Fin k → ℝ) {s : ℝ}
    (hsdef : s = 1 - ∑ j, p j) (m : ℝ) (H : Finset (Fin k)) (x : ℝ) :
    ∑ ℓ, splitRate M p s m H x ℓ = 1 - 3 * s / 4 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hind : ∑ ℓ : Fin k, ((if M.symm ℓ ∈ H then (1 : ℝ) else 0) - (H.card : ℝ) / k) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp M.symm (fun i => if i ∈ H then (1 : ℝ) else 0)]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  unfold splitRate
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : ∑ ℓ : Fin k, s / (8 * k) * ((if M.symm ℓ ∈ H then (1 : ℝ) else 0) - (H.card : ℝ) / k)
      * (x - m) = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hind]; ring
  rw [this]
  field_simp
  rw [hsdef]; ring

/-- **Item 3.** Buyer `i`'s planned addition to label `M i'`: the last factor of the rate has
mean `vT i - m` in her row. -/
theorem splitRate_planned (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (s m : ℝ)
    (H : Finset (Fin k)) (vT : Fin k → ℝ) (i i' : Fin k) :
    vT i * rateOnT M p s m H (M i') + (1 - vT i) * rateOffT M p s m H (M i') =
      p (M i') + s / (4 * k) +
        s / (8 * k) * ((if i' ∈ H then 1 else 0) - (H.card : ℝ) / k) * (vT i - m) := by
  unfold rateOnT rateOffT
  rw [splitRate_apply, splitRate_apply]; ring

lemma splitW_plannedVal (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (s m : ℝ)
    (H : Finset (Fin k)) (vT : Fin k → ℝ) (pre : Fin k → Fin k → ℝ) (i i' : Fin k) :
    plannedVal pre (splitW vT) (splitRates M p s m H) i (M i') =
      pre i (M i') + p (M i') + s / (4 * k) +
        s / (8 * k) * ((if i' ∈ H then 1 else 0) - (H.card : ℝ) / k) * (vT i - m) := by
  unfold plannedVal
  rw [Fin.sum_univ_two]
  simp only [splitW, splitRates, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [splitRate_planned]; ring

/-- The planned shortfall of buyer `i` for label `M i'` in the measured split. -/
lemma splitW_shortfall (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (s m : ℝ)
    (H : Finset (Fin k)) (vT : Fin k → ℝ) (pre : Fin k → Fin k → ℝ) (i i' : Fin k) :
    plannedVal pre (splitW vT) (splitRates M p s m H) i (M i') -
        plannedVal pre (splitW vT) (splitRates M p s m H) i (M i) =
      ((pre i (M i') + p (M i')) - (pre i (M i) + p (M i))) +
        s / (8 * k) * ((if i' ∈ H then 1 else 0) - (if i ∈ H then 1 else 0)) * (vT i - m) := by
  rw [splitW_plannedVal, splitW_plannedVal]; ring

/-- **Item 4.** Within-side comparisons keep their supported shortfall. -/
theorem split_within (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (s m : ℝ)
    (H : Finset (Fin k)) (vT : Fin k → ℝ) (pre : Fin k → Fin k → ℝ) {E : ℝ} (i i' : Fin k)
    (hside : i ∈ H ↔ i' ∈ H) (hE : (pre i (M i') + p (M i')) - (pre i (M i) + p (M i)) ≤ E) :
    plannedVal pre (splitW vT) (splitRates M p s m H) i (M i') -
        plannedVal pre (splitW vT) (splitRates M p s m H) i (M i) ≤ E := by
  rw [splitW_shortfall]
  have : ((if i' ∈ H then (1 : ℝ) else 0) - (if i ∈ H then 1 else 0)) = 0 := by
    by_cases h : i ∈ H
    · rw [ite_eq_left (hside.mp h), ite_eq_left h]; ring
    · rw [ite_eq_right (fun h' => h (hside.mpr h')), ite_eq_right h]; ring
  rw [this]; linarith

/-- **Item 5.** Each cross-side comparison improves by at least `(s/(8k)) δ`, where `δ` is the
distance of every value from the midpoint. -/
theorem split_across (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) {s : ℝ} (hs : 0 ≤ s) (m : ℝ)
    (H : Finset (Fin k)) (vT : Fin k → ℝ) (pre : Fin k → Fin k → ℝ) {E δ : ℝ}
    (hHi : ∀ i ∈ H, δ ≤ vT i - m) (hLo : ∀ i ∉ H, δ ≤ m - vT i) (i i' : Fin k)
    (hside : ¬ (i ∈ H ↔ i' ∈ H)) (hE : (pre i (M i') + p (M i')) - (pre i (M i) + p (M i)) ≤ E) :
    s / (8 * k) * δ - E ≤
      plannedVal pre (splitW vT) (splitRates M p s m H) i (M i) -
        plannedVal pre (splitW vT) (splitRates M p s m H) i (M i') := by
  have h := splitW_shortfall M p s m H vT pre i i'
  have h8 : 0 ≤ s / (8 * k) := by positivity
  by_cases hi : i ∈ H
  · have hi' : i' ∉ H := fun h' => hside ⟨fun _ => h', fun _ => hi⟩
    rw [ite_eq_right hi', ite_eq_left hi] at h
    have := mul_le_mul_of_nonneg_left (hHi i hi) h8
    nlinarith
  · have hi' : i' ∈ H := by by_contra h'; exact hside ⟨fun h'' => absurd h'' hi, fun h'' => absurd h'' h'⟩
    rw [ite_eq_left hi', ite_eq_right hi] at h
    have := mul_le_mul_of_nonneg_left (hLo i hi) h8
    nlinarith

/-- **Item 5, second bound.** `(s/(8k)) (d/(2(k-1))) ≥ s d / (16 k^2)`. -/
lemma split_gain_ge (hk : 2 ≤ k) {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    s * d / (16 * (k : ℝ) ^ 2) ≤ s / (8 * k) * (d / (2 * ((k : ℝ) - 1))) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by nlinarith)]
  have : 0 ≤ s * d := mul_nonneg hs hd
  nlinarith

/-- **Item 6.** With `β = s d/(1000 k^2)` we have `β ≤ 3s/4`, and a cross-side gain of at
least `s d/(16 k^2)` beats any `E ≤ τ_k β` by `4β`. -/
lemma split_beta (hk : 1 ≤ k) {s d E : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hE : E ≤ tau k * (s * d / (1000 * (k : ℝ) ^ 2))) :
    s * d / (1000 * (k : ℝ) ^ 2) ≤ 3 * s / 4 ∧
      4 * (s * d / (1000 * (k : ℝ) ^ 2)) ≤ s * d / (16 * (k : ℝ) ^ 2) - E := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hτ0 : 0 ≤ tau k := by unfold tau; positivity
  have hτ1 : tau k ≤ 1 := by
    unfold tau
    apply pow_le_one₀ (by positivity)
    rw [inv_le_one₀ (by positivity)]; linarith
  have hsd : 0 ≤ s * d := mul_nonneg hs hd
  have hb0 : 0 ≤ s * d / (1000 * (k : ℝ) ^ 2) := by positivity
  have hEb : E ≤ s * d / (1000 * (k : ℝ) ^ 2) := hE.trans (by nlinarith)
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  · have : s * d / (16 * (k : ℝ) ^ 2) = 1000 / 16 * (s * d / (1000 * (k : ℝ) ^ 2)) := by
      field_simp
    rw [this]; nlinarith

/-- **Splitting the group.** Cut the values `vT` of the recorded part `T` at the midpoint of a
largest gap. With `s = 1 - ∑ p > 0` unspent by constant credits whose supported shortfalls
at `M` are at most `E ≤ τ_k β`, the two-cell plan is a measured split into the high and the
low side with `S = 3s/4` and `β = s d/(1000 k^2)`. -/
theorem measuredSplit_of_gap (hk : 2 ≤ k) (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k))
    (vT : Fin k → ℝ) (hv : ∀ i, 0 ≤ vT i ∧ vT i ≤ 1) {d : ℝ} (hd : 0 < d)
    (hab : ∃ a b, d ≤ vT b - vT a) (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j) {s : ℝ}
    (hsdef : s = 1 - ∑ j, p j) (hs : 0 < s) (pre : Fin k → Fin k → ℝ) {E : ℝ}
    (hE : ∀ i j, G i j → (pre i j + p j) - (pre i (M i) + p (M i)) ≤ E)
    (hEτ : E ≤ tau k * (s * d / (1000 * (k : ℝ) ^ 2))) :
    MeasuredSplit G M Finset.univ (fun i => decide (i ∈ highSide vT)) pre (splitW vT)
      (splitRates M p s (gapMid vT) (highSide vT)) (3 * s / 4) (s * d / (1000 * (k : ℝ) ^ 2)) := by
  obtain ⟨hm, ⟨hH0, hHk⟩, hHi, hLo⟩ := gapMid_spec vT hv hd hab
  have hd1 : d ≤ 1 := by
    obtain ⟨a, b, h⟩ := hab; linarith [(hv a).1, (hv b).2]
  have hk0 : 0 < k := by omega
  obtain ⟨hβS, hβ4⟩ := split_beta (by omega) hs.le hd.le hd1 hEτ
  refine ⟨?_, ?_, ?_, ?_, ?_, hβS, ?_, ?_, ?_, ?_⟩
  · intro i _ c
    fin_cases c
    · exact (hv i).1
    · show (0 : ℝ) ≤ 1 - vT i; linarith [(hv i).2]
  · intro i _
    simp [splitW, Fin.sum_univ_two]
  · intro c ℓ
    fin_cases c
    · exact splitRate_nonneg M p hp hs.le hm _ (Or.inr rfl) ℓ
    · exact splitRate_nonneg M p hp hs.le hm _ (Or.inl rfl) ℓ
  · intro c
    fin_cases c
    · show ∑ ℓ, splitRate M p s (gapMid vT) (highSide vT) 1 ℓ = 1 - 3 * s / 4
      exact splitRate_sum M hk0 p hsdef _ _ _
    · show ∑ ℓ, splitRate M p s (gapMid vT) (highSide vT) 0 ℓ = 1 - 3 * s / 4
      exact splitRate_sum M hk0 p hsdef _ _ _
  · positivity
  · intro i _ j hG hgrp
    have hside : i ∈ highSide vT ↔ M.symm j ∈ highSide vT := (decide_eq_decide.mp hgrp).symm
    have h := split_within M p s (gapMid vT) (highSide vT) vT pre (E := E) i (M.symm j) hside
      (by rw [Equiv.apply_symm_apply]; exact hE i j hG)
    rw [Equiv.apply_symm_apply] at h
    linarith
  · intro i _ j hG hgrp
    have hside : ¬ (i ∈ highSide vT ↔ M.symm j ∈ highSide vT) :=
      fun h => hgrp (decide_eq_decide.mpr h.symm)
    have h := split_across M p hs.le (gapMid vT) (highSide vT) vT pre (E := E) hHi hLo i (M.symm j) hside
      (by rw [Equiv.apply_symm_apply]; exact hE i j hG)
    rw [Equiv.apply_symm_apply] at h
    have hg := split_gain_ge hk hs.le hd.le
    have h8 : 0 ≤ s / (8 * k) := by positivity
    linarith
  · intro i hi; exact absurd (Finset.mem_univ i) hi
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp hH0
    obtain ⟨i', hi'⟩ : ∃ i', i' ∉ highSide vT := by
      by_contra hcon
      push Not at hcon
      have : highSide vT = Finset.univ := Finset.eq_univ_iff_forall.mpr hcon
      rw [this, Finset.card_univ, Fintype.card_fin] at hHk
      exact lt_irrefl _ hHk
    refine ⟨i, Finset.mem_univ _, i', Or.inr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [hi, hi']


/-! ### Constant rates on the whole bank -/

/-- The whole bank as a single cell, worth `1` to every positive buyer. -/
def wholeW : Fin k → Fin 1 → ℝ := fun _ _ => 1

/-- Constant rates on the single cell. -/
def constRates (rate : Fin k → ℝ) : Fin 1 → Fin k → ℝ := fun _ => rate

lemma plannedVal_const (pre : Fin k → Fin k → ℝ) (rate : Fin k → ℝ) (i j : Fin k) :
    plannedVal pre wholeW (constRates rate) i j = pre i j + rate j := by
  simp [plannedVal, wholeW, constRates]

lemma tau_nonneg (k : ℕ) : 0 ≤ tau k := by unfold tau; positivity

lemma tau_le_one (k : ℕ) : tau k ≤ 1 := by
  unfold tau
  apply pow_le_one₀ (by positivity)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [inv_le_one₀ (by positivity)]; linarith

/-! ### Null buyers -/

/-- **Null-buyer separation.** If some buyers are null on the bank and hold actual open
favorites, the constant credits alone and one initial group give a measured split with
`S = s` and `β = s/2`, provided `E ≤ τ_k s/2`. Section 2 separates the null buyers. -/
theorem measuredSplit_null (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k))
    (posB : Finset (Fin k)) (hposB : 0 < posB.card ∧ posB.card < k)
    (pre : Fin k → Fin k → ℝ) (hnull : ∀ i ∉ posB, ∀ j, G i j → pre i j ≤ pre i (M i))
    (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j) {s : ℝ} (hsdef : s = 1 - ∑ j, p j) (hs : 0 < s)
    {E : ℝ} (hE : ∀ i ∈ posB, ∀ j, G i j → (pre i j + p j) - (pre i (M i) + p (M i)) ≤ E)
    (hEτ : E ≤ tau k * (s / 2)) :
    MeasuredSplit G M posB (fun _ => ()) pre wholeW (constRates p) s (s / 2) := by
  refine ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [wholeW], fun _ ℓ => hp ℓ,
    fun _ => by simp only [constRates]; linarith, by positivity, by linarith, ?_,
    fun _ _ _ _ h => absurd rfl h, hnull, ?_⟩
  · intro i hi j hG _
    rw [plannedVal_const, plannedVal_const]
    linarith [hE i hi j hG]
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp hposB.1
    obtain ⟨i', hi'⟩ : ∃ i', i' ∉ posB := by
      by_contra hcon
      push Not at hcon
      have : posB = Finset.univ := Finset.eq_univ_iff_forall.mpr hcon
      have h2 := hposB.2
      rw [this, Finset.card_univ, Fintype.card_fin] at h2
      exact lt_irrefl _ h2
    exact ⟨i, hi, i', Or.inl hi'⟩

/-! ### Paying the slacks -/

/-- The reference value of the grant to label `j`. -/
noncomputable def grantRef (p : Fin k → ℝ) (h : ℝ) (j : Fin k) : ℝ :=
  p j + (1 - h / 20 - ∑ ℓ, p ℓ) / k

/-- The reference value of the remainder `B'`, the new bank. -/
noncomputable def remRef (h : ℝ) : ℝ := h / 20

/-- **Item 1.** The reference values are nonnegative and add up to the whole bank. -/
theorem payRefs_spec (hk : 0 < k) (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hpsum : ∑ j, p j ≤ 1 / 4) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    (∀ j, 0 ≤ grantRef p h j) ∧ 0 < remRef h ∧ (∑ j, grantRef p h j) + remRef h = 1 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun j => ?_, by unfold remRef; positivity, ?_⟩
  · unfold grantRef
    have : 0 ≤ 1 - h / 20 - ∑ ℓ, p ℓ := by linarith
    have := hp j
    positivity
  · unfold grantRef remRef
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp; ring

/-- **Item 2.** Matched edges carry no mark. -/
theorem matched_not_marked (T : Fin k → Fin k → ℝ) (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ)
    {h : ℝ} (hh : 0 < h) (marks : Finset (Fin k × Fin k))
    (hmarks : ∀ e ∈ marks, h ≤ supportedSlack T M p e.1 e.2) (i : Fin k) :
    (i, M i) ∉ marks := by
  intro hmem
  have := hmarks _ hmem
  simp only [supportedSlack] at this
  linarith

/-- **Item 3, grant discrepancy.** Buyer `i` values the grant to label `j` at `vg i j` and the
remainder at `vr i`, in units of the bank `B₀` divided into them, and the reference buyer `r`
reads exactly the reference values. If some row differs from a reference value by more than
`τ_k h/200`, the offending piece has value range more than `τ_k h/200`. Undoing the grants, it
gives a measured split on `B₀` with the supporting credits, `s ≥ 3/4` and `E = 0`. -/
theorem grant_discrepancy_split (hk : 2 ≤ k) (G : Fin k → Fin k → Prop)
    (M : Equiv.Perm (Fin k)) (T : Fin k → Fin k → ℝ) (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hpsum : ∑ j, p j ≤ 1 / 4) {h : ℝ} (hh : 0 < h)
    (hsupp : ∀ i j, G i j → T i j + p j ≤ T i (M i) + p (M i))
    (vg : Fin k → Fin k → ℝ) (vr : Fin k → ℝ) (r : Fin k)
    (hvg : ∀ i j, 0 ≤ vg i j) (hvr : ∀ i, 0 ≤ vr i) (hpart : ∀ i, (∑ j, vg i j) + vr i = 1)
    (hrefg : ∀ j, vg r j = grantRef p h j) (hrefr : vr r = remRef h)
    (hbad : (∃ i j, tau k * h / 200 < |vg i j - grantRef p h j|) ∨
      (∃ i, tau k * h / 200 < |vr i - remRef h|)) :
    ∃ (vT : Fin k → ℝ) (d : ℝ), ((∃ j, vT = fun i => vg i j) ∨ vT = vr) ∧
      (∀ i, 0 ≤ vT i ∧ vT i ≤ 1) ∧ tau k * h / 200 < d ∧ (∃ a b, d ≤ vT b - vT a) ∧
      3 / 4 ≤ 1 - ∑ j, p j ∧
      MeasuredSplit G M Finset.univ (fun i => decide (i ∈ highSide vT)) T (splitW vT)
        (splitRates M p (1 - ∑ j, p j) (gapMid vT) (highSide vT)) (3 * (1 - ∑ j, p j) / 4)
        ((1 - ∑ j, p j) * d / (1000 * (k : ℝ) ^ 2)) := by
  have hle1 : ∀ i j, vg i j ≤ 1 := by
    intro i j
    have := Finset.single_le_sum (fun j _ => hvg i j) (Finset.mem_univ j)
    linarith [hpart i, hvr i]
  have hr1 : ∀ i, vr i ≤ 1 := by
    intro i
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hvg i j)
    linarith [hpart i]
  -- the offending piece and the two buyers who disagree on it
  obtain ⟨vT, hvT, hv01, i, hi⟩ : ∃ vT : Fin k → ℝ, ((∃ j, vT = fun i => vg i j) ∨ vT = vr) ∧
      (∀ i, 0 ≤ vT i ∧ vT i ≤ 1) ∧ ∃ i, tau k * h / 200 < |vT i - vT r| := by
    rcases hbad with ⟨i, j, hij⟩ | ⟨i, hi⟩
    · exact ⟨fun i => vg i j, Or.inl ⟨j, rfl⟩, fun i => ⟨hvg i j, hle1 i j⟩, i,
        by simp only [hrefg]; exact hij⟩
    · exact ⟨vr, Or.inr rfl, fun i => ⟨hvr i, hr1 i⟩, i, by rw [hrefr]; exact hi⟩
  have hab : ∃ a b, |vT i - vT r| ≤ vT b - vT a := by
    rcases le_total (vT r) (vT i) with hle | hle
    · exact ⟨r, i, by rw [abs_of_nonneg (by linarith)]⟩
    · exact ⟨i, r, by rw [abs_of_nonpos (by linarith)]; linarith⟩
  have hd : 0 < |vT i - vT r| :=
    lt_of_le_of_lt (by have := tau_nonneg k; positivity) hi
  have hs : 3 / 4 ≤ 1 - ∑ j, p j := by linarith
  refine ⟨vT, |vT i - vT r|, hvT, hv01, hi, hab, hs, ?_⟩
  exact measuredSplit_of_gap hk G M vT hv01 hd hab p hp rfl (by linarith) T (E := 0)
    (fun i j hG => by linarith [hsupp i j hG])
    (by have := tau_nonneg k; have : 0 ≤ (1 - ∑ j, p j) * |vT i - vT r| := by positivity
        positivity)

/-- **Item 4, retirement.** If every grant and the remainder are within `τ_k h/200` of their
reference values in every row, then the new bank `B'` is worth about `h/20` to everyone, each
marked edge has a disadvantage exceeding the whole new bank, and every remaining open
comparison has shortfall at most `τ_k` in units of `B'`. -/
theorem payTheSlacks_retire (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k))
    (T : Fin k → Fin k → ℝ) (p : Fin k → ℝ) {h : ℝ} (hh : 0 < h)
    (hsupp : ∀ i j, G i j → T i j + p j ≤ T i (M i) + p (M i))
    (marks : Finset (Fin k × Fin k)) (hmarks : ∀ e ∈ marks, h ≤ supportedSlack T M p e.1 e.2)
    (vg : Fin k → Fin k → ℝ) (vr : Fin k → ℝ)
    (hg : ∀ i j, |vg i j - grantRef p h j| ≤ tau k * h / 200)
    (hr : ∀ i, |vr i - remRef h| ≤ tau k * h / 200) :
    (∀ i, 0 < h / 20 - tau k * h / 200 ∧ h / 20 - tau k * h / 200 ≤ vr i ∧
      vr i ≤ h / 20 + tau k * h / 200) ∧
    (∀ e ∈ marks,
      h - 2 * (tau k * h / 200) ≤ (T e.1 (M e.1) + vg e.1 (M e.1)) - (T e.1 e.2 + vg e.1 e.2) ∧
      h / 20 + tau k * h / 200 < h - 2 * (tau k * h / 200) ∧
      vr e.1 ≤ h / 20 + tau k * h / 200) ∧
    (∀ i j, G i j → (i, j) ∉ marks →
      (T i j + vg i j) - (T i (M i) + vg i (M i)) ≤ 2 * (tau k * h / 200) ∧
      2 * (tau k * h / 200) ≤ tau k * (h / 20 - tau k * h / 200) ∧
      tau k * (h / 20 - tau k * h / 200) ≤ tau k * vr i) := by
  have hτ0 := tau_nonneg k
  have hτ1 := tau_le_one k
  have hδ : tau k * h / 200 ≤ h / 200 := by
    have : tau k * h ≤ h := by nlinarith
    linarith
  have hrem : ∀ i, h / 20 - tau k * h / 200 ≤ vr i ∧ vr i ≤ h / 20 + tau k * h / 200 := by
    intro i
    have := abs_le.mp (hr i)
    unfold remRef at this
    constructor <;> linarith [this.1, this.2]
  have hgrant : ∀ i j, grantRef p h j - tau k * h / 200 ≤ vg i j ∧
      vg i j ≤ grantRef p h j + tau k * h / 200 := by
    intro i j
    have := abs_le.mp (hg i j)
    constructor <;> linarith [this.1, this.2]
  have hdiff : ∀ j j', grantRef p h j - grantRef p h j' = p j - p j' := by
    intro j j'; unfold grantRef; ring
  refine ⟨fun i => ⟨by linarith, hrem i⟩, fun e he => ⟨?_, by linarith, (hrem e.1).2⟩,
    fun i j hG _ => ⟨?_, ?_, ?_⟩⟩
  · have hs := hmarks e he
    unfold supportedSlack at hs
    have h1 := (hgrant e.1 (M e.1)).1
    have h2 := (hgrant e.1 e.2).2
    have h3 := hdiff (M e.1) e.2
    linarith
  · have h1 := (hgrant i (M i)).1
    have h2 := (hgrant i j).2
    have h3 := hdiff j (M i)
    linarith [hsupp i j hG]
  · have : tau k * (tau k * h / 200) ≤ tau k * h / 200 := by nlinarith
    nlinarith
  · exact mul_le_mul_of_nonneg_left (hrem i).1 hτ0

/-! ### A non-elementary open graph: splitting off a sink component -/

/-- The constant rates of the sink split: the supporting credits, plus `N^{-4}` on each label
outside the sink. -/
noncomputable def sinkRate (p : Fin k → ℝ) (L : Finset (Fin k)) (ℓ : Fin k) : ℝ :=
  p ℓ + if ℓ ∈ L then 0 else ((N_scale k : ℝ))⁻¹ ^ 4

lemma N_scale_cast (k : ℕ) : ((N_scale k : ℕ) : ℝ) = 1000 * (k : ℝ) := by
  unfold N_scale; push_cast; ring

lemma tau_eq (k : ℕ) : tau k = ((N_scale k : ℝ))⁻¹ ^ 12 := by
  rw [N_scale_cast]; rfl

/-- `k^2 τ_k + k N^{-4} ≤ 1/4`. -/
lemma credit_budget (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * tau k + (k : ℝ) * ((N_scale k : ℝ))⁻¹ ^ 4 ≤ 1 / 4 := by
  rw [tau_eq, N_scale_cast]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set x := (1000 * (k : ℝ))⁻¹ with hx
  have hkx : (k : ℝ) * x = 1 / 1000 := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, inv_le_one₀ (by positivity)]; linarith
  have h1 : (k : ℝ) ^ 2 * x ^ 12 = ((k : ℝ) * x) ^ 2 * x ^ 10 := by ring
  have h2 : (k : ℝ) * x ^ 4 = ((k : ℝ) * x) * x ^ 3 := by ring
  have h3 : x ^ 10 ≤ 1 := pow_le_one₀ hx0 hx1
  have h4 : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
  rw [h1, h2, hkx]
  nlinarith

/-- `4 N^{-5} ≤ N^{-4}`. -/
lemma four_N5_le_N4 (hk : 1 ≤ k) :
    4 * ((N_scale k : ℝ))⁻¹ ^ 5 ≤ ((N_scale k : ℝ))⁻¹ ^ 4 := by
  rw [N_scale_cast]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set x := (1000 * (k : ℝ))⁻¹ with hx
  have hx0 : 0 ≤ x := by positivity
  have hx4 : 4 * x ≤ 1 := by
    rw [hx, ← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  have : 4 * x ^ 5 = x ^ 4 * (4 * x) := by ring
  rw [this]
  have : 0 ≤ x ^ 4 := by positivity
  nlinarith

lemma mem_image_iff_symm (M : Equiv.Perm (Fin k)) (S : Finset (Fin k)) (j : Fin k) :
    j ∈ S.image M ↔ M.symm j ∈ S := by
  constructor
  · intro hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    rwa [Equiv.symm_apply_apply]
  · intro hj
    exact Finset.mem_image.mpr ⟨_, hj, Equiv.apply_symm_apply M j⟩

/-- **Item 5.** Discarding provisional placements on `U` and supporting a maximum-weight matching
of the entry table with credits `p_j ≤ k τ_k` (Section 1) gives `E = 0` and `s ≥ 3/4`. -/
theorem entry_credits (hk : 1 ≤ k) (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k))
    (T : Fin k → Fin k → ℝ) (p : Fin k → ℝ) (hpk : ∀ j, p j ≤ k * tau k)
    (hsupp : ∀ i j, G i j → T i j + p j ≤ T i (M i) + p (M i)) :
    (∀ i j, G i j → (T i j + p j) - (T i (M i) + p (M i)) ≤ 0) ∧ 3 / 4 ≤ 1 - ∑ j, p j := by
  refine ⟨fun i j hG => by linarith [hsupp i j hG], ?_⟩
  have hsum : ∑ j, p j ≤ (k : ℝ) ^ 2 * tau k := by
    calc ∑ j, p j ≤ ∑ _j : Fin k, (k : ℝ) * tau k := Finset.sum_le_sum (fun j _ => hpk j)
      _ = (k : ℝ) ^ 2 * tau k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have := credit_budget hk
  have : 0 ≤ (k : ℝ) * ((N_scale k : ℝ))⁻¹ ^ 4 := by positivity
  linarith

/-- **Splitting on a part of the entry bank.** With the entry credits of `entry_credits`, a
recorded part `T` of `U` of value range `d > 0` gives a measured split with `s ≥ 3/4`. -/
theorem measuredSplit_on_entry (hk : 2 ≤ k) (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k))
    (pre : Fin k → Fin k → ℝ) (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hpk : ∀ j, p j ≤ k * tau k) (hsupp : ∀ i j, G i j → pre i j + p j ≤ pre i (M i) + p (M i))
    (vT : Fin k → ℝ) (hv : ∀ i, 0 ≤ vT i ∧ vT i ≤ 1) {d : ℝ} (hd : 0 < d)
    (hab : ∃ a b, d ≤ vT b - vT a) :
    3 / 4 ≤ 1 - ∑ j, p j ∧
    MeasuredSplit G M Finset.univ (fun i => decide (i ∈ highSide vT)) pre (splitW vT)
      (splitRates M p (1 - ∑ j, p j) (gapMid vT) (highSide vT)) (3 * (1 - ∑ j, p j) / 4)
      ((1 - ∑ j, p j) * d / (1000 * (k : ℝ) ^ 2)) := by
  obtain ⟨hE, hs⟩ := entry_credits (by omega) G M pre p hpk hsupp
  refine ⟨hs, measuredSplit_of_gap hk G M vT hv hd hab p hp rfl (by linarith) pre (E := 0) hE ?_⟩
  have := tau_nonneg k
  have : 0 ≤ (1 - ∑ j, p j) * d := mul_nonneg (by linarith) hd.le
  positivity

/-- **Sink split.** Let `M` be a maximum-weight open matching of the entry table `T` with
supporting credits `0 ≤ p_j ≤ k τ_k`, and let the sink `S_sink` be a proper nonempty set of
buyers that `M` maps onto the labels `L_sink`, such that no open edge leaves the sink. Adding
`N^{-4}` to each label outside the sink gives a measured split into the sink and its
complement with `β = N^{-5}`. -/
theorem measuredSplit_sink (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k))
    (T : Fin k → Fin k → ℝ) (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hpk : ∀ j, p j ≤ k * tau k) (hsupp : ∀ i j, G i j → T i j + p j ≤ T i (M i) + p (M i))
    (S_sink : Finset (Fin k)) (hS : 0 < S_sink.card ∧ S_sink.card < k)
    (hclosed : ∀ i ∈ S_sink, ∀ ℓ ∉ S_sink.image M, ¬ G i ℓ) :
    -- item 1
    (∀ ℓ, 0 ≤ sinkRate p (S_sink.image M) ℓ) ∧
    -- item 2
    (1 - (k : ℝ) ^ 2 * tau k - k * ((N_scale k : ℝ))⁻¹ ^ 4 ≤
        1 - ∑ ℓ, sinkRate p (S_sink.image M) ℓ ∧
      3 / 4 ≤ 1 - (k : ℝ) ^ 2 * tau k - k * ((N_scale k : ℝ))⁻¹ ^ 4 ∧
      ((N_scale k : ℝ))⁻¹ ^ 5 ≤ 3 / 4) ∧
    -- item 3
    (∀ i j, G i j → (i ∈ S_sink ↔ M.symm j ∈ S_sink) →
      (T i j + sinkRate p (S_sink.image M) j) -
        (T i (M i) + sinkRate p (S_sink.image M) (M i)) ≤ 0) ∧
    -- item 4
    (∀ i ∈ S_sink, ∀ ℓ ∉ S_sink.image M, ¬ G i ℓ) ∧
    (∀ i ∉ S_sink, ∀ ℓ ∈ S_sink.image M, G i ℓ →
      ((N_scale k : ℝ))⁻¹ ^ 4 ≤ (T i (M i) + sinkRate p (S_sink.image M) (M i)) -
        (T i ℓ + sinkRate p (S_sink.image M) ℓ) ∧
      4 * ((N_scale k : ℝ))⁻¹ ^ 5 ≤ ((N_scale k : ℝ))⁻¹ ^ 4) ∧
    -- the packaged measured split
    MeasuredSplit G M Finset.univ (fun i => decide (i ∈ S_sink)) T wholeW
      (constRates (sinkRate p (S_sink.image M))) (1 - ∑ ℓ, sinkRate p (S_sink.image M) ℓ)
      (((N_scale k : ℝ))⁻¹ ^ 5) := by
  set L := S_sink.image M with hL
  have hk : 1 ≤ k := by omega
  set c := ((N_scale k : ℝ))⁻¹ ^ 4 with hc
  have hc0 : 0 ≤ c := by positivity
  have hβ0 : 0 < ((N_scale k : ℝ))⁻¹ ^ 5 := by
    rw [N_scale_cast]; have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have h4 : 4 * ((N_scale k : ℝ))⁻¹ ^ 5 ≤ c := four_N5_le_N4 hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrate_nonneg : ∀ ℓ, 0 ≤ sinkRate p L ℓ := by
    intro ℓ; unfold sinkRate; have := hp ℓ; split_ifs <;> linarith
  -- item 2
  have hsum : ∑ ℓ, sinkRate p L ℓ ≤ (k : ℝ) ^ 2 * tau k + k * c := by
    unfold sinkRate
    rw [Finset.sum_add_distrib]
    have h1 : ∑ ℓ, p ℓ ≤ (k : ℝ) ^ 2 * tau k := by
      calc ∑ j, p j ≤ ∑ _j : Fin k, (k : ℝ) * tau k := Finset.sum_le_sum (fun j _ => hpk j)
        _ = (k : ℝ) ^ 2 * tau k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : ∑ ℓ : Fin k, (if ℓ ∈ L then (0 : ℝ) else c) ≤ k * c := by
      calc ∑ ℓ : Fin k, (if ℓ ∈ L then (0 : ℝ) else c) ≤ ∑ _ℓ : Fin k, c :=
            Finset.sum_le_sum (fun ℓ _ => by split_ifs <;> linarith)
        _ = k * c := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hbudget := credit_budget hk
  have hunspent : 1 - (k : ℝ) ^ 2 * tau k - k * c ≤ 1 - ∑ ℓ, sinkRate p L ℓ := by linarith
  have h34 : 3 / 4 ≤ 1 - (k : ℝ) ^ 2 * tau k - k * c := by linarith
  have hβ34 : ((N_scale k : ℝ))⁻¹ ^ 5 ≤ 3 / 4 := by
    have : c ≤ k * c := by nlinarith
    have : 0 ≤ (k : ℝ) ^ 2 * tau k := by have := tau_nonneg k; positivity
    linarith
  -- the labels of the sink
  have hmemL : ∀ j, j ∈ L ↔ M.symm j ∈ S_sink := mem_image_iff_symm M S_sink
  have hML : ∀ i, M i ∈ L ↔ i ∈ S_sink := by
    intro i; rw [hmemL, Equiv.symm_apply_apply]
  -- item 3
  have hwithin : ∀ i j, G i j → (i ∈ S_sink ↔ M.symm j ∈ S_sink) →
      (T i j + sinkRate p L j) - (T i (M i) + sinkRate p L (M i)) ≤ 0 := by
    intro i j hG hside
    have hs := hsupp i j hG
    unfold sinkRate
    by_cases hi : i ∈ S_sink
    · have hj : j ∈ L := (hmemL j).mpr (hside.mp hi)
      rw [ite_eq_left hj, ite_eq_left ((hML i).mpr hi)]; linarith
    · have hj : j ∉ L := fun h => hi (hside.mpr ((hmemL j).mp h))
      rw [ite_eq_right hj, ite_eq_right (fun h => hi ((hML i).mp h))]; linarith
  -- item 4
  have hacross : ∀ i ∉ S_sink, ∀ ℓ ∈ L, G i ℓ →
      c ≤ (T i (M i) + sinkRate p L (M i)) - (T i ℓ + sinkRate p L ℓ) := by
    intro i hi ℓ hℓ hG
    have hs := hsupp i ℓ hG
    unfold sinkRate
    rw [ite_eq_left hℓ, ite_eq_right (fun h => hi ((hML i).mp h))]; linarith
  refine ⟨hrate_nonneg, ⟨hunspent, h34, hβ34⟩, hwithin, hclosed,
    fun i hi ℓ hℓ hG => ⟨hacross i hi ℓ hℓ hG, h4⟩, ?_⟩
  refine ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [wholeW], fun _ ℓ => hrate_nonneg ℓ,
    fun _ => by simp only [constRates]; ring, hβ0, by linarith, ?_, ?_,
    fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩
  · intro i _ j hG hgrp
    rw [plannedVal_const, plannedVal_const]
    have := hwithin i j hG (decide_eq_decide.mp hgrp).symm
    have := tau_nonneg k
    have : 0 ≤ tau k * ((N_scale k : ℝ))⁻¹ ^ 5 := by positivity
    linarith
  · intro i _ j hG hgrp
    rw [plannedVal_const, plannedVal_const]
    have hside : ¬ (i ∈ S_sink ↔ M.symm j ∈ S_sink) :=
      fun h => hgrp (decide_eq_decide.mpr h.symm)
    by_cases hi : i ∈ S_sink
    · have hj : j ∉ L := fun h => hside ⟨fun _ => (hmemL j).mp h, fun _ => hi⟩
      exact absurd hG (hclosed i hi j hj)
    · have hj : j ∈ L := by
        by_contra h
        exact hside ⟨fun h' => absurd h' hi, fun h' => absurd ((hmemL j).mpr h') h⟩
      linarith [hacross i hi j hj hG]
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp hS.1
    obtain ⟨i', hi'⟩ : ∃ i', i' ∉ S_sink := by
      by_contra hcon
      push Not at hcon
      have : S_sink = Finset.univ := Finset.eq_univ_iff_forall.mpr hcon
      have h2 := hS.2
      rw [this, Finset.card_univ, Fintype.card_fin] at h2
      exact lt_irrefl _ h2
    refine ⟨i, Finset.mem_univ _, i', Or.inr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [hi, hi']

end LeanAlmostCubic.Section4
