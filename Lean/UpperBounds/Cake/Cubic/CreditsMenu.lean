import Cake.Cubic.Credits

/-! Finite centered menus and the implementation of their matching dual in Lemma 4. -/

namespace Cake.Cubic.Credits

open Cake.NearCubic.Matching Finset

variable {I G F : Type*}

/-- An absent feature is physically empty and has value zero. -/
def featureValue (v : I → F → ℝ) (i : I) (f : Option F) : ℝ :=
  f.elim 0 (v i)

structure CenteredMenu (v : I → F → ℝ) (offer : G → Finset F) (h : I) (b : ℝ) where
  group : I → Option G
  feature : I → Option F
  credit : I → ℝ
  group_unique : ∀ i j g, group i = some g → group j = some g → i = j
  offered : ∀ i f, feature i = some f → ∃ g, group i = some g ∧ f ∈ offer g
  center_group : group h = none
  center_feature : feature h = none
  center_credit : credit h = b
  bounded : ∀ i, 0 ≤ credit i ∧ credit i ≤ b
  feature_bounded : ∀ i j, featureValue v i (feature j) ≤ b
  envy_free : EnvyFreeWith (fun i j => featureValue v i (feature j)) credit
  unmatched : ∀ g, (∀ j, group j ≠ some g) → ∀ i f, f ∈ offer g →
    v i f - v h f ≤ featureValue v i (feature i) + credit i - b

def CenteredMenu.utility {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ}
    (M : CenteredMenu v offer h b) (i : I) : ℝ :=
  featureValue v i (M.feature i) + M.credit i - b

theorem CenteredMenu.utility_center {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ}
    (M : CenteredMenu v offer h b) : M.utility h = 0 := by
  simp [CenteredMenu.utility, M.center_feature, M.center_credit, featureValue]

/-- All utilities are nonnegative and equal the numerical margin over the center. -/
theorem CenteredMenu.utility_nonneg {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ}
    (M : CenteredMenu v offer h b) (i : I) : 0 ≤ M.utility i := by
  have hcomp := M.envy_free i h
  simp only [M.center_feature, M.center_credit, featureValue, Option.elim_none, zero_add] at hcomp
  unfold CenteredMenu.utility featureValue
  linarith

/-- All the options in one group, including the empty feature. -/
noncomputable def centeredOptions (offer : G → Finset F) (g : G) : Finset (Option F) := by
  classical
  exact insert none ((offer g).image some)

/-- The numeric table of a padded centered assignment. -/
def centeredPaddedValue (v : I → F → ℝ) (h : I) (best : I → G → Option F) : (I ⊕ G) → (I ⊕ G) → ℝ
  | .inl i, .inr g => featureValue v i (best i g) - featureValue v h (best i g)
  | _, _ => 0

/-- Interpret a padded assignment and its supporting credits as a physical
centered menu. The maximizing offers, assignment and credits are supplied
as concrete data. -/
noncomputable def centeredMenuOfSupported (v : I → F → ℝ) (offer : G → Finset F) (h : I) {b : ℝ}
    (hb : 0 ≤ b) (bounds : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b)
    (best : I → G → Option F) (hbest : ∀ i g, best i g ∈ centeredOptions offer g)
    (hmaximal : ∀ i g f, f ∈ centeredOptions offer g →
      featureValue v i f - featureValue v h f ≤ featureValue v i (best i g) - featureValue v h (best i g))
    (S : Equiv.Perm (I ⊕ G)) (credit : (I ⊕ G) → ℝ)
    (support : ∀ i j, centeredPaddedValue v h best i j + credit j ≤
      centeredPaddedValue v h best i (S i) + credit (S i)) : CenteredMenu v offer h b := by
  classical
  let menu (g : G) : Finset (Option F) := centeredOptions offer g
  have mem_menu {g : G} {f : F} : some f ∈ menu g ↔ f ∈ offer g := by simp [menu, centeredOptions]
  let delta (i : I) (f : Option F) := featureValue v i f - featureValue v h f
  let w (i : I) (g : G) := delta i (best i g)
  have wzero (g : G) : w h g = 0 := sub_self _
  have wn (i : I) (g : G) : 0 ≤ w i g := by
    simpa [w, delta, featureValue] using hmaximal i g none (by simp [centeredOptions])
  let table (i j : I ⊕ G) : ℝ := match i, j with
    | .inl i, .inr g => w i g
    | _, _ => 0
  have table_nonneg (i j : I ⊕ G) : 0 ≤ table i j := by
    cases i <;> cases j <;> simp [table, wn]
  have table_left (i : I ⊕ G) (j : I) : table i (.inl j) = 0 := by cases i <;> rfl
  let q (j : I ⊕ G) := credit (.inl h) - credit j
  have best_option (i j : I ⊕ G) : table i j - q j ≤ table i (S i) - q (S i) := by
    have hcomp := support i j
    change table i j + credit j ≤ table i (S i) + credit (S i) at hcomp
    dsimp [q]
    linarith
  have q_center : q (.inl h) = 0 := sub_self _
  have q_nonneg (j : I ⊕ G) : 0 ≤ q j := by
    have hup := best_option (S.symm (.inl h)) j
    rw [S.apply_symm_apply, table_left, q_center] at hup
    linarith [table_nonneg (S.symm (.inl h)) j]
  have q_left (j : I) : q (.inl j) = 0 := by
    have hup := best_option (S.symm (.inl j)) (.inl h)
    rw [S.apply_symm_apply, table_left, table_left, q_center] at hup
    exact le_antisymm (by linarith) (q_nonneg _)
  have q_zero_row (i : I ⊕ G) (hi : ∀ j, table i j = 0) : q (S i) = 0 := by
    have hup := best_option i (.inl h)
    rw [hi, hi, q_center] at hup
    exact le_antisymm (by linarith) (q_nonneg _)
  have table_center (j : I ⊕ G) : table (.inl h) j = 0 := by cases j <;> simp [table, wzero]
  let group (i : I) : Option G := if i = h then none else (S (.inl i)).elim (fun _ => none) some
  let feature (i : I) : Option F := (group i).bind (best i)
  let credit' (i : I) := b - featureValue v h (feature i) - (group i).elim 0 (fun g => q (.inr g))
  have group_some {i : I} {g : G} (hi : group i = some g) : S (.inl i) = .inr g := by
    by_cases hh : i = h
    · simp [group, hh] at hi
    · cases he : S (.inl i) <;> simp_all [group]
  have feature_some {i : I} {f : F} (hi : feature i = some f) :
      ∃ g, group i = some g ∧ f ∈ offer g := by
    cases he : group i with
    | none => simp [feature, he] at hi
    | some g =>
      have eq : best i g = some f := by simpa [feature, he] using hi
      exact ⟨g, rfl, mem_menu.mp (eq ▸ hbest i g)⟩
  have own (i : I) : featureValue v i (feature i) + credit' i - b =
      table (.inl i) (S (.inl i)) - q (S (.inl i)) := by
    by_cases hh : i = h
    · subst i
      simp [credit', feature, group, featureValue, table_center, q_zero_row _ table_center]
    · cases he : S (.inl i) with
      | inl j => simp [credit', feature, group, hh, he, featureValue, q_left, table_left]
      | inr g => simp [credit', feature, group, hh, he, table, w, delta]; ring
  have own_nonneg (i : I) : 0 ≤ featureValue v i (feature i) + credit' i - b := by
    rw [own]
    simpa [table_left, q_center] using best_option (.inl i) (.inl h)
  have value_bounds (i j : I) : 0 ≤ featureValue v i (feature j) ∧ featureValue v i (feature j) ≤ b := by
    cases he : feature j with
    | none => simp [featureValue, hb]
    | some f =>
      obtain ⟨g, _, hf⟩ := feature_some he
      simpa [featureValue, he] using bounds i g f hf
  refine ⟨group, feature, credit', ?_, fun _ _ => feature_some, by simp [group],
    by simp [feature, group], by simp [credit', feature, group, featureValue], ?_,
    fun i j => (value_bounds i j).2, ?_, ?_⟩
  · intro i j g hi hj
    exact Sum.inl_injective (S.injective ((group_some hi).trans (group_some hj).symm))
  · intro i
    have extra : 0 ≤ (group i).elim 0 (fun g => q (.inr g)) := by
      cases group i <;> simp [q_nonneg]
    refine ⟨?_, ?_⟩
    · linarith [own_nonneg i, (value_bounds i i).2]
    · dsimp [credit']; linarith [(value_bounds h i).1]
  · intro i j
    suffices featureValue v i (feature j) + credit' j - b ≤
        featureValue v i (feature i) + credit' i - b by linarith
    cases he : group j with
    | none => simpa [feature, credit', he, featureValue] using own_nonneg i
    | some g =>
      rw [own]
      refine le_trans ?_ (best_option (.inl i) (.inr g))
      have hd := hmaximal i g (best j g) (hbest j g)
      simp only [credit', he, Option.elim_some, feature, Option.bind_some]
      change featureValue v i (best j g) + (b - featureValue v h (best j g) - q (.inr g)) - b ≤
        w i g - q (.inr g)
      dsimp [delta, w] at hd ⊢
      linarith
  · intro g unassigned i f hf
    have hg : q (.inr g) = 0 := by
      have value : S (S.symm (.inr g)) = .inr g := S.apply_symm_apply _
      cases he : S.symm (.inr g) with
      | inl j =>
        rw [he] at value
        by_cases hj : j = h
        · subst j
          simpa [value] using q_zero_row (.inl h) table_center
        · have := unassigned j
          simp [group, hj, value] at this
      | inr z =>
        rw [he] at value
        simpa [value] using q_zero_row (.inr z) (by rintro (j | P) <;> rfl)
    rw [own]
    have hd := hmaximal i g (some f) (mem_menu.mpr hf)
    have he := best_option (.inl i) (.inr g)
    change w i g - q (.inr g) ≤ _ at he
    rw [hg, sub_zero] at he
    exact (show v i f - v h f ≤ w i g from hd).trans he

/-- The menu exists for any finite collection of finite offers. Padding the
assignment with zero-valued rows and columns proves the required price support
including zero prices on unmatched groups. -/
theorem centered_menu [Fintype I] [Fintype G] (v : I → F → ℝ) (offer : G → Finset F) (h : I) {b : ℝ}
    (hb : 0 ≤ b) (bounds : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b) :
    Nonempty (CenteredMenu v offer h b) := by
  classical
  let menu (g : G) : Finset (Option F) := centeredOptions offer g
  have mem_menu {g : G} {f : F} : some f ∈ menu g ↔ f ∈ offer g := by simp [menu, centeredOptions]
  let delta (i : I) (f : Option F) := featureValue v i f - featureValue v h f
  have hmax (i : I) (g : G) := Finset.exists_max_image (menu g) (delta i)
    ⟨none, by simp [menu, centeredOptions]⟩
  choose best hbest hmaximal using hmax
  let w (i : I) (g : G) := delta i (best i g)
  have wn (i : I) (g : G) : 0 ≤ w i g := by
    simpa [w, delta, featureValue] using hmaximal i g none (by simp [menu, centeredOptions])
  let table (i j : I ⊕ G) : ℝ := match i, j with
    | .inl i, .inr g => w i g
    | _, _ => 0
  have table_nonneg (i j : I ⊕ G) : 0 ≤ table i j := by
    cases i <;> cases j <;> simp [table, wn]
  let Allowed : (I ⊕ G) → (I ⊕ G) → Prop := fun _ _ => True
  have idAllowed : Feasible Allowed (Equiv.refl (I ⊕ G)) := fun _ => trivial
  obtain ⟨S, optimal⟩ := optimal_exists Allowed table idAllowed
  have small_table (i j : I ⊕ G) : table i j ≤ b := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hb
      | inr g =>
        change delta i (best i g) ≤ b
        cases he : best i g with
        | none => simpa [delta, featureValue, he] using hb
        | some f =>
          have hf := mem_menu.mp (he ▸ hbest i g)
          simp only [delta, featureValue, Option.elim_some]
          linarith [(bounds i g f hf).2, (bounds h g f hf).1]
    | inr g => cases j <;> exact hb
  obtain ⟨credit, _, support, _, _⟩ := supporting_matching Allowed table S (Equiv.refl _)
    optimal idAllowed hb (fun i j _ => by
      exact (small_table i j).trans (by simp; linarith [table_nonneg i i]))
  exact ⟨centeredMenuOfSupported v offer h hb bounds best hbest hmaximal S credit
    (fun i j => support i j trivial)⟩

end Cake.Cubic.Credits
