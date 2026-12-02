import Cake.Cubic.TrainMenusSelectionPaths
import Cake.Cubic.FiniteSelection
import Cake.Cubic.CreditsMenu

/-! Finite priority rules for the maximizing feature, the padded assignment,
and the longest-path credits. All selector fields are measurable functions of
the recorded real table, for fixed finite offers. -/

namespace Cake.Cubic

open Cake.NearCubic.Matching Credits MeasureTheory Set Finset
open scoped BigOperators Classical

noncomputable section

variable {I G F : Type*}

private theorem measurable_finite_dispatch {X A Y : Type*} [Fintype A] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {tag : X → A} (mt : Measurable tag) {data : A → X → Y}
    (md : ∀ a, Measurable (data a)) : Measurable (fun x => data (tag x) x) := by
  intro S hS
  have eq : (fun x => data (tag x) x) ⁻¹' S =
      ⋃ a, (tag ⁻¹' {a}) ∩ (data a ⁻¹' S) := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨tag x, by simp, hx⟩
    · intro hx
      obtain ⟨a, ha, hd⟩ := mem_iUnion.mp hx
      have he : tag x = a := mem_singleton_iff.mp ha
      change data (tag x) x ∈ S
      rw [he]
      exact hd
  rw [eq]
  exact MeasurableSet.iUnion fun a => (mt (measurableSet_singleton a)).inter (md a hS)

abbrev MenuTable (I F : Type*) := I → F → ℝ

def boundedOfferTable (offer : G → Finset F) (b : ℝ) : Set (MenuTable I F) :=
  {v | ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b}

local instance discreteOption (A : Type*) : MeasurableSpace (Option A) := ⊤

local instance singletonOption (A : Type*) : MeasurableSingletonClass (Option A) :=
  ⟨fun _ => trivial⟩

def menuFeatureScore (v : MenuTable I F) (h i : I) (f : Option F) : ℝ :=
  featureValue v i f - featureValue v h f

def bestLocalFeature (offer : G → Finset F) (h : I) (i : I) (g : G) (v : MenuTable I F) :
    Option (offer g) :=
  chooseMaximum (fun a vv => menuFeatureScore vv h i (a.map Subtype.val))
    (Finset.univ : Finset (Option (offer g))).toList none v

/-- The empty alternative participates in the same fixed priority order as
the genuinely offered features. -/
def selectedFeature (offer : G → Finset F) (h : I) (i : I) (g : G) (v : MenuTable I F) : Option F :=
  (bestLocalFeature offer h i g v).map Subtype.val

theorem selectedFeature_offered (offer : G → Finset F) (h : I) (i : I) (g : G) (v : MenuTable I F)
    {f : F} (he : selectedFeature offer h i g v = some f) : f ∈ offer g := by
  unfold selectedFeature at he
  cases hf : bestLocalFeature offer h i g v with
  | none => simp [hf] at he
  | some a =>
    have eq : a.val = f := by simpa [hf] using he
    exact eq ▸ a.property

theorem selectedFeature_maximal (offer : G → Finset F) (h : I) (i : I) (g : G) (v : MenuTable I F)
    (f : Option F) (hf : ∀ x, f = some x → x ∈ offer g) :
    menuFeatureScore v h i f ≤ menuFeatureScore v h i (selectedFeature offer h i g v) := by
  have hm := chooseMaximum_maximal
    (fun (a : Option (offer g)) vv => menuFeatureScore vv h i (a.map Subtype.val))
    (Finset.univ.toList) none (by simp) v
  change ∀ a : Option (offer g), _ at hm
  cases f with
  | none => exact hm none
  | some f =>
    let a : Option (offer g) := some ⟨f, hf f rfl⟩
    exact hm a

private theorem measurable_featureValue_fixed (i : I) (f : Option F) :
    Measurable (fun v : MenuTable I F => featureValue v i f) := by
  cases f with
  | none => exact measurable_const
  | some x => exact (measurable_pi_apply x).comp (measurable_pi_apply i)

private theorem measurable_menuFeatureScore_fixed (h i : I) (f : Option F) :
    Measurable (fun v : MenuTable I F => menuFeatureScore v h i f) :=
  (measurable_featureValue_fixed i f).sub (measurable_featureValue_fixed h f)

theorem measurable_bestLocalFeature (offer : G → Finset F) (h i : I) (g : G) :
    Measurable (bestLocalFeature offer h i g) :=
  measurable_chooseMaximum
    (fun (a : Option (offer g)) => measurable_menuFeatureScore_fixed h i (a.map Subtype.val))
    (Finset.univ : Finset (Option (offer g))).toList none

theorem measurable_selectedFeature
    (offer : G → Finset F) (h i : I) (g : G) : Measurable (selectedFeature offer h i g) :=
  (measurable_of_finite (fun a : Option (offer g) => a.map Subtype.val)).comp
    (measurable_bestLocalFeature offer h i g)

theorem measurable_selectedFeature_score
    (offer : G → Finset F) (h i : I) (g : G) :
    Measurable (fun v => menuFeatureScore v h i (selectedFeature offer h i g v)) :=
  measurable_finite_dispatch (measurable_bestLocalFeature offer h i g)
    (fun (a : Option (offer g)) => measurable_menuFeatureScore_fixed h i (a.map Subtype.val))

/-- The finite assignment uses one dummy row or column for each vertex on the
opposite side. Every dummy entry is zero. -/
def selectedPaddedTable (offer : G → Finset F) (h : I) (v : MenuTable I F) :
    (I ⊕ G) → (I ⊕ G) → ℝ
  | .inl i, .inr g => menuFeatureScore v h i (selectedFeature offer h i g v)
  | _, _ => 0

theorem measurable_selectedPaddedTable
    (offer : G → Finset F) (h : I) (i j : I ⊕ G) : Measurable (fun v => selectedPaddedTable offer h v i j) := by
  cases i with
  | inl i => cases j with
    | inl j => exact measurable_const
    | inr g => exact measurable_selectedFeature_score offer h i g
  | inr g => cases j <;> exact measurable_const

variable [Fintype I] [Fintype G]

theorem measurableSet_boundedOfferTable (offer : G → Finset F) (b : ℝ) :
    MeasurableSet (boundedOfferTable (I := I) offer b) := by
  have repr : boundedOfferTable (I := I) offer b =
      ⋂ i : I, ⋂ g : G, ⋂ f : offer g, {v : MenuTable I F | v i f.val ∈ Icc 0 b} := by
    ext v
    simp only [boundedOfferTable, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_Icc]
    constructor
    · exact fun hl i g f => hl i g f.val f.property
    · exact fun hr i g f hf => hr i g ⟨f, hf⟩
  rw [repr]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun g => MeasurableSet.iInter fun f =>
    ((measurable_pi_apply f.val).comp (measurable_pi_apply i)) measurableSet_Icc

/-- The first maximum-welfare padded assignment in a fixed finite order. -/
def selectedPermutation (offer : G → Finset F) (h : I) (v : MenuTable I F) : Equiv.Perm (I ⊕ G) :=
  chooseMaximum (fun p vv => welfare (selectedPaddedTable offer h vv) p) Finset.univ.toList (Equiv.refl _) v

theorem selectedPermutation_optimal (offer : G → Finset F) (h : I) (v : MenuTable I F)
    (P : Equiv.Perm (I ⊕ G)) :
    welfare (selectedPaddedTable offer h v) P ≤
      welfare (selectedPaddedTable offer h v) (selectedPermutation offer h v) :=
  chooseMaximum_maximal (fun p vv => welfare (selectedPaddedTable offer h vv) p)
    Finset.univ.toList (Equiv.refl _) (by simp) v P

local instance discretePerm (A : Type*) : MeasurableSpace (Equiv.Perm A) := ⊤

local instance singletonPerm (A : Type*) : MeasurableSingletonClass (Equiv.Perm A) :=
  ⟨fun _ => trivial⟩

theorem measurable_selectedPermutation
    (offer : G → Finset F) (h : I) : Measurable (selectedPermutation offer h) := by
  apply measurable_chooseMaximum _ _ _
  intro p
  exact Finset.measurable_sum _ (fun i _ => measurable_selectedPaddedTable offer h i (p i))

/-- Gains between owners in the chosen maximum assignment. -/
def selectedDeviation (offer : G → Finset F) (h : I) (v : MenuTable I F) (i j : I ⊕ G) : ℝ :=
  selectedPaddedTable offer h v i (selectedPermutation offer h v j) -
    selectedPaddedTable offer h v i (selectedPermutation offer h v i)

theorem measurable_selectedDeviation
    (offer : G → Finset F) (h : I) (i j : I ⊕ G) : Measurable (fun v => selectedDeviation offer h v i j) :=
  measurable_finite_dispatch (measurable_selectedPermutation offer h) (fun p =>
    (measurable_selectedPaddedTable offer h i (p j)).sub (measurable_selectedPaddedTable offer h i (p i)))

/-- The credit on a padded label is the owner's maximum simple-path gain. -/
def selectedPaddedCredit (offer : G → Finset F) (h : I) (v : MenuTable I F) (j : I ⊕ G) : ℝ :=
  finitePathCredit (selectedDeviation offer h v) ((selectedPermutation offer h v).symm j)

theorem measurable_selectedPaddedCredit
    (offer : G → Finset F) (h : I) (j : I ⊕ G) :
    Measurable (fun v => selectedPaddedCredit offer h v j) :=
  measurable_finite_dispatch (measurable_selectedPermutation offer h)
    (fun p => measurable_finitePathCredit (measurable_selectedDeviation offer h) (p.symm j))

/-- The finite-max credits support the chosen welfare-maximizing permutation. -/
theorem selectedPaddedCredit_support (offer : G → Finset F) (h : I) (v : MenuTable I F) (i j : I ⊕ G) :
    selectedPaddedTable offer h v i j + selectedPaddedCredit offer h v j ≤
      selectedPaddedTable offer h v i (selectedPermutation offer h v i) +
        selectedPaddedCredit offer h v (selectedPermutation offer h v i) := by
  let S := selectedPermutation offer h v
  let w := selectedDeviation offer h v
  let T := selectedPaddedTable offer h v
  let G' : (I ⊕ G) → (I ⊕ G) → Prop := fun _ _ => True
  have opt (P : Equiv.Perm (I ⊕ G)) : ∑ a, w a (P a) ≤ 0 := by
    have hmax := selectedPermutation_optimal offer h v (P.trans S)
    simpa [w, T, S, selectedDeviation, welfare, Finset.sum_sub_distrib] using sub_nonpos.mpr hmax
  have bound (a : I ⊕ G) (tail : List (I ⊕ G)) (nd : (a :: tail).Nodup) :
      weight w a tail ≤ ∑ z, finitePathCredit w z :=
    (weight_le_finitePathCredit w a tail nd).trans
      (Finset.single_le_sum (fun z _ => finitePathCredit_nonneg w z) (Finset.mem_univ a))
  have support := (simplePathCredit_spec G' w (fun _ => trivial) (by simp [w, selectedDeviation])
    (fun P _ => opt P) (fun a tail nd _ => bound a tail nd)).2.1 i (S.symm j) trivial
  change w i (S.symm j) + simplePathCredit (fun _ _ => True) w (S.symm j) ≤
    simplePathCredit (fun _ _ => True) w i at support
  rw [← finitePathCredit_eq_simplePathCredit, ← finitePathCredit_eq_simplePathCredit] at support
  change T i (S (S.symm j)) - T i (S i) + finitePathCredit w (S.symm j) ≤ finitePathCredit w i at support
  change T i j + finitePathCredit w (S.symm j) ≤ T i (S i) + finitePathCredit w (S.symm (S i))
  rw [S.apply_symm_apply] at support
  rw [S.symm_apply_apply]
  linarith

/-- A centered menu constructed by fixed finite priorities and an explicit
longest-path credit calculation. -/
def selectedCenteredMenu (offer : G → Finset F) (h : I) (v : MenuTable I F) {b : ℝ}
    (hb : 0 ≤ b) (bounds : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b) :
    CenteredMenu v offer h b := by
  refine centeredMenuOfSupported v offer h hb bounds (fun i g => selectedFeature offer h i g v) ?_
    ?_ (selectedPermutation offer h v) (selectedPaddedCredit offer h v) (selectedPaddedCredit_support offer h v)
  · intro i g
    cases he : selectedFeature offer h i g v with
    | none => simp [centeredOptions]
    | some f => simpa [centeredOptions] using selectedFeature_offered offer h i g v he
  · intro i g f hf
    apply selectedFeature_maximal
    intro x he
    simp [centeredOptions, he] at hf
    exact hf

def selectedMenuGroup (offer : G → Finset F) (h : I) (v : MenuTable I F) (i : I) : Option G :=
  if i = h then none else (selectedPermutation offer h v (.inl i)).elim (fun _ => none) some

def selectedMenuFeature (offer : G → Finset F) (h : I) (v : MenuTable I F) (i : I) : Option F :=
  (selectedMenuGroup offer h v i).bind (fun g => selectedFeature offer h i g v)

def selectedMenuCredit (offer : G → Finset F) (h : I) (b : ℝ) (v : MenuTable I F) (i : I) : ℝ :=
  b - featureValue v h (selectedMenuFeature offer h v i) -
    (selectedMenuGroup offer h v i).elim 0
      (fun g => selectedPaddedCredit offer h v (.inl h) - selectedPaddedCredit offer h v (.inr g))

theorem measurable_selectedMenuGroup (offer : G → Finset F) (h i : I) :
    Measurable (fun v => selectedMenuGroup offer h v i) :=
  measurable_finite_dispatch (measurable_selectedPermutation offer h)
    (data := fun p _ => if i = h then none else (p (.inl i)).elim (fun _ => none) some)
    (fun _ => measurable_const)

theorem measurable_selectedMenuFeature (offer : G → Finset F) (h i : I) :
    Measurable (fun v => selectedMenuFeature offer h v i) := by
  apply measurable_finite_dispatch (measurable_selectedMenuGroup offer h i)
    (data := fun g v => g.bind (fun j => selectedFeature offer h i j v))
  rintro (_ | g)
  · exact measurable_const
  · exact measurable_selectedFeature offer h i g

theorem measurable_selectedMenuFeature_value (offer : G → Finset F) (h observer recipient : I) :
    Measurable (fun v => featureValue v observer (selectedMenuFeature offer h v recipient)) := by
  apply measurable_finite_dispatch (measurable_selectedMenuGroup offer h recipient)
    (data := fun g v => featureValue v observer (g.bind (fun j => selectedFeature offer h recipient j v)))
  rintro (_ | g)
  · exact measurable_const
  · exact measurable_finite_dispatch (measurable_bestLocalFeature offer h recipient g)
      (fun a => measurable_featureValue_fixed observer (a.map Subtype.val))

theorem measurable_selectedMenuCredit (offer : G → Finset F) (h : I) (b : ℝ) (i : I) :
    Measurable (fun v => selectedMenuCredit offer h b v i) := by
  apply (measurable_const.sub (measurable_selectedMenuFeature_value offer h h i)).sub
  apply measurable_finite_dispatch (measurable_selectedMenuGroup offer h i)
    (data := fun g v => g.elim 0
      (fun j => selectedPaddedCredit offer h v (.inl h) - selectedPaddedCredit offer h v (.inr j)))
  rintro (_ | g)
  · exact measurable_const
  · exact (measurable_selectedPaddedCredit offer h (.inl h)).sub (measurable_selectedPaddedCredit offer h (.inr g))

def selectedMenuUtility (offer : G → Finset F) (h : I) (b : ℝ) (v : MenuTable I F) (i : I) : ℝ :=
  featureValue v i (selectedMenuFeature offer h v i) + selectedMenuCredit offer h b v i - b

theorem measurable_selectedMenuUtility (offer : G → Finset F) (h : I) (b : ℝ) (i : I) :
    Measurable (fun v => selectedMenuUtility offer h b v i) :=
  ((measurable_selectedMenuFeature_value offer h i i).add (measurable_selectedMenuCredit offer h b i)).sub
    measurable_const

/-- The numerical certificate exposes the same measurable fields as the
explicit selectors. No arbitrary witness selection remains in this menu. -/
theorem selectedCenteredMenu_fields (offer : G → Finset F) (h : I) (v : MenuTable I F) {b : ℝ}
    (hb : 0 ≤ b) (bounds : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b) (i : I) :
    (selectedCenteredMenu offer h v hb bounds).group i = selectedMenuGroup offer h v i ∧
    (selectedCenteredMenu offer h v hb bounds).feature i = selectedMenuFeature offer h v i ∧
    (selectedCenteredMenu offer h v hb bounds).credit i = selectedMenuCredit offer h b v i := by
  exact ⟨rfl, rfl, rfl⟩

end

end Cake.Cubic
