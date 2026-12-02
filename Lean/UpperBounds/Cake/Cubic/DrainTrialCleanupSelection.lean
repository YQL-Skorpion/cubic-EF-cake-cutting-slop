import Cake.Cubic.DrainTrialCleanup
import Cake.Cubic.FiniteSelection

/-! The drain's cleanup rule can be run directly on the finite table of
recorded item values. A fixed priority resolves equality of round schedules. -/

namespace Cake.Cubic

open Credits Finset MeasureTheory Set
open scoped BigOperators Classical

noncomputable section

private theorem measurableSet_lexLE {X R : Type*} [MeasurableSpace X] [Fintype R]
    [LinearOrder R] [WellFoundedLT R] {f g : X → R → ℝ}
    (mf : ∀ r, Measurable (fun x => f x r)) (mg : ∀ r, Measurable (fun x => g x r)) :
    MeasurableSet {x | toLex (f x) ≤ toLex (g x)} := by
  let agree (r : R) : Set X := {x | f x r = g x r}
  let less (r : R) : Set X := {x | f x r < g x r}
  let earlier (r s : R) : Set X := if s < r then agree s else Set.univ
  have decomp : {x | toLex (f x) ≤ toLex (g x)} =
      (⋃ r, (⋂ s, earlier r s) ∩ less r) ∪ (⋂ r, agree r) := by
    ext x
    change toLex (f x) ≤ toLex (g x) ↔ _
    rw [le_iff_lt_or_eq]
    change (∃ r, (∀ s, s < r → f x s = g x s) ∧ f x r < g x r) ∨
      toLex (f x) = toLex (g x) ↔ _
    simp only [mem_union, mem_iUnion, mem_inter_iff, mem_iInter, less, agree, mem_setOf_eq]
    apply or_congr
    · refine exists_congr fun r => and_congr_left' ?_
      constructor
      · intro h s
        by_cases hs : s < r <;> simp [earlier, hs, agree, h]
      · intro h s hs
        simpa [earlier, hs, agree] using h s
    · exact ⟨fun h r => congrFun (congrArg ofLex h) r, fun h => congrArg toLex (funext h)⟩
  rw [decomp]
  apply MeasurableSet.union
  · refine MeasurableSet.iUnion fun r => (MeasurableSet.iInter fun s => ?_).inter
      (measurableSet_lt (mf r) (mg r))
    by_cases h : s < r
    · simpa [earlier, h, agree] using measurableSet_eq_fun (mf s) (mg s)
    · simp [earlier, h]
  · exact MeasurableSet.iInter fun r => measurableSet_eq_fun (mf r) (mg r)

namespace DrainCleanupRule

variable {I J : Type*} [Fintype I] [Fintype J]

abbrev Values (I J : Type*) := I → J → ℝ
abbrev Schedule (I J : Type*) [Fintype J] := Equiv.Perm (Fin (Fintype.card J + 1) × I)

def optimal (i₀ : I) (A : Schedule I J) (v : Values I J) : Prop :=
  ∀ P, toLex (paddedObjective (smallItemPaddedValue i₀ v) P) ≤
    toLex (paddedObjective (smallItemPaddedValue i₀ v) A)

omit [Fintype I] in
private theorem measurable_paddedValue (i₀ i : I) (p : Fin (Fintype.card J + 1) × I) :
    Measurable (fun v : Values I J => smallItemPaddedValue i₀ v i p) := by
  unfold smallItemPaddedValue
  apply Finset.measurable_sum
  intro x _
  by_cases e : smallItemPad i₀ x = p
  · simp only [e, if_true]
    exact (measurable_pi_apply x).comp (measurable_pi_apply i)
  · simp only [e, if_false]
    exact measurable_const

private theorem measurable_objective (i₀ : I) (A : Schedule I J) (t : Fin (Fintype.card J + 1)) :
    Measurable (fun v : Values I J => paddedObjective (smallItemPaddedValue i₀ v) A t) := by
  unfold paddedObjective
  exact Finset.measurable_sum _ (fun i _ => measurable_paddedValue i₀ i (A (t, i)))

theorem measurableSet_optimal (i₀ : I) (A : Schedule I J) :
    MeasurableSet {v : Values I J | optimal i₀ A v} := by
  have eq : {v : Values I J | optimal i₀ A v} =
      ⋂ P : Schedule I J, {v | toLex (paddedObjective (smallItemPaddedValue i₀ v) P) ≤
        toLex (paddedObjective (smallItemPaddedValue i₀ v) A)} := by
    ext v
    simp [optimal]
  rw [eq]
  exact MeasurableSet.iInter fun P => measurableSet_lexLE (measurable_objective i₀ P) (measurable_objective i₀ A)

def priority : List (Schedule I J) := (Finset.univ : Finset (Schedule I J)).toList

def schedule (i₀ : I) : Values I J → Schedule I J :=
  selectFirst (optimal i₀) (fun p _ => p) (fun _ => Equiv.refl _) priority

theorem schedule_optimal (i₀ : I) (v : Values I J) : optimal i₀ (schedule i₀ v) v := by
  obtain ⟨A, _, max⟩ := Finset.exists_max_image (Finset.univ : Finset (Schedule I J))
    (fun A => toLex (paddedObjective (smallItemPaddedValue i₀ v) A)) ⟨Equiv.refl _, Finset.mem_univ _⟩
  obtain ⟨p, _, passes, eq⟩ := selectFirst_found (pass := optimal i₀) (value := fun p _ => p)
    (fallback := fun _ => Equiv.refl _) priority v ⟨A, by simp [priority], fun P => max P (Finset.mem_univ _)⟩
  unfold schedule
  rwa [eq]

/-- Apply a measurable payload to the selected schedule. This avoids needing
any topology on the type of permutations. -/
theorem measurable_scheduleData {Y : Type*} [MeasurableSpace Y] (i₀ : I)
    (data : Schedule I J → Values I J → Y) (meas : ∀ p, Measurable (data p)) :
    Measurable (fun v => data (schedule i₀ v) v) := by
  have eq (ps : List (Schedule I J)) (v : Values I J) :
      data (selectFirst (optimal i₀) (fun p _ => p) (fun _ => Equiv.refl _) ps v) v =
        selectFirst (optimal i₀) data (data (Equiv.refl _)) ps v := by
    induction ps with
    | nil => rfl
    | cons p ps ih => by_cases hp : optimal i₀ p v <;> simp [selectFirst, hp, ih]
  have hn := measurable_selectFirst (measurableSet_optimal i₀) meas (meas (Equiv.refl _)) priority
  have hx : (fun v => data (schedule i₀ v) v) =
      selectFirst (optimal i₀) data (data (Equiv.refl _)) priority := funext (eq priority)
  rwa [hx]

def assignment (i₀ : I) (v : Values I J) : J → I := smallItemAssignment i₀ (schedule i₀ v)

def credit (i₀ : I) (v : Values I J) : I → ℝ :=
  finitePathCredit (paddedDeviation (smallItemPaddedValue i₀ v) (schedule i₀ v))

theorem measurable_assignment [MeasurableSpace I] (i₀ : I) (x : J) :
    Measurable (fun v : Values I J => assignment i₀ v x) :=
  measurable_scheduleData i₀ (fun p _ => smallItemAssignment i₀ p x) (fun _ => measurable_const)

theorem measurable_credit (i₀ i : I) : Measurable (fun v : Values I J => credit i₀ v i) := by
  apply measurable_scheduleData i₀
    (fun p v => finitePathCredit (paddedDeviation (smallItemPaddedValue i₀ v) p) i)
  intro p
  apply measurable_finitePathCredit
  intro j k
  unfold paddedDeviation
  exact Finset.measurable_sum _ (fun t _ =>
    (measurable_paddedValue i₀ j (p (t, k))).sub (measurable_paddedValue i₀ j (p (t, j))))

theorem correct (i₀ : I) (v : Values I J) {cap : ℝ} (cap_nonnegative : 0 ≤ cap)
    (bounds : ∀ i x, 0 ≤ v i x ∧ v i x ≤ cap) :
    (∀ i, 0 ≤ credit i₀ v i ∧ credit i₀ v i ≤ cap) ∧
      EnvyFreeWith (itemBundleValue v (assignment i₀ v)) (credit i₀ v) :=
  small_item_credits_of_optimum i₀ v cap_nonnegative bounds (schedule i₀ v) (schedule_optimal i₀ v)

end DrainCleanupRule

namespace CleanupSelection

def choose {n : ℕ} (i₀ : Fin n) (scale : Fin n → ℝ) (items : List (PricedGroup n))
    {cap : ℝ} (hcap : 0 ≤ cap)
    (bounds : ∀ i p, 0 ≤ cleanupValues scale items i p ∧ cleanupValues scale items i p ≤ cap) :
    CleanupSelection scale items cap :=
  let vals := cleanupValues scale items
  let h := DrainCleanupRule.correct i₀ vals hcap bounds
  ⟨DrainCleanupRule.assignment i₀ vals, DrainCleanupRule.credit i₀ vals, h.1, h.2⟩

end CleanupSelection

end

end Cake.Cubic
