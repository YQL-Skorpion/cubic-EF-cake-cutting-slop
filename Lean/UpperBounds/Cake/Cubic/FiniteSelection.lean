import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.Finset.Max

/-! Measurable choices from finite ordered candidates. In the protocol the
tests use recorded real values. A fixed enumeration resolves ties without
introducing a nonmeasurable choice function. -/

namespace Cake.Cubic

open MeasureTheory Set

noncomputable section
open scoped Classical

variable {X J Y : Type*} [MeasurableSpace X]

/-- Select the first passing candidate, or return a default result if no
candidate passes. A selected candidate can return data computed from `x`. -/
def selectFirst (pass : J → X → Prop) (value : J → X → Y) (fallback : X → Y) : List J → X → Y
  | [], x => fallback x
  | j :: rest, x => if pass j x then value j x else selectFirst pass value fallback rest x

theorem measurable_selectFirst [MeasurableSpace Y] {pass : J → X → Prop} {value : J → X → Y}
    {fallback : X → Y} (test : ∀ j, MeasurableSet {x | pass j x}) (data : ∀ j, Measurable (value j))
    (fallbackMeasurable : Measurable fallback) (candidates : List J) :
    Measurable (selectFirst pass value fallback candidates) := by
  induction candidates with
  | nil => exact fallbackMeasurable
  | cons j js ih => exact (data j).ite (test j) ih

omit [MeasurableSpace X] in
theorem selectFirst_found {pass : J → X → Prop} {value : J → X → Y} {fallback : X → Y}
    (candidates : List J) (x : X) (possible : ∃ j ∈ candidates, pass j x) :
    ∃ j ∈ candidates, pass j x ∧ selectFirst pass value fallback candidates x = value j x := by
  induction candidates with
  | nil => simp at possible
  | cons j js ih =>
    by_cases good : pass j x
    · exact ⟨j, by simp, good, by simp [selectFirst, good]⟩
    · obtain ⟨i, member, valid⟩ := possible
      have tail : i ∈ js := by
        rcases List.mem_cons.mp member with equal | yes
        · exact (good (equal ▸ valid)).elim
        · exact yes
      obtain ⟨k, kMem, passes, result⟩ := ih ⟨i, tail, valid⟩
      exact ⟨k, List.mem_cons_of_mem _ kMem, passes, by simp [selectFirst, good, result]⟩

def scoreMaximal [Fintype J] (score : J → X → ℝ) (j : J) (x : X) : Prop :=
  ∀ i, score i x ≤ score j x

theorem measurableSet_scoreMaximal [Fintype J] {score : J → X → ℝ}
    (meas : ∀ j, Measurable (score j)) (j : J) : MeasurableSet {x | scoreMaximal score j x} := by
  have eq : {x | scoreMaximal score j x} = ⋂ i, {x | score i x ≤ score j x} := by
    ext x
    simp [scoreMaximal]
  rw [eq]
  exact MeasurableSet.iInter fun i => measurableSet_le (meas i) (meas j)

def chooseMaximum [Fintype J] (score : J → X → ℝ) (priority : List J) (default : J) : X → J :=
  selectFirst (scoreMaximal score) (fun j _ => j) (fun _ => default) priority

theorem measurable_chooseMaximum [Fintype J] [MeasurableSpace J] {score : J → X → ℝ}
    (meas : ∀ j, Measurable (score j)) (priority : List J) (default : J) :
    Measurable (chooseMaximum score priority default) :=
  measurable_selectFirst (measurableSet_scoreMaximal meas) (fun _ => measurable_const)
    measurable_const priority

omit [MeasurableSpace X] in
theorem chooseMaximum_maximal [Fintype J] (score : J → X → ℝ)
    (priority : List J) (default : J) (complete : ∀ j : J, j ∈ priority) (x : X) :
    scoreMaximal score (chooseMaximum score priority default x) x := by
  classical
  obtain ⟨best, _, top⟩ := Finset.exists_max_image (Finset.univ : Finset J) (fun j => score j x)
    ⟨default, Finset.mem_univ _⟩
  obtain ⟨j, _, good, eq⟩ := selectFirst_found (pass := scoreMaximal score) (value := fun j _ => j)
    (fallback := fun _ => default) priority x ⟨best, complete best, fun i => top i (Finset.mem_univ _)⟩
  unfold chooseMaximum
  rwa [eq]

end
end Cake.Cubic
