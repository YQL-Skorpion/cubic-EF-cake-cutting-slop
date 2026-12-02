import Cake.Cubic.DrainTrialSnapshot

/-! The offer tags and numerical feature table may both come from the
preceding random transcript. Finite offer tags are handled by disjoint
Borel sections, and the selected credits are affine in the cap. -/

namespace Cake.Cubic.DrainMenuSnapshot

open MeasureTheory Set
open scoped Classical

noncomputable section

variable {I G F X : Type*} [Fintype I] [Fintype G] [Fintype F] [MeasurableSpace X]

local instance dynamicListSpace (Y : Type*) : MeasurableSpace (List Y) := ⊤
local instance dynamicFinsetSpace (Y : Type*) : MeasurableSpace (Finset Y) := ⊤
local instance dynamicFinsetSingleton (Y : Type*) : MeasurableSingletonClass (Finset Y) := ⟨fun _ => trivial⟩

private theorem branch {Y : Type*} [MeasurableSpace Y] {o : X → G → Finset F}
    (meas : Measurable o) {f : (G → Finset F) → X → Y}
    (data : ∀ q, Measurable (f q)) : Measurable (fun x => f (o x) x) := by
  intro B hB
  have eq : (fun x => f (o x) x) ⁻¹' B = ⋃ q, (o ⁻¹' {q}) ∩ (f q ⁻¹' B) := by
    ext x
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun q => (meas (measurableSet_singleton q)).inter (data q hB)

variable {o : X → G → Finset F} {vals : X → MenuTable I F} 
  (ho : Measurable o) (hv : Measurable vals) (h : I) (live : Finset G)

include ho hv in
theorem measurable_dynamicSurvivors : Measurable (fun x => survivors (o x) h live (vals x)) :=
  branch ho (fun a => (measurable_survivors a h live).comp hv)

include ho hv in
theorem measurable_dynamicAwards (i : I) : Measurable (fun x => awards (o x) h live (vals x) i) :=
  branch ho (fun a => (measurable_awards a h live i).comp hv)

include ho hv in
theorem measurable_dynamicThreshold (i : I) : Measurable (fun x => threshold (o x) h live (vals x) i) :=
  branch ho (fun a => (measurable_threshold a h live i).comp hv)

omit [Fintype G] [Fintype F] in
private theorem credit_affine (a : G → Finset F) (b : ℝ) (v : MenuTable I F) (i : I) :
    credits a h live b v i = 2 * b + credits a h live 0 v i := by
  unfold credits credit selectedMenuCredit
  ring

include ho hv in
theorem measurable_dynamicCredits {b : X → ℝ} (hb : Measurable b) (i : I) :
    Measurable (fun x => credits (o x) h live (b x) (vals x) i) := by
  refine branch ho (f := fun a x => credits a h live (b x) (vals x) i) (fun a => ?_)
  have eq : (fun x => credits a h live (b x) (vals x) i) =
      fun x => 2 * b x + credits a h live 0 (vals x) i :=
    funext fun x => credit_affine h live a (b x) (vals x) i
  rw [eq]
  exact (measurable_const.mul hb).add ((measurable_credits a h live 0 i).comp hv)

end

end Cake.Cubic.DrainMenuSnapshot
