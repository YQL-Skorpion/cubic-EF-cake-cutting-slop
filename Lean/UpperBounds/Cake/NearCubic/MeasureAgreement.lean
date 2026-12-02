import Cake.NearCubic.Oracle

/-! The recorded interval values agree with the usual measure of the physical
share. This also makes the treatment of the right endpoint explicit. -/
namespace Cake.NearCubic
open MeasureTheory Set

theorem Valuation.mass_eq_Ico (v : Valuation) (x y : ℝ) :
    v.mass x y = v.measure.real (Ico x y) :=
  measureReal_congr Ico_ae_eq_Ioc.symm

theorem Valuation.mass_eq_Icc (v : Valuation) (x y : ℝ) :
    v.mass x y = v.measure.real (Icc x y) :=
  measureReal_congr Ioc_ae_eq_Icc

theorem bundleValue_eq_measure (v : Valuation) (S : Finset (ℝ × ℝ))
    (disjoint : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (Ico a.1 a.2) (Ico b.1 b.2)) :
    bundleValue v S = v.measure.real (⋃ p ∈ S, Ico p.1 p.2) := by
  classical
  induction S using Finset.induction with
  | empty => simp [bundleValue]
  | @insert p S fresh ih =>
    have ds : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (Ico a.1 a.2) (Ico b.1 b.2) :=
      fun a ha b hb => disjoint a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have sep : Disjoint (Ico p.1 p.2) (⋃ b ∈ S, Ico b.1 b.2) := by
      simp only [Set.disjoint_iUnion_right]
      intro b hb
      exact disjoint p (Finset.mem_insert_self ..) b (Finset.mem_insert_of_mem hb)
        (fun e => fresh (e ▸ hb))
    have meas : MeasurableSet (⋃ b ∈ S, Ico b.1 b.2) :=
      S.finite_toSet.measurableSet_biUnion (fun _ _ => measurableSet_Ico)
    simp only [Finset.set_biUnion_insert,measureReal_union (μ := v.measure) sep meas (measure_ne_top _ _) (measure_ne_top _ _),bundleValue,Finset.sum_insert fresh]
    exact congrArg₂ (·+·) (v.mass_eq_Ico ..) (ih ds)

end Cake.NearCubic
