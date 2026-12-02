import Cake.SingleLog.ClosedCake
import Cake.SingleLog.FeasibleQueries

/-! End-to-end query theorem for measures defined directly on the closed
unit interval. Membership in a terminal share is determined by its finite
interval list and the public right-endpoint convention. -/
namespace Cake.SingleLog
open NearCubic MeasureTheory Set Classical
noncomputable section

/-- Extend a cake measure by zero outside [0,1] for use by the query oracle. -/
def onCake (μ : Measure UnitPoint) [IsFiniteMeasure μ] [NullSingletonClass μ] : Valuation where
  measure := μ.map Subtype.val
  finite := Measure.isFiniteMeasure_map _ _
  atomless := ⟨fun x => by
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton x)]
    by_cases h : x∈Icc (0:ℝ) 1
    · have id : (Subtype.val : UnitPoint → ℝ) ⁻¹' {x}= {⟨x,h⟩} := by
        ext z; exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
      rw [id,measure_singleton]
    · have id : (Subtype.val : UnitPoint → ℝ) ⁻¹' {x}= ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact h ((show z.val=x from hz) ▸ z.property)
      rw [id,measure_empty]⟩

theorem closed_measurable {ι : Type*} (X : Allocation ι) (first i : ι) :
    MeasurableSet (closedShare X first i) := by
  apply MeasurableSet.union
  · exact (X i).finite_toSet.measurableSet_biUnion (fun _ _ => measurableSet_Ico)
  · by_cases h : i=first <;> simp [h]

/-- A complete literal partition of the closed cake, a strict cut-feasibility
guarantee and an ordinary scalar query budget. The uniform constant and
protocol precede all the measures and transcripts in the quantifiers. -/
theorem deterministic_envy_free :
    ∃ C : ℕ, ∀ n : ℕ, (hn : 0<n) → ∃ p : IntervalRW.Protocol (Fin n),
      FeasibleQueries.FeasibleCuts p ∧
      ∀ (μ : Fin n → Measure UnitPoint) [∀ i, IsFiniteMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
        (h : List IntervalRW.Reply), Run (fun i => onCake (μ i)) p h →
        (∀ q, p h=.ask q → h.length<C*n^3*(1+n.log2)) ∧
        ∀ X, p h=.done X →
          Complete X ∧
          (⋃ i, closedShare X ⟨0,hn⟩ i)=Icc (0:ℝ) 1 ∧
          Pairwise (fun i j => Disjoint (closedShare X ⟨0,hn⟩ i) (closedShare X ⟨0,hn⟩ j)) ∧
          ∀ i j, (μ i).real (Subtype.val ⁻¹' closedShare X ⟨0,hn⟩ j) ≤
                 (μ i).real (Subtype.val ⁻¹' closedShare X ⟨0,hn⟩ i) := by
  obtain ⟨C,choose⟩ := FeasibleQueries.upper_bound deterministic_query_bound
  refine ⟨C,fun n hn => ?_⟩
  obtain ⟨p,allowed,valid⟩ := choose n hn
  refine ⟨p,allowed,?_⟩
  intro μ fin atomless h run
  obtain ⟨correct,budget⟩ := valid _ _ run
  refine ⟨budget,?_⟩
  intro X done
  obtain ⟨partition,envy⟩ := correct X done
  let first : Fin n := ⟨0,hn⟩
  obtain ⟨cover,disjoint,equal⟩ := closed_partition X first partition
  refine ⟨partition,cover,disjoint,?_⟩
  intro i j
  have transferred (a : Fin n) : (μ i).real (Subtype.val ⁻¹' closedShare X first a)=
      bundleValue (onCake (μ i)) (X a) := by
    rw [←equal]
    exact (congrArg ENNReal.toReal (Measure.map_apply measurable_subtype_coe (closed_measurable X first a))).symm
  rw [transferred,transferred]; exact envy i j

end
end Cake.SingleLog
