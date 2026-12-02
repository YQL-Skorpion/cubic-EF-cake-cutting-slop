import Cake.Cubic.RecursiveCharts
import Cake.Cubic.ChartMeasurable
import Cake.Cubic.RootRead
import Cake.Cubic.DialogueMachine
import Cake.NearCubic.Initial
import Batteries.Tactic.OpenPrivate

/-! Register the root valuation totals with ordinary Eval queries. Restrict
the chart to the positive rows and lift the complete result to the
original names. -/

namespace Cake.Cubic.RootLedger

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set
open scoped Classical
noncomputable section

open private readWhole beginPoint endPoint from Cake.NearCubic.Initial

variable {n : ℕ}

theorem borel_rootRead : Dialogue.BorelFamily (fun _ : Unit => Initial.rootRead n) := by
  apply borel_gather n (fun _ => readWhole)
  intro i
  let received := fun a : Unit × Answer => a.2.elim id (fun _ => (0 : ℝ))
  have measured : Measurable received :=
    (measurable_id.sumElim measurable_const).comp measurable_snd
  have continuation : Dialogue.BorelFamily (fun a : Unit × Answer =>
      Dialogue.ret (ι := Fin n) (received a)) := Dialogue.BorelFamily.ret measured
  have casesMeasured : Dialogue.BorelFamily (fun a : Unit × Answer =>
      match a.2.reply with
      | .value t => Dialogue.ret (ι := Fin n) t
      | .cut _ => Dialogue.ret 0) := by
    convert continuation using 1
    funext a
    rcases a with ⟨_, _ | (_ | _)⟩ <;> rfl
  have asks := Dialogue.BorelFamily.ask
    (q := fun _ : Unit => RandomProtocol.rootQuery i) measurable_const
    (next := fun _ => fun
      | .value t => Dialogue.ret (ι := Fin n) t
      | .cut _ => Dialogue.ret 0)
    casesMeasured
  exact asks

def rootMachine : TranscriptMachine (Fin n) (Dialogue.ReplayState Unit) :=
  Dialogue.transcriptMachine (fun _ : Unit => Initial.rootRead n) borel_rootRead ()
    (fun _ _ => ∅) (fun _ => ∅)

def wholeInterval : Component :=
  ⟨beginPoint,endPoint,by change (0 : ℝ) ≤ 1; norm_num⟩

def fromTotals (totalValue : Fin n → ℝ) : List (Cell n) :=
  [⟨wholeInterval,totalValue⟩]

theorem fromTotals_sound {v : Fin n → Valuation} {totalValue : Fin n → ℝ}
    (correct : ∀ i, totalValue i = (v i).mass 0 1) :
    Sound v (fromTotals totalValue) := by
  intro c mem i
  change c ∈ [⟨wholeInterval, totalValue⟩] at mem
  have eq := List.mem_singleton.mp mem
  subst c
  exact correct i

theorem fromTotals_covers (totalValue : Fin n → ℝ) (x : ℝ) :
    (atPoint x).cells (fromTotals totalValue) = if x ∈ Ico (0 : ℝ) 1 then 1 else 0 := by
  simp [fromTotals, Content.cells, Content.chart, atPoint, wholeInterval,
    beginPoint, endPoint, mem_Ico]

theorem fromTotals_sparse (totalValue : Fin n → ℝ) (x : ℝ) :
    (atPoint x).cells (fromTotals totalValue) ≤ 1 := by
  rw [fromTotals_covers]
  split <;> omega

def activeSet (totalValue : Fin n → ℝ) := Initial.positiveNames totalValue

def activeNames (totalValue : Fin n → ℝ) : Fin (activeSet totalValue).card ↪ Fin n :=
  ((activeSet totalValue).orderEmbOfFin rfl).toEmbedding

theorem activeNames_range (totalValue : Fin n → ℝ) :
    range (activeNames totalValue) = {i | 0 < totalValue i} := by
  rw [activeNames]
  change range ((activeSet totalValue).orderEmbOfFin rfl) = _
  rw [Finset.range_orderEmbOfFin]
  ext i
  simp [activeSet, Initial.positiveNames]

theorem measurable_activeSet : Measurable (activeSet : (Fin n → ℝ) → Finset (Fin n)) := by
  apply measurable_to_countable'
  intro s
  have describes : activeSet ⁻¹' ({s} : Set (Finset (Fin n))) =
      ⋂ i : Fin n, if i ∈ s then {a : Fin n → ℝ | 0 < a i} else {a : Fin n → ℝ | a i ≤ 0} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · intro equal i
      have mem : i ∈ s ↔ 0 < a i := by rw [← equal]; simp [activeSet, Initial.positiveNames]
      by_cases hi : i ∈ s
      · simpa only [hi, if_true, Set.mem_setOf_eq] using mem.mp hi
      · simpa only [hi, if_false, Set.mem_setOf_eq] using le_of_not_gt (fun h => hi (mem.mpr h))
    · intro counts
      ext i
      simp only [activeSet, Initial.positiveNames, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ s
      · simpa only [hi, iff_true] using (show 0 < a i from by simpa [hi] using counts i)
      · exact iff_of_false (not_lt_of_ge (show a i ≤ 0 from by simpa [hi] using counts i)) hi
  rw [describes]
  apply MeasurableSet.iInter
  intro i
  split
  · exact measurableSet_lt measurable_const (measurable_pi_apply i)
  · exact measurableSet_le (measurable_pi_apply i) measurable_const

def foldPositive {v : Fin n → Valuation} {totalValue : Fin n → ℝ}
    (recorded : ∀ i, totalValue i = (v i).mass 0 1)
    (active : FairBankAllocation (v ∘ activeNames totalValue)
      (AgentChart.restrict (activeNames totalValue) (fromTotals totalValue))) :
    FairBankAllocation v (fromTotals totalValue) := by
  let names := activeNames totalValue
  let lifted := AgentChart.liftAward names active.awards
  have content (x : ℝ) : (∑ i, (atPoint x).cells (lifted i)) =
      (atPoint x).cells (fromTotals totalValue) := by
    rw [AgentChart.liftAward_sum, active.conserve, AgentChart.restrict_content]
  refine ⟨lifted, content, ?_⟩
  intro i j
  by_cases hi : i ∈ range names
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ range names
    · obtain ⟨j,rfl⟩ := hj
      simpa only [lifted, AgentChart.liftAward_inside, AgentChart.eraseRows_content, Function.comp_apply, names]
        using active.fair i j
    · change (byValue (v (names i))).cells (AgentChart.liftAward names active.awards j) ≤ _
      rw [AgentChart.liftAward_outside names active.awards j hj, Content.cells_nil]
      exact List.sum_nonneg (fun c mem => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
        exact (v (names i)).mass_nonneg _ _)
  · have zero : (v i).mass 0 1 = 0 := by
      change i ∉ range (activeNames totalValue) at hi
      rw [activeNames_range] at hi
      exact le_antisymm ((recorded i) ▸ le_of_not_gt hi) ((v i).mass_nonneg ..)
    have bound : (byValue (v i)).cells (lifted j) ≤
        (byValue (v i)).cells (fromTotals totalValue) := by
      apply chart_value_le_of_pointCounts _ _ _ (fromTotals_sparse totalValue)
      intro x
      rw [← content]
      exact Finset.single_le_sum (f := fun p => (atPoint x).cells (lifted p))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have eq : (byValue (v i)).cells (fromTotals totalValue) = 0 := by
      change (v i).mass 0 1 + 0 = 0
      simp [zero]
    change (byValue (v i)).cells (lifted j) ≤ (byValue (v i)).cells (AgentChart.liftAward names active.awards i)
    rw [AgentChart.liftAward_outside names active.awards i hi, Content.cells_nil]
    exact bound.trans_eq eq

end
end Cake.Cubic.RootLedger
