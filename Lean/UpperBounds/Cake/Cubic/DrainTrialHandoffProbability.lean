import Cake.Cubic.FreshSuffix
import Cake.Cubic.RetryProtocol

/-! The exact end of priced training depends on the replies. Condition at
that stopping time by disjoint first-stop events; future draws remain fresh
even when the policy observes all earlier seed draws. -/

namespace Cake.Cubic.RandomProtocol

open MeasureTheory Set Finset Function
open scoped ENNReal BigOperators Classical
noncomputable section

variable {ι : Type*} [MeasurableSpace ι] {v : ι → NearCubic.Valuation}
  (p : RandomProtocol ι) (π : ReplyPolicy v)

private theorem state_count_le (tape : RandomTape) (k : ℕ) : (p.state π tape k).1 ≤ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    change (p.advance π (p.state π tape k) (tape k)).1 ≤ k + 1
    cases tag : p.command (p.state π tape k) with
    | inl a =>
      cases a
      rw [p.advance_finish π tag]
      omega
    | inr a =>
      cases a with
      | inl u =>
        cases u
        unfold RandomProtocol.advance
        rw [tag]
        exact Nat.succ_le_succ ih
      | inr q =>
        rw [p.advance_ask π tag]
        exact Nat.succ_le_succ ih

private theorem state_count_exact (tape : RandomTape) (k : ℕ)
    (before : ∀ j < k, ¬ p.stopped π tape j) : (p.state π tape k).1 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have count := ih (fun j hj => before j (by omega))
    change (p.advance π (p.state π tape k) (tape k)).1 = k + 1
    cases tag : p.command (p.state π tape k) with
    | inl a =>
      cases a
      exact (before k (by omega) tag).elim
    | inr a =>
      cases a with
      | inl u =>
        cases u
        unfold RandomProtocol.advance
        rw [tag]
        exact congrArg (· + 1) count
      | inr q =>
        rw [p.advance_ask π tag]
        exact congrArg (· + 1) count

theorem state_freeze (tape : RandomTape) {j k : ℕ}
    (le : j ≤ k) (stop : p.stopped π tape j) : p.state π tape k = p.state π tape j := by
  induction k, le using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    have frozen : p.stopped π tape k := by unfold stopped; rw [ih]; exact stop
    exact (p.stopped_persists π frozen).trans ih

def atFirstStop (k : ℕ) : Set History := {h | h.1 = k ∧ p.command h = Instruction.finish}

theorem measurableSet_atFirstStop (k : ℕ) : MeasurableSet (p.atFirstStop k) := by
  have e : p.atFirstStop k = Prod.fst ⁻¹' {k} ∩ p.pendingHistoryᶜ := by
    ext h
    simp [atFirstStop, pendingHistory]
  rw [e]
  exact (measurable_fst (measurableSet_singleton k)).inter p.measurableSet_pendingHistory.compl

theorem atFirstStop_iff (tape : RandomTape) (k : ℕ) :
    p.state π tape k ∈ p.atFirstStop k ↔
      p.stopped π tape k ∧ ∀ j < k, ¬ p.stopped π tape j := by
  constructor
  · rintro ⟨length, finish⟩
    refine ⟨finish, ?_⟩
    intro j hj earlier
    rw [p.state_freeze π tape hj.le earlier] at length
    have count := p.state_count_le π tape j
    omega
  · rintro ⟨stop, before⟩
    exact ⟨p.state_count_exact π tape k before, stop⟩

theorem some_first_stop (tape : RandomTape) {k : ℕ} (stop : p.stopped π tape k) :
    ∃ j ≤ k, p.state π tape j ∈ p.atFirstStop j := by
  let existsStop : ∃ j, p.stopped π tape j := ⟨k,stop⟩
  refine ⟨Nat.find existsStop, Nat.find_min' existsStop stop, ?_⟩
  exact (p.atFirstStop_iff π tape _).mpr ⟨Nat.find_spec existsStop, fun j hj => Nat.find_min existsStop hj⟩

/-- A bounded, variable-time handoff multiplies no failure bound by the
number of possible stopping times. Each conditional estimate is weighted
by its disjoint first-stop probability. -/
theorem handoff_failure_le (bound : ℕ) (early failed : Set RandomTape) (late : Set (History × RandomTape))
    (lateMeasurable : MeasurableSet late) (good : Set History) (goodMeasurable : MeasurableSet good) {q : ℝ≥0∞}
    (path : ∀ tape ∈ failed, tape ∈ early ∨ ∃ k ≤ bound,
      p.state π tape k ∈ p.atFirstStop k ∧ (p.state π tape k, suffixTape k tape) ∈ late)
    (localBound : ∀ k ≤ bound, ∀ tape, p.state π tape k ∈ p.atFirstStop k → tape ∉ early →
      tapeLaw (Prod.mk (p.state π tape k) ⁻¹' late) ≤ q)
    (earlyFromHistory : ∀ k ≤ bound, ∀ tape, p.state π tape k ∈ p.atFirstStop k →
      (tape ∉ early ↔ p.state π tape k ∈ good)) :
    tapeLaw failed ≤ tapeLaw early + q := by
  let ready (k : ℕ) : Set History := p.atFirstStop k ∩ good
  let pair (k : ℕ) := fun tape => (p.state π tape k, suffixTape k tape)
  let E (k : ℕ) := pair k ⁻¹' (late ∩ Prod.fst ⁻¹' ready k)
  let W (k : ℕ) := (fun tape => p.state π tape k) ⁻¹' (p.atFirstStop k)
  have Ebound (k : ℕ) (hk : k ≤ bound) : tapeLaw (E k) ≤ q * tapeLaw (W k) := by
    have measured : MeasurableSet (late ∩ Prod.fst ⁻¹' ready k) :=
      lateMeasurable.inter (measurable_fst ((p.measurableSet_atFirstStop k).inter goodMeasurable))
    rw [show tapeLaw (E k) = (tapeLaw.map (pair k)) (late ∩ Prod.fst ⁻¹' ready k) by
      exact (Measure.map_apply ((p.measurable_state π k).prodMk (measurable_suffixTape k)) measured).symm,
      p.state_suffix_law π k, Measure.prod_apply measured]
    have Wm : MeasurableSet (p.atFirstStop k) := p.measurableSet_atFirstStop k
    have Wlaw := Measure.map_apply (μ := tapeLaw) (p.measurable_state π k) Wm
    change _ ≤ q * tapeLaw ((fun tape => p.state π tape k) ⁻¹' p.atFirstStop k)
    rw [← Wlaw, ← lintegral_indicator_const Wm, lintegral_map
      (measurable_const.indicator Wm) (p.measurable_state π k)]
    have sec := measurable_measure_prodMk_left (ν := tapeLaw) measured
    rw [lintegral_map sec (p.measurable_state π k)]
    apply lintegral_mono
    intro tape
    dsimp only
    by_cases readyNow : p.state π tape k ∈ ready k
    · rw [indicator_of_mem readyNow.1]
      exact (measure_mono (fun _ h => h.1)).trans
        (localBound k hk tape readyNow.1 ((earlyFromHistory k hk tape readyNow.1).mpr readyNow.2))
    · have empty : Prod.mk (p.state π tape k) ⁻¹' (late ∩ Prod.fst ⁻¹' ready k) = ∅ := by
        ext t
        simp [readyNow]
      rw [empty, measure_empty]
      exact zero_le
  have sub : failed ⊆ early ∪ ⋃ k ∈ Finset.range (bound + 1), E k := by
    intro tape ht
    by_cases he : tape ∈ early
    · exact Or.inl he
    · obtain ⟨k, hk, finishHere, later⟩ := (path tape ht).resolve_left he
      exact Or.inr (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (by omega), later, finishHere, (earlyFromHistory k hk tape finishHere).mp he⟩⟩)
  have disj : Pairwise (Disjoint on W) := by
    intro k l different
    apply Set.disjoint_left.mpr
    intro tape hk hl
    have a := (p.atFirstStop_iff π tape k).mp hk
    have b := (p.atFirstStop_iff π tape l).mp hl
    rcases lt_or_gt_of_ne different with small | large
    · exact b.2 k small a.1
    · exact a.2 l large b.1
  have Wm (k : ℕ) : MeasurableSet (W k) := (p.measurable_state π k) (p.measurableSet_atFirstStop k)
  have bounded : (∑ k ∈ Finset.range (bound + 1), tapeLaw (W k)) ≤ 1 := by
    rw [← measure_biUnion_finset (fun i _ j _ ne => disj ne) (fun k _ => Wm k)]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  calc
    _ ≤ tapeLaw (early ∪ ⋃ k ∈ Finset.range (bound + 1), E k) := measure_mono sub
    _ ≤ tapeLaw early + tapeLaw (⋃ k ∈ Finset.range (bound + 1), E k) := measure_union_le ..
    _ ≤ tapeLaw early + ∑ k ∈ Finset.range (bound + 1), tapeLaw (E k) :=
      add_le_add_right (measure_biUnion_finset_le _ _) _
    _ ≤ tapeLaw early + ∑ k ∈ Finset.range (bound + 1), q * tapeLaw (W k) :=
      add_le_add_right (Finset.sum_le_sum (s := Finset.range (bound + 1)) fun k hk =>
        Ebound k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) _
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have scaled : q * (∑ i ∈ Finset.range (bound + 1), tapeLaw (W i)) ≤ q * 1 := by gcongr
      exact add_le_add_right (scaled.trans_eq (mul_one q)) _

end

end Cake.Cubic.RandomProtocol
