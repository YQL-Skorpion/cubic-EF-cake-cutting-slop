import Cake.Cubic.CompactTrainingExecution

/-! The sequence records the legal sample and original eligibility at each
center. Its observed records can be passed to a physical menu protocol. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {n q m : ℕ} {v : Fin n → Valuation}

theorem compactTrainingObservation_records (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (centers : List (Fin n)) (input : CompactTrainingLedger n q m) (π : ReplyPolicy v)
    (tape : RandomTape) (sound : ∀ g, Sound v (stock g)) (nonnegative : ∀ h g, 0 ≤ total h (stock g))
    (initialValid : ∀ r ∈ input.2, (groupedFeatureTable stock r.2.2).Valid v) :
    let final := compactTrainingObservation stock fallback scale rounds centers input π tape
    final.2.map Prod.fst = centers.reverse ++ input.2.map Prod.fst ∧
      ∀ r ∈ final.2, (groupedFeatureTable stock r.2.2).Valid v := by
  induction centers generalizing input π tape with
  | nil => exact ⟨rfl,initialValid⟩
  | cons h cs ih =>
    let M := carryCompactCenter stock fallback h input
    have stop := carryCompactCenter_stopped stock fallback h input π sound (nonnegative h) tape
    obtain ⟨k,kle,first⟩ := M.compile.some_first_stop π tape stop
    let prior := M.compile.state π tape k
    let out := groupedTrainingOutput (m := m) h fallback stock π tape
    let later : CompactTrainingLedger n q m :=
      (compactNextEligible stock scale h rounds input.1 out, (h,input.1,out) :: input.2)
    have validLater : ∀ r ∈ later.2, (groupedFeatureTable stock r.2.2).Valid v := by
      intro r hr
      rcases List.mem_cons.mp hr with same | old
      · subst r
        exact groupedTrainingOutput_features_valid h fallback stock π sound (nonnegative h) tape
      · exact initialValid r old
    have contract := ih later (π.withPrefix prior) (suffixTape k tape) validLater
    dsimp only
    rw [compactTrainingObservation_cons stock fallback scale rounds h cs input π tape k sound nonnegative kle first]
    exact ⟨by simpa [later, List.reverse_cons, List.append_assoc] using contract.1, contract.2⟩

theorem compactTrainingSequence_queries_le (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (centers : List (Fin n)) (input : CompactTrainingLedger n q m) (π : ReplyPolicy v)
    (tape : RandomTape) (sound : ∀ g, Sound v (stock g)) (nonnegative : ∀ h g, 0 ≤ total h (stock g)) :
    (compactTrainingSequence stock fallback scale rounds centers input).compile.totalQueries π tape ≤
      (compactCenterHorizon n m * centers.length : ℕ) := by
  let p := (compactTrainingSequence stock fallback scale rounds centers input).compile
  let bound := compactCenterHorizon n m * centers.length
  have stop : p.stopped π tape bound :=
    compactTrainingSequence_stopped stock fallback scale rounds centers input π tape sound nonnegative
  have frozen (k : ℕ) (hk : bound ≤ k) :
      (p.command (p.state π tape k)).queryCharge = 0 := by
    rw [p.state_freeze π tape hk stop]
    change p.command (p.state π tape bound) = Instruction.finish at stop
    rw [stop]
    rfl
  have charge (k : ℕ) : (p.command (p.state π tape k)).queryCharge ≤ 1 := by
    rcases p.command (p.state π tape k) with _ | (_ | _) <;> simp [Instruction.queryCharge]
  change ∑' k, (p.command (p.state π tape k)).queryCharge ≤ (bound : ℝ≥0∞)
  rw [tsum_eq_sum (s := Finset.range bound) (fun k hk => frozen k (Nat.le_of_not_gt (fun less =>
    hk (Finset.mem_range.mpr less))))]
  exact (Finset.sum_le_sum (fun k _ => charge k)).trans_eq (by simp)

end
end Cake.Cubic
