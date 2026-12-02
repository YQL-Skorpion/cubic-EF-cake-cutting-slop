import Cake.Cubic.TrainMenusAwards

/-! Compact preparation processes every center in its designated order.
Each record keeps its entering stock and the threshold computed after its own
retirements. Later centers can only delete groups. All margins add, and a
center with maximum final utility supplies a split at the global scale. -/

namespace Cake.Cubic

open Credits Finset
open scoped Classical

noncomputable section

variable {I G F : Type*} [Fintype I]

structure CenterSnapshot (v : I → F → ℝ) (offers : I → G → Finset F) (b : ℝ) (rounds : ℕ) where
  center : I
  entering : Finset G
  training : CompactTraining v (offers center) center b rounds entering

/-- Each center's entering stock is the preceding center's surviving stock. -/
inductive CompactCenters (v : I → F → ℝ) (offers : I → G → Finset F) (b : ℝ) (rounds : ℕ) :
    List I → Finset G → Type _
  | done (live : Finset G) : CompactCenters v offers b rounds [] live
  | next {h : I} {hs : List I} {live : Finset G}
      (C : CompactTraining v (offers h) h b rounds live)
      (tail : CompactCenters v offers b rounds hs C.remaining) :
      CompactCenters v offers b rounds (h :: hs) live

namespace CompactCenters

variable {v : I → F → ℝ} {offers : I → G → Finset F} {b : ℝ} {rounds : ℕ}
  {centers : List I} {live : Finset G}

def remaining : {cs : List I} → {stock : Finset G} → CompactCenters v offers b rounds cs stock → Finset G
  | _, _, .done stock => stock
  | _, _, .next _ tail => tail.remaining

def snapshots : {cs : List I} → {stock : Finset G} →
    CompactCenters v offers b rounds cs stock → List (CenterSnapshot v offers b rounds)
  | _, _, .done _ => []
  | _, stock, .next (h := h) C tail => ⟨h, stock, C⟩ :: tail.snapshots

def values : {cs : List I} → {stock : Finset G} → CompactCenters v offers b rounds cs stock → I → I → ℝ
  | _, _, .done _ => fun _ _ => 0
  | _, _, .next C tail => fun i j => C.values i j + tail.values i j

def credits : {cs : List I} → {stock : Finset G} → CompactCenters v offers b rounds cs stock → I → ℝ
  | _, _, .done _ => fun _ => 0
  | _, _, .next C tail => fun i => C.credits i + tail.credits i

def learnedMargin : {cs : List I} → {stock : Finset G} →
    CompactCenters v offers b rounds cs stock → I → I → ℝ
  | _, _, .done _ => fun _ _ => 0
  | _, _, .next (h := h) C tail => fun i j =>
      (if j = h then (rounds : ℝ) * C.threshold i else 0) + tail.learnedMargin i j

def finalMargin : {cs : List I} → {stock : Finset G} →
    CompactCenters v offers b rounds cs stock → I → I → ℝ
  | _, _, .done _ => fun _ _ => 0
  | _, _, .next C tail => fun i j => C.output.gap i j + tail.finalMargin i j

def maxHeight : {cs : List I} → {stock : Finset G} → CompactCenters v offers b rounds cs stock → ℝ
  | _, _, .done _ => 0
  | _, _, .next C tail => max C.final.height tail.maxHeight

def high : {cs : List I} → {stock : Finset G} → CompactCenters v offers b rounds cs stock → Finset I
  | _, _, .done _ => ∅
  | _, _, .next C tail => if tail.maxHeight ≤ C.final.height then C.output.high else tail.high

def crossGap (R : CompactCenters v offers b rounds centers live) (i j : I) : ℝ :=
  if (i ∈ R.high ↔ j ∈ R.high) then 0 else R.maxHeight / (2 * (Fintype.card I : ℝ))

theorem remaining_subset (R : CompactCenters v offers b rounds centers live) : R.remaining ⊆ live := by
  induction R with
  | done _ => exact Subset.rfl
  | next C tail ih => exact ih.trans C.remaining_subset

theorem snapshots_centers (R : CompactCenters v offers b rounds centers live) :
    R.snapshots.map CenterSnapshot.center = centers := by
  induction R with
  | done _ => rfl
  | next C tail ih => simp [snapshots, ih]

/-- Every snapshot retains an entering stock within the original stock. Its
surviving stock contains the storage available after all later centers. -/
theorem snapshot_subsets (R : CompactCenters v offers b rounds centers live)
    {S : CenterSnapshot v offers b rounds} (mem : S ∈ R.snapshots) :
    S.entering ⊆ live ∧ R.remaining ⊆ S.training.remaining := by
  induction R with
  | done _ => simp [snapshots] at mem
  | next C tail ih =>
    simp only [snapshots, List.mem_cons] at mem
    rcases mem with equal | later
    · subst S
      exact ⟨Subset.rfl, tail.remaining_subset⟩
    · obtain ⟨h₁, h₂⟩ := ih later
      exact ⟨h₁.trans C.remaining_subset, h₂⟩

theorem deletion_count (R : CompactCenters v offers b rounds centers live) :
    (live \ R.remaining).card ≤ centers.length * ((rounds + 1) * (Fintype.card I - 1)) := by
  induction R with
  | done _ => simp [remaining]
  | @next h hs live C tail ih =>
    have step := Finset.card_sdiff_add_card_eq_card C.remaining_subset
    have rest := Finset.card_sdiff_add_card_eq_card tail.remaining_subset
    have all := Finset.card_sdiff_add_card_eq_card (tail.remaining_subset.trans C.remaining_subset)
    have added : (live \ tail.remaining).card + tail.remaining.card =
        ((C.remaining \ tail.remaining).card + (live \ C.remaining).card) + tail.remaining.card := by
      calc
        _ = live.card := all
        _ = (live \ C.remaining).card + C.remaining.card := step.symm
        _ = _ := by rw [← rest]; ac_rfl
    change (live \ tail.remaining).card ≤ (hs.length + 1) * ((rounds + 1) * (Fintype.card I - 1))
    rw [Nat.add_right_cancel added, Nat.succ_mul]
    exact Nat.add_le_add ih C.deletion_count

theorem credit_bounds (R : CompactCenters v offers b rounds centers live) (i : I) :
    0 ≤ R.credits i ∧ R.credits i ≤ (centers.length : ℝ) * (((rounds : ℝ) + 1) * b) := by
  induction R with
  | done _ => simp [credits]
  | next C tail ih =>
    simp only [credits, List.length_cons, Nat.cast_succ]
    constructor <;> linarith [(C.credit_bounds i).1, (C.credit_bounds i).2, ih.1, ih.2]

theorem learnedMargin_nonneg (R : CompactCenters v offers b rounds centers live) (i j : I) :
    0 ≤ R.learnedMargin i j := by
  induction R with
  | done _ => exact le_rfl
  | @next h hs live C tail ih =>
    simp only [learnedMargin]
    refine add_nonneg ?_ ih
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (C.threshold_nonneg i)
    · exact le_rfl

theorem finalMargin_nonneg (R : CompactCenters v offers b rounds centers live) (i j : I) :
    0 ≤ R.finalMargin i j := by
  induction R with
  | done _ => exact le_rfl
  | next C tail ih => exact add_nonneg (C.output.gap_nonneg i j) ih

theorem maxHeight_nonneg (R : CompactCenters v offers b rounds centers live) : 0 ≤ R.maxHeight := by
  cases R with
  | done _ => exact le_rfl
  | next C tail => exact C.final.height_nonneg.trans (le_max_left _ _)

/-- A feature in a finally surviving group still meets its original center's
test, with no need to relearn that center's threshold. -/
theorem snapshot_feature_pass (R : CompactCenters v offers b rounds centers live)
    {S : CenterSnapshot v offers b rounds} (mem : S ∈ R.snapshots)
    (i : I) {g : G} (hg : g ∈ R.remaining) {f : F} (hf : f ∈ offers S.center g) :
    v i f - v S.center f ≤ S.training.threshold i :=
  S.training.threshold_pass i ((R.snapshot_subsets mem).2 hg) hf

theorem snapshot_threshold_le_height (R : CompactCenters v offers b rounds centers live)
    {S : CenterSnapshot v offers b rounds} (mem : S ∈ R.snapshots) (i : I) :
    S.training.threshold i ≤ R.maxHeight := by
  induction R with
  | done _ => simp [snapshots] at mem
  | next C tail ih =>
    simp only [snapshots, List.mem_cons] at mem
    rcases mem with equal | later
    · subst S
      exact (C.threshold_le_height i).trans (le_max_left _ _)
    · exact (ih later).trans (le_max_right _ _)

theorem snapshot_learned_margin (R : CompactCenters v offers b rounds centers live)
    {S : CenterSnapshot v offers b rounds} (mem : S ∈ R.snapshots) (i : I) :
    (rounds : ℝ) * S.training.threshold i ≤ R.learnedMargin i S.center := by
  induction R with
  | done _ => simp [snapshots] at mem
  | @next h hs live C tail ih =>
    simp only [snapshots, List.mem_cons] at mem
    rcases mem with equal | later
    · subst S
      simpa [learnedMargin] using tail.learnedMargin_nonneg i h
    · refine (ih later).trans ?_
      simp only [learnedMargin]
      apply le_add_of_nonneg_left
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (C.threshold_nonneg i)
      · exact le_rfl

theorem comparison_full (R : CompactCenters v offers b rounds centers live) :
    Supports R.values R.credits (fun i j => R.learnedMargin i j + R.finalMargin i j) := by
  induction R with
  | done _ => intro i j; simp [values, credits, learnedMargin, finalMargin]
  | next C tail ih =>
    have joined := C.comparison.add ih
    intro i j
    have h := joined i j
    simp only [values, credits, learnedMargin, finalMargin]
    linarith

theorem high_nontrivial (R : CompactCenters v offers b rounds centers live) (pos : 0 < R.maxHeight) :
    R.high.Nonempty ∧ ∃ i, i ∉ R.high := by
  induction R with
  | done _ => simp [maxHeight] at pos
  | @next h hs live C tail ih =>
    by_cases pick : tail.maxHeight ≤ C.final.height
    · have hp : 0 < C.final.height := by simpa [maxHeight, max_eq_left pick] using pos
      obtain ⟨someHigh, hLow, _⟩ := C.output.partition_of_pos hp
      exact ⟨by simpa [high, pick] using someHigh, h, by simpa [high, pick] using hLow⟩
    · have hp : 0 < tail.maxHeight := by
        simpa [maxHeight, max_eq_right (le_of_lt (lt_of_not_ge pick))] using pos
      simpa [high, pick] using ih hp

theorem crossGap_le_finalMargin (R : CompactCenters v offers b rounds centers live) (i j : I) :
    R.crossGap i j ≤ R.finalMargin i j := by
  induction R with
  | done _ => simp [crossGap, high, finalMargin]
  | next C tail ih =>
    by_cases pick : tail.maxHeight ≤ C.final.height
    · have selectedGap : (CompactCenters.next C tail).crossGap i j ≤ C.output.gap i j := by
        by_cases pos : 0 < C.final.height
        · rw [(C.output.partition_of_pos pos).2.2]
          simp [crossGap, high, maxHeight, pick]
        · have zero := le_antisymm (le_of_not_gt pos) C.final.height_nonneg
          have tailZero : tail.maxHeight = 0 := le_antisymm (zero ▸ pick) tail.maxHeight_nonneg
          simpa [crossGap, high, maxHeight, zero, tailZero] using C.output.gap_nonneg i j
      exact selectedGap.trans (le_add_of_nonneg_right (tail.finalMargin_nonneg i j))
    · have selectedGap : (CompactCenters.next C tail).crossGap i j = tail.crossGap i j := by
        simp [crossGap, high, maxHeight, pick, max_eq_right (le_of_lt (lt_of_not_ge pick))]
      rw [selectedGap]
      exact ih.trans (le_add_of_nonneg_left (C.output.gap_nonneg i j))

/-- Keep all the learned margins and the largest bilateral split. -/
theorem comparison (R : CompactCenters v offers b rounds centers live) :
    Supports R.values R.credits (fun i j => R.learnedMargin i j + R.crossGap i j) :=
  R.comparison_full.weaken fun i j => add_le_add le_rfl (R.crossGap_le_finalMargin i j)

/-- The schedule consumes only the offers for its current center and groups
retained by earlier centers. The law of producing those offers is separate. -/
def choose (v : I → F → ℝ) (offers : I → G → Finset F) (b : ℝ) (rounds : ℕ) (hb : 0 ≤ b)
    (bounds : ∀ h i g f, f ∈ offers h g → 0 ≤ v i f ∧ v i f ≤ b) :
    (centers : List I) → (live : Finset G) → CompactCenters v offers b rounds centers live
  | [], live => .done live
  | h :: rest, live =>
    let C := CompactTraining.choose v (offers h) h b rounds live hb (bounds h)
    .next C (choose v offers b rounds hb bounds rest C.remaining)

end CompactCenters

end

end Cake.Cubic
