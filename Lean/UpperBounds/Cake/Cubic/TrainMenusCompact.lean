import Cake.Cubic.TrainMenusOffers
import Cake.Cubic.TrainMenusSelectionThreshold

/-! The final menu in compact training is thresholded exactly when its
maximum utility is positive. Both branches retire all the originally
matched parents, and the preceding ordinary rounds retain their learned
comparison margins. -/

namespace Cake.Cubic

open Finset Credits
open scoped Classical

noncomputable section

variable {I G F : Type*} [Fintype I]

namespace CenterRound

variable {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ} {live : Finset G}

/-- The largest untranslated utility of the final matching. -/
def height (M : CenterRound v offer h b live) : ℝ :=
  (Finset.univ.image M.utility).max' ⟨M.utility h, Finset.mem_image_of_mem _ (Finset.mem_univ h)⟩

theorem utility_le_height (M : CenterRound v offer h b live) (i : I) : M.utility i ≤ M.height := by
  unfold height
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem height_nonneg (M : CenterRound v offer h b live) : 0 ≤ M.height :=
  (M.utility_nonneg h).trans (M.utility_le_height h)

theorem height_attained (M : CenterRound v offer h b live) : ∃ i, M.utility i = M.height := by
  have hm : M.height ∈ Finset.univ.image M.utility := Finset.max'_mem _ _
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp hm
  exact ⟨i, he⟩

/-- The last award is kept whole if the height is zero. Otherwise we keep
only the high side of a thresholded menu, without changing what is retired. -/
inductive FinalChoice (M : CenterRound v offer h b live) : Type _
  | ordinary (zero : M.height = 0)
  | thresholded (positive : 0 < M.height)
      (result : ThresholdMenu M (M.height / (2 * (Fintype.card I : ℝ))))

def chooseFinal (M : CenterRound v offer h b live) : FinalChoice M :=
  if hp : 0 < M.height then
    let certificate := selectedThreshold_spec (M.height, M.utility) h M.utility_center hp
    .thresholded hp (M.thresholdAt M.height_attained certificate.1 certificate.2.1 certificate.2.2)
  else
    .ordinary (le_antisymm (le_of_not_gt hp) M.height_nonneg)

namespace FinalChoice

variable {M : CenterRound v offer h b live}

def values : FinalChoice M → I → I → ℝ
  | .ordinary _ => fun i j => featureValue v i (M.feature j)
  | .thresholded _ result => fun i j => featureValue v i (if j ∈ result.high then M.feature j else none)

def credits : FinalChoice M → I → ℝ
  | .ordinary _ => M.credit
  | .thresholded _ result => result.credit

def gap : FinalChoice M → I → I → ℝ
  | .ordinary _ => fun _ _ => 0
  | .thresholded _ result => fun i j =>
    if (i ∈ result.high ↔ j ∈ result.high) then 0 else M.height / (2 * (Fintype.card I : ℝ))

def high : FinalChoice M → Finset I
  | .ordinary _ => ∅
  | .thresholded _ result => result.high

/-- Only the original physical groups can be awarded in the final menu;
all of its originally matched groups remain retired independently of this. -/
def assignedGroup : FinalChoice M → I → Option G
  | .ordinary _ => M.assignedGroup
  | .thresholded _ result => fun i => if i ∈ result.high then M.assignedGroup i else none

theorem retained_original (last : FinalChoice M) {i : I} {g : G}
    (hi : last.assignedGroup i = some g) : M.assignedGroup i = some g := by
  cases last with
  | ordinary _ => exact hi
  | thresholded _ result =>
    by_cases belongs : i ∈ result.high <;> simp [assignedGroup, belongs] at hi
    exact hi

theorem credit_bounds (last : FinalChoice M) (i : I) : 0 ≤ last.credits i ∧ last.credits i ≤ b := by
  cases last with
  | ordinary _ => exact M.bounded i
  | thresholded _ result => exact result.bounded i

theorem comparison (last : FinalChoice M) : Supports last.values last.credits last.gap := by
  cases last with
  | ordinary _ => exact supports_zero.mpr M.envy_free
  | thresholded _ result => exact thresholdMenu_supports result

theorem partition_of_pos (last : FinalChoice M) (pos : 0 < M.height) :
    last.high.Nonempty ∧ h ∉ last.high ∧ ∀ i j,
      last.gap i j = if (i ∈ last.high ↔ j ∈ last.high) then 0 else M.height / (2 * (Fintype.card I : ℝ)) := by
  cases last with
  | ordinary zero => exact (pos.ne' zero).elim
  | thresholded _ result => exact ⟨result.high_nonempty, result.center_low, fun _ _ => rfl⟩

theorem gap_nonneg (last : FinalChoice M) (i j : I) : 0 ≤ last.gap i j := by
  cases last with
  | ordinary _ => exact le_rfl
  | thresholded positive result =>
    change 0 ≤ if (i ∈ result.high ↔ j ∈ result.high) then (0 : ℝ)
      else M.height / (2 * (Fintype.card I : ℝ))
    by_cases same : (i ∈ result.high ↔ j ∈ result.high)
    · simp [same]
    · simpa [same] using div_nonneg positive.le (by positivity : 0 ≤ 2 * (Fintype.card I : ℝ))

end FinalChoice

end CenterRound

/-- One compact preparation center runs `n` ordinary rounds and one final
round on the remaining parents. -/
structure CompactTraining (v : I → F → ℝ) (offer : G → Finset F) (h : I) (b : ℝ)
    (n : ℕ) (live : Finset G) where
  ordinary : TrainingRun v offer h b n live
  final : CenterRound v offer h b ordinary.remaining

namespace CompactTraining

variable {v : I → F → ℝ} {offer : G → Finset F} {h : I} {b : ℝ} {n : ℕ} {live : Finset G}

def choose (v : I → F → ℝ) (offer : G → Finset F) (h : I) (b : ℝ) (n : ℕ) (live : Finset G)
    (hb : 0 ≤ b) (bounds : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b) :
    CompactTraining v offer h b n live :=
  let initial := TrainingRun.choose v offer h b hb bounds n live
  ⟨initial, CenterRound.chooseRound v offer h b initial.remaining hb bounds⟩

def output (R : CompactTraining v offer h b n live) : R.final.FinalChoice := R.final.chooseFinal
def remaining (R : CompactTraining v offer h b n live) : Finset G := R.final.remaining
def threshold (R : CompactTraining v offer h b n live) (i : I) : ℝ := learnedThreshold v offer h R.remaining i
def values (R : CompactTraining v offer h b n live) (i j : I) : ℝ := R.ordinary.values i j + R.output.values i j
def credits (R : CompactTraining v offer h b n live) (i : I) : ℝ := R.ordinary.credits i + R.output.credits i

theorem threshold_nonneg (R : CompactTraining v offer h b n live) (i : I) : 0 ≤ R.threshold i :=
  learnedThreshold_nonneg ..

theorem threshold_le_height (R : CompactTraining v offer h b n live) (i : I) : R.threshold i ≤ R.final.height :=
  (R.final.learns Subset.rfl i).trans (R.final.utility_le_height i)

theorem threshold_pass (R : CompactTraining v offer h b n live) (i : I) {g : G} {f : F}
    (hg : g ∈ R.remaining) (hf : f ∈ offer g) : v i f - v h f ≤ R.threshold i :=
  learnedThreshold_pass hg hf

theorem remaining_subset (R : CompactTraining v offer h b n live) : R.remaining ⊆ live :=
  R.final.remaining_subset.trans R.ordinary.remaining_subset

theorem deletion_count (R : CompactTraining v offer h b n live) :
    (live \ R.remaining).card ≤ (n + 1) * (Fintype.card I - 1) := by
  have ordinary := R.ordinary.deletion_count
  have final := R.final.retire_count
  have cardStep := Finset.card_sdiff_add_card_eq_card R.final.retired_subset
  have cardOrdinary := Finset.card_sdiff_add_card_eq_card R.ordinary.remaining_subset
  have cardAll := Finset.card_sdiff_add_card_eq_card R.remaining_subset
  change R.remaining.card + R.final.retired.card = R.ordinary.remaining.card at cardStep
  have add_count : (live \ R.remaining).card + R.remaining.card =
      ((live \ R.ordinary.remaining).card + R.final.retired.card) + R.remaining.card := by
    calc
      _ = live.card := cardAll
      _ = (live \ R.ordinary.remaining).card + R.ordinary.remaining.card := cardOrdinary.symm
      _ = _ := by rw [← cardStep]; ac_rfl
  rw [Nat.add_right_cancel add_count, Nat.succ_mul]
  exact Nat.add_le_add ordinary final

theorem credit_bounds (R : CompactTraining v offer h b n live) (i : I) :
    0 ≤ R.credits i ∧ R.credits i ≤ ((n : ℝ) + 1) * b := by
  have h₁ := R.ordinary.credit_bounds i
  have h₂ := R.output.credit_bounds i
  unfold credits
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Equations for the outputs of the ordinary rounds and the final choice
hold together, preserving both the training margin and the bilateral gap. -/
theorem comparison (R : CompactTraining v offer h b n live) :
    Supports R.values R.credits (fun i j =>
      (if j = h then (n : ℝ) * R.threshold i else 0) + R.output.gap i j) :=
  (R.ordinary.comparison R.final.remaining_subset).add R.output.comparison

end CompactTraining

end

end Cake.Cubic
