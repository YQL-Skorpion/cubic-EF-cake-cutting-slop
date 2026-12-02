import Cake.Cubic.CompactTrainingSurvivors
import Cake.Cubic.TrainMenusSelectionCompact
import Cake.Cubic.TrainMenusCenterAwards

/-! Total numeric fields of the compact ordinary and thresholded menus.
The formulas depend only on the recorded offered values and priorities. -/

namespace Cake.Cubic.CompactMenuNumeric

open Credits MeasureTheory Set
open scoped Classical
noncomputable section

variable {I G F : Type*} [Fintype I]
variable (offer : G → Finset F) (center : I) (bound : ℝ) (v : MenuTable I F)

abbrev Awards (I G F : Type*) := I → List (G × F)

def ordinaryCredit : (rounds : ℕ) → Finset G → I → ℝ
  | 0, _, _ => 0
  | k+1, live, i => DrainMenuSnapshot.credit offer center live bound v i +
      ordinaryCredit k (DrainMenuSnapshot.remaining offer center live v) i

def ordinaryAwards : (rounds : ℕ) → Finset G → Awards I G F
  | 0, _, _ => []
  | k+1, live, i => (DrainMenuSnapshot.award offer center live v i).toList ++
      ordinaryAwards k (DrainMenuSnapshot.remaining offer center live v) i

def finalUtility (live : Finset G) := selectedMenuUtility (fun g : live => offer g.val) center bound v

def finalHeight (live : Finset G) : ℝ := maximumUtility center (finalUtility offer center bound v live)

def finalCut (live : Finset G) : ℝ :=
  selectedThreshold (finalHeight offer center bound v live, finalUtility offer center bound v live)

def finalKeep (live : Finset G) (i : I) : Prop :=
  finalCut offer center bound v live < finalUtility offer center bound v live i

def finalCredit (live : Finset G) (i : I) : ℝ :=
  if 0 < finalHeight offer center bound v live then
    if finalKeep offer center bound v live i then
      DrainMenuSnapshot.credit offer center live bound v i - finalCut offer center bound v live else bound
  else DrainMenuSnapshot.credit offer center live bound v i

def finalAward (live : Finset G) (i : I) : Option (G × F) :=
  if 0 < finalHeight offer center bound v live then
    if finalKeep offer center bound v live i then DrainMenuSnapshot.award offer center live v i else none
  else DrainMenuSnapshot.award offer center live v i

def finalHigh (live : Finset G) : Finset I :=
  Finset.univ.filter fun i => 0 < finalHeight offer center bound v live ∧ finalKeep offer center bound v live i

variable (validBound : 0 ≤ bound) (valid : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ bound)

theorem ordinary_eq (rounds : ℕ) (live : Finset G) :
    let out := TrainingRun.choose v offer center bound validBound valid rounds live
    out.credits = ordinaryCredit offer center bound v rounds live ∧
      out.awards = ordinaryAwards offer center v rounds live := by
  induction rounds generalizing live with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let out := CenterRound.chooseRound v offer center bound live validBound valid
    have remain := DrainMenuSnapshot.remaining_eq offer center bound live v validBound valid
    have next := ih out.remaining
    constructor
    · funext i
      change out.credit i + (TrainingRun.choose v offer center bound validBound valid k out.remaining).credits i = _
      rw [next.1]
      change DrainMenuSnapshot.credit offer center live bound v i + ordinaryCredit offer center bound v k out.remaining i = _
      rw [show out.remaining = _ from remain]
      rfl
    · funext i
      change (out.award i).toList ++ (TrainingRun.choose v offer center bound validBound valid k out.remaining).awards i = _
      rw [next.2]
      change (DrainMenuSnapshot.award offer center live v i).toList ++ ordinaryAwards offer center v k out.remaining i = _
      rw [show out.remaining = _ from remain]
      rfl

theorem final_eq (live : Finset G) :
    let out := CenterRound.chooseRound v offer center bound live validBound valid
    out.height = finalHeight offer center bound v live ∧
      out.chooseFinal.credits = finalCredit offer center bound v live ∧
      out.chooseFinal.award = finalAward offer center bound v live ∧
      out.chooseFinal.high = finalHigh offer center bound v live := by
  let out := CenterRound.chooseRound v offer center bound live validBound valid
  have utility : out.utility = finalUtility offer center bound v live := rfl
  have height : out.height = finalHeight offer center bound v live := by
    rw [CenterRound.height_eq_maximumUtility,utility]
    rfl
  refine ⟨height,?_,?_,?_⟩
  · funext i
    change out.chooseFinal.credits i = _
    rw [CenterRound.final_credit_formula,height,utility]
    rfl
  · funext i
    change out.chooseFinal.award i = _
    by_cases positive : 0 < out.height
    · unfold CenterRound.chooseFinal
      rw [dif_pos positive]
      simp only [CenterRound.FinalChoice.award]
      change (if i ∈ Finset.univ.filter (fun j => selectedThreshold (out.height,out.utility) < out.utility j)
        then out.award i else none) = _
      rw [height,utility]
      simp only [finalAward,height ▸ positive,if_pos,Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    · unfold CenterRound.chooseFinal
      rw [dif_neg positive]
      unfold finalAward
      rw [if_neg (height ▸ positive)]
      rfl
  · ext i
    change i ∈ out.chooseFinal.high ↔ _
    rw [CenterRound.final_high_iff,height,utility]
    simp only [finalHigh,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl

end
end Cake.Cubic.CompactMenuNumeric
