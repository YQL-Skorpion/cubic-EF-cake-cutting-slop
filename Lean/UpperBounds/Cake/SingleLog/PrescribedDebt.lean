import Cake.SingleLog.PrescribedSuccessor
import Cake.SingleLog.PhysicalDebt

/-! Identify the exact cubic charge on the parent's chosen menu with the
ordinary group decrease on the next prepared division. -/
namespace Cake.SingleLog.Preparation
open NearCubic NearCubic.Physical NearCubic.Rounding NearCubic.Stage Finset Classical
open Cake.SingleLog.PhysicalSplit Cake.SingleLog.Balanced
noncomputable section

namespace DivisionData
variable {n k a b : ℕ} {B : Type*} [DecidableEq B] [NeZero n]
variable (d : Preparation.DivisionData n k a b B)

private theorem count_primary (p : Fin n → Prop) [DecidablePred p] :
    (univ.filter (fun i => p (d.primaryNames i))).card = (d.primary.filter p).card := by
  have range : (univ.map d.primaryNames) = d.primary := by simp [primaryNames]
  calc
    _ = ((univ.map d.primaryNames).filter p).card := by rw [filter_map,card_map]; rfl
    _ = _ := congrArg (fun s : Finset (Fin n) => (s.filter p).card) range

/-- Both accounting calculations use exactly the same people on each side.
This equation also applies when the next division succeeds on its first pass. -/
theorem prescribed_decrease_eq (result : d.Result) (positive : 0<d.primary.card)
    (both : ∃ i j, d.nextSide result i ≠ d.nextSide result j) :
    d.prescribedDecrease result = decrease d.primary.card (d.nextData result positive both).size := by
  let side := d.nextSide result
  let chosen := chooseFirst result.menu.first result.menu.second result.menu.threshold
  have cubes := binary_group_cubes side (groupCode (positiveNames d.primary.card) side)
    (Equiv.refl _) (every_group_used _ _) both (fun i j => by
      simpa only [Equiv.refl_apply,positives_all,mem_univ,true_and] using
        pos_code (positiveNames _) side (j:=i) (l:=j) (by simp [positives_all]))
  change _ = d.primary.card^3-(∑ j,(groupLabels (positiveNames _) side j).card^3)
  change (∑ j,(groupLabels (positiveNames _) side j).card^3) = _ at cubes
  rw [cubes]
  have yesSize : (univ.filter (fun i => side i=true)).card = (d.primary.filter chosen).card := by
    simpa [side,nextSide,chosen] using d.count_primary chosen
  have noSize : (univ.filter (fun i => side i=false)).card = (d.primary.filter (fun j => ¬chosen j)).card := by
    simpa [side,nextSide,chosen] using d.count_primary (fun j => ¬chosen j)
  rw [yesSize,noSize]
  let H := (d.primary.filter chosen).card
  let T := (d.primary.filter (fun j => ¬chosen j)).card
  change (H+T)^3-(H^3+T^3) = d.primary.card^3-(H^3+T^3)
  rw [show H+T=d.primary.card from card_filter_add_card_filter_not ..]

end DivisionData
end
end Cake.SingleLog.Preparation
