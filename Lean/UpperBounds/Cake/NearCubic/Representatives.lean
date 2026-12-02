import Cake.NearCubic.RefineClasses
import Mathlib.Data.Fintype.EquivFin

namespace Cake.NearCubic.Rounding
noncomputable section
open Finset
open Classical
variable {n d : ℕ}

def classIndex (s : Signature n) : Fin (classes s).card ≃ {a // a ∈ classes s} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

def representative (s : Signature n) (j : Fin (classes s).card) : Fin n :=
  (Finset.mem_image.mp (classIndex s j).property).choose

def classOf (s : Signature n) (i : Fin n) : Fin (classes s).card :=
  (classIndex s).symm ⟨s i,mem_image_of_mem _ (mem_univ i)⟩

theorem representative_eq (s : Signature n) (i : Fin n) :
    s (representative s (classOf s i)) = s i := by
  have h := (Finset.mem_image.mp (classIndex s (classOf s i)).property).choose_spec.2
  simpa [representative,classOf] using h

theorem Close.to_rep {s : Signature n} {value : Fin n → Fin d → ℝ} {ξ : ℝ}
    (h : Close s value ξ) (i : Fin n) (a : Fin d) :
    |value i a - value (representative s (classOf s i)) a| ≤ ξ :=
  h _ _ (representative_eq s i).symm a

end
end Cake.NearCubic.Rounding
