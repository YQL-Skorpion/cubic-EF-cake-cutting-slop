import Cake.NearCubic.Matching
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Order.Lattice

/-! Finite enumeration for the supporting longest-simple-path credits.
All paths are named before the real valuation table is read. -/

namespace Cake.Cubic

open Cake.NearCubic.Matching MeasureTheory Finset
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I]

private def listsOfLength (n : ℕ) : Finset (List I) :=
  (Finset.univ : Finset (Fin n → I)).image List.ofFn

/-- All simple paths beginning at the named vertex. The list contains the
vertices after the start, so the empty path is included. -/
def simplePathTails (start : I) : Finset (List I) :=
  ((Finset.range (Fintype.card I + 1)).biUnion listsOfLength).filter
    (fun tail => (start :: tail).Nodup)

theorem mem_simplePathTails (start : I) (tail : List I) :
    tail ∈ simplePathTails start ↔ (start :: tail).Nodup := by
  constructor
  · exact fun hm => (Finset.mem_filter.mp hm).2
  · intro nd
    have hbound : tail.length < Fintype.card I + 1 :=
      Nat.lt_succ_of_le nd.of_cons.length_le_card
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨tail.length, Finset.mem_range.mpr hbound, Finset.mem_image.mpr
        ⟨tail.get, Finset.mem_univ _, List.ofFn_get _⟩⟩, nd⟩

theorem simplePathTails_nonempty (start : I) : (simplePathTails start).Nonempty :=
  ⟨[], (mem_simplePathTails _ _).mpr (by simp)⟩

/-- An explicit finite maximum, using only the recorded gains on the edges. -/
def finitePathCredit (w : I → I → ℝ) (start : I) : ℝ :=
  (simplePathTails start).sup' (simplePathTails_nonempty start) (weight w start)

theorem weight_le_finitePathCredit (w : I → I → ℝ) (start : I) (tail : List I)
    (nd : (start :: tail).Nodup) : weight w start tail ≤ finitePathCredit w start :=
  Finset.le_sup' _ ((mem_simplePathTails _ _).mpr nd)

theorem finitePathCredit_le (w : I → I → ℝ) (start : I) {a : ℝ}
    (le : ∀ tail, (start :: tail).Nodup → weight w start tail ≤ a) :
    finitePathCredit w start ≤ a :=
  Finset.sup'_le _ _ fun tail ht => le tail ((mem_simplePathTails _ _).mp ht)

theorem finitePathCredit_nonneg (w : I → I → ℝ) (start : I) : 0 ≤ finitePathCredit w start :=
  weight_le_finitePathCredit w start [] (by simp)

/-- The finite maximum is the certified path-credit supremum when all
comparisons are eligible. -/
theorem finitePathCredit_eq_simplePathCredit (w : I → I → ℝ) (start : I) :
    finitePathCredit w start = simplePathCredit (fun _ _ => True) w start := by
  obtain ⟨tail, ht, best⟩ := Finset.exists_max_image (simplePathTails start) (weight w start)
    (simplePathTails_nonempty start)
  have hnd := (mem_simplePathTails start tail).mp ht
  have eq : weight w start tail = finitePathCredit w start :=
    le_antisymm (weight_le_finitePathCredit w start tail hnd)
      (finitePathCredit_le w start fun l nd => best l ((mem_simplePathTails start l).mpr nd))
  symm
  exact simplePathCredit_eq_ofGreatest _ w start
    ⟨tail, hnd, List.isChain_iff_getElem.mpr (fun _ _ => trivial), eq⟩
    (fun l nd _ => weight_le_finitePathCredit w start l nd)

omit [Fintype I] in
theorem measurable_weight {X : Type*} [MeasurableSpace X] {w : X → I → I → ℝ}
    (meas : ∀ i j, Measurable (fun x => w x i j)) (start : I) (tail : List I) :
    Measurable (fun x => weight (w x) start tail) := by
  induction tail generalizing start with
  | nil => exact measurable_const
  | cons y ys ih => exact (meas start y).add (ih y)

theorem measurable_finitePathCredit {X : Type*} [MeasurableSpace X] {w : X → I → I → ℝ}
    (meas : ∀ i j, Measurable (fun x => w x i j)) (start : I) :
    Measurable (fun x => finitePathCredit (w x) start) := by
  have eval_eq : (fun x => finitePathCredit (w x) start) =
      (simplePathTails start).sup' (simplePathTails_nonempty start)
        (fun tail x => weight (w x) start tail) := by
    funext x
    rw [Finset.sup'_apply]
    rfl
  rw [eval_eq]
  exact Finset.measurable_sup' _ (fun tail _ => measurable_weight meas start tail)

end

end Cake.Cubic
