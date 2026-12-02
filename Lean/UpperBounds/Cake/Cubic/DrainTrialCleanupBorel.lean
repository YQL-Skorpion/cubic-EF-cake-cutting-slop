import Cake.Cubic.DrainTrialGroupBorel

/-! Cleanup accepts a variable-length list of measured items. Each length
section uses the finite Borel lexicographic rule and assigns every item to
the selected buyer. -/

namespace Cake.Cubic

open MeasureTheory NearCubic.Physical
open scoped Classical

noncomputable section

variable {n : ℕ}

abbrev CleanupData (n : ℕ) := List (PricedGroup n) × (Fin n → ℝ)

def cleanupDataCredit (i₀ i : Fin n) (d : CleanupData n) : ℝ :=
  DrainCleanupRule.credit i₀ (cleanupValues d.2 d.1) i

def cleanupDataAwards (i₀ i : Fin n) (d : CleanupData n) : PricedGroup n :=
  (Finset.univ.filter fun p => DrainCleanupRule.assignment i₀ (cleanupValues d.2 d.1) p = i).toList.flatMap d.1.get

private def fixedValues {k : ℕ} (p : (Fin k → PricedGroup n) × (Fin n → ℝ)) (i : Fin n) (x : Fin k) :=
  pricedRowValue p.2 i (p.1 x)

private theorem measurable_fixedValues (k : ℕ) :
    Measurable (fixedValues (n := n) (k := k)) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun x =>
    (measurable_pricedRowValue i).comp (measurable_snd.prodMk ((measurable_pi_apply x).comp measurable_fst))

theorem measurable_cleanupDataCredit (i₀ i : Fin n) : Measurable (cleanupDataCredit i₀ i) := by
  apply measurable_from_list_prod
  intro k
  have castCredit (xs : List (PricedGroup n)) (scale : Fin n → ℝ) {m : ℕ} (len : xs.length = m) :
      cleanupDataCredit i₀ i (xs, scale) =
        DrainCleanupRule.credit i₀ (fun j (x : Fin m) => pricedRowValue scale j (xs.get (x.cast len.symm))) i := by
    cases len
    rfl
  have eq (p : (Fin k → PricedGroup n) × (Fin n → ℝ)) :
      cleanupDataCredit i₀ i (List.ofFn p.1, p.2) = DrainCleanupRule.credit i₀ (fixedValues p) i := by
    rw [castCredit (List.ofFn p.1) p.2 List.length_ofFn]
    simp
    rfl
  simp_rw [eq]
  exact (DrainCleanupRule.measurable_credit i₀ i).comp (measurable_fixedValues k)

private def fixedAwards {k : ℕ} (i : Fin n) (assign : Fin k → Fin n) (cells : Fin k → PricedGroup n) :=
  (Finset.univ.filter fun p => assign p = i).toList.flatMap cells

private theorem measurable_fixedAwards (k : ℕ) (i : Fin n) :
    Measurable (fun p : (Fin k → PricedGroup n) × (Fin k → Fin n) => fixedAwards i p.2 p.1) := by
  apply measurable_from_prod_countable_left
  intro tags
  unfold fixedAwards
  let indices := (Finset.univ.filter fun p => tags p = i).toList
  change Measurable (fun cells : Fin k → PricedGroup n => indices.flatMap cells)
  induction indices with
  | nil => exact measurable_const
  | cons j js ih => exact measurable_list_append.comp ((measurable_pi_apply j).prodMk ih)

theorem measurable_cleanupDataAwards (i₀ i : Fin n) : Measurable (cleanupDataAwards i₀ i) := by
  apply measurable_from_list_prod
  intro k
  have castAwards (xs : List (PricedGroup n)) (scale : Fin n → ℝ) {m : ℕ} (len : xs.length = m) :
      cleanupDataAwards i₀ i (xs, scale) =
        fixedAwards i (DrainCleanupRule.assignment i₀
          (fun j (x : Fin m) => pricedRowValue scale j (xs.get (x.cast len.symm))))
          (fun x => xs.get (x.cast len.symm)) := by
    cases len
    rfl
  have eq (p : (Fin k → PricedGroup n) × (Fin n → ℝ)) :
      cleanupDataAwards i₀ i (List.ofFn p.1, p.2) =
        fixedAwards i (DrainCleanupRule.assignment i₀ (fixedValues p)) p.1 := by
    rw [castAwards (List.ofFn p.1) p.2 List.length_ofFn]
    simp
    rfl
  simp_rw [eq]
  have choose : Measurable (fun p : (Fin k → PricedGroup n) × (Fin n → ℝ) =>
      DrainCleanupRule.assignment i₀ (fixedValues p)) :=
    measurable_pi_lambda _ fun x => (DrainCleanupRule.measurable_assignment i₀ x).comp (measurable_fixedValues k)
  exact (measurable_fixedAwards k i).comp (measurable_fst.prodMk choose)

end

end Cake.Cubic
