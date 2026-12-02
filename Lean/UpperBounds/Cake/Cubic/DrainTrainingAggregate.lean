import Cake.Cubic.DrainTrialPayments

/-! Collect the concurrently measured private stocks into one drain training
ledger. Each center's survivor list is still available in its own original
group coordinates. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {A G : Fin n → Type*}

structure DrainTrainingLedger (A G : Fin n → Type*) where
  table : ∀ h, TrainingFeatureTable (A h) (G h) n
  samples : ∀ h, Finset (A h)
  live : ∀ h, Finset (G h)
  scale : Fin n → ℝ
  u : ℝ
  runs : ∀ h, (table h).DrainRun scale (samples h) h u (live h)

namespace DrainTrainingLedger

def ofTables (table : ∀ h, TrainingFeatureTable (A h) (G h) n) (samples : ∀ h, Finset (A h))
    (live : ∀ h, Finset (G h)) (scale : Fin n → ℝ) (u : ℝ)
    {v : Fin n → Valuation} (valid : ∀ h, (table h).Valid v) (hu : 0 ≤ u)
    (nonnegative : ∀ i, 0 ≤ scale i)
    (inside : ∀ h a, a ∈ samples h → (table h).group a ∈ live h)
    (stockBound : ∀ h i g, g ∈ live h → pricedRowValue scale i ((table h).stock g) ≤ 2 * u) :
    DrainTrainingLedger A G :=
  ⟨table, samples, live, scale, u, fun h =>
    (table h).chooseDrainRun scale (samples h) h u (live h) (valid h) hu nonnegative
      (inside h) (stockBound h)⟩

variable (L : DrainTrainingLedger A G)

def awardsByCenter (h i : Fin n) : PricedGroup n :=
  (L.table h).drainAwards L.scale (L.samples h) h L.u (L.live h) (L.runs h) i

def cleanupByCenter (h : Fin n) : List (PricedGroup n) :=
  (L.table h).drainCleanupItems L.scale (L.samples h) h L.u (L.live h) (L.runs h)

def retainedByCenter (h : Fin n) : PricedGroup n :=
  (L.table h).drainRetained L.scale (L.samples h) h L.u (L.live h) (L.runs h)

def originalByCenter (h : Fin n) : PricedGroup n := (L.table h).drainOriginal (L.live h)

def awards (i : Fin n) : PricedGroup n := (List.ofFn fun h => L.awardsByCenter h i).flatten

def cleanup : List (PricedGroup n) := (List.ofFn L.cleanupByCenter).flatten

def retained : PricedGroup n := (List.ofFn L.retainedByCenter).flatten

def original : PricedGroup n := (List.ofFn L.originalByCenter).flatten

def threshold (i h : Fin n) : ℝ :=
  learnedThreshold ((L.table h).featureValue L.scale) ((L.table h).offers (L.samples h) false)
    h (L.runs h).remaining i

def credits (i : Fin n) : ℝ := ∑ h, (L.runs h).credits i

theorem credit_bounds (i : Fin n) : 0 ≤ L.credits i ∧ L.credits i ≤ 4 * (n : ℝ) * L.u := by
  have line : ∀ h : Fin n, 0 ≤ (L.runs h).credits i ∧ (L.runs h).credits i ≤ 2 * (2 * L.u) := by
    intro h
    simpa using (L.runs h).credit_bounds i
  refine ⟨Finset.sum_nonneg fun h _ => (line h).1, ?_⟩
  calc
    _ ≤ ∑ _h : Fin n, (2 * (2 * L.u)) := Finset.sum_le_sum fun h _ => (line h).2
    _ = _ := by simp; ring

theorem awards_sound {v : Fin n → Valuation} (valid : ∀ h, (L.table h).Valid v) (i : Fin n) :
    Sound v (L.awards i) := by
  intro c hc j
  obtain ⟨C, hC, hit⟩ := List.mem_flatten.mp hc
  obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hC
  exact (L.table h).drainAwards_sound L.scale (L.samples h) h L.u (L.live h) (valid h) (L.runs h) i c hit j

theorem cleanup_sound {v : Fin n → Valuation} (valid : ∀ h, (L.table h).Valid v)
    {C : PricedGroup n} (mem : C ∈ L.cleanup) : Sound v C := by
  obtain ⟨stock, hs, hit⟩ := List.mem_flatten.mp mem
  obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hs
  exact (L.table h).drainCleanupItems_sound L.scale (L.samples h) h L.u (L.live h) (valid h) (L.runs h) hit

theorem cleanup_cap {v : Fin n → Valuation} (valid : ∀ h, (L.table h).Valid v)
    (nonnegative : ∀ i, 0 ≤ L.scale i)
    (stockBound : ∀ h i g, g ∈ L.live h → pricedRowValue L.scale i ((L.table h).stock g) ≤ 2 * L.u)
    (i : Fin n) {C : PricedGroup n} (mem : C ∈ L.cleanup) : pricedRowValue L.scale i C ≤ 2 * L.u := by
  obtain ⟨stock, hs, hit⟩ := List.mem_flatten.mp mem
  obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hs
  exact (L.table h).drainCleanupItems_cap L.scale (L.samples h) h L.u (L.live h)
    (valid h) (L.runs h) nonnegative (stockBound h) i hit

/-- Only the menus at center `j` contribute the designated comparison
margin toward buyer `j`; all other menus preserve it. -/
theorem support {v : Fin n → Valuation} (valid : ∀ h, (L.table h).Valid v) :
    Supports (fun i j => pricedRowValue L.scale i (L.awards j)) L.credits
      (fun i j => 2 * L.threshold i j) := by
  have all := Supports.sum (s := (Finset.univ : Finset (Fin n))) fun h _ =>
    (L.table h).drainAwards_support L.scale (L.samples h) h L.u (L.live h) (valid h) (L.runs h)
  have combine (i j : Fin n) : pricedRowValue L.scale i (L.awards j) =
      ∑ h, L.scale i * total i (L.awardsByCenter h j) := by
    rw [pricedRowValue, ← cells_actual (L.awards_sound valid j), awards, Content.cells_collect, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    exact congrArg (L.scale i * ·)
      (cells_actual ((L.table h).drainAwards_sound L.scale (L.samples h) h L.u (L.live h)
        (valid h) (L.runs h) j) i)
  intro i j
  have h := all i j
  simp only [credits, threshold, awardsByCenter, combine] at h ⊢
  simpa [Finset.sum_ite_eq', eq_comm] using h

/-- Counting every point preserves all entering training stock exactly. -/
theorem conserve {B : Type*} [AddCommMonoid B] (w : Content B)
    {v : Fin n → Valuation} (valid : ∀ h, (L.table h).Valid v) :
    (∑ i, w.cells (L.awards i)) + w.cells L.cleanup.flatten + w.cells L.retained = w.cells L.original := by
  have flatten (xs : List (List (PricedGroup n))) :
      xs.flatten.flatten = (xs.map List.flatten).flatten := by
    induction xs with
    | nil => rfl
    | cons c cs ih => simp [List.flatten_append, ih]
  have clean : w.cells L.cleanup.flatten = ∑ h, w.cells (L.cleanupByCenter h).flatten := by
    rw [cleanup, flatten, List.map_ofFn, Content.cells_collect]
    rfl
  rw [clean, retained, original, Content.cells_collect, Content.cells_collect]
  simp_rw [awards, Content.cells_collect]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ =>
    (L.table h).drain_content L.scale (L.samples h) h L.u (L.live h) w (valid h) (L.runs h)

end DrainTrainingLedger

end

end Cake.Cubic
