import Cake.Cubic.RestrictAgents
import Cake.Cubic.ProtectedLedger

/-! Lift a child allocation to the parent's participant list. Only interval
geometry is needed after a child returns. An outside row's valuation of
the child cake is bounded by its already recorded parent bank value. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical Finset Set
open scoped BigOperators Classical
noncomputable section

variable {k n : ℕ}

namespace AgentChart

def eraseRows (n : ℕ) (chart : List (Cell k)) : List (Cell n) :=
  chart.map (fun c => ⟨c.interval, fun _ => 0⟩)

@[simp] theorem eraseRows_content {A : Type*} [AddCommMonoid A] (w : Content A)
    (chart : List (Cell k)) :
    w.cells (eraseRows n chart) = w.cells chart := by
  unfold eraseRows Content.cells
  rw [List.map_map]
  rfl

def liftAward (name : Fin k ↪ Fin n) (award : Fin k → List (Cell k))
    (i : Fin n) : List (Cell n) :=
  if inside : ∃ j, name j = i then eraseRows n (award (Classical.choose inside)) else []

@[simp] theorem liftAward_inside (name : Fin k ↪ Fin n) (award : Fin k → List (Cell k))
    (j : Fin k) : liftAward name award (name j) = eraseRows n (award j) := by
  have witness : ∃ p, name p = name j := ⟨j,rfl⟩
  rw [liftAward, dif_pos witness, name.injective (Classical.choose_spec witness)]

theorem liftAward_outside (name : Fin k ↪ Fin n) (award : Fin k → List (Cell k))
    (i : Fin n) (outside : i ∉ Set.range name) : liftAward name award i = [] := by
  exact dif_neg outside

theorem liftAward_sum {A : Type*} [AddCommMonoid A] (w : Content A)
    (name : Fin k ↪ Fin n) (award : Fin k → List (Cell k)) :
    (∑ i, w.cells (liftAward name award i)) = ∑ j, w.cells (award j) := by
  let active := (Finset.univ : Finset (Fin k)).map name
  calc
    _ = ∑ i ∈ active, w.cells (liftAward name award i) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ outside
      have out : i ∉ Set.range name := by
        rintro ⟨j,rfl⟩
        exact outside (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      simp [liftAward_outside name award i out]
    _ = _ := by rw [show active = Finset.univ.map name from rfl, Finset.sum_map]; simp

end AgentChart

/-- Allocation of one arbitrary bank. Conservation uses the finite chart
point counts, and comparisons use physical valuations. -/
structure FairBankAllocation (v : Fin n → Valuation) (bank : List (Cell n)) where
  awards : Fin n → List (Cell n)
  conserve : ∀ x, (∑ i, (atPoint x).cells (awards i)) = (atPoint x).cells bank
  fair : ∀ i j, (byValue (v i)).cells (awards j) ≤ (byValue (v i)).cells (awards i)

structure ProtectedBankSplit (v : Fin n → Valuation) (entering : List (Cell n)) where
  awards : Fin n → List (Cell n)
  bank : List (Cell n)
  scale : Fin n → ℝ
  margin : ℝ
  smaller : ℕ
  childNames : Fin smaller ↪ Fin n
  population_half : 2 * smaller ≤ n
  scale_positive : ∀ i, 0 < scale i
  bank_sound : Sound v bank
  bank_positive : ∀ i, 0 < total i bank
  conserve : ∀ x, (∑ i, (atPoint x).cells (awards i)) + (atPoint x).cells bank =
    (atPoint x).cells entering
  fair : ∀ i j, (byValue (v i)).cells (awards j) ≤ (byValue (v i)).cells (awards i)
  outside_margin : ∀ i j, i ∉ Set.range childNames → j ∈ Set.range childNames →
    margin ≤ scale i * ((byValue (v i)).cells (awards i) - (byValue (v i)).cells (awards j))
  fits : ∀ i, i ∉ Set.range childNames → scale i * total i bank ≤ margin

namespace ProtectedBankSplit

variable {v : Fin n → Valuation} {entering : List (Cell n)}
variable (split : ProtectedBankSplit v entering)

def childBank : List (Cell split.smaller) := AgentChart.restrict split.childNames split.bank

theorem childBank_sound : Sound (v ∘ split.childNames) split.childBank :=
  AgentChart.restrict_sound _ split.bank_sound

theorem childBank_positive (i : Fin split.smaller) : 0 < total i split.childBank := by
  rw [childBank, AgentChart.restrict_total]
  exact split.bank_positive _

private theorem physical_nonnegative (v : Valuation) (c : List (Cell n)) :
    0 ≤ (byValue v).cells c := by
  induction c with
  | nil => simp
  | cons c cs ih =>
    change 0 ≤ v.mass c.interval.left.val c.interval.right.val + (byValue v).cells cs
    exact add_nonneg (v.mass_nonneg ..) ih

def appendChild (enteringSparse : ∀ x, (atPoint x).cells entering ≤ 1)
    (child : FairBankAllocation (v ∘ split.childNames) split.childBank) :
    FairBankAllocation v entering := by
  let additional := AgentChart.liftAward split.childNames child.awards
  have newSheet (x : ℝ) : ∑ i, (atPoint x).cells (additional i) = (atPoint x).cells split.bank := by
    rw [AgentChart.liftAward_sum, child.conserve, childBank, AgentChart.restrict_content]
  have bankSparse (x : ℝ) : (atPoint x).cells split.bank ≤ 1 := by
    have eq := split.conserve x
    have bound := enteringSparse x
    omega
  have addedBound (i j : Fin n) :
      (byValue (v i)).cells (additional j) ≤ (byValue (v i)).cells split.bank := by
    apply chart_value_le_of_pointCounts _ _ _ bankSparse
    intro x
    rw [← newSheet]
    exact Finset.single_le_sum (f := fun p => (atPoint x).cells (additional p))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  refine ⟨fun i => split.awards i ++ additional i, ?_, ?_⟩
  · intro x
    simp only [Content.cells_append, Finset.sum_add_distrib, newSheet, split.conserve]
  · intro i j
    simp only [Content.cells_append]
    have earlier := split.fair i j
    by_cases hi : i ∈ Set.range split.childNames <;> by_cases hj : j ∈ Set.range split.childNames
    · obtain ⟨i,rfl⟩ := hi
      obtain ⟨j,rfl⟩ := hj
      apply add_le_add earlier
      simpa only [additional, AgentChart.liftAward_inside, AgentChart.eraseRows_content, Function.comp_apply]
        using child.fair i j
    · have none : additional j = [] := AgentChart.liftAward_outside split.childNames child.awards j hj
      rw [none, Content.cells_nil]
      linarith only [earlier, physical_nonnegative (v i) (additional i)]
    · have none : additional i = [] := AgentChart.liftAward_outside split.childNames child.awards i hi
      rw [none, Content.cells_nil]
      have bound := (mul_le_mul_of_nonneg_left (addedBound i j) (split.scale_positive i).le)
      rw [cells_actual split.bank_sound] at bound
      have final := le_of_mul_le_mul_left ((bound.trans (split.fits i hi)).trans
        (split.outside_margin i j hi hj)) (split.scale_positive i)
      linarith only [final]
    · have nonei : additional i = [] := AgentChart.liftAward_outside split.childNames child.awards i hi
      have nonej : additional j = [] := AgentChart.liftAward_outside split.childNames child.awards j hj
      rw [nonei, nonej, Content.cells_nil,
        add_zero, add_zero]
      exact earlier

end ProtectedBankSplit

theorem FairBankAllocation.complete_on_unit {v : Fin n → Valuation} {chart : List (Cell n)}
    (fair : FairBankAllocation v chart) (covers : ∀ x,
      (atPoint x).cells chart = if x ∈ Ico (0 : ℝ) 1 then 1 else 0) :
    Complete (renderLedger fair.awards) ∧ IsEnvyFree v (renderLedger fair.awards) :=
  renderLedger_envyFree v (fun x => (fair.conserve x).trans (covers x)) fair.fair

end
end Cake.Cubic
