import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-! Prefix queries and normalized finite-interval allocations on the unit cake. -/

namespace Cake

structure CDF where
  val : ℝ → ℝ
  continuous_val : Continuous val
  strictMono_val : StrictMono val
  at_zero : val 0 = 0
  at_one : val 1 = 1

def CDF.uniform : CDF := ⟨id, continuous_id, strictMono_id, rfl, rfl⟩

noncomputable def shareValue (F : ℝ → ℝ) (piece : Finset (ℝ × ℝ)) : ℝ :=
  ∑ t ∈ piece, (F t.2 - F t.1)

abbrev Allocation (ι : Type*) := ι → Finset (ℝ × ℝ)

/-- The half-open component convention assigns every point below 1 exactly once.
Components for one owner are maximal, as they can always be merged offline. -/
structure Complete {ι : Type*} (X : Allocation ι) : Prop where
  bounded : ∀ i t, t ∈ X i → 0 ≤ t.1 ∧ t.1 < t.2 ∧ t.2 ≤ 1
  covers : ∀ x ∈ Set.Ico (0:ℝ) 1, ∃ i t, t ∈ X i ∧ x ∈ Set.Ico t.1 t.2
  separate : ∀ i t j u, t ∈ X i → u ∈ X j → i ≠ j ∨ t ≠ u →
    Disjoint (Set.Ico t.1 t.2) (Set.Ico u.1 u.2)
  merged : ∀ i t u, t ∈ X i → u ∈ X i → t.2 ≠ u.1

def EnvyFree {ι : Type*} (F : ι → CDF) (X : Allocation ι) : Prop :=
  ∀ i j, shareValue (F i).val (X j) ≤ shareValue (F i).val (X i)

structure Mark (ι : Type*) where
  agent : ι
  point : ℝ
  amount : ℝ

def agrees {ι : Type*} (F : ι → CDF) (marks : List (Mark ι)) : Prop :=
  ∀ q ∈ marks, (F q.agent).val q.point = q.amount

abbrev UnitPoint := Set.Icc (0 : ℝ) 1

inductive Action (ι : Type*) where
  | eval (i : ι) (x : UnitPoint)
  | cut (i : ι) (a : UnitPoint)
  | done (allocation : Allocation ι)

/-- Histories are stored newest first. The protocol may compute arbitrarily
with its previous exact real answers. -/
abbrev Protocol (ι : Type*) := List (Mark ι) → Action ι

inductive Transcript {ι : Type*} (p : Protocol ι) : List (Mark ι) → Prop
  | start : Transcript p []
  | eval {h i x y} : Transcript p h → p h = .eval i x →
      Transcript p (⟨i, x, y⟩ :: h)
  | cut {h i x a} : Transcript p h → p h = .cut i a → x ∈ Set.Icc (0:ℝ) 1 →
      Transcript p (⟨i, x, a⟩ :: h)

def Correct {ι : Type*} (p : Protocol ι) : Prop :=
  ∀ F h X, Transcript p h → agrees F h → p h = .done X → Complete X ∧ EnvyFree F X

/-- A consistent path of length q is a lower bound, also for protocols
that need not halt on every profile. -/
def HasLongInput {ι : Type*} (p : Protocol ι) (q : ℕ) : Prop :=
  ∃ (F : ι → CDF) (h : List (Mark ι)), Transcript p h ∧ agrees F h ∧ q ≤ h.length

theorem CDF.inverse_exists (F : CDF) (a : UnitPoint) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, F.val x = a := by
  have ha : (a : ℝ) ∈ Set.Icc (F.val 0) (F.val 1) := by
    simpa [F.at_zero, F.at_one] using a.property
  exact intermediate_value_Icc (by norm_num) F.continuous_val.continuousOn ha

theorem CDF.inverse_unique (F : CDF) {x y : ℝ} (h : F.val x = F.val y) : x = y :=
  F.strictMono_val.injective h

theorem transcript_extend {ι : Type*} (p : Protocol ι) (F : ι → CDF) (h : List (Mark ι))
    (path : Transcript p h) (ok : agrees F h) (running : ∀ X, p h ≠ .done X) :
    ∃ m, Transcript p (m :: h) ∧ agrees F (m :: h) := by
  cases a : p h with
  | done X => exact (running X a).elim
  | eval i x =>
    refine ⟨⟨i, x, (F i).val x⟩, path.eval a, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | rest
    · rfl
    · exact ok q rest
  | cut i v =>
    obtain ⟨x, hx, value⟩ := (F i).inverse_exists v
    refine ⟨⟨i, x, v⟩, path.cut a hx, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | rest
    · exact value
    · exact ok q rest

end Cake
