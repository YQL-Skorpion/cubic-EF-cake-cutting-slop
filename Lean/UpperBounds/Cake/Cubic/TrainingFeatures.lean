import Cake.Cubic.TrainMenusOffers
import Cake.NearCubic.ChartGeometry
import Cake.NearCubic.Boundary

/-! Attach the numbered training features to physical charts. Prefix and
suffix offers are paired complements at the same recorded mark. Selecting
a feature from a group leaves its physical complement available for cleanup. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators Classical

noncomputable section

variable {A G : Type*} {n : ℕ}

abbrev TrainingFeature (A G : Type*) := G ⊕ (A × Bool)

structure TrainingFeatureTable (A G : Type*) (n : ℕ) where
  group : A → G
  stock : G → List (Cell n)
  left : A → List (Cell n)
  right : A → List (Cell n)
  mark : A → ℝ

namespace TrainingFeatureTable

def Valid (T : TrainingFeatureTable A G n) (v : Fin n → Valuation) : Prop :=
  (∀ g, Sound v (T.stock g)) ∧
    (∀ a, Boundary v (T.stock (T.group a)) (T.mark a) (T.left a, T.right a))

def piece (T : TrainingFeatureTable A G n) : TrainingFeature A G → List (Cell n)
  | .inl g => T.stock g
  | .inr (a, left) => if left then T.left a else T.right a

def complement (T : TrainingFeatureTable A G n) : TrainingFeature A G → List (Cell n)
  | .inl _ => []
  | .inr (a, left) => if left then T.right a else T.left a

def ownerGroup (T : TrainingFeatureTable A G n) : TrainingFeature A G → G
  | .inl g => g
  | .inr (a, _) => T.group a

def offers (T : TrainingFeatureTable A G n) (sample : Finset A) (includeWhole : Bool) :
    G → Finset (TrainingFeature A G) :=
  trainingOffers sample T.group (fun a => .inr (a, true)) (fun a => .inr (a, false))
    (fun g => if includeWhole then some (.inl g) else none)

theorem group_of_offer (T : TrainingFeatureTable A G n) (sample : Finset A) (includeWhole : Bool)
    {g : G} {f : TrainingFeature A G} (hf : f ∈ T.offers sample includeWhole g) : T.ownerGroup f = g := by
  simp only [offers, trainingOffers, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hf
  rcases hf with (⟨a, ⟨_, h⟩, rfl⟩ | ⟨a, ⟨_, h⟩, rfl⟩) | whole
  · exact h
  · exact h
  · cases includeWhole
    · simp at whole
    · simp at whole
      subst f
      rfl

theorem piece_sound {T : TrainingFeatureTable A G n} {v : Fin n → Valuation} (valid : T.Valid v)
    (f : TrainingFeature A G) : Sound v (T.piece f) := by
  rcases f with g | ⟨a, l⟩
  · exact valid.1 g
  · cases l
    · exact (valid.2 a).2.1
    · exact (valid.2 a).1

theorem complement_sound {T : TrainingFeatureTable A G n} {v : Fin n → Valuation} (valid : T.Valid v)
    (f : TrainingFeature A G) : Sound v (T.complement f) := by
  rcases f with g | ⟨a, l⟩
  · simp [complement, Sound]
  · cases l
    · exact (valid.2 a).1
    · exact (valid.2 a).2.1

theorem piece_complement {T : TrainingFeatureTable A G n} {v : Fin n → Valuation} (valid : T.Valid v)
    (f : TrainingFeature A G) {B : Type*} [AddCommMonoid B] (w : Content B) :
    w.cells (T.piece f) + w.cells (T.complement f) = w.cells (T.stock (T.ownerGroup f)) := by
  rcases f with g | ⟨a, l⟩
  · simp [piece, complement, ownerGroup]
  · have cert := (valid.2 a).conserves w
    simp only at cert
    cases l
    · simpa [piece, complement, ownerGroup, add_comm] using cert
    · exact cert

def featureValue (T : TrainingFeatureTable A G n) (scale : Fin n → ℝ)
    (i : Fin n) (f : TrainingFeature A G) : ℝ := scale i * total i (T.piece f)

theorem featureValue_actual {T : TrainingFeatureTable A G n} {v : Fin n → Valuation} (valid : T.Valid v)
    (scale : Fin n → ℝ) (i : Fin n) (f : TrainingFeature A G) :
    T.featureValue scale i f = scale i * (byValue (v i)).cells (T.piece f) := by
  rw [featureValue, cells_actual (piece_sound valid f)]

def assignedHalf (T : TrainingFeatureTable A G n) (assigned : G → Option (TrainingFeature A G))
    (g : G) : List (Cell n) := (assigned g).elim [] T.piece

def unassignedHalf (T : TrainingFeatureTable A G n) (assigned : G → Option (TrainingFeature A G))
    (g : G) : List (Cell n) := (assigned g).elim (T.stock g) T.complement

/-- Retiring matched groups and keeping both the awarded and cleanup halves
preserves every point count and every valuation of the original stock. -/
theorem split_assignments [Fintype G] {T : TrainingFeatureTable A G n} {v : Fin n → Valuation}
    (valid : T.Valid v) (sample : Finset A) (includeWhole : Bool)
    (assigned : G → Option (TrainingFeature A G))
    (allowed : ∀ g f, assigned g = some f → f ∈ T.offers sample includeWhole g)
    {B : Type*} [AddCommMonoid B] (w : Content B) :
    (∑ g, w.cells (T.assignedHalf assigned g)) + (∑ g, w.cells (T.unassignedHalf assigned g)) =
      ∑ g, w.cells (T.stock g) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  cases h : assigned g with
  | none => simp [assignedHalf, unassignedHalf, h]
  | some f =>
    have group := T.group_of_offer sample includeWhole (allowed g f h)
    simpa [assignedHalf, unassignedHalf, h, group] using piece_complement valid f w

end TrainingFeatureTable
end
end Cake.Cubic
