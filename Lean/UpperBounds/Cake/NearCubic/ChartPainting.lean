import Cake.NearCubic.ChartGeometry
import Cake.NearCubic.FenceMesh

/-! # Interpreting rounded physical chart colors on the global cake

The construction overlays all retained endpoints on the current global mesh,
then determines the color of a tile from its left endpoint. The conservation of
point counts proves uniqueness and gives the correct totals for *every*
valuation, including buyers outside the subroutine. -/
namespace Cake.NearCubic.Spatial
noncomputable section
open Classical Finset Physical
open scoped BigOperators
variable {T : Type*} {n c : ℕ}

def boundaries (C : List (Cell n)) : List ℝ :=
  C.flatMap fun a => [a.interval.left.val,a.interval.right.val]

def allBoundaries (colors : Fin c → List (Cell n)) : List ℝ :=
  (List.ofFn (fun j => boundaries (colors j))).flatten

theorem contains_boundaries (colors : Fin c → List (Cell n)) (j : Fin c) (a : Cell n) (inC : a ∈ colors j) :
    a.interval.left.val ∈ allBoundaries colors ∧ a.interval.right.val ∈ allBoundaries colors := by
  have take (q : ℝ) (h : q ∈ boundaries (colors j)) : q ∈ allBoundaries colors :=
    List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩
  exact ⟨take _ (List.mem_flatMap.mpr ⟨a,inC,by simp⟩),take _ (List.mem_flatMap.mpr ⟨a,inC,by simp⟩)⟩

theorem chart_weight {marks : List ℝ} (m : Mesh (Tagged T) 0 1) (aligned : Aligned m marks)
    (C : List (Cell n)) (inMarks : ∀ a ∈ C, a.interval.left.val ∈ marks ∧ a.interval.right.val ∈ marks)
    (v : Valuation) :
    m.weighted v (fun t => ((atPoint t.2.1).cells C : ℝ)) = (byValue v).cells C := by
  induction C with
  | nil =>
    have zero := m.weighted_indicator v (fun _ => False)
    simp only [if_false] at zero
    have none {a b : ℝ} (s : Mesh (Tagged T) a b) : s.All (fun _ => ¬False) := by
      induction s with
      | nil => trivial
      | tile t lt tail ih => exact ⟨id,ih⟩
    simpa using zero.trans (m.value_of_none v (none m))
  | cons a C ih =>
    let f (t : Tagged T) : ℝ := if a.interval.left.val ≤ t.2.1 ∧ t.2.1 < a.interval.right.val then 1 else 0
    have openInterval : m.weighted v f = a.interval.value v := by
      let p := fun t : Tagged T => a.interval.left.val ≤ t.2.1 ∧ t.2.1 < a.interval.right.val
      have eqF : f = fun t => @ite ℝ (p t) (Classical.propDecidable _) 1 0 := by
        funext t; by_cases h : p t <;> simp_all [f,p]
      rw [eqF,m.weighted_indicator]
      exact aligned_component a.interval m aligned (inMarks a (by simp)).1 (inMarks a (by simp)).2 v
    have eval (t : Tagged T) : ((atPoint t.2.1).cells (a::C) : ℝ) =
        f t + ((atPoint t.2.1).cells C : ℝ) := by
      change (((if a.interval.left.val ≤ t.2.1 ∧ t.2.1<a.interval.right.val then 1 else 0) +
        (atPoint t.2.1).cells C : ℕ):ℝ) = _
      push_cast; split <;> simp_all [f]
    simp_rw [eval]; rw [m.weighted_add,openInterval,ih (fun d h => inMarks d (List.mem_cons_of_mem _ h))]
    rfl

/-- Pointwise multiplicity determines which part of the global bank was
originally available. It counts multiplicity across *and within* the charts. -/
def Covers (m : Mesh T 0 1) (active : T → Prop) (colors : Fin c → List (Cell n)) : Prop :=
  m.OnTiles (fun t a b => ∀ q, a ≤ q → q < b →
    (∑ j, (atPoint q).cells (colors j)) = if active t then 1 else 0)

private def pick (hc : 0<c) (w : Fin c → ℕ) : Fin c :=
  if h : ∃ j, 0 < w j then Classical.choose h else ⟨0,hc⟩

private theorem of_one (hc : 0<c) (w : Fin c → ℕ) (one : ∑ j, w j = 1) (j : Fin c) :
    w j = if pick hc w = j then 1 else 0 := by
  have has : ∃ i, 0 < w i := by
    by_contra! no
    have all i : w i = 0 := by have := no i; omega
    simp [all] at one
  have chosen : 0 < w (pick hc w) := by simpa [pick,has] using Classical.choose_spec has
  have cap (i) : w i ≤ 1 := one ▸ Finset.single_le_sum (fun x _ => Nat.zero_le (w x)) (mem_univ i)
  by_cases eq : pick hc w = j
  · rw [if_pos eq,←eq]; have := cap (pick hc w); omega
  · have small := Finset.sum_le_sum_of_subset_of_nonneg (s := {pick hc w,j}) (t := univ)
        (f := w) (subset_univ _) (fun i _ _ => Nat.zero_le _)
    simp [eq,one] at small
    rw [if_neg eq]; omega

/-- Unused tags are assigned a deterministic default if their artificial test
counts are inconsistent; tags of real tiles have a unique positive color. -/
def painting (hc : 0<c) (active : T → Prop) (colors : Fin c → List (Cell n)) (u : Tagged T) :
    Option (Fin c) :=
  if active u.1 then some (pick hc (fun j => (atPoint u.2.1).cells (colors j))) else none

theorem painting_domain (hc : 0<c) (active : T → Prop) (colors : Fin c → List (Cell n)) (u : Tagged T) :
    (painting hc active colors u).isSome ↔ active u.1 := by
  by_cases h : active u.1 <;> simp [painting,h]

theorem painted_mass (hc : 0<c) (m : Mesh T 0 1) (active : T → Prop) (colors : Fin c → List (Cell n))
    (cover : Covers m active colors) (v : Valuation) (j : Fin c) :
    (m.withEndpoints (allBoundaries colors)).value v (fun u => painting hc active colors u = some j) =
      (byValue v).cells (colors j) := by
  let marks := allBoundaries colors
  let fine := m.withEndpoints marks
  have align : Aligned fine marks := m.endpoints_aligned marks
  have old := m.inherit_points marks (fun t q =>
    (∑ i, (atPoint q).cells (colors i)) = if active t then 1 else 0) cover
  rw [←Mesh.weighted_indicator]
  refine (fine.weighted_congr v _ (fun u => ((atPoint u.2.1).cells (colors j):ℝ)) ?_).trans
    (chart_weight fine align (colors j) (contains_boundaries colors j) v)
  apply Mesh.OnTiles.combine fine align old
  intro u a b lt hd stock
  have count := stock a le_rfl lt
  have left : u.2.1 = a := congrArg Prod.fst hd.1
  rw [←left] at count
  let w := fun i => (atPoint u.2.1).cells (colors i)
  by_cases yes : active u.1
  · rw [if_pos yes] at count
    have eq := of_one hc w count j
    change (@ite ℝ (painting hc active colors u = some j) (Classical.propDecidable _) 1 0) = (w j:ℝ)
    rw [eq]
    by_cases h : pick hc w = j <;> simp [painting,yes,w] at h ⊢ <;> simp [h]
  · rw [if_neg yes] at count
    have le := Finset.single_le_sum (f := w) (fun i _ => Nat.zero_le _) (mem_univ j)
    change (∑ i, w i) = 0 at count
    have zero : w j = 0 := by omega
    change (@ite ℝ (painting hc active colors u = some j) (Classical.propDecidable _) 1 0) = (w j:ℝ)
    simp [painting,yes,zero]

end
end Cake.NearCubic.Spatial
