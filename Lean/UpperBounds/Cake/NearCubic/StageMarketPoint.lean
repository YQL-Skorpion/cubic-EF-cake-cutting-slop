import Cake.NearCubic.StageMarket
import Cake.NearCubic.ChartPainting

/-! Half-open point counts under maximal-run rendering. Every boundary is
treated by the same convention as the occupied-point count on a chart. -/
namespace Cake.NearCubic.Spatial
noncomputable section
open Classical Finset Physical Stage.Market
variable {T L : Type*}

def pointMass (q a b : ℝ) : ℕ := if a ≤ q ∧ q < b then 1 else 0

theorem pointMass_add (q : ℝ) {a b c : ℝ} (ab : a≤b) (bc : b≤c) :
    pointMass q a b + pointMass q b c = pointMass q a c := by
  by_cases h : a≤q <;> by_cases k : q<b <;> by_cases d : q<c <;>
    simp_all [pointMass] <;> linarith

def Mesh.pointSum {a b : ℝ} (m : Mesh T a b) (q : ℝ) (p : T → Prop) : ℕ :=
  match m with
  | .nil _ => 0
  | .tile (x:=x) (y:=y) t _ s => (if p t then pointMass q x y else 0) + s.pointSum q p

private theorem count_tile {x y z : ℝ} {f} (q : ℝ) (i j : L)
    (lt : x < y) (r : Runs L y z f) (ne : f ≠ some j) :
    pointCount ((Runs.tile j lt r ne).pieces i) q =
      (if i = j then pointMass q x y else 0) + pointCount (r.pieces i) q := by
  have fresh : (x,y) ∉ r.pieces i := fun h => (not_lt_of_ge (r.bounds h).1) lt
  by_cases eq : i=j
  · subst j; by_cases hit : x ≤ q ∧ q < y
    · have hf : (x,y) ∉ (r.pieces i).filter (fun t => q ∈ Set.Ico t.1 t.2) :=
        fun h => fresh (mem_filter.mp h).1
      simp [Runs.pieces,pointCount,pointMass,Finset.filter_insert,Set.mem_Ico,hit,hf,Nat.add_comm,fresh]
    · simp [Runs.pieces,pointCount,pointMass,Finset.filter_insert,Set.mem_Ico,hit]
  · simp [Runs.pieces,eq]

private theorem count_prepend {x y z : ℝ} {f} (q : ℝ) (i j : L)
    (lt : x<y) (r : Runs L y z f) :
    pointCount ((prepend j lt r).pieces i) q =
      (if i=j then pointMass q x y else 0) + pointCount (r.pieces i) q := by
  cases r with
  | nil => exact count_tile q i j lt _ _
  | @tile a b c f k lt' r' ne =>
    by_cases h : j=k
    · subst k; simp only [prepend,↓reduceDIte,count_tile]
      by_cases eq : i=j
      · simpa only [if_pos eq,←add_assoc] using
          congrArg (fun d => d + pointCount (r'.pieces i) q) (pointMass_add q lt.le lt'.le).symm
      · simp [eq]
    · simp only [prepend,dif_neg h,count_tile]

theorem render_point {x y : ℝ} (s : Mesh T x y) (owner : T → L) (q : ℝ)
    (j : L) : pointCount ((render s owner).2.pieces j) q = s.pointSum q (fun t => owner t=j) := by
  induction s with
  | nil => simp [render,Runs.pieces,Mesh.pointSum,pointCount]
  | tile t lt s ih =>
    simp only [render,count_prepend,Mesh.pointSum,ih]
    by_cases h : owner t=j <;> simp [h,Ne.symm]

/-- If a tag tests the same at the queried point as at its left endpoint,
the sum over the mesh is exactly the physical indicator. -/
theorem Mesh.pointSum_of_tiles {a b : ℝ} (m : Mesh T a b) (q : ℝ)
    (p : T → Prop) (active : Prop) (correct : m.OnTiles fun t l r =>
      l ≤ q → q < r → (p t ↔ active)) :
    m.pointSum q p = if active then pointMass q a b else 0 := by
  induction m with
  | nil => simp [pointSum,pointMass]
  | @tile l r z t lt tail ih =>
    have cell : (if p t then pointMass q l r else 0) = if active then pointMass q l r else 0 := by
      by_cases h : l≤q ∧ q<r
      · rw [propext (correct.1 h.1 h.2)]
      · simp [pointMass,h]
    simp only [pointSum,cell,ih correct.2]
    by_cases h : active <;> simp [h,pointMass_add q lt.le tail.ordered]

theorem chart_local {m : ℕ} (C : List (Cell m)) (marks : List ℝ)
    (bounds : ∀ a ∈ C, a.interval.left.val ∈ marks ∧ a.interval.right.val ∈ marks)
    {l r q : ℝ} (lq : l≤q) (qr : q<r) (clear : ∀ p ∈ marks, ¬(l<p ∧ p<r)) :
    (atPoint l).cells C = (atPoint q).cells C := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    have endpts := bounds c (by simp)
    have inside : (c.interval.left.val≤l ∧ l<c.interval.right.val) ↔
        (c.interval.left.val≤q ∧ q<c.interval.right.val) := by
      constructor
      · rintro ⟨a,b⟩; refine ⟨a.trans lq,?_⟩
        by_contra! bad; exact clear _ endpts.2 ⟨b,bad.trans_lt qr⟩
      · rintro ⟨a,b⟩; refine ⟨?_,lq.trans_lt b⟩
        by_contra! bad; exact clear _ endpts.1 ⟨bad,a.trans_lt qr⟩
    change (if _ then 1 else 0) + (atPoint l).cells C =
       (if _ then 1 else 0) + (atPoint q).cells C
    simp only [inside,ih (fun a h => bounds _ (List.mem_cons_of_mem _ h))]

end
end Cake.NearCubic.Spatial
