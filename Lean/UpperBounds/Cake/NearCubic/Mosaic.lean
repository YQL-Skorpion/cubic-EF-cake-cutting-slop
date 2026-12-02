import Cake.NearCubic.Charts
import Mathlib.Tactic.Linarith

/-! # From a labeled spatial subdivision to complete finite-interval shares

The ordered chain may contain arbitrarily many consecutive tiles owned by the
same label. Rendering coalesces exactly those consecutive tiles. This is an
operation on the coordinates and labels alone. -/
namespace Cake.NearCubic.Spatial
open Set
noncomputable section
open Classical

/-- A physical subdivision of [x,y), in increasing order. The tag can record an
atom of a common refinement, its present stock, or its eventual owner. -/
inductive Mesh (T : Type*) : ℝ → ℝ → Type _
  | nil (x : ℝ) : Mesh T x x
  | tile {x y z : ℝ} (tag : T) (lt : x < y) (tail : Mesh T y z) : Mesh T x z

theorem Mesh.ordered {T : Type*} {x y : ℝ} (s : Mesh T x y) : x ≤ y := by
  induction s with
  | nil => exact le_rfl
  | tile _ lt _ ih => exact lt.le.trans ih

/-- Sum the physical values of the tiles satisfying a tag predicate. -/
def Mesh.value {T : Type*} {x y : ℝ} (s : Mesh T x y) (v : Valuation) (p : T → Prop) : ℝ :=
  match s with
  | .nil _ => 0
  | .tile (x:=a) (y:=b) t _ rest => (if p t then v.mass a b else 0) + rest.value v p

/-- Maximal contiguous runs, keeping the leftmost label in the type. -/
inductive Runs (L : Type*) : ℝ → ℝ → Option L → Type _
  | nil (x : ℝ) : Runs L x x none
  | tile {x y z : ℝ} {first : Option L} (j : L) (lt : x < y)
      (tail : Runs L y z first) (different : first ≠ some j) : Runs L x z (some j)

theorem Runs.ordered {L : Type*} {x y : ℝ} {f} (s : Runs L x y f) : x ≤ y := by
  induction s with
  | nil => exact le_rfl
  | tile _ lt _ _ ih => exact lt.le.trans ih

def Runs.pieces {L : Type*} {x y : ℝ} {f} (s : Runs L x y f) (i : L) : Finset (ℝ × ℝ) :=
  match s with
  | .nil _ => ∅
  | .tile (x:=a) (y:=b) j _ rest _ => if i = j then insert (a,b) (rest.pieces i) else rest.pieces i

private theorem mem_tile {L : Type*} {x y z : ℝ} {f} {j i : L} {lt : x < y}
    {r : Runs L y z f} {ne : f ≠ some j} {t : ℝ × ℝ} :
    t ∈ (Runs.tile j lt r ne).pieces i ↔
      (i = j ∧ t = (x,y)) ∨ t ∈ r.pieces i := by
  by_cases h : i = j <;> simp [Runs.pieces,h]

theorem Runs.bounds {L : Type*} {x y : ℝ} {f} (s : Runs L x y f)
    {i : L} {t : ℝ × ℝ} (h : t ∈ s.pieces i) : x ≤ t.1 ∧ t.1 < t.2 ∧ t.2 ≤ y := by
  induction s with
  | nil => simp [pieces] at h
  | tile j lt r ne ih =>
    rcases mem_tile.mp h with ⟨_,rfl⟩|old
    · exact ⟨le_rfl,lt,r.ordered⟩
    · obtain ⟨a,b,c⟩ := ih old; exact ⟨lt.le.trans a,b,c⟩

theorem Runs.owner_at_start {L : Type*} {x y : ℝ} {f} (s : Runs L x y f)
    {i : L} {t : ℝ × ℝ} (h : t ∈ s.pieces i) (hx : t.1 = x) : f = some i := by
  cases s with
  | nil => simp [pieces] at h
  | tile j lt r ne =>
    rcases mem_tile.mp h with ⟨rfl,_⟩ | old
    · rfl
    · have := (r.bounds old).1; linarith

theorem Runs.covers {L : Type*} {x y : ℝ} {f} (s : Runs L x y f) {p : ℝ}
    (hp : p ∈ Ico x y) : ∃ i t, t ∈ s.pieces i ∧ p ∈ Ico t.1 t.2 := by
  induction s with
  | nil => exact ((not_lt_of_ge hp.1) hp.2).elim
  | @tile a b c f j lt r ne ih =>
    by_cases before : p < b
    · exact ⟨j,(a,b),mem_tile.mpr (Or.inl ⟨rfl,rfl⟩),hp.1,before⟩
    · obtain ⟨i,t,ht,hx⟩ := ih ⟨le_of_not_gt before,hp.2⟩
      exact ⟨i,t,mem_tile.mpr (Or.inr ht),hx⟩

theorem Runs.separate {L : Type*} {x y : ℝ} {f} (s : Runs L x y f)
    {i j : L} {t u : ℝ × ℝ} (ht : t ∈ s.pieces i) (hu : u ∈ s.pieces j)
    (diff : i ≠ j ∨ t ≠ u) : Disjoint (Ico t.1 t.2) (Ico u.1 u.2) := by
  induction s with
  | nil => simp [pieces] at ht
  | tile l lt r ne ih =>
    rcases mem_tile.mp ht with ⟨rfl,rfl⟩ | htTail <;> rcases mem_tile.mp hu with ⟨rfl,rfl⟩ | huTail
    · simp at diff
    · exact Set.disjoint_left.mpr fun p hp hq => (not_lt_of_ge ((r.bounds huTail).1.trans hq.1)) hp.2
    · exact Set.disjoint_left.mpr fun p hp hq => (not_lt_of_ge ((r.bounds htTail).1.trans hp.1)) hq.2
    · exact ih htTail huTail

theorem Runs.merged {L : Type*} {x y : ℝ} {f} (s : Runs L x y f)
    {i : L} {t u : ℝ × ℝ} (ht : t ∈ s.pieces i) (hu : u ∈ s.pieces i) : t.2 ≠ u.1 := by
  induction s with
  | nil => simp [pieces] at ht
  | tile l lt r ne ih =>
    rcases mem_tile.mp ht with ⟨hi,rfl⟩ | ht <;> rcases mem_tile.mp hu with ⟨hj,rfl⟩ | hu
    · exact ne_of_gt lt
    · subst i; exact fun h => ne (r.owner_at_start hu h.symm)
    · obtain ⟨a,b,_⟩ := r.bounds ht; exact ne_of_gt ((lt.trans_le a).trans b)
    · exact ih ht hu

theorem Runs.complete {L : Type*} {f} (s : Runs L 0 1 f) : Cake.Complete s.pieces :=
  ⟨fun _ _ h => s.bounds h,fun _ h => s.covers h,
    fun _ _ _ _ ht hu d => s.separate ht hu d,fun _ _ _ ht hu => s.merged ht hu⟩

/-- Insert one tile. Equal owners at the seam become a single longer interval. -/
def prepend {L : Type*} {x y z : ℝ} {f} (i : L) (lt : x < y) (r : Runs L y z f) :
    Runs L x z (some i) :=
  match r with
  | .nil _ => .tile i lt (.nil _) (by simp)
  | .tile j lt' r' ne =>
    if h : i = j then .tile i (lt.trans lt') r' (h ▸ ne)
    else .tile i lt (.tile j lt' r' ne) (fun eq => h (Option.some.inj eq).symm)

/-- The owner at the left end is determined by the eventual label of its first tile. -/
def render {T L : Type*} {x y : ℝ} (s : Mesh T x y) (owner : T → L) :
    Σ f : Option L, Runs L x y f :=
  match s with
  | .nil z => ⟨none,.nil z⟩
  | .tile t lt rest => ⟨some (owner t), prepend (owner t) lt (render rest owner).2⟩

private theorem value_tile {L : Type*} {x y z : ℝ} {f} (v : Valuation) (i j : L)
    (lt : x < y) (r : Runs L y z f) (ne : f ≠ some j) :
    bundleValue v ((Runs.tile j lt r ne).pieces i) =
      (if i = j then v.mass x y else 0) + bundleValue v (r.pieces i) := by
  have fresh : (x,y) ∉ r.pieces i := fun h => (not_lt_of_ge (r.bounds h).1) lt
  by_cases h : i = j
  · subst j; simp [Runs.pieces,bundleValue,fresh]
  · simp [Runs.pieces,h]

private theorem value_prepend {L : Type*} {x y z : ℝ} {f} (v : Valuation) (i j : L)
    (lt : x < y) (r : Runs L y z f) :
    bundleValue v ((prepend j lt r).pieces i) =
      (if i = j then v.mass x y else 0) + bundleValue v (r.pieces i) := by
  cases r with
  | nil => exact value_tile v i j lt _ _
  | @tile a b c f k lt' r' ne =>
    by_cases h : j = k
    · subst k
      simp only [prepend, ↓reduceDIte, value_tile]
      by_cases eq : i = j
      · simpa only [if_pos eq,← add_assoc] using
          congrArg (fun d => d + bundleValue v (r'.pieces i)) (v.mass_add lt.le lt'.le).symm
      · simp [eq]
    · simp only [prepend,dif_neg h,value_tile]

/-- Coalescing neighboring equal labels preserves the value to every possible buyer. -/
theorem render_value {T L : Type*} {x y : ℝ} (s : Mesh T x y) (owner : T → L) (v : Valuation)
    (j : L) : bundleValue v ((render s owner).2.pieces j) = s.value v (fun t => owner t = j) := by
  induction s with
  | nil => simp [render,Runs.pieces,Mesh.value,bundleValue]
  | tile t lt r ih =>
    simp only [render,value_prepend,Mesh.value,ih]
    by_cases h : owner t = j
    · simp [h]
    · simp [h, Ne.symm h]

end
end Cake.NearCubic.Spatial
