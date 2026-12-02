import Cake.NearCubic.ChartGeometry
import Cake.NearCubic.Gather

/-! Rebuilding the original recorded chart after a restart. Each retained test
is one physical interval, hence supplies only two new coordinates. At each
coordinate one containing original component can request a prefix in all rows.
Every other newly needed value then follows by subtraction. -/
namespace Cake.NearCubic.Physical
noncomputable section
open Classical Finset
variable {n d : ℕ}

def interior (c : Component) (p : UnitPoint) := c.left.val < p.val ∧ p.val < c.right.val

def DisjointInteriors (D : Fin d → Cell n) : Prop :=
  ∀ a b p, interior (D a).interval p → interior (D b).interval p → a = b

/-- The physical location and the component are selected using endpoints only. -/
def samplePoint (D : Fin d → Cell n) (p : UnitPoint) : Dialogue (Fin n) (Fin n → ℝ) :=
  if has : ∃ a, interior (D a).interval p then
    let a := Classical.choose has
    Dialogue.gather n (fun i => readPrefix i [D a] p.val)
  else .ret (fun _ => 0)

theorem samplePoint_checked (v : Fin n → Valuation) (D : Fin d → Cell n) (p : UnitPoint)
    (sound : ∀ a, Sound v [D a]) (disjoint : DisjointInteriors D) :
    Dialogue.Checked v (fun read => ∀ a, interior (D a).interval p →
      ∀ i, read i = (v i).mass (D a).interval.left p) n (samplePoint D p) := by
  unfold samplePoint
  split
  next has =>
    have h := Dialogue.gather_checked v n 1 _ _
      (fun i => readPrefix_checked v i [D (Classical.choose has)] (sound _) p)
    rw [Nat.mul_one] at h
    apply h.post
    intro vals hv a inside i
    have eq := disjoint _ _ p (Classical.choose_spec has) inside
    have hi := hv i; rw [eq] at hi
    have less : p.val < 2 := by linarith [p.property.2]
    have left := inside.1; have right := inside.2
    simpa [chartPrefix,less,boundedPoint,min_eq_left right.le,max_eq_right left.le] using hi
  next no => exact .ret (fun a h => (no ⟨a,h⟩).elim)

def samples (D : Fin d → Cell n) (marks : List UnitPoint) :=
  Dialogue.gather marks.length (fun q => samplePoint D (marks.get q))

theorem samples_checked (v : Fin n → Valuation) (D : Fin d → Cell n) (marks : List UnitPoint)
    (sound : ∀ a, Sound v [D a]) (disjoint : DisjointInteriors D) :
    Dialogue.Checked v (fun read => ∀ q a, interior (D a).interval (marks.get q) →
        ∀ i, read q i = (v i).mass (D a).interval.left (marks.get q)) (marks.length*n)
      (samples D marks) :=
  Dialogue.gather_checked v marks.length n _ _ (fun q => samplePoint_checked v D _ sound disjoint)

/-- A list can be physically huge. The reconstruction introduces no oracle cost
at old component boundaries. -/
def fragments : List UnitPoint → Component → List Component
  | [],c => [c]
  | p::rest,c =>
    if h : interior c p then fragments rest ⟨c.left,p,h.1.le⟩ ++ fragments rest ⟨p,c.right,h.2.le⟩
    else fragments rest c

theorem fragments_sum {A : Type*} [AddCommMonoid A] (w : Content A) (marks : List UnitPoint) (c : Component) :
    w.chart (fragments marks c) = w.weight c := by
  induction marks generalizing c with
  | nil => simp [fragments,Content.chart]
  | cons p marks ih =>
    unfold fragments; split
    next inside =>
      have app (a b : List Component) : w.chart (a++b) = w.chart a + w.chart b := by simp [Content.chart]
      rw [app,ih,ih,w.split]
    next => exact ih c

theorem fragments_inside (marks : List UnitPoint) (c a : Component) (mem : a ∈ fragments marks c) :
    c.left.val ≤ a.left.val ∧ a.right.val ≤ c.right.val ∧
    (a.left = c.left ∨ a.left = c.right ∨ a.left ∈ marks) ∧
    (a.right = c.left ∨ a.right = c.right ∨ a.right ∈ marks) ∧
    ∀ p ∈ marks, ¬ interior a p := by
  induction marks generalizing c with
  | nil =>
    obtain rfl : a=c := by simpa [fragments] using mem
    simp
  | cons p rest ih =>
    simp only [fragments] at mem
    split at mem
    next inside =>
      rcases List.mem_append.mp mem with h|h
      · obtain ⟨lo,hi,bl,br,avoid⟩ := ih _ h
        change c.left.val ≤ a.left.val at lo
        change a.right.val ≤ p.val at hi
        refine ⟨lo,hi.trans inside.2.le,?_,?_,?_⟩
        · rcases bl with eq|eq|old <;> simp_all
        · rcases br with eq|eq|old <;> simp_all
        · intro q hq; rcases List.mem_cons.mp hq with rfl|hq
          · exact fun h => (not_lt_of_ge hi) h.2
          · exact avoid q hq
      · obtain ⟨lo,hi,bl,br,avoid⟩ := ih _ h
        change p.val ≤ a.left.val at lo
        change a.right.val ≤ c.right.val at hi
        refine ⟨inside.1.le.trans lo,hi,?_,?_,?_⟩
        · rcases bl with eq|eq|old <;> simp_all
        · rcases br with eq|eq|old <;> simp_all
        · intro q hq; rcases List.mem_cons.mp hq with rfl|hq
          · exact fun h => (not_lt_of_ge lo) h.1
          · exact avoid q hq
    next miss =>
      obtain ⟨lo,hi,bl,br,avoid⟩ := ih c mem
      refine ⟨lo,hi,?_,?_,?_⟩
      · rcases bl with eq|eq|old <;> simp_all
      · rcases br with eq|eq|old <;> simp_all
      · intro q hq; rcases List.mem_cons.mp hq with rfl|hq
        · exact fun h => miss ⟨lo.trans_lt h.1,h.2.trans_le hi⟩
        · exact avoid q hq

/-- Known endpoints and sampled internal endpoints form a prefix cache for each
original component. All comparisons refer to its own left endpoint. -/
def lookup (marks : List UnitPoint) (read : Fin marks.length → Fin n → ℝ)
    (old : Cell n) (p : UnitPoint) (i : Fin n) : ℝ :=
  if p = old.interval.left then 0 else if p = old.interval.right then old.mass i else
  if found : ∃ j : Fin marks.length, marks.get j = p then read (Classical.choose found) i else 0

theorem lookup_sound (v : Fin n → Valuation) (D : Fin d → Cell n) (marks : List UnitPoint)
    (read : Fin marks.length → Fin n → ℝ) (sound : ∀ a, Sound v [D a])
    (record : ∀ q a, interior (D a).interval (marks.get q) →
      ∀ i, read q i = (v i).mass (D a).interval.left (marks.get q))
    (a : Fin d) (p : UnitPoint) (lo : (D a).interval.left.val ≤ p.val) (hi : p.val ≤ (D a).interval.right.val)
    (known : p=(D a).interval.left ∨ p=(D a).interval.right ∨ p∈marks) (i : Fin n) :
    lookup marks read (D a) p i = (v i).mass (D a).interval.left p := by
  unfold lookup
  split
  next left => simp [left]
  next nl =>
    split
    next right => simpa [right,Component.value] using sound a (D a) (by simp) i
    next nr =>
      obtain ⟨q,hq⟩ := List.mem_iff_get.mp ((known.resolve_left nl).resolve_left nr)
      have found : ∃ q : Fin marks.length, marks.get q = p := ⟨q,hq⟩
      rw [dif_pos found]
      have eq := Classical.choose_spec found
      have inside : interior (D a).interval p :=
        ⟨lt_of_le_of_ne lo (fun h => nl (Subtype.ext h.symm)),lt_of_le_of_ne hi (fun h => nr (Subtype.ext h))⟩
      have inside' : interior (D a).interval (marks.get (Classical.choose found)) := eq.symm ▸ inside
      simpa only [eq] using record (Classical.choose found) a inside' i

def reconstructed (D : Fin d → Cell n) (marks : List UnitPoint)
    (read : Fin marks.length → Fin n → ℝ) (a : Fin d) (c : Component) : Cell n :=
  ⟨c, fun i => lookup marks read (D a) c.right i - lookup marks read (D a) c.left i⟩

theorem reconstructed_sound (v : Fin n → Valuation) (D : Fin d → Cell n) (marks : List UnitPoint)
    (read : Fin marks.length → Fin n → ℝ) (sound : ∀ a, Sound v [D a])
    (record : ∀ q a, interior (D a).interval (marks.get q) →
      ∀ i, read q i = (v i).mass (D a).interval.left (marks.get q))
    (a : Fin d) (c : Component) (mem : c ∈ fragments marks (D a).interval) :
    Sound v [reconstructed D marks read a c] := by
  intro y hy i; obtain rfl : y = reconstructed D marks read a c := by simpa using hy
  obtain ⟨lo,hi,left,right,_⟩ := fragments_inside marks _ c mem
  change lookup _ _ _ c.right i - lookup _ _ _ c.left i = (v i).mass c.left c.right
  rw [lookup_sound v D marks read sound record a _ (lo.trans c.order) hi right,
      lookup_sound v D marks read sound record a _ lo (c.order.trans hi) left]
  linarith [(v i).mass_add lo c.order]

end
end Cake.NearCubic.Physical
