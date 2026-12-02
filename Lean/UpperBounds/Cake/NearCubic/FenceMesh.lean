import Cake.NearCubic.MeshRefinement

/-! A single common grid containing every finite list of retained endpoints.
A fine tag records its old tag and the actual endpoints of its new elementary
interval. All subdivisions in this file are offline manipulations of coordinates. -/
namespace Cake.NearCubic.Spatial
noncomputable section
open Classical
variable {T U : Type*} {x y z : ℝ}

abbrev Tagged (T : Type*) := T × (ℝ × ℝ)

def Mesh.OnTiles {x y : ℝ} (m : Mesh T x y) (p : T → ℝ → ℝ → Prop) : Prop :=
  match m with
  | .nil _ => True
  | .tile (x:=a) (y:=b) t _ s => p t a b ∧ s.OnTiles p

theorem Mesh.OnTiles.imp (m : Mesh T x y) {p q : T → ℝ → ℝ → Prop} (h : m.OnTiles p)
    (f : ∀ t a b, p t a b → q t a b) : m.OnTiles q := by
  induction m with
  | nil => trivial
  | tile t lt s ih => exact ⟨f _ _ _ h.1,ih h.2⟩

theorem Mesh.OnTiles.append (m : Mesh T x y) (n : Mesh T y z) {p : T → ℝ → ℝ → Prop}
    (hm : m.OnTiles p) (hn : n.OnTiles p) : (m.append n).OnTiles p := by
  induction m with
  | nil => exact hn
  | tile t lt s ih => exact ⟨hm.1,ih n hm.2 hn⟩

private def cutList (t : T) : (marks : List ℝ) → (x y : ℝ) → x < y → Mesh (Tagged T) x y
  | [],x,y,lt => .tile (t,(x,y)) lt (.nil y)
  | p::rest,x,y,lt =>
    if h : x < p ∧ p < y then
      (cutList t rest x p h.1).append (cutList t rest p y h.2)
    else cutList t rest x y lt

private theorem cutList_sound (t : T) (marks : List ℝ) {x y : ℝ} (lt : x < y) :
    (cutList t marks x y lt).OnTiles
      (fun u a b => u = (t,(a,b)) ∧ x ≤ a ∧ b ≤ y ∧ ∀ q ∈ marks, ¬(a<q ∧ q<b)) := by
  induction marks generalizing x y with
  | nil => exact ⟨⟨rfl,le_rfl,le_rfl,by simp⟩,trivial⟩
  | cons p rest ih =>
    simp only [cutList]
    split
    next hit =>
      apply Mesh.OnTiles.append
      · apply Mesh.OnTiles.imp _ (ih hit.1)
        rintro u a b ⟨tag,lo,hi,old⟩
        refine ⟨tag,lo,hi.trans hit.2.le,?_⟩
        intro q hq; rcases List.mem_cons.mp hq with rfl|hq <;> first | exact old _ hq | exact fun h => (not_lt_of_ge hi) h.2
      · apply Mesh.OnTiles.imp _ (ih hit.2)
        rintro u a b ⟨tag,lo,hi,old⟩
        refine ⟨tag,hit.1.le.trans lo,hi,?_⟩
        intro q hq; rcases List.mem_cons.mp hq with rfl|hq <;> first | exact old _ hq | exact fun h => (not_lt_of_ge lo) h.1
    next miss =>
      apply Mesh.OnTiles.imp _ (ih lt)
      rintro u a b ⟨tag,lo,hi,old⟩
      refine ⟨tag,lo,hi,?_⟩
      intro q hq; rcases List.mem_cons.mp hq with rfl|hq
      · exact fun h => miss ⟨lo.trans_lt h.1,h.2.trans_le hi⟩
      · exact old _ hq

def Mesh.withEndpoints (m : Mesh T x y) (marks : List ℝ) : Mesh (Tagged T) x y :=
  m.refine (fun t => cutList t marks)

theorem Mesh.endpoints_refine (m : Mesh T x y) (marks : List ℝ) : Refines (m.withEndpoints marks) m Prod.fst := by
  apply m.refine_correct
  intro t a b lt
  have h := cutList_sound t marks lt
  have convert {x y : ℝ} (fine : Mesh (Tagged T) x y)
      (h : fine.OnTiles (fun u a b => u = (t,(a,b)))) : fine.All (fun u => u.1 = t) := by
    induction fine with
    | nil => trivial
    | tile z lt rest ih => exact ⟨congrArg Prod.fst h.1,ih h.2⟩
  exact convert _ (Mesh.OnTiles.imp _ h (fun _ _ _ ok => ok.1))

def Aligned (m : Mesh (Tagged T) x y) (marks : List ℝ) : Prop :=
  m.OnTiles (fun t a b => t.2 = (a,b) ∧ ∀ q ∈ marks, ¬(a<q ∧ q<b))

theorem Mesh.endpoints_aligned (m : Mesh T x y) (marks : List ℝ) : Aligned (m.withEndpoints marks) marks := by
  induction m with
  | nil => trivial
  | tile t lt s ih =>
    apply Mesh.OnTiles.append
    · exact Mesh.OnTiles.imp _ (cutList_sound t marks lt) (fun _ _ _ ok => ⟨congrArg Prod.snd ok.1,ok.2.2.2⟩)
    · exact ih

/-- Any invariant that holds at every physical point of a coarse tile also
holds at every physical point of each fine subtile of that tile. -/
theorem Mesh.inherit_points (m : Mesh T x y) (marks : List ℝ) (p : T → ℝ → Prop)
    (h : m.OnTiles (fun t a b => ∀ q, a ≤ q → q < b → p t q)) :
    (m.withEndpoints marks).OnTiles (fun u a b => ∀ q, a ≤ q → q < b → p u.1 q) := by
  induction m with
  | nil => trivial
  | tile t lt s ih =>
    apply Mesh.OnTiles.append
    · apply Mesh.OnTiles.imp _ (cutList_sound t marks lt)
      rintro _ a b ⟨rfl,lo,hi,_⟩ q aq qb
      exact h.1 q (lo.trans aq) (qb.trans_le hi)
    · exact ih h.2

theorem Mesh.OnTiles.combine (m : Mesh T x y) {p q r : T → ℝ → ℝ → Prop}
    (hp : m.OnTiles p) (hq : m.OnTiles q) (f : ∀ t a b, a<b → p t a b → q t a b → r t a b) :
    m.OnTiles r := by
  induction m with
  | nil => trivial
  | tile t lt s ih => exact ⟨f _ _ _ lt hp.1 hq.1,ih hp.2 hq.2⟩

def Mesh.weighted {x y : ℝ} (m : Mesh T x y) (v : Valuation) (f : T → ℝ) : ℝ :=
  match m with
  | .nil _ => 0
  | .tile (x:=a) (y:=b) t _ s => v.mass a b * f t + s.weighted v f

theorem Mesh.weighted_add (m : Mesh T x y) (v : Valuation) (f h : T → ℝ) :
    m.weighted v (fun t => f t+h t) = m.weighted v f + m.weighted v h := by
  induction m with
  | nil => simp [weighted]
  | tile t lt s ih => simp only [weighted,ih,mul_add]; ring

theorem Mesh.weighted_congr (m : Mesh T x y) (v : Valuation) (f h : T → ℝ)
    (pointwise : m.OnTiles (fun t _ _ => f t = h t)) : m.weighted v f = m.weighted v h := by
  induction m with
  | nil => rfl
  | tile t lt s ih => simp only [weighted,pointwise.1,ih pointwise.2]

theorem Mesh.weighted_indicator (m : Mesh T x y) (v : Valuation) (p : T → Prop) :
    m.weighted v (fun t => if p t then 1 else 0) = m.value v p := by
  induction m with
  | nil => rfl
  | tile t lt s ih => by_cases hit : p t <;> simp [weighted,value,ih,hit]

/-- Clipping an endpoint to a component is monotone even when the original
physical intervals are disjoint. Each aligned tile is wholly inside or outside. -/
private def clip (c : Component) (t : ℝ) := max c.left.val (min t c.right.val)

private theorem clipped {T : Type*} (c : Component) {marks : List ℝ} {x y : ℝ}
    (m : Mesh (Tagged T) x y) (align : Aligned m marks) (l : c.left.val ∈ marks) (r : c.right.val ∈ marks)
    (v : Valuation) :
    m.value v (fun t => c.left.val ≤ t.2.1 ∧ t.2.1 < c.right.val) = v.mass (clip c x) (clip c y) := by
  have mono : Monotone (clip c) := fun _ _ h => max_le_max_left _ (min_le_min_right _ h)
  induction m with
  | nil => simp [Mesh.value]
  | @tile a b d t lt s ih =>
    obtain ⟨tag,lines⟩ := align.1
    have sub := ih align.2
    simp only [Mesh.value,tag,sub]
    rw [← v.mass_add (mono lt.le) (mono s.ordered)]
    congr 1
    by_cases mid : c.left.val ≤ a ∧ a < c.right.val
    · have top : b ≤ c.right.val := le_of_not_gt (fun h => lines _ r ⟨mid.2,h⟩)
      simp [mid,clip,min_eq_left mid.2.le,min_eq_left top,max_eq_right mid.1,max_eq_right (mid.1.trans lt.le)]
    · rw [if_neg mid]
      by_cases lower : a < c.left.val
      · have endLow : b ≤ c.left.val := le_of_not_gt (fun h => lines _ l ⟨lower,h⟩)
        have lo (q : ℝ) (hq : q ≤ c.left.val) : clip c q = c.left.val :=
          max_eq_left ((min_le_left q c.right.val).trans hq)
        simp [lo a lower.le,lo b endLow]
      · have upper : c.right.val ≤ a := le_of_not_gt (fun h => mid ⟨le_of_not_gt lower,h⟩)
        simp [clip,min_eq_right upper,min_eq_right (upper.trans lt.le),max_eq_right c.order]

theorem aligned_component {T : Type*} (c : Component) {marks : List ℝ}
    (m : Mesh (Tagged T) 0 1) (align : Aligned m marks) (l : c.left.val ∈ marks) (r : c.right.val ∈ marks)
    (v : Valuation) :
    m.value v (fun t => c.left.val ≤ t.2.1 ∧ t.2.1<c.right.val) = c.value v := by
  rw [clipped c m align l r v]
  simp [clip,Component.value,min_eq_left c.right.property.1,max_eq_left c.left.property.1,
    min_eq_right c.right.property.2,max_eq_right c.order]

end
end Cake.NearCubic.Spatial
