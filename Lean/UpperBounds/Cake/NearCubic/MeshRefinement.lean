import Cake.NearCubic.Mosaic

/-! # Refining physical intervals and preserving old measured values -/
namespace Cake.NearCubic.Spatial
noncomputable section
open Classical

variable {T U W : Type*} {x y z : ℝ}

def Mesh.append {x y z : ℝ} (front : Mesh T x y) (back : Mesh T y z) : Mesh T x z :=
  match front with
  | .nil _ => back
  | .tile t lt s => .tile t lt (s.append back)

theorem Mesh.value_append (front : Mesh T x y) (back : Mesh T y z) (v : Valuation) (p : T → Prop) :
    (front.append back).value v p = front.value v p + back.value v p := by
  induction front with
  | nil => simp [append,value]
  | tile t lt s ih => simp [append,value,ih,add_assoc]

/-- Replace each physical tile by a separately specified partition of exactly
that interval. Parts of the different replacements may be assigned new tags. -/
def Mesh.refine {x y : ℝ} (m : Mesh T x y) (replacement : T → (a b : ℝ) → a < b → Mesh U a b) :
    Mesh U x y :=
  match m with
  | .nil a => .nil a
  | .tile t lt s => (replacement t _ _ lt).append (s.refine replacement)

def Mesh.All {x y : ℝ} (m : Mesh T x y) (p : T → Prop) : Prop :=
  match m with
  | .nil _ => True
  | .tile t _ s => p t ∧ s.All p

theorem Mesh.All.imp (m : Mesh T x y) {p q : T → Prop} (hp : m.All p) (h : ∀ t, p t → q t) :
    m.All q := by
  induction m with
  | nil => trivial
  | tile t lt s ih => exact ⟨h t hp.1,ih hp.2⟩

theorem Mesh.value_of_all (m : Mesh T x y) (v : Valuation) {p : T → Prop} (h : m.All p) :
    m.value v p = v.mass x y := by
  induction m with
  | nil => simp [value]
  | tile t lt s ih => simp only [value,if_pos h.1,ih h.2,v.mass_add lt.le s.ordered]

theorem Mesh.value_of_none (m : Mesh T x y) (v : Valuation) {p : T → Prop}
    (h : m.All (fun t => ¬p t)) : m.value v p = 0 := by
  induction m with
  | nil => rfl
  | tile t lt s ih => simp only [value,if_neg h.1,ih h.2,zero_add]

/-- Every old tag selection has the same real measure on the refined mesh.
This permits later owners of different subtiles of the same old tile to differ. -/
def Refines (fine : Mesh U x y) (coarse : Mesh T x y) (parent : U → T) : Prop :=
  ∀ (v : Valuation) (p : T → Prop), fine.value v (fun u => p (parent u)) = coarse.value v p

theorem Refines.refl (m : Mesh T x y) : Refines m m id := fun _ _ => rfl

theorem Refines.trans {fine : Mesh W x y} {mid : Mesh U x y} {coarse : Mesh T x y}
    {up : W → U} {parent : U → T} (a : Refines fine mid up) (b : Refines mid coarse parent) :
    Refines fine coarse (parent ∘ up) := fun v p =>
  (a v (p ∘ parent)).trans (b v p)

/-- The preservation property is proved by ordinary interval additivity. -/
theorem Mesh.refine_correct (m : Mesh T x y)
    (replacement : T → (a b : ℝ) → a < b → Mesh U a b) (parent : U → T)
    (inside : ∀ t a b lt, (replacement t a b lt).All (fun u => parent u = t)) :
    Refines (m.refine replacement) m parent := by
  intro v p
  induction m with
  | nil => rfl
  | @tile a b c t lt s ih =>
    simp only [refine,value_append,value,ih]
    by_cases hit : p t
    · rw [if_pos hit,Mesh.value_of_all]
      exact Mesh.All.imp _ (inside t a b lt) (fun u hu => hu ▸ hit)
    · rw [if_neg hit,Mesh.value_of_none]
      exact Mesh.All.imp _ (inside t a b lt) (fun u hu => hu ▸ hit)

/-- One ordinary interior cut yields a two-tile replacement. -/
def splitTile (left right : T) (x mark y : ℝ) (a : x < mark) (b : mark < y) : Mesh T x y :=
  .tile left a (.tile right b (.nil y))

theorem splitTile_all {Q : T → Prop} {left right : T} {x mark y : ℝ}
    {a : x < mark} {b : mark < y} (l : Q left) (r : Q right) :
    (splitTile left right x mark y a b).All Q := ⟨l,r,trivial⟩

end
end Cake.NearCubic.Spatial
