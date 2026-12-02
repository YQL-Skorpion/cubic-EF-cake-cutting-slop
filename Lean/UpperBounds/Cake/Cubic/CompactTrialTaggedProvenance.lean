import Cake.Cubic.CompactTrialTaggedArc

/-! A tagged cut retains the original interval provenance. Its endpoint
comes from an identified component of its entering tagged chart. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped Classical
noncomputable section

variable {k : ℕ}

theorem TaggedSplitShape.empty_if_no_endpoint {C : TaggedParentChart k} {out : TaggedSplitResult k}
    (cut : TaggedSplitShape C out) (empty : out.endpoint = none) : C = [] := by
  cases cut <;> simp_all

theorem TaggedSplitShape.right_endpoint {C : TaggedParentChart k} {out : TaggedSplitResult k}
    (cut : TaggedSplitShape C out) {c : TaggedParentCell k} (hc : out.right.head? = some c) :
    ∃ x, out.endpoint = some (x, c.leftEndpoint) := by
  induction cut with
  | nil => simp at hc
  | stop c' rest =>
    change some c' = some c at hc
    cases hc
    exact ⟨_, rfl⟩
  | advance c' cut ih =>
    obtain ⟨x, eq⟩ := ih hc
    refine ⟨2 + x, ?_⟩
    simp [eq]
  | within c' l r cs first middle last values =>
    change some (c'.rightChild r) = some c at hc
    cases hc
    refine ⟨l.interval.right.val, ?_⟩
    have ends : (c'.leftChild l).rightEndpoint = (c'.rightChild r).leftEndpoint := by
      unfold TaggedParentCell.rightEndpoint TaggedParentCell.leftEndpoint
        TaggedParentCell.leftChild TaggedParentCell.rightChild
      congr 1
      · rw [middle]
      · funext i
        linarith only [values i]
    simp [ends]

def EndpointInTaggedChart (C : TaggedParentChart k) (x : ℝ) (p : ParentEndpoint k) : Prop :=
  ∃ (j : ℕ) (c : TaggedParentCell k) (y : UnitPoint),
    C[j]? = some c ∧ x = 2 * (j : ℝ) + y.val ∧
      c.cell.interval.left.val ≤ y.val ∧ y.val ≤ c.cell.interval.right.val ∧
      p.parent = c.parent ∧ p.coordinate = 2 * (c.slot : ℝ) + y.val

theorem TaggedSplitShape.endpoint_in_chart {C : TaggedParentChart k} {out : TaggedSplitResult k}
    (cut : TaggedSplitShape C out) {x : ℝ} {p : ParentEndpoint k} (hp : out.endpoint = some (x, p)) :
    EndpointInTaggedChart C x p := by
  induction cut generalizing x p with
  | nil => simp at hp
  | stop c rest =>
    change some (c.cell.interval.left.val, c.leftEndpoint) = some (x, p) at hp
    cases hp
    exact ⟨0, c, c.cell.interval.left, rfl, by simp, le_rfl, c.cell.interval.order, rfl, rfl⟩
  | @advance c cs out cut ih =>
    cases tail : out.endpoint with
    | none =>
      change some (out.endpoint.elim (c.cell.interval.right.val, c.rightEndpoint)
        (fun p => (2 + p.1, p.2))) = some (x, p) at hp
      rw [tail] at hp
      cases hp
      exact ⟨0, c, c.cell.interval.right, rfl, by simp, c.cell.interval.order, le_rfl, rfl, rfl⟩
    | some marked =>
      obtain ⟨z, q⟩ := marked
      obtain ⟨j, found, y, own, loc, lo, hi, parent, parentCoord⟩ := ih tail
      change some (out.endpoint.elim (c.cell.interval.right.val, c.rightEndpoint)
        (fun p => (2 + p.1, p.2))) = some (x, p) at hp
      rw [tail] at hp
      cases hp
      refine ⟨j + 1, found, y, ?_, ?_, lo, hi, parent, parentCoord⟩
      · simpa only [List.getElem?_cons_succ] using own
      · rw [loc, Nat.cast_add, Nat.cast_one]
        ring
  | within c l r cs first middle last values =>
    change some (l.interval.right.val, (c.leftChild l).rightEndpoint) = some (x, p) at hp
    cases hp
    refine ⟨0, c, l.interval.right, rfl, by simp, ?_, ?_, rfl, rfl⟩
    · rw [← first]
      exact l.interval.order
    · rw [middle, ← last]
      exact r.interval.order

def TaggedParentChart.parentsSatisfy (C : TaggedParentChart k) (good : PricedGroup k → Prop) : Prop :=
  ∀ c ∈ C, good c.parent

theorem TaggedSplitShape.parentsSatisfy {C : TaggedParentChart k} {out : TaggedSplitResult k}
    (cut : TaggedSplitShape C out) {P : PricedGroup k → Prop} (h : C.parentsSatisfy P) :
    out.left.parentsSatisfy P ∧ out.right.parentsSatisfy P := by
  induction cut with
  | nil => exact ⟨fun c hc => by simp at hc, fun c hc => by simp at hc⟩
  | stop c rest => exact ⟨fun c hc => by simp at hc, h⟩
  | advance c cut ih =>
    obtain ⟨L, R⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    exact ⟨fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ h c (by simp)) (L d), R⟩
  | within c l r cs first middle last values =>
    have hc := h c (List.mem_cons_self ..)
    constructor
    · intro d hd
      simp only [List.mem_singleton] at hd
      exact hd ▸ hc
    · intro d hd
      exact (List.mem_cons.mp hd).elim (fun e => e ▸ hc) (fun e => h d (List.mem_cons_of_mem _ e))

theorem TaggedParentChart.parentsSatisfy_append {C D : TaggedParentChart k} {P : PricedGroup k → Prop}
    (hC : C.parentsSatisfy P) (hD : D.parentsSatisfy P) : (C ++ D).parentsSatisfy P :=
  fun c hc => (List.mem_append.mp hc).elim (hC c) (hD c)

theorem TaggedArcPost.parentsSatisfy {v : Fin k → Valuation} {ref : Fin k} {start len : ℝ}
    {C : TaggedParentChart k} {out : TaggedArcResult k} (cert : TaggedArcPost v ref start len C out)
    {P : PricedGroup k → Prop} (h : C.parentsSatisfy P) :
    out.second.left.parentsSatisfy P ∧ out.second.right.parentsSatisfy P := by
  obtain ⟨L, R⟩ := cert.first.shape.parentsSatisfy h
  exact cert.second.shape.parentsSatisfy (TaggedParentChart.parentsSatisfy_append R L)

/-- Additive content can depend on the immutable parent and slot.
Restricted bad mass is one such content. -/
structure ParentContent (k : ℕ) (A : Type) [AddCommMonoid A] where
  content : List (Cell k) → ℕ → Content A

def ParentContent.value {A : Type} [AddCommMonoid A] (w : ParentContent k A) (t : TaggedParentCell k) : A :=
  (w.content t.parent t.slot).weight t.cell.interval

def ParentContent.total {A : Type} [AddCommMonoid A] (w : ParentContent k A) (C : TaggedParentChart k) : A :=
  (C.map w.value).sum

@[simp] theorem ParentContent.total_append {A : Type} [AddCommMonoid A] (w : ParentContent k A)
    (C D : TaggedParentChart k) : w.total (C ++ D) = w.total C + w.total D := by
  simp [total]

private theorem component_eq (a b : Component) (lo : a.left = b.left) (hi : a.right = b.right) :
    a = b := by
  cases a
  cases b
  simp_all

theorem TaggedSplitShape.conserves_parentContent {C : TaggedParentChart k} {out : TaggedSplitResult k}
    (cut : TaggedSplitShape C out) {A : Type} [AddCommMonoid A] (w : ParentContent k A) :
    w.total out.left + w.total out.right = w.total C := by
  induction cut with
  | nil => simp [ParentContent.total]
  | stop => simp [ParentContent.total]
  | advance c cut ih =>
    change (w.value c + w.total _) + w.total _ = w.value c + w.total _
    rw [add_assoc, ih]
  | within c l r cs first middle last values =>
    have hL : c.cell.interval.left.val ≤ l.interval.right.val := by rw [← first]; exact l.interval.order
    have hR : l.interval.right.val ≤ c.cell.interval.right.val := by rw [middle, ← last]; exact r.interval.order
    have prior := (w.content c.parent c.slot).split c.cell.interval l.interval.right hL hR
    have leftEq : (⟨c.cell.interval.left, l.interval.right, hL⟩ : Component) = l.interval :=
      component_eq _ _ first.symm rfl
    have rightEq : (⟨l.interval.right, c.cell.interval.right, hR⟩ : Component) = r.interval :=
      component_eq _ _ middle last.symm
    rw [leftEq, rightEq] at prior
    simp only [ParentContent.total, ParentContent.value, TaggedParentCell.leftChild, TaggedParentCell.rightChild,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [← add_assoc, prior]

theorem TaggedArcPost.conserves_parentContent {v : Fin k → Valuation} {i : Fin k} {start len : ℝ}
    {C : TaggedParentChart k} {out : TaggedArcResult k} (cert : TaggedArcPost v i start len C out)
    {A : Type} [AddCommMonoid A] (w : ParentContent k A) :
    w.total out.second.left + w.total out.second.right = w.total C := by
  rw [cert.second.shape.conserves_parentContent w, ParentContent.total_append, add_comm]
  exact cert.first.shape.conserves_parentContent w

end
end Cake.Cubic
