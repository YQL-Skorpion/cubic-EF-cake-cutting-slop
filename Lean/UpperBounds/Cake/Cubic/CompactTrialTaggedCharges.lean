import Cake.Cubic.CompactTrialTaggedProvenance

/-! The row comparison of a tagged chart telescopes across internal
parent seams. Keep the sum of the absolute uncancelled jumps as an
upper bound. An accepted cut adds at most its two new endpoint jumps. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
noncomputable section

variable {k : ℕ}

def ParentEndpoint.rowDifference (a : ParentEndpoint k) (scale : Fin k → ℝ) (i j : Fin k) : ℝ :=
  scale i * a.readings i - scale j * a.readings j

def taggedTrace (scale : Fin k → ℝ) (i j : Fin k) : ℝ → TaggedParentChart k → ℝ
  | z, [] => |z|
  | z, c :: cs =>
    |z - c.leftEndpoint.rowDifference scale i j| +
      taggedTrace scale i j (c.rightEndpoint.rowDifference scale i j) cs

def taggedCharge (scale : Fin k → ℝ) (i j : Fin k) (C : TaggedParentChart k) : ℝ :=
  taggedTrace scale i j 0 C

theorem taggedTrace_bounds (scale : Fin k → ℝ) (i j : Fin k) (z : ℝ) (C : TaggedParentChart k) :
    |z + (scale i * total i (taggedCells C) - scale j * total j (taggedCells C))| ≤
      taggedTrace scale i j z C := by
  induction C generalizing z with
  | nil => simp [taggedTrace, taggedCells, total]
  | cons c cs ih =>
    let left := c.leftEndpoint.rowDifference scale i j
    let right := c.rightEndpoint.rowDifference scale i j
    have step : scale i * c.cell.mass i - scale j * c.cell.mass j = right - left := by
      unfold left right ParentEndpoint.rowDifference TaggedParentCell.leftEndpoint TaggedParentCell.rightEndpoint
      dsimp only
      ring
    have rewrite :
        z + (scale i * total i (taggedCells (c :: cs)) - scale j * total j (taggedCells (c :: cs))) =
        (z - left) + (right + (scale i * total i (taggedCells cs) - scale j * total j (taggedCells cs))) := by
      change z + (scale i * (c.cell.mass i + total i (taggedCells cs)) -
          scale j * (c.cell.mass j + total j (taggedCells cs))) = _
      linarith only [step]
    rw [rewrite, taggedTrace]
    exact (abs_add_le _ _).trans (add_le_add_right (ih right) _)

theorem taggedCharge_bounds (scale : Fin k → ℝ) (i j : Fin k) (C : TaggedParentChart k) :
    |scale i * total i (taggedCells C) - scale j * total j (taggedCells C)| ≤ taggedCharge scale i j C := by
  simpa only [zero_add, taggedCharge] using taggedTrace_bounds scale i j 0 C

theorem taggedTrace_append (scale : Fin k → ℝ) (i j : Fin k) (z : ℝ)
    (C D : TaggedParentChart k) :
    taggedTrace scale i j z (C ++ D) ≤
      taggedTrace scale i j z C + taggedCharge scale i j D := by
  induction C generalizing z with
  | nil =>
    cases D with
    | nil => simp [taggedTrace, taggedCharge]
    | cons d ds =>
      simp only [List.nil_append, taggedTrace, taggedCharge, zero_sub, abs_neg]
      have h := abs_sub_le z 0 (d.leftEndpoint.rowDifference scale i j)
      rw [sub_zero, zero_sub, abs_neg] at h
      linarith only [h]
  | cons c cs ih =>
    simp only [List.cons_append, taggedTrace]
    have h := ih (c.rightEndpoint.rowDifference scale i j)
    linarith only [h]

theorem taggedCharge_append (scale : Fin k → ℝ) (i j : Fin k) (C D : TaggedParentChart k) :
    taggedCharge scale i j (C ++ D) ≤ taggedCharge scale i j C + taggedCharge scale i j D :=
  taggedTrace_append scale i j 0 C D

theorem TaggedSplitShape.trace_bound {C : TaggedParentChart k} {out : TaggedSplitResult k}
    (cut : TaggedSplitShape C out) (scale : Fin k → ℝ) (i j : Fin k)
    (D : ℝ) (hD : 0 ≤ D)
    (reading : ∀ x p, out.endpoint = some (x, p) → |p.rowDifference scale i j| ≤ D) (z : ℝ) :
    taggedTrace scale i j z out.left + taggedCharge scale i j out.right ≤
      taggedTrace scale i j z C + 2 * D := by
  induction cut generalizing z with
  | nil => simp [taggedTrace, taggedCharge, hD]
  | stop c cs =>
    let left := c.leftEndpoint.rowDifference scale i j
    have good : |left| ≤ D := reading _ _ rfl
    have jump := abs_add_le (z - left) left
    rw [sub_add_cancel] at jump
    simp only [taggedTrace, taggedCharge, zero_sub, abs_neg]
    linarith only [jump, good]
  | @advance c cs result cut ih =>
    cases found : result.endpoint with
    | none =>
      cases cut <;> simp_all [taggedTrace, taggedCharge]
    | some mark =>
      have limits (x : ℝ) (p : ParentEndpoint k) (eq : result.endpoint = some (x, p)) :
          |p.rowDifference scale i j| ≤ D := by
        exact reading (2 + x) p (by simp [eq])
      have tail := ih limits (c.rightEndpoint.rowDifference scale i j)
      simp only [taggedTrace]
      linarith only [tail]
  | within c l r cs first middle last values =>
    let boundary := (c.leftChild l).rightEndpoint.rowDifference scale i j
    have good : |boundary| ≤ D := reading _ _ rfl
    have start : (c.leftChild l).leftEndpoint.rowDifference scale i j =
        c.leftEndpoint.rowDifference scale i j := rfl
    have finish : (c.rightChild r).rightEndpoint.rowDifference scale i j =
        c.rightEndpoint.rowDifference scale i j := by
      unfold ParentEndpoint.rowDifference TaggedParentCell.rightEndpoint TaggedParentCell.rightChild
      ring
    have middle : (c.rightChild r).leftEndpoint.rowDifference scale i j = boundary := by
      unfold boundary ParentEndpoint.rowDifference TaggedParentCell.leftEndpoint TaggedParentCell.rightEndpoint
        TaggedParentCell.leftChild TaggedParentCell.rightChild
      dsimp only
      rw [← values i, ← values j]
      ring
    simp only [taggedTrace, taggedCharge, start, finish, middle, zero_sub, abs_neg]
    linarith only [good]

theorem TaggedArcPost.charge_bound {v : Fin k → Valuation} {owner : Fin k} {start length : ℝ}
    {C : TaggedParentChart k} {out : TaggedArcResult k} (cert : TaggedArcPost v owner start length C out)
    (scale : Fin k → ℝ) (i j : Fin k) (D : ℝ) (hD : 0 ≤ D)
    (first : ∀ x p, out.first.endpoint = some (x, p) → |p.rowDifference scale i j| ≤ D)
    (second : ∀ x p, out.second.endpoint = some (x, p) → |p.rowDifference scale i j| ≤ D) :
    taggedCharge scale i j out.second.left + taggedCharge scale i j out.second.right ≤
      taggedCharge scale i j C + 4 * D := by
  have one := cert.first.shape.trace_bound scale i j D hD first 0
  have two := cert.second.shape.trace_bound scale i j D hD second 0
  have rotate := taggedCharge_append scale i j out.first.right out.first.left
  unfold taggedCharge at rotate ⊢ one two
  linarith only [one, two, rotate]

def ParentRowBound (scale : Fin k → ℝ) (H : ℝ) (C : PricedGroup k) : Prop :=
  ∀ i j, |scale i * total i C - scale j * total j C| ≤ H

theorem TaggedArcPost.charge_certified {v : Fin k → Valuation} {ref : Fin k} {start length : ℝ}
    {C : TaggedParentChart k} {out : TaggedArcResult k} (cert : TaggedArcPost v ref start length C out)
    (scale threshold : Fin k → ℝ) (i j : Fin k) (H : ℝ) (hH : 0 ≤ H)
    (bounded : ∀ a, threshold a ≤ H) (parents : C.parentsSatisfy (ParentRowBound scale H))
    (passed : out.passes scale ref threshold = true) :
    taggedCharge scale i j out.second.left + taggedCharge scale i j out.second.right ≤
      taggedCharge scale i j C + 12 * H := by
  obtain ⟨x, y, p, q, hp, hq, gp, gq⟩ := out.passes_certifies scale ref threshold H passed bounded
  obtain ⟨_, cp, _, memp, _, _, _, pp, _⟩ := cert.first.shape.endpoint_in_chart hp
  obtain ⟨_, cq, _, memq, _, _, _, qp, _⟩ := cert.second.shape.endpoint_in_chart hq
  have wp : ParentRowBound scale H p.parent := pp ▸ parents cp (List.mem_of_getElem? memp)
  have wq : ParentRowBound scale H q.parent := by
    rw [qp]
    obtain ⟨L, R⟩ := cert.first.shape.parentsSatisfy parents
    exact (TaggedParentChart.parentsSatisfy_append R L) cq (List.mem_of_getElem? memq)
  have goodP : |p.rowDifference scale i j| ≤ 3 * H := gp.prefix_difference wp i j
  have goodQ : |q.rowDifference scale i j| ≤ 3 * H := gq.prefix_difference wq i j
  have estimate := cert.charge_bound scale i j (3 * H) (by positivity)
    (fun x' p' eq => by rw [hp] at eq; cases eq; exact goodP)
    (fun y' q' eq => by rw [hq] at eq; cases eq; exact goodQ)
  convert estimate using 1 <;> ring

theorem taggedCharge_nonneg (scale : Fin k → ℝ) (i j : Fin k) (C : TaggedParentChart k) :
    0 ≤ taggedCharge scale i j C := (abs_nonneg _).trans (taggedCharge_bounds scale i j C)

end
end Cake.Cubic
