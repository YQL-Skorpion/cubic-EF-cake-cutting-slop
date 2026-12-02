import Cake.NearCubic.Boundary

/-! The scan of a disagreement cell uses two private queries per proposed
mark. A finite selection made from the scanned table then determines which
boundaries are priced in all active rows. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
noncomputable section

variable {n m r : ℕ}

/-- Query a single value-coordinate mark and the other row's value there. -/
def scanReading (owner observer : Fin n) (C : List (Cell n)) (target : ℝ) :
    Dialogue (Fin n) (ℝ × ℝ) :=
  (mark owner C target).bind fun x =>
    (readPrefix observer C x).bind fun y => .ret (x, y)

def ScanReadingCorrect (v : Fin n → Valuation) (owner observer : Fin n) (C : List (Cell n))
    (target : ℝ) (out : ℝ × ℝ) : Prop :=
  0 ≤ out.1 ∧ chartPrefix (v owner) C out.1 = target ∧ out.2 = chartPrefix (v observer) C out.1

theorem scanReading_checked (v : Fin n → Valuation) (owner observer : Fin n) (C : List (Cell n))
    (sound : Sound v C) (target : ℝ) (lo : 0 ≤ target) (hi : target ≤ total owner C) :
    Dialogue.Checked v (ScanReadingCorrect v owner observer C target) 2 (scanReading owner observer C target) := by
  unfold scanReading
  apply (mark_checked v owner C sound target lo hi).bind (n := 1)
  rintro x ⟨xLower, xAmount⟩
  simpa only [Nat.add_zero] using
    (readPrefix_checked v observer C sound x).bind (n := 0)
      (p' := ScanReadingCorrect v owner observer C target)
      (fun y => .ret (x, y)) (fun _ yAmount => .ret ⟨xLower, xAmount, yAmount⟩)

def scanGrid (owner observer : Fin n) (C : List (Cell n)) (target : Fin m → ℝ) :
    Dialogue (Fin n) (Fin m → ℝ × ℝ) :=
  Dialogue.gather m fun j => scanReading owner observer C (target j)

theorem scanGrid_checked (v : Fin n → Valuation) (owner observer : Fin n) (C : List (Cell n))
    (sound : Sound v C) (target : Fin m → ℝ) (fits : ∀ j, 0 ≤ target j ∧ target j ≤ total owner C) :
    Dialogue.Checked v (fun out => ∀ j, ScanReadingCorrect v owner observer C (target j) (out j))
      (m * 2) (scanGrid owner observer C target) :=
  Dialogue.gather_checked v m 2 _ _ fun j =>
    scanReading_checked v owner observer C sound (target j) (fits j).1 (fits j).2

/-- The selection may depend on every scan result. Repricing makes no new
Cut calls, and only pays to read positions retained by `choose`. -/
def scanAndRetain (owner observer : Fin n) (C : List (Cell n)) (target : Fin m → ℝ)
    (choose : (Fin m → ℝ × ℝ) → Fin r → Fin m) :
    Dialogue (Fin n) ((Fin m → ℝ × ℝ) × (Fin r → List (Cell n) × List (Cell n))) :=
  (scanGrid owner observer C target).bind fun grid =>
    (Dialogue.gather r fun j => separate C (grid (choose grid j)).1).bind fun priced =>
      .ret (grid, priced)

theorem scanAndRetain_checked (v : Fin n → Valuation) (owner observer : Fin n) (C : List (Cell n))
    (sound : Sound v C) (target : Fin m → ℝ) (fits : ∀ j, 0 ≤ target j ∧ target j ≤ total owner C)
    (choose : (Fin m → ℝ × ℝ) → Fin r → Fin m) :
    Dialogue.Checked v (fun out =>
      (∀ j, ScanReadingCorrect v owner observer C (target j) (out.1 j)) ∧
      (∀ j, Boundary v C (out.1 (choose out.1 j)).1 (out.2 j)))
      (m * 2 + r * n) (scanAndRetain owner observer C target choose) := by
  unfold scanAndRetain
  apply (scanGrid_checked v owner observer C sound target fits).bind (n := r * n)
  intro grid readings
  have pricing := Dialogue.gather_checked v r n _ _ fun j =>
    separate_checked v C sound (grid (choose grid j)).1
  simpa only [Nat.add_zero] using pricing.bind (n := 0)
    (p' := fun out : (Fin m → ℝ × ℝ) × (Fin r → List (Cell n) × List (Cell n)) =>
      (∀ j, ScanReadingCorrect v owner observer C (target j) (out.1 j)) ∧
      (∀ j, Boundary v C (out.1 (choose out.1 j)).1 (out.2 j)))
    (fun priced => .ret (grid, priced)) (fun _ prices => .ret ⟨readings, prices⟩)

end
end Cake.Cubic
