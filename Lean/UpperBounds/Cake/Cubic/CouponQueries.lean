import Cake.Cubic.CertificateArcs

/-! The drain's forward coupon on a reserved block. The initial crop uses
the supplied share of the first group's value, and the second crop stays
in the suffix. Both crops price their new boundaries in all active rows. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Set
noncomputable section

variable {n : ℕ}

structure ForwardCoupon (n : ℕ) where
  before : List (Cell n)
  tail : List (Cell n)
  coupon : List (Cell n)
  after : List (Cell n)

def forwardCoupon (owner : Fin n) (first rest : List (Cell n)) (seed : UnitPoint)
    (target : ℝ) : Dialogue (Fin n) (ForwardCoupon n) :=
  (split owner (seed.val * total owner first) (first ++ rest)).bind fun sides =>
    (split owner target sides.2).bind fun pieces =>
      .ret ⟨sides.1, sides.2, pieces.1, pieces.2⟩

def ForwardCoupon.Correct (out : ForwardCoupon n) (v : Fin n → Valuation) (owner : Fin n)
    (first rest : List (Cell n)) (seed : UnitPoint) (target : ℝ) : Prop :=
  spec v owner (seed.val * total owner first) (first ++ rest) (out.before, out.tail) ∧
  spec v owner target out.tail (out.coupon, out.after)

theorem forwardCoupon_checked (v : Fin n → Valuation) (owner : Fin n) (first rest : List (Cell n))
    (seed : UnitPoint) (target : ℝ) (sound : Sound v (first ++ rest))
    (firstNonnegative : 0 ≤ total owner first) (targetNonnegative : 0 ≤ target)
    (room : total owner first + target ≤ total owner (first ++ rest)) :
    Dialogue.Checked v (fun out => out.Correct v owner first rest seed target)
      (2 * (n + 1)) (forwardCoupon owner first rest seed target) := by
  have startNonnegative : 0 ≤ seed.val * total owner first := mul_nonneg seed.property.1 firstNonnegative
  have startUpper : seed.val * total owner first ≤ total owner first :=
    mul_le_of_le_one_left firstNonnegative seed.property.2
  have fits : seed.val * total owner first ≤ total owner (first ++ rest) := by linarith
  unfold forwardCoupon
  rw [two_mul]
  apply (split_checked v owner _ _ sound startNonnegative fits).bind (n := n + 1)
  rintro ⟨L,R⟩ atStart
  have tailValue := atStart.2.2.2.2 owner
  have targetFits : target ≤ total owner R := by
    have prefixValue := atStart.2.2.2.1
    dsimp only at tailValue prefixValue ⊢
    linarith only [prefixValue, tailValue, startUpper, room]
  have onTail := split_checked v owner target R atStart.2.1 targetNonnegative targetFits
  simpa only [Nat.add_zero] using onTail.bind (n := 0)
    (p' := fun out : ForwardCoupon n => out.Correct v owner first rest seed target)
    (fun pieces => .ret ⟨L,R,pieces.1,pieces.2⟩) (fun _ cut => .ret ⟨atStart, cut⟩)

theorem ForwardCoupon.faceValue {out : ForwardCoupon n} {v : Fin n → Valuation} {owner : Fin n}
    {first rest : List (Cell n)} {seed : UnitPoint} {target : ℝ}
    (valid : out.Correct v owner first rest seed target) : total owner out.coupon = target :=
  valid.2.2.2.2.1

theorem ForwardCoupon.conserves {out : ForwardCoupon n} {v : Fin n → Valuation} {owner : Fin n}
    {first rest : List (Cell n)} {seed : UnitPoint} {target : ℝ}
    (valid : out.Correct v owner first rest seed target) {A : Type*} [AddCommMonoid A] (w : Content A) :
    w.cells out.coupon + (w.cells out.before + w.cells out.after) = w.cells (first ++ rest) := by
  have splitStart : w.cells out.before + w.cells out.tail = w.cells (first ++ rest) :=
    valid.1.2.2.1.conserves w
  have splitEnd : w.cells out.coupon + w.cells out.after = w.cells out.tail := valid.2.2.2.1.conserves w
  rw [← splitStart, ← splitEnd]
  ac_rfl

/-- The 16-group block necessarily contains a forward coupon with
target below 8u from any start in a first group of value at most 2u. -/
theorem forwardCoupon_reserved_checked (v : Fin n → Valuation) (owner : Fin n) (first rest : List (Cell n))
    (seed : UnitPoint) {target u : ℝ} (uPositive : 0 < u) (sound : Sound v (first ++ rest))
    (firstMass : total owner first ∈ Icc 0 (2 * u)) (block : 16 * u ≤ total owner (first ++ rest))
    (targetMass : target ∈ Icc (4 * u) (8 * u)) :
    Dialogue.Checked v (fun out => out.Correct v owner first rest seed target)
      (2 * (n + 1)) (forwardCoupon owner first rest seed target) := by
  apply forwardCoupon_checked v owner first rest seed target sound firstMass.1
  · linarith [targetMass.1]
  · linarith [firstMass.2, targetMass.2]

end
end Cake.Cubic
