import Cake.Cubic.DrainTrialCouponQueries
import Cake.Cubic.EndpointTest
import Cake.Cubic.MarketPhysicalEpoch

/-! A compact coupon uses two splits in different whole parents. The
two endpoint tests compare the prefix, suffix and whole parent. The
whole intervening parents contribute one threshold each. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ}

def compactBoundaryTest (scale : Fin k → ℝ) (owner : Fin k) (threshold : Fin k → ℝ)
    (left right : PricedGroup k) : Prop :=
  ∀ i, endpointFeature scale owner i true (fun j => total j left + total j right)
    (fun j => total j left) ≤ threshold i

theorem compactBoundaryTest_bounds (scale : Fin k → ℝ) (owner : Fin k) (threshold : Fin k → ℝ)
    (left right : PricedGroup k) (valid : compactBoundaryTest scale owner threshold left right) (i : Fin k) :
    pricedRowValue scale i left - pricedRowValue scale owner left ≤ threshold i ∧
      pricedRowValue scale i right - pricedRowValue scale owner right ≤ threshold i ∧
      pricedRowValue scale i (left ++ right) - pricedRowValue scale owner (left ++ right) ≤ threshold i := by
  have h := (endpointFeature_le_iff scale owner i true
    (fun j => total j left + total j right) (fun j => total j left) (threshold i)).mp (valid i)
  simpa [pricedRowValue, endpointDifference, total_append, add_sub_cancel_left] using h

structure CompactCouponPass (scale : Fin k → ℝ) (owner : Fin k) (threshold : Fin k → ℝ)
    (B : ℕ) (out : SegmentedCoupon k) : Prop where
  first : compactBoundaryTest scale owner threshold out.startPrefix out.startSuffix
  last : compactBoundaryTest scale owner threshold out.lastPrefix out.lastSuffix
  middle : ∀ i g, g ∈ out.whole →
    pricedRowValue scale i g - pricedRowValue scale owner g ≤ threshold i
  count : out.whole.length + 2 ≤ B

def compactCouponProposal (scale : Fin k → ℝ) (owner : Fin k) (threshold : Fin k → ℝ)
    (B : ℕ) (first : PricedGroup k) (rest : List (PricedGroup k)) (seed : UnitPoint) (target : ℝ) :
    Dialogue (Fin k) (Option (SegmentedCoupon k)) :=
  let raw := target / scale owner
  if 0 < scale owner ∧ total owner first < raw ∧
      total owner first + raw ≤ total owner (first ++ rest.flatten) then
    (segmentedCoupon owner first rest seed raw).bind fun result =>
      match result with
      | none => .ret none
      | some out => .ret (if CompactCouponPass scale owner threshold B out then some out else none)
  else .ret none

theorem CompactCouponPass.rival {scale : Fin k → ℝ} {owner : Fin k} {threshold : Fin k → ℝ}
    {B : ℕ} {out : SegmentedCoupon k} (yes : CompactCouponPass scale owner threshold B out)
    (hT : ∀ i, 0 ≤ threshold i) (i : Fin k) :
    pricedRowValue scale i out.taken ≤ pricedRowValue scale owner out.taken + (B : ℝ) * threshold i := by
  have first := (compactBoundaryTest_bounds scale owner threshold _ _ yes.first i).2.1
  have last := (compactBoundaryTest_bounds scale owner threshold _ _ yes.last i).1
  have sumBound (l : List (PricedGroup k))
      (hl : ∀ g ∈ l, pricedRowValue scale i g - pricedRowValue scale owner g ≤ threshold i) :
      pricedRowValue scale i l.flatten - pricedRowValue scale owner l.flatten ≤ (l.length : ℝ) * threshold i := by
    induction l with
    | nil => simp [pricedRowValue, total]
    | cons a l ih =>
      have early := hl a (by simp)
      have tail := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
      simp only [List.flatten_cons, pricedRowValue_append, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul]
      linarith only [early, tail]
  have middle := sumBound out.whole (yes.middle i)
  have count : (out.whole.length : ℝ) + 2 ≤ B := by exact_mod_cast yes.count
  have product := mul_le_mul_of_nonneg_right count (hT i)
  simp only [SegmentedCoupon.taken, pricedRowValue_append]
  nlinarith only [first, last, middle, product]

structure CompactCouponPost (v : Fin k → Valuation) (scale : Fin k → ℝ) (owner : Fin k)
    (threshold : Fin k → ℝ) (B : ℕ) (first : PricedGroup k) (rest : List (PricedGroup k))
    (seed : UnitPoint) (target : ℝ) (out : SegmentedCoupon k) : Prop where
  certified : out.Correct v owner first rest seed (target / scale owner)
  pass : CompactCouponPass scale owner threshold B out
  exact_price : pricedRowValue scale owner out.taken = target
  rival_price : ∀ i, pricedRowValue scale i out.taken ≤ target + (B : ℝ) * threshold i

theorem compactCouponProposal_checked (v : Fin k → Valuation) (scale : Fin k → ℝ) (owner : Fin k)
    (threshold : Fin k → ℝ) (hT : ∀ i, 0 ≤ threshold i) (B : ℕ)
    (first : PricedGroup k) (rest : List (PricedGroup k)) (seed : UnitPoint) (target : ℝ)
    (firstSound : Sound v first) (restSound : ∀ g ∈ rest, Sound v g) :
    Dialogue.Checked v (fun result => ∀ out, result = some out →
      CompactCouponPost v scale owner threshold B first rest seed target out)
      (2 * (k + 1)) (compactCouponProposal scale owner threshold B first rest seed target) := by
  unfold compactCouponProposal
  dsimp only
  split
  next guard =>
    have physical := segmentedCoupon_checked v owner first rest seed (target / scale owner)
      firstSound restSound guard.2.1 guard.2.2
    simpa only [Nat.add_zero] using physical.bind (n := 0)
      (fun result => match result with
        | none => .ret none
        | some out => .ret (if CompactCouponPass scale owner threshold B out then some out else none))
      (p' := fun result => ∀ out, result = some out →
        CompactCouponPost v scale owner threshold B first rest seed target out)
      (fun result valid => by
        obtain ⟨out, rfl, spec⟩ := valid
        dsimp only
        by_cases pass : CompactCouponPass scale owner threshold B out
        · rw [if_pos pass]
          apply Dialogue.Checked.ret
          intro selected eq
          cases eq
          have exact_price : pricedRowValue scale owner out.taken = target := by
            rw [pricedRowValue, spec.faceValue, mul_comm, div_mul_cancel₀ _ guard.1.ne']
          exact ⟨spec, pass, exact_price, fun i => (pass.rival hT i).trans_eq (by rw [exact_price])⟩
        · rw [if_neg pass]
          exact .ret (by simp))
  next _ =>
    exact .ret (by simp)

end
end Cake.Cubic
