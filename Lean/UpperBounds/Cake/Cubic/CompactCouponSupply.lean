import Cake.Cubic.CompactCouponPreparation
import Cake.Cubic.CompactTrialResidue

/-! The compact reserve sizes leave enough live mass at every coupon. The
raw lower bound is stable under any preceding sequence of capped retirements. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market
open scoped Classical BigOperators
noncomputable section

variable {n q m : ℕ} [NeZero n] {H : ChartTable n (Fin q)}

theorem CompactStock.eligible_scaled_lower (S : CompactStock H) (i : Fin n) {g : Fin q}
    (hg : g ∈ S.eligibleParents) (hq : 0 < q) :
    (1 : ℝ) / (16*(q : ℝ)) ≤ pricedRowValue S.physicalScale i (H.cells g) := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hg
  change _ ≤ S.physicalScale i * total i (H.cells p.val)
  rw [S.physicalScale_parent]
  have raw : (1 : ℝ) / (2*(q : ℝ)) ≤ compactRaw H i p := by
    have reg := (regularParent_rows (Finset.mem_sdiff.mp p.property).2 i).1
    exact (show (1 : ℝ) / (2*(q : ℝ)) = (1/q)/2 by ring).trans_le reg
  have cmp := mul_le_mul (S.scaleBounds i).1 raw (by positivity : 0 ≤ (1 : ℝ)/(2*(q : ℝ))) (S.market.scale_pos i).le
  exact (show (1 : ℝ)/(16*(q : ℝ)) = (1/8) * (1/(2*(q : ℝ))) by ring).trans_le cmp

set_option maxHeartbeats 1700000 in
theorem CompactMenuRun.couponSubset_raw_mass (S : CompactStock H) {rounds B : ℕ}
    (out : CompactMenuRun H S m rounds) (R : out.Run) {β : ℝ}
    (hk : 2 ≤ n) (hq : 0 < q) (small : β ≤ 1 / 80)
    (reserveFine : 1024 * (n : ℝ) ^ 2 ≤ (q : ℝ))
    (fine : 32 * ((rounds : ℝ) + B + 18) * (n : ℝ) ^ 2 ≤ (q : ℝ))
    (passes : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (q : ℝ)|) / 2 ≤ β / (n : ℝ))
    (live : Finset (Fin q)) (subset : live ⊆ R.remaining) (count : (R.remaining \ live).card ≤ B*n)
    (i : Fin n) : 3 / 4 ≤ ∑ g ∈ live, H.numeric.raw i g := by
  have initial := out.couponStock_raw_lower R (B := B) hk hq small reserveFine fine passes i
  have eq := Finset.sum_sdiff (f := H.numeric.raw i) subset
  have cost : (∑ g ∈ R.remaining \ live, H.numeric.raw i g) ≤ 2 * (B : ℝ) * n / q := by
    calc
      _ ≤ ∑ _g ∈ R.remaining \ live, 2/(q : ℝ) := Finset.sum_le_sum fun g hg =>
        CompactMenuRun.eligible_raw_cap (S := S) i (R.remaining_subset (Finset.mem_sdiff.mp hg).1)
      _ = ((R.remaining \ live).card : ℝ) * (2 / q) := by simp
      _ ≤ (B : ℝ) * n * (2 / q) := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
      _ = _ := by ring
  linarith only [cost,eq,initial]

omit [NeZero n] in
theorem compactCouponParent_geometry {scale : Fin n → ℝ} {owner : Fin n} {target mass x : ℝ}
    (positive : 0 < scale owner) {u : ℝ} (uPos : 0 < u) (parentCap : scale owner * x ≤ u)
    (targetLow : 2*u ≤ target) (targetHigh : target < 4*u) (massLower : 5*u ≤ scale owner * mass) :
    x < target / scale owner ∧ x + target / scale owner ≤ mass := by
  constructor
  · exact (lt_div_iff₀ positive).mpr (by linarith only [parentCap,targetLow,uPos])
  · apply (le_of_mul_le_mul_left _ positive)
    rw [mul_add, mul_div_cancel₀ _ positive.ne']
    linarith only [parentCap,targetHigh,massLower]

end
end Cake.Cubic
