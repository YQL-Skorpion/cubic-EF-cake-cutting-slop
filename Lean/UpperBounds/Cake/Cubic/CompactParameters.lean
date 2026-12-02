import Cake.Cubic.CompactFreshUniform
import Cake.Cubic.CompactCouponSupply
import Cake.Cubic.DrainParameters

/-! Fixed compact parameters. The same histogram size works for private
payments, stock left after capped coupons, and bin concentration. -/

namespace Cake.Cubic.CompactParameters

open NearCubic NearCubic.Physical Market
open scoped ENNReal Classical
noncomputable section

def parentCount (n : ℕ) : ℕ := 2097152 * n ^ 2
def rounds : ℕ := 261
def touched : ℕ := 260
def histogramTolerance : ℝ := 1 / 80
def trainingTolerance : ℝ := 1 / 1000
def proposalCount (n : ℕ) : ℕ := 16 * n
def comparisonMultiplier (n : ℕ) : ℝ := 2048 * (n : ℝ) * ((parentCount n : ℝ) + n)
def repairTolerance (n : ℕ) : ℝ := 1 / (16 * (n : ℝ) ^ 2)
def bufferFraction (n : ℕ) (margin : ℝ) : ℝ := 4 * (comparisonMultiplier n * margin) / repairTolerance n
def residualFactor : ℝ := 512 * (2048 * 2097153 : ℝ)

theorem bufferFraction_nonneg (n : ℕ) {margin : ℝ} (h : 0 ≤ margin) : 0 ≤ bufferFraction n margin := by
  unfold bufferFraction comparisonMultiplier repairTolerance
  positivity

theorem bufferFraction_zero (n : ℕ) : bufferFraction n 0 = 0 := by simp [bufferFraction]

theorem repairTolerance_bounds {n : ℕ} (hn : 2 ≤ n) : 0 < repairTolerance n ∧ repairTolerance n ≤ 1 := by
  have nLarge : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) nLarge 2
  unfold repairTolerance
  have pos : (0 : ℝ) < 16 * (n : ℝ) ^ 2 := by positivity
  exact ⟨by positivity, (div_le_one pos).mpr (by linarith only [sq])⟩

theorem comparison_bounds {n : ℕ} (hn : 2 ≤ n) {height : ℝ} (nonnegative : 0 ≤ height) :
    ((8 * (parentCount n : ℝ) + 28 * n) * height) / (3 / 32) ≤
      comparisonMultiplier n * (height / (4 * n)) ∧
    comparisonMultiplier n ≤ (2048 * 2097153 : ℝ) * (n : ℝ) ^ 3 := by
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have none : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  constructor
  · have exactScale : comparisonMultiplier n * (height / (4 * n)) =
        512 * ((parentCount n : ℝ) + n) * height := by
      unfold comparisonMultiplier
      field_simp
      ring
    rw [exactScale, show (8 * (parentCount n : ℝ) + 28 * n) * height / (3 / 32) =
      ((8 * (parentCount n : ℝ) + 28 * n) / (3 / 32)) * height by ring]
    apply mul_le_mul_of_nonneg_right _ nonnegative
    linarith only [Nat.cast_nonneg (α := ℝ) (parentCount n), np]
  · have castQ : (parentCount n : ℝ) = 2097152 * (n : ℝ) ^ 2 := by simp [parentCount]
    have nLE : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right none np.le]
    unfold comparisonMultiplier
    rw [castQ]
    calc
      _ ≤ 2048 * (n : ℝ) * (2097152 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add_right nLE _) (by positivity)
      _ = _ := by ring

theorem large_buffer_polynomial {n : ℕ} (hn : 2 ≤ n) {margin : ℝ} (nonnegative : 0 ≤ margin)
    (large : 1 / (8 * (n : ℝ)) ≤ bufferFraction n margin) :
    1 ≤ residualFactor * (n : ℝ) ^ 6 * margin := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have shrink := omitted_buffer_bound pos (show bufferFraction n margin = _ from rfl) large
  have expand := (comparison_bounds hn (height := 0) (by norm_num)).2
  calc
    _ ≤ (32 * (n : ℝ) * comparisonMultiplier n / repairTolerance n) * margin := shrink
    _ ≤ (32 * (n : ℝ) * ((2048 * 2097153 : ℝ) * (n : ℝ) ^ 3) / repairTolerance n) * margin := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left expand (by positivity)) (repairTolerance_bounds hn).1.le) nonnegative
    _ = _ := by unfold residualFactor repairTolerance; field_simp; ring

theorem basic : touched ≤ rounds ∧ 0 < histogramTolerance ∧ histogramTolerance ≤ 1 / 80 ∧
    0 < trainingTolerance := by
  norm_num [touched, rounds, histogramTolerance, trainingTolerance]

theorem size_bounds {n : ℕ} (hn : 2 ≤ n) :
    256 ≤ parentCount n ∧ 0 < parentCount n ∧
    1024 * (n : ℝ) ^ 2 ≤ (parentCount n : ℝ) ∧
    32 * ((rounds : ℝ) + touched + 18) * (n : ℝ) ^ 2 ≤ (parentCount n : ℝ) ∧
    1024 * ((rounds : ℝ) + 1) * (n : ℝ) ^ 2 ≤ (parentCount n : ℝ) ∧
    1310720 * (n : ℝ) ^ 2 ≤ (parentCount n : ℝ) := by
  have lower : 268288 * n ^ 2 ≤ parentCount n := Nat.mul_le_mul_right _ (by norm_num)
  have rest := compact_parent_count_bounds hn lower
  have nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  refine ⟨rest.1, by omega, ?_, ?_, ?_, ?_⟩
  · simp only [parentCount, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by norm_num) nn
  · simpa only [rounds, touched, Nat.cast_ofNat] using rest.2.1
  · simpa only [rounds, Nat.cast_ofNat] using rest.2.2
  · simp only [parentCount, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by norm_num) nn

theorem restore_budget {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ proposalCount n ≤ ENNReal.ofReal (1 / 100) := by
  have e := DrainParameters.linear_trials_error hn
  have half : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) by simp, ← half,
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  exact ENNReal.ofReal_le_ofReal e

theorem equalizer_retries_budget {n : ℕ} (hn : 2 ≤ n) :
    (↑(n * proposalCount n) : ℝ≥0∞) * ENNReal.ofReal (1 / 20) ^ proposalCount n ≤ ENNReal.ofReal (1 / 100) := by
  have absorb : (proposalCount n : ℝ) * (1 / 20 : ℝ) ^ proposalCount n ≤ (2⁻¹ : ℝ) ^ proposalCount n := by
    have height : (proposalCount n : ℝ) ≤ (10 : ℝ) ^ proposalCount n := by
      exact_mod_cast (Nat.lt_two_pow_self (n := proposalCount n)).le.trans
        (Nat.pow_le_pow_left (by norm_num : 2 ≤ 10) (proposalCount n))
    calc
      _ ≤ (10 : ℝ) ^ proposalCount n * (1 / 20 : ℝ) ^ proposalCount n :=
        mul_le_mul_of_nonneg_right height (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have bound := ENNReal.ofReal_le_ofReal absorb
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 20),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at bound
  change ENNReal.ofReal (proposalCount n : ℝ) * ENNReal.ofReal (1 / 20) ^ proposalCount n ≤ _ at bound
  have half : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_natCast, half] at bound
  rw [Nat.cast_mul, mul_assoc]
  exact (mul_le_mul_right bound (n : ℝ≥0∞)).trans (restore_budget hn)

variable {n : ℕ} [NeZero n] {H : ChartTable n (Fin (parentCount n))} (S : CompactStock H)

theorem scaledTarget_geometry (hn : 2 ≤ n) (owner : Fin n) (g : Fin (parentCount n))
    (eligible : g ∈ S.eligibleParents) {target mass : ℝ}
    (targetRange : 2 * (4 / (parentCount n : ℝ)) ≤ target ∧ target < 4 * (4 / (parentCount n : ℝ)))
    (massFloor : 3 / 32 ≤ S.physicalScale owner * mass) :
    total owner (H.cells g) < target / S.physicalScale owner ∧
      total owner (H.cells g) + target / S.physicalScale owner ≤ mass := by
  have qpos : (0 : ℝ) < parentCount n := Nat.cast_pos.mpr (size_bounds hn).2.1
  have uPos : (0 : ℝ) < 4 / (parentCount n : ℝ) := by positivity
  have budget : 5 * (4 / (parentCount n : ℝ)) ≤ 3 / 32 := by
    have hq : (256 : ℝ) ≤ parentCount n := by exact_mod_cast (size_bounds hn).1
    rw [← mul_div_assoc]
    apply (div_le_iff₀ qpos).mpr
    linarith only [hq]
  exact compactCouponParent_geometry (S.physicalScale_pos owner) uPos (S.eligible_cap owner g eligible)
    targetRange.1 targetRange.2 (budget.trans massFloor)

theorem coupon_count_geometry (hn : 2 ≤ n) (owner : Fin n) {target : ℝ}
    (targetHigh : target < 4 * (4 / (parentCount n : ℝ))) :
    let ℓ := (1 / (16 * (parentCount n : ℝ))) / S.physicalScale owner
    0 < ℓ ∧
      (∀ g ∈ S.eligibleParents, ℓ ≤ total owner (H.cells g)) ∧
      target / S.physicalScale owner + 2 * ℓ ≤ (touched : ℝ) * ℓ := by
  have qpos : 0 < parentCount n := (size_bounds hn).2.1
  have qposR : (0 : ℝ) < parentCount n := Nat.cast_pos.mpr qpos
  have positive := S.physicalScale_pos owner
  let u : ℝ := 1 / (16 * (parentCount n : ℝ))
  have bin : 0 < u := by unfold u; positivity
  change 0 < u / S.physicalScale owner ∧ _ ∧ _
  refine ⟨div_pos bin positive, ?_, ?_⟩
  · intro g eligible
    apply (div_le_iff₀ positive).mpr
    rw [mul_comm]
    simpa only [pricedRowValue, u, mul_comm] using S.eligible_scaled_lower owner eligible qpos
  · have cost : target + 2 * u ≤ (touched : ℝ) * u := by
      have hCost : (4 * (4 / (parentCount n : ℝ)) : ℝ) = 256 * u := by unfold u; ring
      rw [hCost] at targetHigh
      unfold touched
      push_cast
      linarith only [bin, targetHigh]
    simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right cost positive.le

theorem coupon_live_scaled_mass {m : ℕ} {v : Fin n → Valuation}
    (menu : CompactMenuRun H S m rounds) (R : menu.Run) (hn : 2 ≤ n)
    (valid : (compactTrainingTable H menu.samples).Valid v)
    (passes : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (parentCount n : ℝ)|) / 2 ≤ histogramTolerance / (n : ℝ))
    (live : Finset (Fin (parentCount n))) (subset : live ⊆ R.remaining)
    (deleted : (R.remaining \ live).card ≤ touched * n)
    (owner : Fin n) :
    3 / 32 ≤ S.physicalScale owner * total owner (live.toList.map H.cells).flatten := by
  have bounds := size_bounds hn
  have raw := menu.couponSubset_raw_mass S R hn bounds.2.1 basic.2.2.1 bounds.2.2.1
    bounds.2.2.2.1 passes live subset deleted owner
  have stockSound : Sound v (live.toList.map H.cells).flatten := by
    intro c hc i
    obtain ⟨parent, member, physical⟩ := List.mem_flatten.mp hc
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp member
    exact valid.1 g c physical i
  have sum := cells_collectFinset (byValue (v owner)) H.cells live
  simp_rw [show ∀ g, (byValue (v owner)).cells (H.cells g) = total owner (H.cells g) from
    fun g => cells_actual (valid.1 g) owner] at sum
  have conversion : total owner (live.toList.map H.cells).flatten / H.rowTotal owner =
      ∑ g ∈ live, H.numeric.raw owner g := by
    rw [← cells_actual stockSound, ← List.flatMap_def, sum, Finset.sum_div]
    rfl
  have reform : S.physicalScale owner * total owner (live.toList.map H.cells).flatten =
      S.market.scale owner * (total owner (live.toList.map H.cells).flatten / H.rowTotal owner) := by
    unfold CompactStock.physicalScale
    ring
  rw [reform, conversion]
  have mul := mul_le_mul (S.scaleBounds owner).1 raw (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (S.market.scale_pos owner).le
  norm_num at mul ⊢
  exact mul

end
end Cake.Cubic.CompactParameters
