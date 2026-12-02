import Cake.NearCubic.ExchangeSearch
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A common bounded statistic for disjoint pairs of normalized valuation rows.
Choose signs maximizing a finite energy, then take the median of the pair
midpoints. The midpoint construction retains half of the pairs on each weak
side and avoids the loss from finding a gap between consecutive scores. -/
namespace Cake.SingleLog.Balanced
open Finset
noncomputable section
open Classical

private def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

private def vector {u : ℕ} (z : Fin u → Fin u → ℝ) (s : Fin u → Bool) (j : Fin u) :=
  ∑ i, sign (s i) * z i j

private theorem flip_vector {u : ℕ} (z : Fin u → Fin u → ℝ) (s : Fin u → Bool) (b j : Fin u) :
    vector z (Function.update s b (!(s b))) j = vector z s j - 2 * sign (s b) * z b j := by
  classical
  let s' := Function.update s b (!(s b))
  have eq : ∑ i ∈ univ.erase b, sign (s' i) * z i j =
      ∑ i ∈ univ.erase b, sign (s i) * z i j := by
    apply sum_congr rfl
    intro i hi
    simp [s',Function.update_of_ne (ne_of_mem_erase hi)]
  change (∑ i, sign (s' i) * z i j) = (∑ i, sign (s i) * z i j) - _
  rw [←sum_erase_add univ (fun i => sign (s' i) * z i j) (mem_univ b),
      ←sum_erase_add univ (fun i => sign (s i) * z i j) (mem_univ b), eq]
  have neg : sign (s' b) = - sign (s b) := by
    dsimp [s']; rw [Function.update_self]; cases s b <;> norm_num [sign]
  rw [neg]; ring

private theorem signs_exist {u : ℕ} (z : Fin u → Fin u → ℝ)
    (unit : ∀ b, 1 ≤ ∑ j, (z b j)^2) :
    ∃ s : Fin u → Bool, ∀ b, 1 ≤ |∑ j, vector z s j * z b j| := by
  classical
  let energy (s : Fin u → Bool) := ∑ j, (vector z s j)^2
  obtain ⟨s, _, maximal⟩ := univ.exists_max_image energy univ_nonempty
  refine ⟨s, fun b => ?_⟩
  let s' := Function.update s b (!(s b))
  have bound := maximal s' (mem_univ _)
  have coord (j : Fin u) : (vector z s' j)^2 - (vector z s j)^2 =
      4 * ((z b j)^2 - sign (s b) * (vector z s j * z b j)) := by
    rw [show vector z s' j = _ from flip_vector z s b j]
    cases s b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> ring
  have sumEq := sum_congr (s₁ := univ) rfl (fun j _ => coord j)
  simp only [sum_sub_distrib, ←mul_sum] at sumEq
  change (∑ j, (vector z s' j)^2) ≤ ∑ j, (vector z s j)^2 at bound
  have signed : 1 ≤ sign (s b) * (∑ j, vector z s j * z b j) := by linarith [unit b]
  calc
    1 ≤ sign (s b) * (∑ j, vector z s j * z b j) := signed
    _ ≤ |sign (s b) * (∑ j, vector z s j * z b j)| := le_abs_self _
    _ = _ := by rw [abs_mul, abs_sign, one_mul]

/-- Coefficients with total absolute weight at most one detect every row's
disagreement by at least δ/u². The diagonal names one separating test per pair. -/
theorem common_projection {u : ℕ} (hu : 0 < u) (d : Fin u → Fin u → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (gap : ∀ i, δ ≤ |d i i|) :
    ∃ c : Fin u → ℝ, (∑ j, |c j|) ≤ 1 ∧
      ∀ i, δ / (u:ℝ)^2 ≤ |∑ j, c j * d i j| := by
  classical
  letI : NeZero u := ⟨hu.ne'⟩
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  choose idx _ maxIdx using fun b : Fin u => univ.exists_max_image (fun j => |d b j|) univ_nonempty
  let norm (b : Fin u) := |d b (idx b)|
  have maxNorm (b j : Fin u) : |d b j| ≤ norm b := maxIdx b j (mem_univ _)
  have large b : δ ≤ norm b := (gap b).trans (maxNorm b b)
  have normPos b : 0 < norm b := hδ.trans_le (large b)
  let z (b j : Fin u) := d b j / norm b
  have cap b j : |z b j| ≤ 1 := by
    dsimp only [z]; rw [abs_div, abs_of_pos (normPos b), div_le_one (normPos b)]
    exact maxNorm b j
  have unit b : 1 ≤ ∑ j, (z b j)^2 := by
    have one : |z b (idx b)| = 1 := by
      dsimp only [z]; rw [abs_div, abs_of_pos (normPos b)]
      exact div_self (normPos b).ne'
    have sq : (z b (idx b))^2 = 1 := by nlinarith [sq_abs (z b (idx b))]
    rw [←sq]
    exact single_le_sum (fun j _ => sq_nonneg (z b j)) (mem_univ _)
  obtain ⟨s, projected⟩ := signs_exist z unit
  let v := vector z s
  have vcap j : |v j| ≤ (u:ℝ) := calc
    _ ≤ ∑ b, |sign (s b) * z b j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin u, (1:ℝ) := by
      apply sum_le_sum; intro b _
      simpa only [abs_mul,abs_sign,one_mul] using cap b j
    _ = u := by simp
  refine ⟨fun j => v j / (u:ℝ)^2, ?_, fun i => ?_⟩
  · simp_rw [abs_div,abs_of_pos (sq_pos_of_pos hu')]
    rw [←sum_div,div_le_one (sq_pos_of_pos hu')]
    calc
      ∑ j, |v j| ≤ ∑ _ : Fin u, (u:ℝ) := sum_le_sum fun j _ => vcap j
      _ = _ := by simp [pow_two]
  · have restore j : d i j = norm i * z i j := by
      dsimp only [z]; field_simp [(normPos i).ne']
    have restoreSum : (∑ j, v j * d i j) = norm i * (∑ j, v j * z i j) := by
      rw [mul_sum]; apply sum_congr rfl; intro j _; rw [restore j]; ring
    have eq : (∑ j, v j / (u:ℝ)^2 * d i j) = (∑ j, v j * d i j) / (u:ℝ)^2 := by
      rw [sum_div]; apply sum_congr rfl; intro j _; ring
    rw [eq, abs_div, abs_of_pos (sq_pos_of_pos hu'), restoreSum, abs_mul, abs_of_pos (normPos i)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (large i).trans (le_mul_of_one_le_right (normPos i).le (projected i))


/-- The value of a linear combination of test indicators is the same linear
combination of the corresponding recorded readings. -/
def score {u : ℕ} (c reading : Fin u → ℝ) : ℝ := ∑ j, c j * reading j

/-- Covers both the actual function on the cake (indicator readings are zero
or one) and its integral for each normalized buyer (test values lie in [0,1]). -/
theorem score_bound {u : ℕ} (c reading : Fin u → ℝ) (budget : (∑ j, |c j|) ≤ 1)
    (bounded : ∀ j, |reading j| ≤ 1) : |score c reading| ≤ 1 := by
  calc
    |score c reading| ≤ ∑ j, |c j * reading j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |c j| := by
      apply sum_le_sum; intro j _
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (bounded j)
    _ ≤ 1 := budget

theorem midpoint_threshold {u : ℕ} (hu : 0 < u) (v : Fin u × Bool → ℝ)
    (bounded : ∀ x, |v x| ≤ 1) {g : ℝ} (separated : ∀ i, g ≤ |v (i,false) - v (i,true)|) :
    ∃ m : ℝ, |m| ≤ 1 ∧
      u ≤ 2*(univ.filter (fun x => v x ≤ m - g/2)).card ∧
      u ≤ 2*(univ.filter (fun x => m + g/2 ≤ v x)).card := by
  classical
  letI : NeZero u := ⟨hu.ne'⟩
  let mid (i : Fin u) := (v (i,false) + v (i,true))/2
  obtain ⟨pivot, _, lower, upper⟩ := NearCubic.Slots.median_exists univ mid univ_nonempty
  let low (i : Fin u) := (i, if v (i,false) ≤ v (i,true) then false else true)
  let high (i : Fin u) := (i, if v (i,false) ≤ v (i,true) then true else false)
  have margins i : v (low i) ≤ mid i - g/2 ∧ mid i + g/2 ≤ v (high i) := by
    have h := separated i
    by_cases order : v (i, false) ≤ v (i, true)
    · rw [abs_of_nonpos (sub_nonpos.mpr order)] at h
      simp only [low,high,if_pos order,mid]; constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge order))] at h
      simp only [low,high,if_neg order,mid]; constructor <;> linarith
  refine ⟨mid pivot, ?_, ?_, ?_⟩
  · have h₁ := abs_le.mp (bounded (pivot,false))
    have h₂ := abs_le.mp (bounded (pivot,true))
    apply abs_le.mpr; dsimp only [mid]; constructor <;> linarith
  · have mapLower : (univ.filter fun i => mid i ≤ mid pivot).card ≤
        (univ.filter fun x => v x ≤ mid pivot - g/2).card := by
      apply card_le_card_of_injOn low
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,(margins i).1.trans
          (sub_le_sub_right (mem_filter.mp hi).2 _)⟩
      · exact fun i _ j _ h => congrArg Prod.fst h
    simp only [card_univ,Fintype.card_fin] at lower
    omega
  · have mapUpper : (univ.filter fun i => mid pivot ≤ mid i).card ≤
        (univ.filter fun x => mid pivot + g/2 ≤ v x).card := by
      apply card_le_card_of_injOn high
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,(add_le_add_left (mem_filter.mp hi).2 _).trans (margins i).2⟩
      · exact fun i _ j _ h => congrArg Prod.fst h
    simp only [card_univ,Fintype.card_fin] at upper
    omega

/-- Given disjoint buyer pairs (indexed by pair and side) and one separating
recorded test for each pair, obtain a single bounded test and a balanced
threshold. Each side contains at least half the number of pairs, counted as
distinct buyers, and its distance from the threshold is at least δ/(2u²). -/
theorem balanced_statistic {u : ℕ} (hu : 0 < u) (reading : Fin u × Bool → Fin u → ℝ)
    (bounded : ∀ i j, |reading i j| ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (test : ∀ i, δ ≤ |reading (i,false) i - reading (i,true) i|) :
    ∃ (c : Fin u → ℝ) (m : ℝ), (∑ j, |c j|) ≤ 1 ∧ |m| ≤ 1 ∧
      u ≤ 2*(univ.filter (fun x => score c (reading x) ≤ m - δ / (u:ℝ)^2 / 2)).card ∧
      u ≤ 2*(univ.filter (fun x => m + δ / (u:ℝ)^2 / 2 ≤ score c (reading x))).card := by
  classical
  let d (i j : Fin u) := reading (i,false) j - reading (i,true) j
  obtain ⟨c,budget,projects⟩ := common_projection hu d hδ test
  have gap i : δ/(u:ℝ)^2 ≤ |score c (reading (i,false)) - score c (reading (i,true))| := by
    have h := projects i
    simpa only [d,mul_sub,sum_sub_distrib,score] using h
  obtain ⟨m,bound,lo,hi⟩ := midpoint_threshold hu (fun x => score c (reading x))
    (fun x => score_bound c _ budget (bounded x)) gap
  exact ⟨c,m,budget,bound,lo,hi⟩

end
end Cake.SingleLog.Balanced
