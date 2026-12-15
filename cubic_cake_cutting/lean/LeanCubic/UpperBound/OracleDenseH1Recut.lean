import LeanCubic.UpperBound.OracleDenseLoop
import LeanCubic.UpperBound.OracleDensePrelim
import LeanCubic.UpperBound.OracleDenseAuditG3
import LeanCubic.UpperBound.TrialDenseScale

/-!
# Appendices H.1 and H.2: the pooled recut and the grant-fragmentation invariant

A dense level-`j` call reads the grants of its stopped layouts in its incoming class readers, and
the genuine root reads the grants of its account in every open reader (`OracleDenseLoop.HeldBound`).
Without consolidation, the pieces of a title multiply by `128^3` per level. This module recuts the
grants of the private titles of a stopped layout, defines a fragmentation invariant that passes
from level `j + 1` to level `j`, and derives from it the audience readings and the root bound, with
explicit constants.

1. Absorption (Part 1). Above the cutoff, `128^H ≤ K^{1/25} / 2`, so `T_H ≤ K^{1/5}`
   (`scaleT_H_le_rpow`), `K^{9/5} ≤ A_{j-1}` (`rpow_45_le_budgetA`) and the joint block count
   `B_* = (2 T_H + 1)^{H + 1} ≤ K^{2/5}` (`blockCap_le`). The caps `O_j, R_j, E_j` grow by `128^4`
   per level, and `(K + 1) E_j ≤ A_{j-1} / 2` (`K_succ_mul_Ecap_le`). For the caps of
   `TrialDenseScale`, `k_mul_divSlotCap_le` and `k_mul_grantBreakCap_le`.
2. Classes (Part 2). Classes are read through reader maps (`reader_eq_iff`). Under the class-size
   invariant `ClassSizeInv` (every nonsingleton class has at least `d_H` rows), which holds at the
   root and passes to the child of `OracleDensePrelim` (`classSizeInv_child`), there are at most
   `2 T_H` nonsingleton classes (`nonsingleton_classes_card_le`). So refining a block map by the
   private classes of one more level multiplies its blocks by at most `2 T_H + 1`
   (`card_image_refineBlk_le_pow`). The public titles of a valid child have total degree at most
   `603 A_j` (`sum_pubTitles_deg_le`).
3. Runs (Part 3). `runCount X` is the least number of disjoint slots with union `X`. It is
   subadditive over disjoint unions, and `blockRuns blk g` counts the runs of `g` over the blocks of
   `blk`.
4. The recut (Part 4). `recutStoppedLayoutPriv` groups the private titles of the child partition
   into cells by class and joint block. In each cell it reads the old grants in the class reader,
   pools them into a shortest disjoint list and cuts consecutive quotas with `TK.recutSlotPool`.
   Public titles keep their grants. The recut keeps every block union and creates at most
   `blockRuns` extra pieces (`RecutPost.extra_le`).
5. The invariant (Part 5). `DenseGrantsFrag K j G rd blk g` splits the pieces of each title into
   ordinary and extra ones. It bounds the ordinary pieces per title and weighted by the audiences,
   the extra pieces in total, and the runs over the joint blocks. `denseGrantsFrag_recut` shows that
   one dense level preserves it. From it, `evalRecutLayoutScores_spec` reads every title in its
   incoming readers within `(Dcoef + 1) A_{j-1}` queries, `length_le_budgetA_of_frag` bounds every
   title's pieces by `A_{j-1}`, and `heldBound_of_denseOutFrag_root` gives `HeldBound` at the root
   for `C_w ≥ C_w_h1 = 2 Dcoef + 3`.
6. Glue (Part 6). `runOneLayoutLoop_shrink`: every child of a layout starts after fewer than `A_H`
   edges were lost. `recutStoppedLayoutPriv_spec`: on a stopped layout, the recut grants and the
   last child's held pieces cover the working slot, and every open reader sees in its child class
   measure exactly the old value of the title's grants. `recutCost_le_budget` bounds the recut by
   `3 A_{j-1}` queries, and `denseGrantsFrag_of_layout` assembles the invariant from a layout record.

What the invariant needs from the other stages, as hypotheses:
* The level's own pieces (bases, shell grants and settled reserve shares) give each title at most
  `P0 = 16` pieces, with at most `R0 K` runs over the joint blocks (`hPEruns` in
  `denseGrantsFrag_recut`). This requires the preliminary stage to cut in the joint block order of
  Appendix H.1. The current `OracleDensePrelim` cuts its bases and shell grants in the order of
  `Fin k`, which can give `Θ(k)` runs, so it does not meet this hypothesis.
* The children's returns satisfy the invariant at level `j + 1` for the refined joint partition,
  and the last scale satisfies it at level `H + 1` (`denseGrantsFrag_of_singlePass` shows when one
  pass does).
* At the root, the held chart has at most `divSlotCap K j₀` pieces.
-/

namespace LeanCubic.UpperBound.OracleDenseH1Recut

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Absorption lemmas -/

section Absorption

lemma k25_of_cutoff {K : ℕ} (hK : K_0_cutoff TK.C_star_trial ≤ K) : 25600 ^ 50 ≤ K :=
  le_trans TK.cutoff_25600_le_K_0_trial hK

lemma K_pos_of {K : ℕ} (hK : 25600 ^ 50 ≤ K) : (0 : ℝ) < K := by
  have : (0 : ℕ) < K := lt_of_lt_of_le (by positivity) hK
  exact_mod_cast this

lemma one_le_K_of {K : ℕ} (hK : 25600 ^ 50 ≤ K) : (1 : ℝ) ≤ K := by
  have : (1 : ℕ) ≤ K := le_trans (by norm_num) hK
  exact_mod_cast this

lemma one_le_levelsH (K : ℕ) : 1 ≤ GlobalComplexity.levelsH K := le_max_left _ _

/-- `128^H ≤ K^{1/25} / 2` above the cutoff. -/
lemma pow128_levelsH_le {K : ℕ} (hK : 25600 ^ 50 ≤ K) :
    (128 : ℝ) ^ GlobalComplexity.levelsH K ≤ (1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25) :=
  (GlobalComplexity.pow_levelsH_le (le_trans (by norm_num) hK)).trans (mul_log_two_mul_le_rpow hK)

/-- `H + 1 ≤ 128^H ≤ K^{1/25}`. -/
lemma levelsH_succ_le_rpow {K : ℕ} (hK : 25600 ^ 50 ≤ K) :
    ((GlobalComplexity.levelsH K + 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 25) := by
  have h1 : GlobalComplexity.levelsH K + 1 ≤ 128 ^ GlobalComplexity.levelsH K := by
    have h2 := Nat.lt_two_pow_self (n := GlobalComplexity.levelsH K)
    have h3 : 2 ^ GlobalComplexity.levelsH K ≤ 128 ^ GlobalComplexity.levelsH K :=
      Nat.pow_le_pow_left (by norm_num) _
    omega
  have h1r : ((GlobalComplexity.levelsH K + 1 : ℕ) : ℝ) ≤ (128 : ℝ) ^ GlobalComplexity.levelsH K := by
    exact_mod_cast h1
  have h0 : (0 : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 25) := by positivity
  linarith [pow128_levelsH_le hK]

/-- `T_H = 128^{5H} ≤ K^{1/5}`. -/
theorem scaleT_H_le_rpow {K : ℕ} (hK : 25600 ^ 50 ≤ K) :
    (GlobalComplexity.scaleT (GlobalComplexity.levelsH K) : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 5) := by
  have h := pow128_levelsH_le hK
  have hT : (GlobalComplexity.scaleT (GlobalComplexity.levelsH K) : ℝ) =
      ((128 : ℝ) ^ GlobalComplexity.levelsH K) ^ 5 := by
    unfold GlobalComplexity.scaleT; push_cast; rw [← pow_mul, mul_comm]
  rw [hT]
  have h5 : ((K : ℝ) ^ ((1 : ℝ) / 25)) ^ 5 = (K : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (K_pos_of hK).le]; norm_num
  have h0 : (0 : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 5) := by positivity
  calc ((128 : ℝ) ^ GlobalComplexity.levelsH K) ^ 5
      ≤ ((1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25)) ^ 5 := pow_le_pow_left₀ (by positivity) h 5
    _ = (1 / 32) * ((K : ℝ) ^ ((1 : ℝ) / 25)) ^ 5 := by ring
    _ ≤ (K : ℝ) ^ ((1 : ℝ) / 5) := by rw [h5]; linarith

lemma scaleT_mono {a b : ℕ} (h : a ≤ b) :
    (GlobalComplexity.scaleT a : ℝ) ≤ (GlobalComplexity.scaleT b : ℝ) := by
  unfold GlobalComplexity.scaleT
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)

lemma scaleT_pos_real (a : ℕ) : (0 : ℝ) < (GlobalComplexity.scaleT a : ℝ) := by
  exact_mod_cast GlobalComplexity.scaleT_pos a

/-- `K^{9/5} ≤ A_{j-1}` at every level `1 ≤ j ≤ H + 1`. -/
theorem rpow_45_le_budgetA {K j : ℕ} (hK : 25600 ^ 50 ≤ K) (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    (K : ℝ) ^ ((9 : ℝ) / 5) ≤ GlobalComplexity.budgetA K (j - 1) := by
  have hKp := K_pos_of hK
  have hT := scaleT_H_le_rpow hK
  have hmono := scaleT_mono (show j - 1 ≤ GlobalComplexity.levelsH K by omega)
  have hTp := scaleT_pos_real (j - 1)
  unfold GlobalComplexity.budgetA
  rw [le_div_iff₀ hTp]
  have hsplit : (K : ℝ) ^ (2 : ℕ) = (K : ℝ) ^ ((9 : ℝ) / 5) * (K : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_add hKp, ← Real.rpow_natCast]; norm_num
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (hmono.trans hT) (by positivity)

/-- `K ≤ A_{j-1}` at every level `1 ≤ j ≤ H + 1`. -/
lemma K_le_budgetA {K j : ℕ} (hK : 25600 ^ 50 ≤ K) (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    (K : ℝ) ≤ GlobalComplexity.budgetA K (j - 1) := by
  have h1 : (K : ℝ) ≤ (K : ℝ) ^ ((9 : ℝ) / 5) := by
    calc (K : ℝ) = (K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (K : ℝ) ^ ((9 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_K_of hK) (by norm_num)
  exact h1.trans (rpow_45_le_budgetA hK hj)

lemma budgetA_nonneg' (K j : ℕ) : 0 ≤ GlobalComplexity.budgetA K j := by
  unfold GlobalComplexity.budgetA; positivity

/-- `A_j = A_{j-1} / 128^5` for `j ≥ 1`. -/
lemma budgetA_succ_eq (K : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    GlobalComplexity.budgetA K j = GlobalComplexity.budgetA K (j - 1) / 128 ^ 5 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  unfold GlobalComplexity.budgetA
  rw [Nat.add_sub_cancel, GlobalComplexity.scaleT_succ]
  push_cast
  field_simp
  norm_num

/-- `A_H ⋅ T_H = K^2`, used to compare the deepest budget with shallower ones. -/
lemma budgetA_mul_pow (K a : ℕ) :
    GlobalComplexity.budgetA K a * (128 : ℝ) ^ (5 * a) = (K : ℝ) ^ 2 := by
  unfold GlobalComplexity.budgetA GlobalComplexity.scaleT
  push_cast
  field_simp

/-- The divided-slot cap is negligible: `2 k (D_j + 1) ≤ A_{j-1}`. -/
theorem k_mul_divSlotCap_le {K k j : ℕ} (hK : K_0_cutoff TK.C_star_trial ≤ K) (hkK : k ≤ K)
    (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    ((2 * k * (divSlotCap K j + 1) : ℕ) : ℝ) ≤ GlobalComplexity.budgetA K (j - 1) := by
  have h25 := k25_of_cutoff hK
  have hKp := K_pos_of h25
  set H := GlobalComplexity.levelsH K
  have hdiv : divSlotCap K j + 1 ≤ 128 ^ 2 * 128 ^ H := by
    unfold divSlotCap
    have hHH : H_levels K = H := rfl
    rw [hHH]
    have h1 : 100 ^ (H + 1 - j) ≤ 128 * 128 ^ H := by
      calc 100 ^ (H + 1 - j) ≤ 128 ^ (H + 1 - j) :=
            Nat.pow_le_pow_left (by norm_num) _
        _ ≤ 128 ^ (H + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 128 * 128 ^ H := by ring
    nlinarith [Nat.one_le_pow H 128 (by norm_num)]
  have hdivR : ((divSlotCap K j + 1 : ℕ) : ℝ) ≤ 128 ^ 2 * ((1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25)) := by
    have := pow128_levelsH_le h25
    have h' : ((divSlotCap K j + 1 : ℕ) : ℝ) ≤ 128 ^ 2 * (128 : ℝ) ^ H := by exact_mod_cast hdiv
    nlinarith
  have hkR : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hcast : ((2 * k * (divSlotCap K j + 1) : ℕ) : ℝ) =
      2 * (k : ℝ) * ((divSlotCap K j + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  have hbig : (32768 : ℝ) ≤ (K : ℝ) ^ ((19 : ℝ) / 25) := by
    have h1 : ((25600 : ℝ) ^ 50) ^ ((19 : ℝ) / 25) ≤ (K : ℝ) ^ ((19 : ℝ) / 25) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast h25) (by norm_num)
    have h2 : ((25600 : ℝ) ^ 50) ^ ((19 : ℝ) / 25) = (25600 : ℝ) ^ (38 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h1
    have h3 : (32768 : ℝ) ≤ (25600 : ℝ) ^ (38 : ℕ) := by norm_num
    linarith
  have hsplit : (K : ℝ) ^ ((9 : ℝ) / 5) = (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25) *
      (K : ℝ) ^ ((19 : ℝ) / 25) := by
    rw [mul_assoc, ← Real.rpow_add hKp]
    conv_lhs => rw [show (9 : ℝ) / 5 = 1 + (1 / 25 + 19 / 25) by norm_num]
    rw [Real.rpow_add hKp, Real.rpow_one]
  have hrpos : (0 : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 25) := by positivity
  refine le_trans ?_ (rpow_45_le_budgetA h25 hj)
  rw [hsplit]
  calc 2 * (k : ℝ) * ((divSlotCap K j + 1 : ℕ) : ℝ)
      ≤ 2 * (K : ℝ) * (128 ^ 2 * ((1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25))) := by
        apply mul_le_mul (by linarith) hdivR (by positivity) (by positivity)
    _ = (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25) * 16384 := by ring
    _ ≤ (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25) * (K : ℝ) ^ ((19 : ℝ) / 25) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Absorption
/-! ### The joint block count `B_* = (2 T_H + 1)^{H + 1} ≤ K^{2/5}` -/

section BlockCount

/-- Above the cutoff, `log (2K) ≥ 500`. -/
lemma log_two_mul_ge {K : ℕ} (hK : 25600 ^ 50 ≤ K) : 500 ≤ Real.log (2 * (K : ℝ)) := by
  have hKp := K_pos_of hK
  have hexp10 : Real.exp 10 ≤ 25600 := by
    have h1 := Real.exp_one_lt_d9
    have h : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    calc Real.exp 1 ^ 10 ≤ (2.7182818286 : ℝ) ^ 10 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 10
      _ ≤ 25600 := by norm_num
  have hlog25600 : 10 ≤ Real.log 25600 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact hexp10
  have hlogK : 500 ≤ Real.log (K : ℝ) := by
    have h1 : Real.log ((25600 : ℝ) ^ 50) ≤ Real.log K :=
      Real.log_le_log (by positivity) (by exact_mod_cast hK)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  rw [Real.log_mul (by norm_num) hKp.ne']
  linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

/-- **The joint partition is small.** Above the cutoff, the product over the `H + 1` levels of the
`2 T_H + 1` parts of one level's partition is at most `K^{2/5}`. -/
theorem blockCap_le {K : ℕ} (hK : 25600 ^ 50 ≤ K) :
    (((2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^
      (GlobalComplexity.levelsH K + 1) : ℕ) : ℝ) ≤ (K : ℝ) ^ ((2 : ℝ) / 5) := by
  set H := GlobalComplexity.levelsH K with hH
  have hKp := K_pos_of hK
  have hK2 : 2 ≤ K := le_trans (by norm_num) hK
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast one_le_levelsH K
  set a := Real.log 2 with ha
  have ha1 := Real.log_two_gt_d9
  have ha2 := Real.log_two_lt_d9
  set L := Real.log (2 * (K : ℝ)) with hL
  have hL500 := log_two_mul_ge hK
  have hLK : Real.log (K : ℝ) = L - a := by
    rw [hL, Real.log_mul (by norm_num) hKp.ne']; ring
  -- `s = √(L / 500) ≥ 1`
  set s := Real.sqrt (L / 500) with hs
  have hs1 : 1 ≤ s := by
    rw [hs, Real.one_le_sqrt, le_div_iff₀ (by norm_num)]; linarith
  have hs2 : s ^ 2 = L / 500 := Real.sq_sqrt (by positivity)
  have hLs : L = 500 * s ^ 2 := by rw [hs2]; ring
  -- `log L ≤ 9 log 2 + 2 s - 2`
  have hu1 : Real.log L ≤ 9 * a + 2 * s - 2 := by
    have h1 : Real.log L = Real.log 500 + 2 * Real.log s := by
      rw [hLs, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    have h2 : Real.log 500 ≤ 9 * a := by
      have h3 : Real.log 500 ≤ Real.log 512 := Real.log_le_log (by norm_num) (by norm_num)
      have h512 : Real.log 512 = 9 * a := by
        rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; push_cast; ring
      linarith
    have h3 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  -- `7 a H ≤ 7 a + log L`, from `128^H ≤ 128 L`
  have hHlog : 7 * a * (H : ℝ) ≤ 7 * a + Real.log L := by
    have h1 := GlobalComplexity.pow_levelsH_le hK2
    have h2 : Real.log ((128 : ℝ) ^ H) ≤ Real.log (128 * L) := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at h2
    have h128 : Real.log 128 = 7 * a := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; push_cast; ring
    rw [h128] at h2
    linarith
  -- `log (2 T_H + 1) ≤ 2 a + 35 a H`
  have hTpos : (0 : ℝ) < ((2 * GlobalComplexity.scaleT H + 1 : ℕ) : ℝ) := by positivity
  have hTlog : Real.log (2 * (GlobalComplexity.scaleT H : ℝ) + 1) ≤ 2 * a + 35 * a * H := by
    have h1 : ((2 * GlobalComplexity.scaleT H + 1 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ (35 * H) := by
      unfold GlobalComplexity.scaleT
      push_cast
      have h3 : (128 : ℝ) ^ (5 * H) = (2 : ℝ) ^ (35 * H) := by
        rw [show (128 : ℝ) = 2 ^ 7 by norm_num, ← pow_mul]; ring_nf
      rw [h3]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (35 * H) := one_le_pow₀ (by norm_num)
      linarith
    have h2 := Real.log_le_log hTpos h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h2
    push_cast at h2
    rw [← ha] at h2
    linarith
  -- reduce to logarithms
  have hcast : ((((2 * GlobalComplexity.scaleT H + 1) ^ (H + 1) : ℕ)) : ℝ) =
      ((2 * GlobalComplexity.scaleT H + 1 : ℕ) : ℝ) ^ (H + 1) := by push_cast; ring
  rw [hcast, ← Real.exp_log (pow_pos hTpos (H + 1)), Real.rpow_def_of_pos hKp]
  apply Real.exp_le_exp.mpr
  rw [Real.log_pow, hLK]
  push_cast
  -- numerical inequality in `y = a H` and `s`
  set y := a * (H : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyle : y ≤ 1.29864 + 2 / 7 * s := by nlinarith
  have hstep1 : ((H : ℝ) + 1) * Real.log (2 * (GlobalComplexity.scaleT H : ℝ) + 1) ≤
      ((H : ℝ) + 1) * (2 * a + 35 * a * H) :=
    mul_le_mul_of_nonneg_left hTlog (by positivity)
  have hstep2 : ((H : ℝ) + 1) * (2 * a + 35 * a * H) ≤ 37 * y + 2 * a + 50.5 * y ^ 2 := by
    have : 35 * a * (H : ℝ) ^ 2 ≤ 50.5 * (a * H) ^ 2 := by
      have hH2 : (0 : ℝ) ≤ a * (H : ℝ) ^ 2 := by positivity
      nlinarith
    rw [hy]; nlinarith
  have hy2 : y ^ 2 ≤ (1.29864 + 2 / 7 * s) ^ 2 := pow_le_pow_left₀ hy0 hyle 2
  have hfin : 37 * y + 2 * a + 50.5 * y ^ 2 ≤ (L - a) * (2 / 5) := by
    rw [hLs]; nlinarith
  linarith

end BlockCount

/-! ### The fragmentation caps and their recursions -/

section Caps

/-- Pieces that one level's own placements and settled reserve shares give a title. -/
def P0 : ℕ := 16

/-- Growth factor of the caps per level: `128^3` children per layout, with room to spare. -/
def Qm : ℕ := 128 ^ 4

/-- The joint block count `B_* = (2 T_H + 1)^{H + 1}` of Appendix H.1. -/
noncomputable def Bmax (K : ℕ) : ℕ :=
  (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (GlobalComplexity.levelsH K + 1)

/-- Number of levels below level `j`, down to the last scale `H + 1`. -/
noncomputable def depth (K j : ℕ) : ℕ := GlobalComplexity.levelsH K + 1 - j

/-- Runs that one level's own pieces may add: `O(1)` per joint block, and `O(m_H)` special pieces at
the last scale. -/
noncomputable def R0 (K : ℕ) : ℕ :=
  P0 * (Bmax K + GlobalComplexity.stockM K (GlobalComplexity.levelsH K) + 1)

/-- Cap on the ordinary pieces of one title at level `j`. -/
noncomputable def Ocap (K j : ℕ) : ℕ := (P0 + 1) * Qm ^ depth K j

/-- Cap on the runs of a layout's grants over the joint blocks at level `j`. -/
noncomputable def Rcap (K j : ℕ) : ℕ := R0 K * Qm ^ depth K j

/-- Cap on the extra pieces, i.e. those created by the pooled recuts at levels `j + 1, …, H + 1`. -/
noncomputable def Ecap (K j : ℕ) : ℕ := depth K j * R0 K * Qm ^ depth K j

/-- Constant of the degree-weighted ordinary piece count, `∑_l o_l w_l ≤ Dcoef A_{j-1}`. -/
noncomputable def Dcoef : ℝ := 11000

lemma depth_succ {K j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) :
    depth K j = depth K (j + 1) + 1 := by
  unfold depth; omega

lemma one_le_Qm_pow (d : ℕ) : 1 ≤ Qm ^ d := Nat.one_le_pow _ _ (by unfold Qm; norm_num)

lemma Ocap_step {K j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) :
    P0 + 128 ^ 3 * Ocap K (j + 1) ≤ Ocap K j := by
  unfold Ocap
  rw [depth_succ hj, pow_succ Qm]
  have := one_le_Qm_pow (depth K (j + 1))
  unfold P0 Qm at *
  nlinarith

lemma P0_succ_le_Ocap (K j : ℕ) : P0 + 1 ≤ Ocap K j := by
  unfold Ocap
  have := one_le_Qm_pow (depth K j)
  nlinarith

lemma Rcap_step {K j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) :
    R0 K + 128 ^ 3 * Rcap K (j + 1) ≤ Rcap K j := by
  unfold Rcap
  rw [depth_succ hj, pow_succ Qm]
  have := one_le_Qm_pow (depth K (j + 1))
  unfold Qm at *
  nlinarith [Nat.zero_le (R0 K)]

lemma R0_le_Rcap (K j : ℕ) : R0 K ≤ Rcap K j := by
  unfold Rcap
  have := one_le_Qm_pow (depth K j)
  nlinarith [Nat.zero_le (R0 K)]

lemma Ecap_step {K j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) :
    128 ^ 3 * (Ecap K (j + 1) + Rcap K (j + 1)) ≤ Ecap K j := by
  unfold Ecap Rcap
  rw [depth_succ hj, pow_succ Qm]
  have h0 := Nat.zero_le (depth K (j + 1) * R0 K * Qm ^ depth K (j + 1))
  have h1 := Nat.zero_le (R0 K * Qm ^ depth K (j + 1))
  unfold Qm at *
  nlinarith

lemma nat_mul_128_le_pow : ∀ d : ℕ, 1 ≤ d → d * 128 ≤ 128 ^ d
  | 0, h => absurd h (by norm_num)
  | 1, _ => by norm_num
  | d + 2, _ => by
      have ih := nat_mul_128_le_pow (d + 1) (by omega)
      rw [pow_succ]
      nlinarith

lemma stockM_le (K a : ℕ) :
    (GlobalComplexity.stockM K a : ℝ) ≤ (K : ℝ) / (GlobalComplexity.scaleT a : ℝ) + 1 := by
  have hT := GlobalComplexity.scaleT_pos a
  have hTr : (0 : ℝ) < (GlobalComplexity.scaleT a : ℝ) := by exact_mod_cast hT
  unfold GlobalComplexity.stockM
  have h1 : ((K + GlobalComplexity.scaleT a - 1) / GlobalComplexity.scaleT a : ℕ) * GlobalComplexity.scaleT a
      ≤ K + GlobalComplexity.scaleT a - 1 := Nat.div_mul_le_self _ _
  have h2 : ((((K + GlobalComplexity.scaleT a - 1) / GlobalComplexity.scaleT a : ℕ) : ℝ)) *
      (GlobalComplexity.scaleT a : ℝ) ≤ (K : ℝ) + (GlobalComplexity.scaleT a : ℝ) := by
    have h3 : K + GlobalComplexity.scaleT a - 1 ≤ K + GlobalComplexity.scaleT a := Nat.sub_le _ _
    exact_mod_cast h1.trans h3
  rw [div_add_one hTr.ne', le_div_iff₀ hTr]
  exact h2

/-- `A_b = A_a / 128^{5 (b - a)}` for `a ≤ b`. -/
lemma budgetA_eq_div (K : ℕ) {a b : ℕ} (hab : a ≤ b) :
    GlobalComplexity.budgetA K b = GlobalComplexity.budgetA K a / (128 : ℝ) ^ (5 * (b - a)) := by
  unfold GlobalComplexity.budgetA GlobalComplexity.scaleT
  have h : (128 : ℝ) ^ (5 * b) = (128 : ℝ) ^ (5 * a) * (128 : ℝ) ^ (5 * (b - a)) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [h, div_div]

/-- **Extra pieces are negligible.** `(K + 1) E_j ≤ A_{j-1} / 2` at every level. -/
theorem K_succ_mul_Ecap_le {K j : ℕ} (hK : 25600 ^ 50 ≤ K) (hj1 : 1 ≤ j)
    (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    ((K : ℝ) + 1) * (Ecap K j : ℝ) ≤ (1 / 2) * GlobalComplexity.budgetA K (j - 1) := by
  set H := GlobalComplexity.levelsH K with hH
  set d := depth K j with hd
  have hdH : d ≤ H := by rw [hd]; unfold depth; omega
  have hjd : j - 1 = H - d := by rw [hd]; unfold depth; omega
  have hKp := K_pos_of hK
  have hK1 := one_le_K_of hK
  -- `A_{j-1} 128^{5 (H - d)} = K^2`
  have hA := budgetA_mul_pow K (j - 1)
  rw [hjd] at hA ⊢
  have hP : (0 : ℝ) < (128 : ℝ) ^ (5 * (H - d)) := by positivity
  have hAeq : GlobalComplexity.budgetA K (H - d) = (K : ℝ) ^ 2 / (128 : ℝ) ^ (5 * (H - d)) := by
    rw [eq_div_iff hP.ne']; exact hA
  rw [hAeq]
  -- the pieces of `E_j`
  have hpow : (128 : ℝ) ^ (4 * d) * (128 : ℝ) ^ (5 * (H - d)) * (128 : ℝ) ^ d =
      (128 : ℝ) ^ (5 * H) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hQ : ((Qm ^ d : ℕ) : ℝ) = (128 : ℝ) ^ (4 * d) := by
    unfold Qm; rw [pow_mul]; push_cast; norm_num
  have hR0 : (R0 K : ℝ) ≤ 16 * ((Bmax K : ℝ) + 2) + 16 * ((K : ℝ) / (128 : ℝ) ^ (5 * H)) := by
    unfold R0 P0
    have hm := stockM_le K H
    have hT : (GlobalComplexity.scaleT H : ℝ) = (128 : ℝ) ^ (5 * H) := by
      unfold GlobalComplexity.scaleT; push_cast; rfl
    rw [hT] at hm
    push_cast
    linarith
  have hB : (Bmax K : ℝ) + 2 ≤ 3 * (K : ℝ) ^ ((2 : ℝ) / 5) := by
    have h1 := blockCap_le hK
    have h2 : (1 : ℝ) ≤ (K : ℝ) ^ ((2 : ℝ) / 5) := Real.one_le_rpow hK1 (by norm_num)
    unfold Bmax; linarith
  have hd25 : (d : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 25) := by
    have h1 := levelsH_succ_le_rpow hK
    have h2 : (d : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by exact_mod_cast (show d ≤ H + 1 by omega)
    linarith
  have hT5 : (128 : ℝ) ^ (5 * H) ≤ (K : ℝ) ^ ((1 : ℝ) / 5) := by
    have := scaleT_H_le_rpow hK
    unfold GlobalComplexity.scaleT at this; push_cast at this; exact this
  have hpd : (128 : ℝ) ^ (4 * d) * (128 : ℝ) ^ (5 * (H - d)) ≤ (128 : ℝ) ^ (5 * H) := by
    rw [← hpow]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  -- `d / 128^d ≤ 1 / 128`
  have hdd : (d : ℝ) * (128 : ℝ) ^ (5 * (H - d)) * (128 : ℝ) ^ (4 * d) * 128 ≤
      (128 : ℝ) ^ (5 * H) := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
    · have h1 := nat_mul_128_le_pow d hpos
      have h1r : (d : ℝ) * 128 ≤ (128 : ℝ) ^ d := by exact_mod_cast h1
      rw [← hpow]
      have hp0 : (0 : ℝ) ≤ (128 : ℝ) ^ (4 * d) * (128 : ℝ) ^ (5 * (H - d)) := by positivity
      nlinarith
  -- the main computation
  have hE : (Ecap K j : ℝ) = (d : ℝ) * (R0 K : ℝ) * (128 : ℝ) ^ (4 * d) := by
    unfold Ecap; rw [← hd]; push_cast; rw [← hQ]; push_cast; ring
  rw [hE]
  have hKK : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by linarith
  rw [mul_div_assoc', le_div_iff₀ hP]
  have hRnn : (0 : ℝ) ≤ (R0 K : ℝ) := Nat.cast_nonneg _
  -- split `R0` into its block part and its stock part
  have hsplit : ((K : ℝ) + 1) * ((d : ℝ) * (R0 K : ℝ) * (128 : ℝ) ^ (4 * d)) *
      (128 : ℝ) ^ (5 * (H - d)) ≤
      ((K : ℝ) + 1) * ((d : ℝ) * (16 * ((Bmax K : ℝ) + 2)) * ((128 : ℝ) ^ (4 * d) *
        (128 : ℝ) ^ (5 * (H - d)))) +
      16 * ((K : ℝ) + 1) * (K : ℝ) * ((d : ℝ) * (128 : ℝ) ^ (5 * (H - d)) * (128 : ℝ) ^ (4 * d) /
        (128 : ℝ) ^ (5 * H)) := by
    have hX : (0 : ℝ) ≤ ((K : ℝ) + 1) * (d : ℝ) * (128 : ℝ) ^ (4 * d) *
        (128 : ℝ) ^ (5 * (H - d)) := by positivity
    have h := mul_le_mul_of_nonneg_left hR0 hX
    have e : 16 * ((K : ℝ) + 1) * (K : ℝ) * ((d : ℝ) * (128 : ℝ) ^ (5 * (H - d)) *
        (128 : ℝ) ^ (4 * d) / (128 : ℝ) ^ (5 * H)) = ((K : ℝ) + 1) * (d : ℝ) *
        (128 : ℝ) ^ (4 * d) * (128 : ℝ) ^ (5 * (H - d)) *
        (16 * ((K : ℝ) / (128 : ℝ) ^ (5 * H))) := by ring
    rw [e]
    nlinarith
  refine hsplit.trans ?_
  -- first term: `≤ K^2 / 4`
  have hfirst : ((K : ℝ) + 1) * ((d : ℝ) * (16 * ((Bmax K : ℝ) + 2)) * ((128 : ℝ) ^ (4 * d) *
      (128 : ℝ) ^ (5 * (H - d)))) ≤ (1 / 4) * (K : ℝ) ^ 2 := by
    have hbig : (384 : ℝ) ≤ (K : ℝ) ^ ((9 : ℝ) / 25) := by
      have h1 : ((25600 : ℝ) ^ 50) ^ ((9 : ℝ) / 25) ≤ (K : ℝ) ^ ((9 : ℝ) / 25) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hK) (by norm_num)
      have h2 : ((25600 : ℝ) ^ 50) ^ ((9 : ℝ) / 25) = (25600 : ℝ) ^ (18 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h2] at h1
      have h3 : (384 : ℝ) ≤ (25600 : ℝ) ^ (18 : ℕ) := by norm_num
      linarith
    have hsq : (K : ℝ) ^ 2 = (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25) * (K : ℝ) ^ ((2 : ℝ) / 5) *
        (K : ℝ) ^ ((1 : ℝ) / 5) * (K : ℝ) ^ ((9 : ℝ) / 25) := by
      rw [mul_assoc, mul_assoc, mul_assoc, ← Real.rpow_add hKp, ← Real.rpow_add hKp,
        ← Real.rpow_add hKp]
      conv_rhs => rw [show (1 : ℝ) / 25 + (2 / 5 + (1 / 5 + 9 / 25)) = 1 by norm_num]
      rw [Real.rpow_one, sq]
    have e1 : 0 ≤ (K : ℝ) ^ ((1 : ℝ) / 25) := by positivity
    have e2 : 0 ≤ (K : ℝ) ^ ((2 : ℝ) / 5) := by positivity
    have e3 : 0 ≤ (K : ℝ) ^ ((1 : ℝ) / 5) := by positivity
    calc ((K : ℝ) + 1) * ((d : ℝ) * (16 * ((Bmax K : ℝ) + 2)) * ((128 : ℝ) ^ (4 * d) *
          (128 : ℝ) ^ (5 * (H - d))))
        ≤ (2 * (K : ℝ)) * ((K : ℝ) ^ ((1 : ℝ) / 25) * (16 * (3 * (K : ℝ) ^ ((2 : ℝ) / 5))) *
            (K : ℝ) ^ ((1 : ℝ) / 5)) := by
          apply mul_le_mul hKK _ (by positivity) (by positivity)
          apply mul_le_mul _ (hpd.trans hT5) (by positivity) (by positivity)
          exact mul_le_mul hd25 (by linarith) (by positivity) e1
      _ = 96 * ((K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25) * (K : ℝ) ^ ((2 : ℝ) / 5) *
            (K : ℝ) ^ ((1 : ℝ) / 5)) := by ring
      _ ≤ (1 / 4) * (K : ℝ) ^ 2 := by
          rw [hsq]
          have : 0 ≤ (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25) * (K : ℝ) ^ ((2 : ℝ) / 5) *
              (K : ℝ) ^ ((1 : ℝ) / 5) := by positivity
          nlinarith
  -- second term: `≤ K^2 / 4`
  have hsecond : 16 * ((K : ℝ) + 1) * (K : ℝ) * ((d : ℝ) * (128 : ℝ) ^ (5 * (H - d)) *
      (128 : ℝ) ^ (4 * d) / (128 : ℝ) ^ (5 * H)) ≤ (1 / 4) * (K : ℝ) ^ 2 := by
    have hT0 : (0 : ℝ) < (128 : ℝ) ^ (5 * H) := by positivity
    have hfrac : (d : ℝ) * (128 : ℝ) ^ (5 * (H - d)) * (128 : ℝ) ^ (4 * d) / (128 : ℝ) ^ (5 * H) ≤
        1 / 128 := by
      rw [div_le_iff₀ hT0]; linarith
    have hfrac0 : 0 ≤ (d : ℝ) * (128 : ℝ) ^ (5 * (H - d)) * (128 : ℝ) ^ (4 * d) /
        (128 : ℝ) ^ (5 * H) := by positivity
    have h16 : 0 ≤ 16 * ((K : ℝ) + 1) * (K : ℝ) := by positivity
    calc 16 * ((K : ℝ) + 1) * (K : ℝ) * ((d : ℝ) * (128 : ℝ) ^ (5 * (H - d)) *
          (128 : ℝ) ^ (4 * d) / (128 : ℝ) ^ (5 * H))
        ≤ 16 * ((K : ℝ) + 1) * (K : ℝ) * (1 / 128) := mul_le_mul_of_nonneg_left hfrac h16
      _ ≤ (1 / 4) * (K : ℝ) ^ 2 := by nlinarith
  linarith

/-- **Deleted edges are negligible.** At a dense level `j`, the `128^3` children carry at most
`O_{j+1}` ordinary pieces per title, and the `A_H` edges that may vanish before a child starts cost
at most `A_{j-1} / 128`. -/
theorem Ocap_mul_budgetA_H_le {K j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ GlobalComplexity.levelsH K) :
    (128 ^ 3 * (Ocap K (j + 1) : ℝ)) * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) ≤
      (1 / 128) * GlobalComplexity.budgetA K (j - 1) := by
  set H := GlobalComplexity.levelsH K
  set d := depth K j with hd
  have hd1 : 1 ≤ d := by rw [hd]; unfold depth; omega
  have hds : depth K (j + 1) = d - 1 := by rw [hd]; unfold depth; omega
  have hjH : j - 1 ≤ H := by omega
  rw [budgetA_eq_div K hjH]
  have hexp : 5 * (H - (j - 1)) = 5 * d := by rw [hd]; unfold depth; omega
  rw [hexp]
  have hA := budgetA_nonneg' K (j - 1)
  have hQ : ((Ocap K (j + 1) : ℕ) : ℝ) = 17 * (128 : ℝ) ^ (4 * (d - 1)) := by
    unfold Ocap Qm P0; rw [hds, pow_mul]; push_cast; norm_num
  rw [hQ]
  have hP : (0 : ℝ) < (128 : ℝ) ^ (5 * d) := by positivity
  rw [mul_div_assoc', div_le_iff₀ hP]
  have hpow : (128 : ℝ) ^ 3 * (128 : ℝ) ^ (4 * (d - 1)) * 128 * (128 : ℝ) ^ d =
      (128 : ℝ) ^ (5 * d) := by
    rw [show (128 : ℝ) ^ 3 * (128 : ℝ) ^ (4 * (d - 1)) * 128 * (128 : ℝ) ^ d =
      (128 : ℝ) ^ (3 + 4 * (d - 1) + 1 + d) by rw [pow_add, pow_add, pow_add, pow_one]]
    congr 1; omega
  have h17 : (17 : ℝ) ≤ (128 : ℝ) ^ d := by
    calc (17 : ℝ) ≤ 128 := by norm_num
      _ = (128 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (128 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
  have hX : (0 : ℝ) ≤ (128 : ℝ) ^ 3 * (128 : ℝ) ^ (4 * (d - 1)) * 128 *
      GlobalComplexity.budgetA K (j - 1) := by positivity
  calc 128 ^ 3 * (17 * (128 : ℝ) ^ (4 * (d - 1))) * GlobalComplexity.budgetA K (j - 1)
      = (1 / 128) * (17 * ((128 : ℝ) ^ 3 * (128 : ℝ) ^ (4 * (d - 1)) * 128 *
          GlobalComplexity.budgetA K (j - 1))) := by ring
    _ ≤ (1 / 128) * ((128 : ℝ) ^ d * ((128 : ℝ) ^ 3 * (128 : ℝ) ^ (4 * (d - 1)) * 128 *
          GlobalComplexity.budgetA K (j - 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right h17 hX
    _ = 1 / 128 * GlobalComplexity.budgetA K (j - 1) * (128 : ℝ) ^ (5 * d) := by
        rw [← hpow]; ring

end Caps
/-! ## Part 2: Classes, private titles and public titles

Classes are described through the reader map `rd : Fin k → Fin n` (row `a` reads through `rd a`).
Under `EnclosedLevelInput.Valid`, two rows share a reader exactly when they share a class
(`reader_eq_iff`), and readers are what a layout's steps keep (`ChildStep.Feeds`). -/

section Classes

variable {n k : ℕ}

/-- Reader `r` serves at least two rows, i.e. its class is not a singleton. -/
def IsNS (rd : Fin k → Fin n) (r : Fin n) : Prop :=
  ∃ a b, a ≠ b ∧ rd a = r ∧ rd b = r

/-- Title `l` is private: it has open readers, and all of them read through one nonsingleton
class. -/
def IsPrivT (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) (l : Fin k) : Prop :=
  (G.readers l).Nonempty ∧ ∃ r, IsNS rd r ∧ ∀ a ∈ G.readers l, rd a = r

open Classical in
/-- The private titles of a partition, `⋃_c PrivTitles_c`. -/
noncomputable def PrivTitles (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) :
    Finset (Fin k) :=
  Finset.univ.filter (IsPrivT G rd)

open Classical in
/-- The public titles of a partition. -/
noncomputable def PubTitles (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) :
    Finset (Fin k) :=
  Finset.univ.filter fun l => ¬ IsPrivT G rd l

open Classical in
/-- The private class of a title (`none` for a public title). -/
noncomputable def prv (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) (l : Fin k) :
    Option (Fin n) :=
  if h : IsPrivT G rd l then some (rd ((G.readers l).min' h.1)) else none

open Classical in
/-- Audience weight of a title: one class reader for a private title, else its degree plus one. -/
noncomputable def wt (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) (l : Fin k) : ℕ :=
  if IsPrivT G rd l then 1 else G.titleDeg l + 1

variable {G : BipOpenGraph (Fin k) (Fin k)} {rd rd' : Fin k → Fin n} {l : Fin k}

lemma mem_PrivTitles : l ∈ PrivTitles G rd ↔ IsPrivT G rd l := by
  classical
  simp [PrivTitles]

lemma mem_PubTitles : l ∈ PubTitles G rd ↔ ¬ IsPrivT G rd l := by
  classical
  simp [PubTitles]

lemma prv_of_priv (h : IsPrivT G rd l) {a : Fin k} (ha : a ∈ G.readers l) :
    prv G rd l = some (rd a) := by
  classical
  unfold prv
  rw [dite_eq_left h]
  obtain ⟨-, r, -, hr⟩ := h
  rw [hr _ (Finset.min'_mem _ _), hr a ha]

lemma prv_of_not_priv (h : ¬ IsPrivT G rd l) : prv G rd l = none := by
  classical
  unfold prv
  exact dite_eq_right h

lemma prv_eq_some {r : Fin n} (h : prv G rd l = some r) :
    IsPrivT G rd l ∧ ∀ a ∈ G.readers l, rd a = r := by
  classical
  by_cases hp : IsPrivT G rd l
  · refine ⟨hp, fun a ha => ?_⟩
    rw [prv_of_priv hp ha] at h
    exact Option.some.inj h
  · rw [prv_of_not_priv hp] at h
    exact absurd h (by simp)

lemma isNS_of_prv {r : Fin n} (h : prv G rd l = some r) : IsNS rd r := by
  obtain ⟨⟨⟨a, ha⟩, r', hr', hall⟩, hall'⟩ := prv_eq_some h
  rw [← hall' a ha, hall a ha]
  exact hr'

lemma prv_ne_none_iff : prv G rd l ≠ none ↔ IsPrivT G rd l := by
  constructor
  · intro h
    by_contra hp
    exact h (prv_of_not_priv hp)
  · intro hp
    obtain ⟨a, ha⟩ := hp.1
    rw [prv_of_priv hp ha]
    simp

lemma wt_le_deg (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) (l : Fin k) :
    wt G rd l ≤ G.titleDeg l + 1 := by
  classical
  unfold wt
  split_ifs <;> omega

lemma one_le_wt (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) (l : Fin k) :
    1 ≤ wt G rd l := by
  classical
  unfold wt
  split_ifs <;> omega

lemma wt_of_not_priv (h : ¬ IsPrivT G rd l) : wt G rd l = G.titleDeg l + 1 := by
  classical
  unfold wt
  rw [ite_eq_right h]

/-- A title's class readers never exceed its weight. -/
lemma card_image_readers_le_wt (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n)
    (l : Fin k) : ((G.readers l).image rd).card ≤ wt G rd l := by
  classical
  by_cases hp : IsPrivT G rd l
  · have h1 : ((G.readers l).image rd).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      obtain ⟨-, r, -, hr⟩ := hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rw [hr a ha, hr b hb]
    unfold wt; rw [ite_eq_left hp]; exact h1
  · rw [wt_of_not_priv hp]
    exact Finset.card_image_le.trans (Nat.le_succ _)

/-- A coarser partition keeps private titles private. -/
lemma isPrivT_of_coarse (hco : ∀ a b, rd a = rd b → rd' a = rd' b) (h : IsPrivT G rd l) :
    IsPrivT G rd' l := by
  obtain ⟨⟨a₀, ha₀⟩, r, ⟨x, y, hxy, hx, hy⟩, hall⟩ := h
  refine ⟨⟨a₀, ha₀⟩, rd' a₀, ⟨x, y, hxy, ?_, ?_⟩, fun a ha => hco a a₀ ?_⟩
  · exact hco x a₀ (by rw [hx, hall a₀ ha₀])
  · exact hco y a₀ (by rw [hy, hall a₀ ha₀])
  · rw [hall a ha, hall a₀ ha₀]

/-- An injective reader map has no nonsingleton class. -/
lemma not_isNS_of_injective (hinj : Function.Injective rd) (r : Fin n) : ¬ IsNS rd r := by
  rintro ⟨a, b, hab, ha, hb⟩
  exact hab (hinj (ha.trans hb.symm))

lemma not_isPrivT_of_injective (hinj : Function.Injective rd) : ¬ IsPrivT G rd l := by
  rintro ⟨-, r, hr, -⟩
  exact not_isNS_of_injective hinj r hr

end Classes

/-! ### The weights of a valid entrance -/

section Weights

variable {n K k : ℕ}

/-- Two rows of a valid entrance share a reader exactly when they share a class. -/
lemma reader_eq_iff {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
    (hinp : inp.Valid j₀ V) {a b : Fin k} : inp.reader a = inp.reader b ↔ inp.cls a = inp.cls b := by
  constructor
  · intro h
    have h1 : inp.clsRep (inp.cls a) = inp.clsRep (inp.cls b) := inp.buyers.injective h
    have h2 := congrArg inp.cls h1
    rwa [hinp.rep_cls, hinp.rep_cls] at h2
  · intro h
    simp [EnclosedLevelInput.reader, h]

/-- A public title has at most one open reader outside the active incidences. -/
lemma titleDeg_le_of_not_priv {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V) {l : Fin k}
    (hl : ¬ IsPrivT inp.G inp.reader l) :
    inp.G.titleDeg l ≤ 1 + (inp.activeEdges.filter fun e => e.2 = l).card := by
  classical
  by_cases hpub : inp.IsPrivateTitle l
  · -- all readers share one class, which must be a singleton
    have hle : inp.G.titleDeg l ≤ 1 := by
      unfold BipOpenGraph.titleDeg
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      by_contra hxy
      apply hl
      refine ⟨⟨x, hx⟩, inp.reader x, ⟨x, y, hxy, rfl, ?_⟩, fun a ha => ?_⟩
      · exact (reader_eq_iff hinp).mpr
          (hpub y x (inp.G.mem_readers.mp hy) (inp.G.mem_readers.mp hx))
      · exact (reader_eq_iff hinp).mpr
          (hpub a x (inp.G.mem_readers.mp ha) (inp.G.mem_readers.mp hx))
    omega
  · have h2 : inp.G.titleDeg l ≤ (inp.activeEdges.filter fun e => e.2 = l).card := by
      unfold BipOpenGraph.titleDeg
      refine Finset.card_le_card_of_injOn (fun i => (i, l)) (fun i hi => ?_) ?_
      · have hil := (inp.G.mem_readers).mp (Finset.mem_coe.mp hi)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, rfl⟩)
        unfold EnclosedLevelInput.activeEdges
        exact Finset.mem_filter.mpr ⟨hil, hpub⟩
      · intro x _ y _ hxy
        exact (Prod.mk.inj hxy).1
    omega

/-- The weights of a valid entrance sum to at most `2 k` plus its active incidences. -/
theorem sum_wt_le {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
    (hinp : inp.Valid j₀ V) :
    ∑ l, wt inp.G inp.reader l ≤ 2 * k + inp.activeEdges.card := by
  classical
  have hfib : inp.activeEdges.card =
      ∑ l : Fin k, (inp.activeEdges.filter fun e => e.2 = l).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hl : ∀ l : Fin k, wt inp.G inp.reader l ≤
      2 + (inp.activeEdges.filter fun e => e.2 = l).card := by
    intro l
    by_cases hp : IsPrivT inp.G inp.reader l
    · unfold wt; rw [ite_eq_left hp]; omega
    · rw [wt_of_not_priv hp]
      have := titleDeg_le_of_not_priv hinp hp
      omega
  calc ∑ l, wt inp.G inp.reader l
      ≤ ∑ l : Fin k, (2 + (inp.activeEdges.filter fun e => e.2 = l).card) :=
        Finset.sum_le_sum fun l _ => hl l
    _ = 2 * k + inp.activeEdges.card := by
        rw [Finset.sum_add_distrib, hfib]; simp [mul_comm]

/-- In budget units: `∑_l w_l ≤ 603 A_{j-1}`. -/
theorem sum_wt_le_budget {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
    (hinp : inp.Valid j₀ V) :
    ((∑ l, wt inp.G inp.reader l : ℕ) : ℝ) ≤ 603 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have h1 := sum_wt_le hinp
  have h25 := k25_of_cutoff hinp.K_cutoff
  have hK := K_le_budgetA (j := inp.j) h25 hinp.j_le
  have hk : (k : ℝ) ≤ K := by exact_mod_cast hinp.k_le
  have haud := hinp.audience
  unfold C_aud at haud
  have h1r : ((∑ l, wt inp.G inp.reader l : ℕ) : ℝ) ≤ 2 * (k : ℝ) + (inp.activeEdges.card : ℝ) := by
    exact_mod_cast h1
  linarith

/-- **The public titles of a child partition have small total degree.** For a valid child entrance
on the same graph, `∑_{l public} (deg l + 1) ≤ 603 A_j`. (Appendix H.2: a title that stays
visible to the parent is public in the child's partition.) -/
theorem sum_pubTitles_deg_le {V : Fin n → CakeValuation} {j₀ : ℕ}
    {child : EnclosedLevelInput n K k} (hchild : child.Valid j₀ V) :
    ((∑ l ∈ PubTitles child.G child.reader, (child.G.titleDeg l + 1) : ℕ) : ℝ) ≤
      603 * GlobalComplexity.budgetA K (child.j - 1) := by
  refine le_trans ?_ (sum_wt_le_budget hchild)
  have h : ∑ l ∈ PubTitles child.G child.reader, (child.G.titleDeg l + 1) ≤
      ∑ l, wt child.G child.reader l := by
    calc ∑ l ∈ PubTitles child.G child.reader, (child.G.titleDeg l + 1)
        = ∑ l ∈ PubTitles child.G child.reader, wt child.G child.reader l :=
          Finset.sum_congr rfl fun l hl => (wt_of_not_priv (mem_PubTitles.mp hl)).symm
      _ ≤ ∑ l, wt child.G child.reader l :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  exact_mod_cast h

end Weights
/-! ### Nonsingleton classes are large, so there are few of them -/

section ClassSize

variable {n K k : ℕ}

/-- Size invariant on a reader map: every nonsingleton class has at least `D` rows. -/
def RdSizeInv (D : ℕ) (rd : Fin k → Fin n) : Prop :=
  ∀ r, IsNS rd r → D ≤ (Finset.univ.filter fun a => rd a = r).card

/-- **Class-size invariant of Appendix H.1.** Every nonsingleton class of `inp` contains at least
`d_H` buyers. (Classes are read through `inp.reader`; under `EnclosedLevelInput.Valid` two rows
share a reader exactly when they share a class, by `reader_eq_iff`.) -/
def ClassSizeInv (K : ℕ) (inp : EnclosedLevelInput n K k) : Prop :=
  RdSizeInv (GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K)) inp.reader

/-- At the genuine root every row reads its own measure, so there is no nonsingleton class. -/
theorem classSizeInv_root {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
    (hinp : inp.Valid j₀ V) (hj : inp.j = j₀) : ClassSizeInv K inp := by
  intro r hr
  exfalso
  refine not_isNS_of_injective (rd := inp.reader) ?_ r hr
  intro a b h
  rw [hinp.root_reader hj a, hinp.root_reader hj b] at h
  exact inp.buyers.injective h

/-- The invariant depends only on the readers, so it passes along a layout's list of children,
which keep their readers (`ChildStep.Feeds`), and across `OracleDenseLoop.nextInput`. -/
lemma classSizeInv_of_reader_eq {inp inp' : EnclosedLevelInput n K k}
    (h : ∀ a, inp'.reader a = inp.reader a) (hcs : ClassSizeInv K inp) : ClassSizeInv K inp' := by
  have : inp'.reader = inp.reader := funext h
  unfold ClassSizeInv; rw [this]; exact hcs

lemma classSizeInv_nextInput {inp : EnclosedLevelInput n K k} (hcs : ClassSizeInv K inp)
    (tail : CakeSlot) (G' : BipOpenGraph (Fin k) (Fin k)) (M' : Fin k ≃ Fin k)
    (newA : Fin k → Fin k → ℝ) (vW' : ℝ) :
    ClassSizeInv K (OracleDenseLoop.nextInput inp tail G' M' newA vW') :=
  classSizeInv_of_reader_eq (fun _ => rfl) hcs

lemma cutoffD_anti (K : ℕ) {a b : ℕ} (h : a ≤ b) :
    GlobalComplexity.cutoffD K b ≤ GlobalComplexity.cutoffD K a := by
  unfold GlobalComplexity.cutoffD
  refine Nat.div_le_div_left ?_ (GlobalComplexity.scaleT_pos a)
  unfold GlobalComplexity.scaleT
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

open Classical OracleDensePrelim in
/-- A link between two distinct rows already reaches `d_H` rows of the link graph. -/
lemma le_card_reach_of_link {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hcs : ClassSizeInv K inp) {u v : Fin k}
    (huv : u ≠ v) (hl : Link inp u v) :
    GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K) ≤
      (Finset.univ.filter fun z => (linkGraph inp).Reachable u z).card := by
  classical
  rcases hl with hcls | ⟨⟨i, hreach, hθ⟩, -⟩
  · -- `u` and `v` share an incoming class, which is nonsingleton
    have hNS : IsNS inp.reader (inp.reader u) :=
      ⟨u, v, huv, rfl, ((reader_eq_iff hinp).mpr hcls).symm⟩
    refine (hcs _ hNS).trans (Finset.card_le_card fun z hz => ?_)
    have hz' := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, reachable_of_link inp (Or.inl ?_)⟩
    exact ((reader_eq_iff hinp).mp hz').symm
  · -- `u` reaches a heavy buyer `i`; all readers of a heavy title of `i` are linked to `u`
    have hne : (GlobalComplexity.heavyNbrs inp.G (dLev inp) i).Nonempty := by
      rw [← Finset.card_pos]
      exact lt_of_le_of_lt (Nat.zero_le _) hθ
    obtain ⟨l, hl⟩ := hne
    obtain ⟨hil, hheavy⟩ := GlobalComplexity.mem_heavyNbrs.mp hl
    have hD : GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K) ≤ inp.G.titleDeg l :=
      (cutoffD_anti K hdense).trans hheavy
    refine hD.trans (Finset.card_le_card fun z hz => ?_)
    have hzl : (z, l) ∈ inp.G.edges := inp.G.mem_readers.mp hz
    have hil' : (GlobalComplexity.heavyGraph inp.G (dLev inp)).Adj (Sum.inl i) (Sum.inr l) :=
      GlobalComplexity.heavyGraph_adj_inl_inr.mpr ⟨hil, hheavy⟩
    have hzl' : (GlobalComplexity.heavyGraph inp.G (dLev inp)).Adj (Sum.inl z) (Sum.inr l) :=
      GlobalComplexity.heavyGraph_adj_inl_inr.mpr ⟨hzl, hheavy⟩
    have hR : (GlobalComplexity.heavyGraph inp.G (dLev inp)).Reachable (Sum.inl u) (Sum.inl z) :=
      hreach.trans (hil'.reachable.trans hzl'.reachable.symm)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, reachable_of_link inp (Or.inr ⟨?_, hR⟩)⟩
    exact ⟨i, hreach, hθ⟩

open OracleDensePrelim in
/-- **The class-size invariant passes to the child of the preliminary stage.** A nonsingleton
class of the child is a component of the link graph with a link between two distinct rows. Such a
link is a shared incoming class, which has at least `d_H` rows, or a retained heavy component,
whose heavy titles have at least `d_j ≥ d_H` open readers, all linked to it. -/
theorem classSizeInv_child {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hcs : ClassSizeInv K inp)
    (sv : Fin k → ℝ) (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (p : Fin k → ℝ)
    (Wa : CakeSlot) (vWa : ℝ) :
    ClassSizeInv K (childInput inp sv A M p Wa vWa) := by
  classical
  have hrep := hinp.rep_cls
  intro r ⟨a, b, hab, ha, hb⟩
  rw [child_reader] at ha hb
  have hroot : root inp a = root inp b := inp.buyers.injective (ha.trans hb.symm)
  have hreach : (linkGraph inp).Reachable a b :=
    (root_reach hrep a).trans (hroot ▸ (root_reach hrep b).symm)
  -- the first edge of a walk from `a` to `b`
  obtain ⟨x, hax⟩ : ∃ x, (linkGraph inp).Adj a x := by
    obtain ⟨w⟩ := hreach
    cases w with
    | nil => exact absurd rfl hab
    | cons h _ => exact ⟨_, h⟩
  have hcomp : (Finset.univ.filter fun z => (linkGraph inp).Reachable a z) ⊆
      Finset.univ.filter fun z => (childInput inp sv A M p Wa vWa).reader z = r := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [child_reader, ← root_eq_of_reach hrep hz', ha]
  refine le_trans ?_ (Finset.card_le_card hcomp)
  obtain ⟨hax_ne, hlink | hlink⟩ := (SimpleGraph.fromRel_adj _ a x).mp hax
  · exact le_card_reach_of_link hinp hdense hcs hax_ne hlink
  · refine (le_card_reach_of_link hinp hdense hcs (Ne.symm hax_ne) hlink).trans
      (Finset.card_le_card fun z hz => ?_)
    have hz' := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax.reachable.trans hz'⟩

open OracleDensePrelim in
/-- The child partition of the preliminary stage is coarser than the incoming one. -/
lemma prelim_child_coarse {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V) (sv : Fin k → ℝ)
    (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (p : Fin k → ℝ) (Wa : CakeSlot) (vWa : ℝ)
    {a b : Fin k} (h : inp.reader a = inp.reader b) :
    (childInput inp sv A M p Wa vWa).reader a = (childInput inp sv A M p Wa vWa).reader b := by
  rw [child_reader, child_reader,
    root_eq_of_reach hinp.rep_cls (reachable_of_link inp (Or.inl ((reader_eq_iff hinp).mp h)))]

open Classical in
/-- **Few nonsingleton classes.** Under the class-size invariant there are at most `2 T_H`
nonsingleton classes. -/
theorem nonsingleton_classes_card_le {rd : Fin k → Fin n}
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hkK : k ≤ K)
    (hcs : RdSizeInv (GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K)) rd) :
    (Finset.univ.filter (IsNS rd)).card ≤ 2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) := by
  classical
  set H := GlobalComplexity.levelsH K
  set T := GlobalComplexity.scaleT H
  set D := GlobalComplexity.cutoffD K H
  set NS := Finset.univ.filter (IsNS rd)
  have h25 := k25_of_cutoff hK
  have hTK : T ≤ K := by
    have h1 := scaleT_H_le_rpow h25
    have h2 : (K : ℝ) ^ ((1 : ℝ) / 5) ≤ (K : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_K_of h25) (by norm_num)
    rw [Real.rpow_one] at h2
    exact_mod_cast h1.trans h2
  have hTpos : 0 < T := GlobalComplexity.scaleT_pos H
  have hD1 : 1 ≤ D := (Nat.le_div_iff_mul_le hTpos).mpr (by omega)
  have hlt : K < T * (D + 1) := Nat.lt_mul_div_succ K hTpos
  have hfib : k = ∑ r : Fin n, (Finset.univ.filter fun a => rd a = r).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := rd) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa using this
  have hsum : NS.card * D ≤ k := by
    calc NS.card * D = ∑ _r ∈ NS, D := by simp
      _ ≤ ∑ r ∈ NS, (Finset.univ.filter fun a => rd a = r).card :=
          Finset.sum_le_sum fun r hr => hcs r (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : Fin n, (Finset.univ.filter fun a => rd a = r).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = k := hfib.symm
  by_contra hgt
  push Not at hgt
  have h1 : 2 * T * D < NS.card * D := Nat.mul_lt_mul_of_pos_right hgt hD1
  nlinarith

/-- Refine a block map by the private classes of a partition (public titles form one more part). -/
noncomputable def refineBlk {β : Type*} (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n)
    (blk : Fin k → β) (l : Fin k) : β × Option (Fin n) :=
  (blk l, prv G rd l)

open Classical in
/-- Refining multiplies the number of blocks by at most the number of parts. -/
lemma card_image_refineBlk_le {β : Type*} [DecidableEq β] (G : BipOpenGraph (Fin k) (Fin k))
    (rd : Fin k → Fin n) (blk : Fin k → β) :
    (Finset.univ.image (refineBlk G rd blk)).card ≤
      (Finset.univ.image blk).card * ((Finset.univ.filter (IsNS rd)).card + 1) := by
  classical
  have hsub : Finset.univ.image (refineBlk G rd blk) ⊆
      (Finset.univ.image blk) ×ˢ insert none ((Finset.univ.filter (IsNS rd)).image some) := by
    intro x hx
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    simp only [refineBlk]
    rcases h : prv G rd l with _ | r
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isNS_of_prv h⟩, rfl⟩)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  refine Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans ?_)
  exact Nat.succ_le_succ Finset.card_image_le

open Classical in
/-- **The joint partition stays below `B_*`.** One more level of refinement under the class-size
invariant multiplies the number of blocks by at most `2 T_H + 1`. -/
theorem card_image_refineBlk_le_pow {β : Type*} [DecidableEq β] {rd : Fin k → Fin n}
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hkK : k ≤ K)
    (hcs : RdSizeInv (GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K)) rd)
    (G : BipOpenGraph (Fin k) (Fin k)) (blk : Fin k → β) {a : ℕ}
    (hblk : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ a) :
    (Finset.univ.image (refineBlk G rd blk)).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (a + 1) := by
  refine (card_image_refineBlk_le G rd blk).trans ?_
  rw [pow_succ]
  exact Nat.mul_le_mul hblk (by have := nonsingleton_classes_card_le hK hkK hcs; omega)

lemma pow_le_Bmax {K a : ℕ} (ha : a ≤ GlobalComplexity.levelsH K + 1) :
    (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ a ≤ Bmax K :=
  Nat.pow_le_pow_right (by omega) ha

end ClassSize
/-! ## Part 3: Runs of slots

The number of runs of a set `X` is the least number of pairwise disjoint slots whose union is `X`.
Pooling grants and recutting them never needs more pieces than the runs of the pool, and runs are
subadditive over disjoint unions. -/

section Runs

/-- Pairwise disjointness of a list of slots. -/
abbrev SlotsPW (L : List CakeSlot) : Prop := L.Pairwise fun S T => Disjoint S.toSet T.toSet

/-- `X` is the union of `m` pairwise disjoint slots. -/
def RunsRep (X : Set ℝ) (m : ℕ) : Prop :=
  ∃ L : List CakeSlot, L.length = m ∧ SlotsPW L ∧ TK.slotListSet L = X

/-- `X` is a finite union of disjoint slots. -/
def Representable (X : Set ℝ) : Prop := ∃ m, RunsRep X m

open Classical in
/-- Number of runs of `X`: the least number of pairwise disjoint slots with union `X`. -/
noncomputable def runCount (X : Set ℝ) : ℕ := if h : Representable X then Nat.find h else 0

open Classical in
/-- A shortest list of pairwise disjoint slots with union `X`. -/
noncomputable def runsWitness (X : Set ℝ) : List CakeSlot :=
  if h : Representable X then (Nat.find_spec h).choose else []

lemma representable_of_list {L : List CakeSlot} (hpw : SlotsPW L) :
    Representable (TK.slotListSet L) :=
  ⟨L.length, L, rfl, hpw, rfl⟩

lemma runsWitness_spec {X : Set ℝ} (h : Representable X) :
    (runsWitness X).length = runCount X ∧ SlotsPW (runsWitness X) ∧
      TK.slotListSet (runsWitness X) = X := by
  classical
  unfold runsWitness runCount
  simp only [h, ↓reduceDIte]
  exact (Nat.find_spec h).choose_spec

lemma runCount_le {X : Set ℝ} {L : List CakeSlot} (hpw : SlotsPW L) (hX : TK.slotListSet L = X) :
    runCount X ≤ L.length := by
  classical
  have h : Representable X := ⟨L.length, L, rfl, hpw, hX⟩
  unfold runCount
  simp only [h, ↓reduceDIte]
  exact Nat.find_min' h ⟨L, rfl, hpw, hX⟩

lemma representable_empty : Representable ∅ := ⟨0, [], rfl, List.Pairwise.nil, by simp⟩

lemma runCount_union_le {X Y : Set ℝ} (hX : Representable X) (hY : Representable Y)
    (hXY : Disjoint X Y) :
    runCount (X ∪ Y) ≤ runCount X + runCount Y ∧ Representable (X ∪ Y) := by
  obtain ⟨hlX, hpwX, hsX⟩ := runsWitness_spec hX
  obtain ⟨hlY, hpwY, hsY⟩ := runsWitness_spec hY
  have hpw : SlotsPW (runsWitness X ++ runsWitness Y) := by
    refine List.pairwise_append.mpr ⟨hpwX, hpwY, fun S hS T hT => ?_⟩
    refine hXY.mono ?_ ?_
    · rw [← hsX]; exact OracleDenseAuditG3.subset_slotListSet hS
    · rw [← hsY]; exact OracleDenseAuditG3.subset_slotListSet hT
  have hu : TK.slotListSet (runsWitness X ++ runsWitness Y) = X ∪ Y := by
    rw [TK.slotListSet_append, hsX, hsY]
  refine ⟨?_, ⟨_, _, rfl, hpw, hu⟩⟩
  calc runCount (X ∪ Y) ≤ (runsWitness X ++ runsWitness Y).length := runCount_le hpw hu
    _ = runCount X + runCount Y := by rw [List.length_append, hlX, hlY]

/-- Runs are subadditive over a finite disjoint family of finite unions of slots. -/
theorem runCount_biUnion_le {ι : Type*} [DecidableEq ι] (X : ι → Set ℝ) :
    ∀ s : Finset ι, (∀ i ∈ s, Representable (X i)) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (X i) (X j)) →
      runCount (⋃ i ∈ s, X i) ≤ ∑ i ∈ s, runCount (X i) ∧ Representable (⋃ i ∈ s, X i) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro _ _
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
      exact ⟨le_of_eq (Nat.le_zero.mp (runCount_le List.Pairwise.nil (by simp))),
        representable_empty⟩
  | insert i s hi ih =>
      intro hrep hd
      have ih' := ih (fun j hj => hrep j (Finset.mem_insert_of_mem hj))
        (fun a ha b hb hab => hd a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
      have hU : (⋃ j ∈ insert i s, X j) = X i ∪ ⋃ j ∈ s, X j := Finset.set_biUnion_insert _ _ _
      have hdisj : Disjoint (X i) (⋃ j ∈ s, X j) := by
        rw [Set.disjoint_iUnion₂_right]
        intro j hj
        exact hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (fun h => hi (h ▸ hj))
      have hu := runCount_union_le (hrep i (Finset.mem_insert_self _ _)) ih'.2 hdisj
      rw [hU, Finset.sum_insert hi]
      exact ⟨hu.1.trans (Nat.add_le_add_left ih'.1 _), hu.2⟩

end Runs

/-! ### Unions of grants over sets of titles -/

section GrantUnion

variable {k : ℕ}

/-- Union of the grants of the titles in `S`. -/
def grantUnion (g : Fin k → List CakeSlot) (S : Finset (Fin k)) : Set ℝ :=
  ⋃ l ∈ S, TK.slotListSet (g l)

/-- Each title holds pairwise disjoint slots, and different titles hold disjoint pieces. -/
structure GrantsPW (g : Fin k → List CakeSlot) : Prop where
  pw : ∀ l, SlotsPW (g l)
  disj : Pairwise fun l₁ l₂ => Disjoint (TK.slotListSet (g l₁)) (TK.slotListSet (g l₂))

lemma GrantsPW.ofSetCover {X : Set ℝ} {g : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : OracleDenseAuditG3.SetCover X g rest) : GrantsPW g :=
  ⟨h.grants_pw, h.grants_disj⟩

variable {g : Fin k → List CakeSlot}

lemma mem_grantUnion {S : Finset (Fin k)} {x : ℝ} :
    x ∈ grantUnion g S ↔ ∃ l ∈ S, x ∈ TK.slotListSet (g l) := by
  simp [grantUnion]

lemma slotListSet_subset_grantUnion {S : Finset (Fin k)} {l : Fin k} (hl : l ∈ S) :
    TK.slotListSet (g l) ⊆ grantUnion g S :=
  fun _ hx => mem_grantUnion.mpr ⟨l, hl, hx⟩

lemma grantUnion_mono {S T : Finset (Fin k)} (h : S ⊆ T) : grantUnion g S ⊆ grantUnion g T := by
  intro x hx
  obtain ⟨l, hl, hx⟩ := mem_grantUnion.mp hx
  exact mem_grantUnion.mpr ⟨l, h hl, hx⟩

lemma disjoint_grantUnion (hg : GrantsPW g) {S T : Finset (Fin k)} (hST : Disjoint S T) :
    Disjoint (grantUnion g S) (grantUnion g T) := by
  rw [Set.disjoint_left]
  intro x hxS hxT
  obtain ⟨l, hl, hxl⟩ := mem_grantUnion.mp hxS
  obtain ⟨l', hl', hxl'⟩ := mem_grantUnion.mp hxT
  have hne : l ≠ l' := fun h => Finset.disjoint_left.mp hST hl (h ▸ hl')
  exact Set.disjoint_left.mp (hg.disj hne) hxl hxl'

lemma measurableSet_grantUnion (g : Fin k → List CakeSlot) (S : Finset (Fin k)) :
    MeasurableSet (grantUnion g S) :=
  Finset.measurableSet_biUnion S fun l _ => TK.measurableSet_slotListSet (g l)

/-- The union of the grants over any set of titles is a finite union of disjoint slots, with at
most as many runs as pieces. -/
theorem runCount_grantUnion (hg : GrantsPW g) (S : Finset (Fin k)) :
    runCount (grantUnion g S) ≤ ∑ l ∈ S, (g l).length ∧ Representable (grantUnion g S) := by
  have h := runCount_biUnion_le (fun l => TK.slotListSet (g l)) S
    (fun l _ => representable_of_list (hg.pw l))
    (fun a _ b _ hab => hg.disj hab)
  refine ⟨h.1.trans (Finset.sum_le_sum fun l _ => runCount_le (hg.pw l) rfl), h.2⟩

lemma representable_grantUnion (hg : GrantsPW g) (S : Finset (Fin k)) :
    Representable (grantUnion g S) :=
  (runCount_grantUnion hg S).2

/-- The value of a union of grants is the sum over the titles. -/
theorem val_grantUnion (v : CakeValuation) (hg : GrantsPW g) :
    ∀ S : Finset (Fin k), v.val (grantUnion g S) = ∑ l ∈ S, v.val (TK.slotListSet (g l)) := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp [grantUnion]
  | insert l S hl ih =>
      have hU : grantUnion g (insert l S) = TK.slotListSet (g l) ∪ grantUnion g S := by
        unfold grantUnion; exact Finset.set_biUnion_insert _ _ _
      have hd : Disjoint (TK.slotListSet (g l)) (grantUnion g S) := by
        rw [grantUnion, Set.disjoint_iUnion₂_right]
        intro l' hl'
        exact hg.disj (fun h => hl (h ▸ hl'))
      rw [hU, v.val_union_disjoint hd (measurableSet_grantUnion g S), ih, Finset.sum_insert hl]

/-- A list of disjoint slots has the value of its pieces counted once each. -/
lemma val_eq_listVal (v : CakeValuation) {L : List CakeSlot} (hpw : SlotsPW L) :
    v.val (TK.slotListSet L) = OracleDenseAuditG3.listVal v L :=
  TK.val_slotListSet_eq_sum v L hpw

end GrantUnion

/-! ### Runs over the blocks of a partition of the titles -/

section BlockRuns

variable {k : ℕ}

/-- Runs of the grants `g` over the blocks of `blk`. -/
noncomputable def blockRuns {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (g : Fin k → List CakeSlot) : ℕ :=
  ∑ b ∈ Finset.univ.image blk, runCount (grantUnion g (Finset.univ.filter fun l => blk l = b))

variable {β : Type*} [DecidableEq β]

/-- Splitting each title's pieces into two disjoint families splits the runs. -/
theorem blockRuns_le_of_union (blk : Fin k → β) {g g₁ g₂ : Fin k → List CakeSlot}
    (hsplit : ∀ l, TK.slotListSet (g l) = TK.slotListSet (g₁ l) ∪ TK.slotListSet (g₂ l))
    (hg₁ : GrantsPW g₁) (hg₂ : GrantsPW g₂)
    (hd : ∀ l l', Disjoint (TK.slotListSet (g₁ l)) (TK.slotListSet (g₂ l'))) :
    blockRuns blk g ≤ blockRuns blk g₁ + blockRuns blk g₂ := by
  unfold blockRuns
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  set S := Finset.univ.filter fun l => blk l = b
  have hU : grantUnion g S = grantUnion g₁ S ∪ grantUnion g₂ S := by
    ext x
    simp only [mem_grantUnion, Set.mem_union, hsplit]
    constructor
    · rintro ⟨l, hl, hx | hx⟩
      · exact Or.inl ⟨l, hl, hx⟩
      · exact Or.inr ⟨l, hl, hx⟩
    · rintro (⟨l, hl, hx⟩ | ⟨l, hl, hx⟩)
      · exact ⟨l, hl, Or.inl hx⟩
      · exact ⟨l, hl, Or.inr hx⟩
  have hD : Disjoint (grantUnion g₁ S) (grantUnion g₂ S) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨l, -, hxl⟩ := mem_grantUnion.mp hx1
    obtain ⟨l', -, hxl'⟩ := mem_grantUnion.mp hx2
    exact Set.disjoint_left.mp (hd l l') hxl hxl'
  rw [hU]
  exact (runCount_union_le (representable_grantUnion hg₁ S) (representable_grantUnion hg₂ S) hD).1

/-- A finer partition has at least as many runs. -/
theorem blockRuns_le_of_refine {β' : Type*} [DecidableEq β'] (blk : Fin k → β) (blk' : Fin k → β')
    (f : β' → β) (hf : ∀ l, blk l = f (blk' l)) {g : Fin k → List CakeSlot} (hg : GrantsPW g) :
    blockRuns blk g ≤ blockRuns blk' g := by
  classical
  unfold blockRuns
  have hmaps : ∀ b' ∈ Finset.univ.image blk', f b' ∈ Finset.univ.image blk := by
    intro b' hb'
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hb'
    rw [← hf]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun b _ => ?_
  set T := (Finset.univ.image blk').filter fun b' => f b' = b
  have hU : grantUnion g (Finset.univ.filter fun l => blk l = b) =
      ⋃ b' ∈ T, grantUnion g (Finset.univ.filter fun l => blk' l = b') := by
    ext x
    simp only [mem_grantUnion, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · rintro ⟨l, hl, hx⟩
      refine ⟨blk' l, ?_, l, rfl, hx⟩
      simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨l, rfl⟩, by rw [← hf, hl]⟩
    · rintro ⟨b', hb', l, hl, hx⟩
      refine ⟨l, ?_, hx⟩
      simp only [T, Finset.mem_filter] at hb'
      rw [hf, hl, hb'.2]
  rw [hU]
  refine (runCount_biUnion_le _ T (fun b' _ => representable_grantUnion hg _) ?_).1
  intro b₁ _ b₂ _ hne
  refine disjoint_grantUnion hg (Finset.disjoint_left.mpr fun l hl1 hl2 => hne ?_)
  rw [← (Finset.mem_filter.mp hl1).2, ← (Finset.mem_filter.mp hl2).2]

/-- Grants that agree on every block union have the same runs. -/
lemma blockRuns_congr (blk : Fin k → β) {g g' : Fin k → List CakeSlot}
    (h : ∀ b, grantUnion g (Finset.univ.filter fun l => blk l = b) =
      grantUnion g' (Finset.univ.filter fun l => blk l = b)) :
    blockRuns blk g = blockRuns blk g' := by
  unfold blockRuns
  exact Finset.sum_congr rfl fun b _ => by rw [h b]

end BlockRuns

/-! ### Regrouping the grants of a cover -/

section Regroup

variable {k : ℕ}

/-- Replacing the grants group by group, keeping each group's union and keeping the new grants of
one group disjoint, preserves a cover. -/
theorem setCover_regroup {γ : Type*} [DecidableEq γ] (key : Fin k → γ) {X : Set ℝ}
    {L g : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : OracleDenseAuditG3.SetCover X L rest) (hpw : ∀ l, SlotsPW (g l))
    (hdisj : ∀ l₁ l₂, l₁ ≠ l₂ → key l₁ = key l₂ →
      Disjoint (TK.slotListSet (g l₁)) (TK.slotListSet (g l₂)))
    (hunion : ∀ l, grantUnion g (Finset.univ.filter fun l' => key l' = key l) =
      grantUnion L (Finset.univ.filter fun l' => key l' = key l)) :
    OracleDenseAuditG3.SetCover X g rest := by
  have hL : GrantsPW L := GrantsPW.ofSetCover h
  have hsub : ∀ l, TK.slotListSet (g l) ⊆
      grantUnion L (Finset.univ.filter fun l' => key l' = key l) := by
    intro l
    rw [← hunion l]
    exact slotListSet_subset_grantUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have hsubL : ∀ (S : Finset (Fin k)), grantUnion L S ⊆ ⋃ b, TK.slotListSet (L b) := by
    intro S x hx
    obtain ⟨l, -, hx⟩ := mem_grantUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨l, hx⟩
  refine ⟨hpw, h.rest_pw, ?_, ?_, ?_⟩
  · intro l₁ l₂ hne
    by_cases hkey : key l₁ = key l₂
    · exact hdisj l₁ l₂ hne hkey
    · refine (disjoint_grantUnion hL ?_).mono (hsub l₁) (hsub l₂)
      refine Finset.disjoint_left.mpr fun l hl1 hl2 => hkey ?_
      rw [← (Finset.mem_filter.mp hl1).2, ← (Finset.mem_filter.mp hl2).2]
  · intro l
    have hR : Disjoint (⋃ b, TK.slotListSet (L b)) (TK.slotListSet rest) := by
      rw [Set.disjoint_iUnion_left]; exact h.grants_rest_disj
    exact hR.mono_left ((hsub l).trans (hsubL _))
  · rw [← h.cover]
    congr 1
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨l, hx⟩
      obtain ⟨l', -, hx'⟩ := mem_grantUnion.mp (hsub l hx)
      exact ⟨l', hx'⟩
    · rintro ⟨l, hx⟩
      have hmem : l ∈ Finset.univ.filter (fun l' => key l' = key l) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hxL : x ∈ grantUnion L (Finset.univ.filter fun l' => key l' = key l) :=
        mem_grantUnion.mpr ⟨l, hmem, hx⟩
      rw [← hunion l] at hxL
      obtain ⟨l', -, hx''⟩ := mem_grantUnion.mp hxL
      exact ⟨l', hx''⟩

end Regroup
/-! ## Part 4: The private-class pooled recut (Appendix H.1)

A stopped layout hands the call the grants `L = listGrants steps` of all its children. The titles
that are private in the child partition are grouped into cells by their joint block and their
class. Each cell is recut in its class's measure: we read the old pieces of its titles there, pool
the cell's grants into a shortest list of disjoint slots, and cut the pool into consecutive quotas
equal to the old values. Public titles keep their grants. -/

section Recut

variable {n k : ℕ}

/-- One cell of the recut, in the class reader `r`. Titles outside `S` get nothing. -/
noncomputable def recutCell (r : Fin n) (S : Finset (Fin k)) (L : Fin k → List CakeSlot) :
    RWTree n (Fin k → List CakeSlot) :=
  if hS : 0 < S.card then
    (runFin S.card fun t => TK.evalSlotListForReader r (L (S.equivFin.symm t).1)).bind fun q =>
      (TK.recutSlotPool r (runsWitness (grantUnion L S)) hS q).map fun out l =>
        if h : l ∈ S then out (S.equivFin ⟨l, h⟩) else []
  else .pure fun _ => []

/-- Queries of one cell: one reading per old piece, one per pool slot and one cut per title. -/
noncomputable def cellCost (S : Finset (Fin k)) (L : Fin k → List CakeSlot) : ℕ :=
  (∑ l ∈ S, (L l).length) + runCount (grantUnion L S) + S.card

/-- What one cell guarantees on its titles. -/
structure CellPost (V : Fin n → CakeValuation) (r : Fin n) (S : Finset (Fin k))
    (L out : Fin k → List CakeSlot) : Prop where
  pw : ∀ l ∈ S, SlotsPW (out l)
  disj : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ →
    Disjoint (TK.slotListSet (out l₁)) (TK.slotListSet (out l₂))
  union : grantUnion out S = grantUnion L S
  val : ∀ l ∈ S, (V r).val (TK.slotListSet (out l)) = OracleDenseAuditG3.listVal (V r) (L l)
  extra : ∑ l ∈ S, ((out l).length - 1) ≤ runCount (grantUnion L S)

lemma grantUnion_congr {g g' : Fin k → List CakeSlot} {S : Finset (Fin k)}
    (h : ∀ l ∈ S, g l = g' l) : grantUnion g S = grantUnion g' S := by
  ext x
  simp only [mem_grantUnion]
  constructor
  · rintro ⟨l, hl, hx⟩; exact ⟨l, hl, h l hl ▸ hx⟩
  · rintro ⟨l, hl, hx⟩; exact ⟨l, hl, (h l hl).symm ▸ hx⟩

lemma CellPost.congr {V : Fin n → CakeValuation} {r : Fin n} {S : Finset (Fin k)}
    {L out out' : Fin k → List CakeSlot} (h : ∀ l ∈ S, out l = out' l)
    (hp : CellPost V r S L out) : CellPost V r S L out' where
  pw l hl := h l hl ▸ hp.pw l hl
  disj l₁ h₁ l₂ h₂ hne := by rw [← h l₁ h₁, ← h l₂ h₂]; exact hp.disj l₁ h₁ l₂ h₂ hne
  union := by rw [← grantUnion_congr h]; exact hp.union
  val l hl := by rw [← h l hl]; exact hp.val l hl
  extra := by
    have hs : ∑ l ∈ S, ((out' l).length - 1) = ∑ l ∈ S, ((out l).length - 1) :=
      Finset.sum_congr rfl fun l hl => by rw [h l hl]
    rw [hs]; exact hp.extra

/-- **One cell.** Within `S` the new grants are disjoint, have the cell's old union and the old
values in the class reader, and have at most as many extra pieces as the pool has runs. -/
theorem recutCell_spec (V : Fin n → CakeValuation) (r : Fin n) (S : Finset (Fin k))
    (L : Fin k → List CakeSlot) (hL : GrantsPW L) :
    RWTree.Spec V (CellPost V r S L) (cellCost S L) (recutCell r S L) := by
  classical
  unfold recutCell
  split_ifs with hS
  · set m := S.card
    set e := S.equivFin
    have hq := spec_runFin (V := V) m
      (fun t q => q = OracleDenseAuditG3.listVal (V r) (L (e.symm t).1))
      (fun t => (L (e.symm t).1).length) (fun t => TK.evalSlotListForReader r (L (e.symm t).1))
      (fun t => TK.evalSlotListForReader_spec V r _)
    obtain ⟨hlen, hpwP, hsP⟩ := runsWitness_spec (representable_grantUnion hL S)
    have hsumS : ∀ f : Fin k → ℕ, ∑ t : Fin m, f (e.symm t).1 = ∑ l ∈ S, f l := by
      intro f
      rw [Equiv.sum_comp e.symm (fun x : S => f x.1)]
      exact Finset.sum_coe_sort S f
    have hcost : cellCost S L = (∑ t : Fin m, (L (e.symm t).1).length) +
        ((runsWitness (grantUnion L S)).length + m) := by
      unfold cellCost; rw [hsumS (fun l => (L l).length), hlen]; ring
    rw [hcost]
    refine hq.bind fun q hq' => ?_
    have hqv : ∀ t, q t = (V r).val (TK.slotListSet (L (e.symm t).1)) := fun t => by
      rw [hq' t, val_eq_listVal _ (hL.pw _)]
    have hq_nn : ∀ t, 0 ≤ q t := fun t => by rw [hqv]; exact (V r).val_nonneg _
    have hq_sum : ∑ t, q t = (V r).val (TK.slotListSet (runsWitness (grantUnion L S))) := by
      rw [hsP, val_grantUnion _ hL S]
      simp_rw [hqv]
      rw [Equiv.sum_comp e.symm (fun x : S => (V r).val (TK.slotListSet (L x.1)))]
      exact Finset.sum_coe_sort S (fun l => (V r).val (TK.slotListSet (L l)))
    refine (TK.recutSlotPool_spec V r _ hpwP hS q hq_nn hq_sum).map
      fun out ⟨hpw, hdisj, hunion, hval, hext⟩ => ?_
    have hout : ∀ l (h : l ∈ S), (if h' : l ∈ S then out (e ⟨l, h'⟩) else []) = out (e ⟨l, h⟩) :=
      fun l h => dite_eq_left h
    refine ⟨fun l hl => ?_, fun l₁ h₁ l₂ h₂ hne => ?_, ?_, fun l hl => ?_, ?_⟩
    · rw [hout l hl]; exact hpw _
    · rw [hout l₁ h₁, hout l₂ h₂]
      refine hdisj fun h => hne ?_
      have := congrArg Subtype.val (e.injective h)
      exact this
    · rw [← hsP, ← hunion]
      ext x
      simp only [mem_grantUnion, Set.mem_iUnion]
      constructor
      · rintro ⟨l, hl, hx⟩
        rw [hout l hl] at hx
        exact ⟨_, hx⟩
      · rintro ⟨t, hx⟩
        refine ⟨(e.symm t).1, (e.symm t).2, ?_⟩
        rw [hout _ (e.symm t).2]
        simpa using hx
    · rw [hout l hl, hval, hq']
      simp
    · have h1 : ∑ l ∈ S, ((if h' : l ∈ S then out (e ⟨l, h'⟩) else []).length - 1) =
          ∑ t : Fin m, ((out t).length - 1) := by
        rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hout _ (e.symm t).2]
        simp
      rw [h1, ← hlen]
      exact hext
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    refine .pure ⟨by simp, by simp, by simp [grantUnion], by simp, by simp⟩

/-- Reader of a private title's class (`rd l` for a public title, where it is never used). -/
noncomputable def prvR (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) (l : Fin k) :
    Fin n :=
  (prv G rd l).getD (rd l)

/-- Cell of a title: its joint block and its class reader. -/
noncomputable def cellOf {β : Type*} (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n)
    (blk : Fin k → β) (l : Fin k) : β × Fin n :=
  (blk l, prvR G rd l)

/-- The cells that contain a private title. -/
noncomputable def cellKeys {β : Type*} [DecidableEq β] (G : BipOpenGraph (Fin k) (Fin k))
    (rd : Fin k → Fin n) (blk : Fin k → β) : Finset (β × Fin n) :=
  (PrivTitles G rd).image (cellOf G rd blk)

/-- The private titles of a cell. -/
noncomputable def cellSet {β : Type*} [DecidableEq β] (G : BipOpenGraph (Fin k) (Fin k))
    (rd : Fin k → Fin n) (blk : Fin k → β) (κ : β × Fin n) : Finset (Fin k) :=
  (PrivTitles G rd).filter fun l => cellOf G rd blk l = κ

/-- **The pooled recut of a stopped layout (Appendix H.1).** `G` and `rd` are the graph and the
child partition, `blk` is the enclosing joint partition, and `L` are the layout's grants. -/
noncomputable def recutStoppedLayoutPriv {β : Type*} [DecidableEq β]
    (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) (blk : Fin k → β)
    (L : Fin k → List CakeSlot) : RWTree n (Fin k → List CakeSlot) :=
  (runFin (cellKeys G rd blk).card fun c =>
      recutCell ((cellKeys G rd blk).equivFin.symm c).1.2
        (cellSet G rd blk ((cellKeys G rd blk).equivFin.symm c).1) L).map
    fun outs l =>
      if h : l ∈ PrivTitles G rd then
        outs ((cellKeys G rd blk).equivFin ⟨cellOf G rd blk l, Finset.mem_image_of_mem _ h⟩) l
      else L l

/-- Queries of the recut. -/
noncomputable def recutCost {β : Type*} [DecidableEq β] (G : BipOpenGraph (Fin k) (Fin k))
    (rd : Fin k → Fin n) (blk : Fin k → β) (L : Fin k → List CakeSlot) : ℕ :=
  ∑ κ ∈ cellKeys G rd blk, cellCost (cellSet G rd blk κ) L

/-- What the recut guarantees: public titles keep their grants, and every cell is recut. -/
structure RecutPost {β : Type*} [DecidableEq β] (V : Fin n → CakeValuation)
    (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) (blk : Fin k → β)
    (L out : Fin k → List CakeSlot) : Prop where
  pub : ∀ l, l ∉ PrivTitles G rd → out l = L l
  cell : ∀ κ ∈ cellKeys G rd blk, CellPost V κ.2 (cellSet G rd blk κ) L out

variable {β : Type*} [DecidableEq β]

lemma mem_cellSet {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n} {blk : Fin k → β}
    {κ : β × Fin n} {l : Fin k} :
    l ∈ cellSet G rd blk κ ↔ l ∈ PrivTitles G rd ∧ cellOf G rd blk l = κ := by
  unfold cellSet; rw [Finset.mem_filter]

theorem recutStoppedLayoutPriv_tree_spec (V : Fin n → CakeValuation)
    (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) (blk : Fin k → β)
    (L : Fin k → List CakeSlot) (hL : GrantsPW L) :
    RWTree.Spec V (RecutPost V G rd blk L) (recutCost G rd blk L)
      (recutStoppedLayoutPriv G rd blk L) := by
  classical
  set keys := cellKeys G rd blk
  set e := keys.equivFin
  have hrun := spec_runFin (V := V) keys.card
    (fun c out => CellPost V (e.symm c).1.2 (cellSet G rd blk (e.symm c).1) L out)
    (fun c => cellCost (cellSet G rd blk (e.symm c).1) L)
    (fun c => recutCell (e.symm c).1.2 (cellSet G rd blk (e.symm c).1) L)
    (fun c => recutCell_spec V _ _ L hL)
  have hcost : (∑ c : Fin keys.card, cellCost (cellSet G rd blk (e.symm c).1) L) =
      recutCost G rd blk L := by
    unfold recutCost
    rw [Equiv.sum_comp e.symm (fun x : keys => cellCost (cellSet G rd blk x.1) L)]
    exact Finset.sum_coe_sort keys (fun κ => cellCost (cellSet G rd blk κ) L)
  rw [← hcost]
  unfold recutStoppedLayoutPriv
  refine hrun.map fun outs houts => ⟨fun l hl => dite_eq_right hl, fun κ hκ => ?_⟩
  have hc := houts (e ⟨κ, hκ⟩)
  simp only [Equiv.symm_apply_apply] at hc
  refine hc.congr fun l hl => ?_
  obtain ⟨hlP, hlκ⟩ := mem_cellSet.mp hl
  rw [dite_eq_left hlP]
  congr 2
  exact Subtype.ext hlκ.symm

end Recut
/-! ### What the recut keeps -/

section RecutFacts

variable {n k : ℕ} {β : Type*} [DecidableEq β]
variable {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n} {blk : Fin k → β}

lemma prv_eq_prvR {l : Fin k} (h : IsPrivT G rd l) : prv G rd l = some (prvR G rd l) := by
  obtain ⟨a, ha⟩ := h.1
  unfold prvR
  rw [prv_of_priv h ha]
  rfl

lemma prvR_of_reader {l a : Fin k} (h : IsPrivT G rd l) (ha : a ∈ G.readers l) :
    prvR G rd l = rd a := by
  unfold prvR
  rw [prv_of_priv h ha]
  rfl

open Classical in
/-- Grouping key of the recut: the cell of a private title, the title itself if public. -/
noncomputable def recutKey (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n)
    (blk : Fin k → β) (l : Fin k) : (β × Fin n) ⊕ Fin k :=
  if l ∈ PrivTitles G rd then Sum.inl (cellOf G rd blk l) else Sum.inr l

omit [DecidableEq β] in
lemma recutKey_priv {l : Fin k} (h : l ∈ PrivTitles G rd) :
    recutKey G rd blk l = Sum.inl (cellOf G rd blk l) := by
  classical
  unfold recutKey; exact ite_eq_left h

omit [DecidableEq β] in
lemma recutKey_pub {l : Fin k} (h : l ∉ PrivTitles G rd) : recutKey G rd blk l = Sum.inr l := by
  classical
  unfold recutKey; exact ite_eq_right h

omit [DecidableEq β] in
lemma recutKey_eq {l l' : Fin k} (h : recutKey G rd blk l' = recutKey G rd blk l) :
    l' = l ∨ (l ∈ PrivTitles G rd ∧ l' ∈ PrivTitles G rd ∧ cellOf G rd blk l' = cellOf G rd blk l) := by
  classical
  by_cases hl : l ∈ PrivTitles G rd <;> by_cases hl' : l' ∈ PrivTitles G rd
  · rw [recutKey_priv hl, recutKey_priv hl'] at h
    exact Or.inr ⟨hl, hl', Sum.inl.inj h⟩
  · rw [recutKey_priv hl, recutKey_pub hl'] at h; exact absurd h (by simp)
  · rw [recutKey_pub hl, recutKey_priv hl'] at h; exact absurd h (by simp)
  · rw [recutKey_pub hl, recutKey_pub hl'] at h; exact Or.inl (Sum.inr.inj h)

lemma recutKey_fiber_priv {l : Fin k} (h : l ∈ PrivTitles G rd) :
    (Finset.univ.filter fun l' => recutKey G rd blk l' = recutKey G rd blk l) =
      cellSet G rd blk (cellOf G rd blk l) := by
  ext l'
  rw [Finset.mem_filter, mem_cellSet]
  constructor
  · rintro ⟨-, hk⟩
    rcases recutKey_eq hk with rfl | ⟨-, hl', hc⟩
    · exact ⟨h, rfl⟩
    · exact ⟨hl', hc⟩
  · rintro ⟨hl', hc⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [recutKey_priv h, recutKey_priv hl', hc]

lemma recutKey_fiber_pub {l : Fin k} (h : l ∉ PrivTitles G rd) :
    (Finset.univ.filter fun l' => recutKey G rd blk l' = recutKey G rd blk l) = {l} := by
  ext l'
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hk⟩
    rcases recutKey_eq hk with rfl | ⟨hl, -⟩
    · rfl
    · exact absurd hl h
  · rintro rfl; exact ⟨Finset.mem_univ _, rfl⟩

lemma cellOf_mem_cellKeys {l : Fin k} (h : l ∈ PrivTitles G rd) :
    cellOf G rd blk l ∈ cellKeys G rd blk :=
  Finset.mem_image_of_mem _ h

variable {V : Fin n → CakeValuation} {L out : Fin k → List CakeSlot}

/-- Each group of the recut keeps its union. -/
lemma RecutPost.key_union (h : RecutPost V G rd blk L out) (l : Fin k) :
    grantUnion out (Finset.univ.filter fun l' => recutKey G rd blk l' = recutKey G rd blk l) =
      grantUnion L (Finset.univ.filter fun l' => recutKey G rd blk l' = recutKey G rd blk l) := by
  by_cases hl : l ∈ PrivTitles G rd
  · rw [recutKey_fiber_priv hl]
    exact (h.cell _ (cellOf_mem_cellKeys hl)).union
  · rw [recutKey_fiber_pub hl]
    simp [grantUnion, h.pub l hl]

/-- A set of titles that is a union of groups keeps its union. -/
lemma RecutPost.union_eq (h : RecutPost V G rd blk L out) {S : Finset (Fin k)}
    (hS : ∀ l ∈ S, ∀ l', recutKey G rd blk l' = recutKey G rd blk l → l' ∈ S) :
    grantUnion out S = grantUnion L S := by
  have key := h.key_union
  ext x
  simp only [mem_grantUnion]
  constructor
  · rintro ⟨l, hl, hx⟩
    have hx' : x ∈ grantUnion out
        (Finset.univ.filter fun l' => recutKey G rd blk l' = recutKey G rd blk l) :=
      mem_grantUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hx⟩
    rw [key l] at hx'
    obtain ⟨l', hl', hx''⟩ := mem_grantUnion.mp hx'
    exact ⟨l', hS l hl l' (Finset.mem_filter.mp hl').2, hx''⟩
  · rintro ⟨l, hl, hx⟩
    have hx' : x ∈ grantUnion L
        (Finset.univ.filter fun l' => recutKey G rd blk l' = recutKey G rd blk l) :=
      mem_grantUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hx⟩
    rw [← key l] at hx'
    obtain ⟨l', hl', hx''⟩ := mem_grantUnion.mp hx'
    exact ⟨l', hS l hl l' (Finset.mem_filter.mp hl').2, hx''⟩

/-- A block of the enclosing partition keeps its union. -/
lemma RecutPost.union_blk (h : RecutPost V G rd blk L out) (b : β) :
    grantUnion out (Finset.univ.filter fun l => blk l = b) =
      grantUnion L (Finset.univ.filter fun l => blk l = b) := by
  refine h.union_eq fun l hl l' hk => ?_
  rw [Finset.mem_filter] at hl ⊢
  rcases recutKey_eq hk with rfl | ⟨-, -, hc⟩
  · exact hl
  · exact ⟨Finset.mem_univ _, (congrArg Prod.fst hc).trans hl.2⟩

/-- **The recut keeps the slot's cover.** -/
theorem RecutPost.setCover (h : RecutPost V G rd blk L out) {X : Set ℝ} {rest : List CakeSlot}
    (hcov : OracleDenseAuditG3.SetCover X L rest) : OracleDenseAuditG3.SetCover X out rest := by
  refine setCover_regroup (recutKey G rd blk) hcov (fun l => ?_) (fun l₁ l₂ hne hk => ?_)
    h.key_union
  · by_cases hl : l ∈ PrivTitles G rd
    · exact (h.cell _ (cellOf_mem_cellKeys hl)).pw l (mem_cellSet.mpr ⟨hl, rfl⟩)
    · rw [h.pub l hl]; exact hcov.grants_pw l
  · rcases recutKey_eq hk with heq | ⟨hl₂, hl₁, hc⟩
    · exact absurd heq hne
    · exact (h.cell _ (cellOf_mem_cellKeys hl₂)).disj l₁ (mem_cellSet.mpr ⟨hl₁, hc⟩) l₂
        (mem_cellSet.mpr ⟨hl₂, rfl⟩) hne

/-- **Exact child-modeled score preservation.** Every open reader of a title sees, in its class
measure, the old value of the title's grants. -/
theorem RecutPost.val_eq (h : RecutPost V G rd blk L out) (hL : GrantsPW L) {i l : Fin k}
    (hil : (i, l) ∈ G.edges) :
    (V (rd i)).val (TK.slotListSet (out l)) = OracleDenseAuditG3.listVal (V (rd i)) (L l) := by
  by_cases hl : l ∈ PrivTitles G rd
  · have hc := h.cell _ (cellOf_mem_cellKeys hl)
    have hv := hc.val l (mem_cellSet.mpr ⟨hl, rfl⟩)
    have hr : (cellOf G rd blk l).2 = rd i :=
      prvR_of_reader (mem_PrivTitles.mp hl) (G.mem_readers.mpr hil)
    rw [hr] at hv
    exact hv
  · rw [h.pub l hl]
    exact val_eq_listVal _ (hL.pw l)

/-- The cell of `κ` is the fiber of the refined block `(κ.1, some κ.2)`. -/
lemma cellSet_eq_fiber (κ : β × Fin n) :
    cellSet G rd blk κ = Finset.univ.filter fun l => refineBlk G rd blk l = (κ.1, some κ.2) := by
  ext l
  rw [mem_cellSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, refineBlk, cellOf, Prod.ext_iff]
  constructor
  · rintro ⟨hl, h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [prv_eq_prvR (mem_PrivTitles.mp hl), h2]
  · rintro ⟨h1, h2⟩
    have hp := (prv_eq_some h2).1
    refine ⟨mem_PrivTitles.mpr hp, h1, ?_⟩
    rw [prv_eq_prvR hp] at h2
    exact Option.some.inj h2

/-- The cells' runs are part of the runs over the refined partition. -/
lemma sum_cell_runs_le (L : Fin k → List CakeSlot) :
    ∑ κ ∈ cellKeys G rd blk, runCount (grantUnion L (cellSet G rd blk κ)) ≤
      blockRuns (refineBlk G rd blk) L := by
  classical
  unfold blockRuns
  set φ : β × Fin n → β × Option (Fin n) := fun κ => (κ.1, some κ.2)
  have hinj : Set.InjOn φ (cellKeys G rd blk : Set (β × Fin n)) := by
    intro a _ b _ hab
    simp only [φ, Prod.ext_iff, Option.some.injEq] at hab
    exact Prod.ext hab.1 hab.2
  have hsub : (cellKeys G rd blk).image φ ⊆ Finset.univ.image (refineBlk G rd blk) := by
    intro b' hb'
    obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp hb'
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hκ
    refine Finset.mem_image.mpr ⟨l, Finset.mem_univ _, ?_⟩
    simp only [φ, refineBlk, cellOf, prv_eq_prvR (mem_PrivTitles.mp hl)]
  calc ∑ κ ∈ cellKeys G rd blk, runCount (grantUnion L (cellSet G rd blk κ))
      = ∑ κ ∈ cellKeys G rd blk, runCount (grantUnion L
          (Finset.univ.filter fun l => refineBlk G rd blk l = φ κ)) :=
        Finset.sum_congr rfl fun κ _ => by rw [cellSet_eq_fiber]
    _ = ∑ b' ∈ (cellKeys G rd blk).image φ, runCount (grantUnion L
          (Finset.univ.filter fun l => refineBlk G rd blk l = b')) :=
        (Finset.sum_image (f := fun b' => runCount (grantUnion L
          (Finset.univ.filter fun l => refineBlk G rd blk l = b'))) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

lemma sum_over_cells (f : Fin k → ℕ) :
    ∑ κ ∈ cellKeys G rd blk, ∑ l ∈ cellSet G rd blk κ, f l = ∑ l ∈ PrivTitles G rd, f l := by
  classical
  unfold cellSet
  exact Finset.sum_fiberwise_of_maps_to (s := PrivTitles G rd) (t := cellKeys G rd blk)
    (g := cellOf G rd blk) (fun l hl => cellOf_mem_cellKeys hl) f

/-- **Extra pieces of the recut.** Beyond one piece per private title, the recut creates at most
as many pieces as the old grants have runs over the refined partition. -/
theorem RecutPost.extra_le (h : RecutPost V G rd blk L out) :
    ∑ l ∈ PrivTitles G rd, ((out l).length - 1) ≤ blockRuns (refineBlk G rd blk) L := by
  rw [← sum_over_cells (blk := blk) (fun l => (out l).length - 1)]
  refine le_trans (Finset.sum_le_sum fun κ hκ => (h.cell κ hκ).extra) (sum_cell_runs_le L)

/-- **Queries of the recut**: one reading per old piece at a private title, plus the runs of the
pools and one cut per title. -/
theorem recutCost_le (L : Fin k → List CakeSlot) :
    recutCost G rd blk L ≤
      (∑ l ∈ PrivTitles G rd, (L l).length) + blockRuns (refineBlk G rd blk) L + k := by
  unfold recutCost cellCost
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_over_cells]
  have h1 := sum_cell_runs_le (G := G) (rd := rd) (blk := blk) L
  have h2 : ∑ κ ∈ cellKeys G rd blk, (cellSet G rd blk κ).card ≤ k := by
    have := sum_over_cells (G := G) (rd := rd) (blk := blk) (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
    rw [this]
    exact (Finset.card_le_univ _).trans (by simp)
  omega

end RecutFacts
/-! ## Part 5: The multi-level grant-fragmentation invariant (Appendices H.1 and H.2)

A level-`j` return hands each title `l` some pieces. We split them into `o l` *ordinary* pieces,
the ones a title receives from the passes of its own and of deeper public levels, and `e l`
*extra* pieces, the ones created where a pooled quota crosses a run of its pool. The invariant
`DenseGrantsFrag` bounds
* the ordinary pieces of each title by `O_j`, and by `P0 + 1` on a private title,
* the ordinary pieces weighted by their audiences, `∑ o_l w_l ≤ Dcoef A_{j-1}` (Appendix H.2),
* the extra pieces in total by `E_j` (Appendix H.1), and
* the runs of the grants over the blocks of the enclosing joint partition by `R_j`, which is what
  the next pooled recut up the tree needs. -/

section FragDefs

variable {n k : ℕ}

/-- Witness of the fragmentation invariant at level `j`. -/
structure FragWitness (K j : ℕ) {β : Type*} [DecidableEq β] (G : BipOpenGraph (Fin k) (Fin k))
    (rd : Fin k → Fin n) (blk : Fin k → β) (g : Fin k → List CakeSlot) (o e : Fin k → ℕ) :
    Prop where
  len_le : ∀ l, (g l).length ≤ o l + e l
  o_le : ∀ l, o l ≤ Ocap K j
  o_priv : ∀ l, IsPrivT G rd l → o l ≤ P0 + 1
  wsum : ((∑ l, o l * wt G rd l : ℕ) : ℝ) ≤ Dcoef * GlobalComplexity.budgetA K (j - 1)
  esum : ∑ l, e l ≤ Ecap K j
  runs : blockRuns blk g ≤ Rcap K j

/-- **The grant-fragmentation invariant at level `j`**, for grants `g` read through the partition
`rd` on the graph `G`, with enclosing joint partition `blk`. -/
def DenseGrantsFrag (K j : ℕ) {β : Type*} [DecidableEq β] (G : BipOpenGraph (Fin k) (Fin k))
    (rd : Fin k → Fin n) (blk : Fin k → β) (g : Fin k → List CakeSlot) : Prop :=
  ∃ o e : Fin k → ℕ, FragWitness K j G rd blk g o e

/-- The invariant for the grants of a returned outcome. -/
def DenseOutFrag (K j : ℕ) {β : Type*} [DecidableEq β] (G : BipOpenGraph (Fin k) (Fin k))
    (rd : Fin k → Fin n) (blk : Fin k → β) (out : EnclosedLevelOutcome k) : Prop :=
  DenseGrantsFrag K j G rd blk (OracleDenseAuditG3.outGrants out)

end FragDefs

/-! ### Grants of a list of steps -/

section StepGrants

variable {n K k : ℕ}

lemma GrantsPW.split {A B : Fin k → List CakeSlot} (h : GrantsPW fun l => A l ++ B l) :
    GrantsPW A ∧ GrantsPW B ∧ ∀ l l', Disjoint (TK.slotListSet (A l)) (TK.slotListSet (B l')) := by
  have hpw := fun l => List.pairwise_append.mp (h.pw l)
  refine ⟨⟨fun l => (hpw l).1, fun l₁ l₂ hne => ?_⟩, ⟨fun l => (hpw l).2.1, fun l₁ l₂ hne => ?_⟩,
    fun l l' => ?_⟩
  · refine (h.disj hne).mono ?_ ?_ <;> rw [TK.slotListSet_append] <;> exact Set.subset_union_left
  · refine (h.disj hne).mono ?_ ?_ <;> rw [TK.slotListSet_append] <;> exact Set.subset_union_right
  · by_cases hll : l = l'
    · subst hll
      rw [OracleDenseAuditG3.disjoint_slotListSet_left]
      intro S hS
      rw [disjoint_comm, OracleDenseAuditG3.disjoint_slotListSet_left]
      intro T hT
      exact ((hpw l).2.2 S hS T hT).symm
    · refine (h.disj hll).mono ?_ ?_
      · rw [TK.slotListSet_append]; exact Set.subset_union_left
      · rw [TK.slotListSet_append]; exact Set.subset_union_right

lemma GrantsPW.perm {g g' : Fin k → List CakeSlot} (h : GrantsPW g) (hp : ∀ l, (g l).Perm (g' l)) :
    GrantsPW g' := by
  refine ⟨fun l => (hp l).pairwise (h.pw l) (fun hd => hd.symm), fun l₁ l₂ hne => ?_⟩
  show Disjoint (TK.slotListSet (g' l₁)) (TK.slotListSet (g' l₂))
  rw [← OracleDenseAuditG3.slotListSet_perm (hp l₁), ← OracleDenseAuditG3.slotListSet_perm (hp l₂)]
  exact h.disj hne

lemma length_listGrants (steps : List (ChildStep n K k)) (l : Fin k) :
    (OracleDenseAuditG3.listGrants steps l).length =
      (steps.map fun s => (OracleDenseAuditG3.outGrants s.out l).length).sum := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
      rw [OracleDenseAuditG3.listGrants_cons, List.length_append, ih, List.map_cons, List.sum_cons]

/-- The runs of a layout's grants are at most the runs of its steps' grants. -/
theorem blockRuns_listGrants_le {β : Type*} [DecidableEq β] (blk : Fin k → β) :
    ∀ steps : List (ChildStep n K k), GrantsPW (OracleDenseAuditG3.listGrants steps) →
      blockRuns blk (OracleDenseAuditG3.listGrants steps) ≤
        (steps.map fun s => blockRuns blk (OracleDenseAuditG3.outGrants s.out)).sum
  | [], _ => by
      have h : blockRuns blk (OracleDenseAuditG3.listGrants ([] : List (ChildStep n K k))) = 0 := by
        unfold blockRuns
        refine Finset.sum_eq_zero fun b _ => ?_
        have : grantUnion (OracleDenseAuditG3.listGrants ([] : List (ChildStep n K k)))
            (Finset.univ.filter fun l => blk l = b) = ∅ := by simp [grantUnion]
        rw [this]
        exact Nat.le_zero.mp (runCount_le List.Pairwise.nil (by simp))
      simp [h]
  | s :: rest, hpw => by
      have hg : OracleDenseAuditG3.listGrants (s :: rest) =
          fun l => OracleDenseAuditG3.outGrants s.out l ++ OracleDenseAuditG3.listGrants rest l := by
        funext l; exact OracleDenseAuditG3.listGrants_cons s rest l
      rw [hg] at hpw ⊢
      obtain ⟨h1, h2, h3⟩ := hpw.split
      refine (blockRuns_le_of_union blk (fun l => TK.slotListSet_append _ _) h1 h2 h3).trans ?_
      rw [List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left (blockRuns_listGrants_le blk rest h2) _

lemma sum_list_comm (steps : List (ChildStep n K k)) (f : ChildStep n K k → Fin k → ℕ) :
    ∑ l, (steps.map fun s => f s l).sum = (steps.map fun s => ∑ l, f s l).sum := by
  induction steps with
  | nil => simp
  | cons s rest ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

lemma list_sum_le_length_mul (steps : List (ChildStep n K k)) (f : ChildStep n K k → ℕ) (c : ℕ)
    (h : ∀ s ∈ steps, f s ≤ c) : (steps.map f).sum ≤ steps.length * c := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := h s List.mem_cons_self
      have h2 := ih fun t ht => h t (List.mem_cons_of_mem s ht)
      omega

lemma list_sum_le_length_mul_real (steps : List (ChildStep n K k)) (f : ChildStep n K k → ℝ)
    (c : ℝ) (h : ∀ s ∈ steps, f s ≤ c) : (steps.map f).sum ≤ steps.length * c := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h s List.mem_cons_self
      have h2 := ih fun t ht => h t (List.mem_cons_of_mem s ht)
      push_cast
      linarith

end StepGrants

/-! ### The base case, the audience readings and the root -/

section FragUse

variable {n K k : ℕ}

lemma P0_le_Ocap (K j : ℕ) : P0 ≤ Ocap K j := by
  have := P0_succ_le_Ocap K j; omega

/-- **Base case.** A return that hands each title at most `P0` pieces in one pass, with runs over
the joint blocks at most `R0 K` (one run per block and `O(m_H)` special pieces), satisfies the
invariant at any level whose weights fit `603 A_{j-1}`. -/
theorem denseGrantsFrag_of_singlePass {K j : ℕ} {β : Type*} [DecidableEq β]
    {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n} {blk : Fin k → β}
    {g : Fin k → List CakeSlot} (hP : ∀ l, (g l).length ≤ P0)
    (hwt : ((∑ l, wt G rd l : ℕ) : ℝ) ≤ 603 * GlobalComplexity.budgetA K (j - 1))
    (hruns : blockRuns blk g ≤ R0 K) : DenseGrantsFrag K j G rd blk g := by
  refine ⟨fun l => (g l).length, fun _ => 0, fun l => by simp, fun l => (hP l).trans (P0_le_Ocap K j),
    fun l _ => (hP l).trans (Nat.le_succ _), ?_, by simp, hruns.trans (R0_le_Rcap K j)⟩
  have h1 : (∑ l, (g l).length * wt G rd l) ≤ P0 * ∑ l, wt G rd l := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ (hP l)
  have h1r : ((∑ l, (g l).length * wt G rd l : ℕ) : ℝ) ≤ 16 * ((∑ l, wt G rd l : ℕ) : ℝ) := by
    have : ((∑ l, (g l).length * wt G rd l : ℕ) : ℝ) ≤ ((P0 * ∑ l, wt G rd l : ℕ) : ℝ) := by
      exact_mod_cast h1
    unfold P0 at this; push_cast at this ⊢; linarith
  have hA := budgetA_nonneg' K (j - 1)
  unfold Dcoef
  linarith

/-- A return without grants satisfies the invariant. -/
lemma denseGrantsFrag_nil (K j : ℕ) {β : Type*} [DecidableEq β] (G : BipOpenGraph (Fin k) (Fin k))
    (rd : Fin k → Fin n) (blk : Fin k → β) :
    DenseGrantsFrag K j G rd blk (fun _ => []) := by
  refine ⟨fun _ => 0, fun _ => 0, fun l => by simp, fun l => Nat.zero_le _,
    fun l _ => Nat.zero_le _, ?_, by simp, ?_⟩
  · simp only [zero_mul, Finset.sum_const_zero, Nat.cast_zero]
    unfold Dcoef; have := budgetA_nonneg' K (j - 1); positivity
  · have : blockRuns blk (fun _ : Fin k => ([] : List CakeSlot)) = 0 := by
      unfold blockRuns
      refine Finset.sum_eq_zero fun b _ => ?_
      have : grantUnion (fun _ : Fin k => ([] : List CakeSlot))
          (Finset.univ.filter fun l => blk l = b) = ∅ := by simp [grantUnion]
      rw [this]
      exact Nat.le_zero.mp (runCount_le List.Pairwise.nil (by simp))
    rw [this]; exact Nat.zero_le _

/-- A discrepancy hands out no grants. -/
lemma denseOutFrag_discrepancy (K j : ℕ) {β : Type*} [DecidableEq β]
    (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) (blk : Fin k → β) (D : CakeSlot)
    (i₁ i₂ : Fin k) : DenseOutFrag K j G rd blk (.discrepancy D i₁ i₂) :=
  denseGrantsFrag_nil K j G rd blk

/-- Pieces weighted by a weight of at most `k + 1` cost at most the invariant's two budgets. -/
lemma sum_len_mul_le {K j : ℕ} {β : Type*} [DecidableEq β] {G : BipOpenGraph (Fin k) (Fin k)}
    {rd : Fin k → Fin n} {blk : Fin k → β} {g : Fin k → List CakeSlot}
    (hK : 25600 ^ 50 ≤ K) (hkK : k ≤ K) (hj1 : 1 ≤ j) (hj : j ≤ GlobalComplexity.levelsH K + 1)
    (hfrag : DenseGrantsFrag K j G rd blk g) (w : Fin k → ℕ) (hw : ∀ l, w l ≤ wt G rd l)
    (hwk : ∀ l, w l ≤ k + 1) :
    ((∑ l, (g l).length * w l : ℕ) : ℝ) ≤ (Dcoef + 1) * GlobalComplexity.budgetA K (j - 1) := by
  obtain ⟨o, e, hW⟩ := hfrag
  have h1 : ∑ l, (g l).length * w l ≤ ∑ l, o l * wt G rd l + (k + 1) * ∑ l, e l := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    calc (g l).length * w l ≤ (o l + e l) * w l := Nat.mul_le_mul_right _ (hW.len_le l)
      _ = o l * w l + e l * w l := by ring
      _ ≤ o l * wt G rd l + (k + 1) * e l := by
          have := Nat.mul_le_mul_left (o l) (hw l)
          have := Nat.mul_le_mul_left (e l) (hwk l)
          nlinarith
  have h1r : ((∑ l, (g l).length * w l : ℕ) : ℝ) ≤
      ((∑ l, o l * wt G rd l : ℕ) : ℝ) + ((k : ℝ) + 1) * ((∑ l, e l : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hE : ((∑ l, e l : ℕ) : ℝ) ≤ (Ecap K j : ℝ) := by exact_mod_cast hW.esum
  have hkE : ((k : ℝ) + 1) * ((∑ l, e l : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * (Ecap K j : ℝ) := by
    have hk : (k : ℝ) ≤ K := by exact_mod_cast hkK
    exact mul_le_mul (by linarith) hE (by positivity) (by positivity)
  have hKE := K_succ_mul_Ecap_le hK hj1 hj
  have hA := budgetA_nonneg' K (j - 1)
  have hw' := hW.wsum
  linarith

/-- **Reading the audiences (spec item 5).** Every title's grants can be read in its incoming class
readers `titleReaders inp l` with at most `(Dcoef + 1) A_{j-1}` queries in total. -/
theorem sum_titleReaders_le_of_frag {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {g : Fin k → List CakeSlot}
    (hfrag : DenseGrantsFrag K inp.j inp.G inp.reader blk g) :
    ((∑ l, (g l).length * (OracleDenseAuditG3.titleReaders inp l).card : ℕ) : ℝ) ≤
      (Dcoef + 1) * GlobalComplexity.budgetA K (inp.j - 1) := by
  refine sum_len_mul_le (k25_of_cutoff hinp.K_cutoff) hinp.k_le
    (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le hfrag _
    (fun l => card_image_readers_le_wt _ _ l) (fun l => ?_)
  unfold OracleDenseAuditG3.titleReaders
  refine Finset.card_image_le.trans ?_
  unfold BipOpenGraph.readers
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Read every title's grants in its incoming class readers. -/
noncomputable def evalRecutLayoutScores (inp : EnclosedLevelInput n K k)
    (g : Fin k → List CakeSlot) : RWTree n (Fin k → CakeSlot → Fin n → ℝ) :=
  runFin k fun l => OracleDenseAuditG3.evalTable (OracleDenseAuditG3.titleReaders inp l) (g l)

/-- **The audience readings of a recut layout.** They are exact, and cost at most
`(Dcoef + 1) A_{j-1}` queries. -/
theorem evalRecutLayoutScores_spec {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {g : Fin k → List CakeSlot}
    (hfrag : DenseGrantsFrag K inp.j inp.G inp.reader blk g) :
    SpecDep V (fun tbl q => (∀ l, ∀ S ∈ g l, ∀ r ∈ OracleDenseAuditG3.titleReaders inp l,
        tbl l S r = (V r).val S.toSet) ∧
      (q : ℝ) ≤ (Dcoef + 1) * GlobalComplexity.budgetA K (inp.j - 1))
      (evalRecutLayoutScores inp g) := by
  have hs := spec_runFin (V := V) k
    (fun l tbl => ∀ S ∈ g l, ∀ r ∈ OracleDenseAuditG3.titleReaders inp l, tbl S r = (V r).val S.toSet)
    (fun l => (g l).length * (OracleDenseAuditG3.titleReaders inp l).card)
    (fun l => OracleDenseAuditG3.evalTable (OracleDenseAuditG3.titleReaders inp l) (g l))
    (fun l => OracleDenseAuditG3.evalTable_spec V _ _)
  refine (SpecDep.of_spec hs).mono fun tbl q ⟨htbl, hq⟩ => ⟨htbl, ?_⟩
  have hb := sum_titleReaders_le_of_frag hinp hfrag
  have hq' : (q : ℝ) ≤ ((∑ l, (g l).length * (OracleDenseAuditG3.titleReaders inp l).card : ℕ) : ℝ) := by
    exact_mod_cast hq
  linarith

/-- Constant of the root bound: reading a stopped account costs at most `(2 Dcoef + 3) A_{j-1}`. -/
noncomputable def C_w_h1 : ℝ := 2 * Dcoef + 3

lemma sum_edges_eq (G : BipOpenGraph (Fin k) (Fin k)) (f : Fin k → ℕ) :
    ∑ e ∈ G.edges, f e.2 = ∑ l, f l * G.titleDeg l := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := G.edges) (t := Finset.univ) (g := fun e => e.2)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2]), Finset.sum_const,
    smul_eq_mul, mul_comm]
  congr 1
  unfold BipOpenGraph.titleDeg BipOpenGraph.readers
  refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun e₁ h₁ e₂ h₂ h => ?_) (fun a ha => ?_)
  · have hm := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hm.2]; exact hm.1
  · obtain ⟨-, h1⟩ := Finset.mem_filter.mp h₁
    obtain ⟨-, h2⟩ := Finset.mem_filter.mp h₂
    exact Prod.ext h (h1.trans h2.symm)
  · exact ⟨(a, l), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl⟩, rfl⟩

/-- **The root reads its account within its budget (`HeldBound`).** At the genuine root every row
reads its own measure, so the invariant weighs every title by its degree. Reading the grants on the
pruned graph and the held chart then fits `levelWorkBudget C_w K j₀` for `C_w ≥ C_w_h1`. -/
theorem heldBound_of_denseOutFrag_root {C_w : ℝ} (hCw : C_w_h1 ≤ C_w) {V : Fin n → CakeValuation}
    {j₀ : ℕ} {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V) (hroot : inp.j = j₀)
    {β : Type*} [DecidableEq β] {blk : Fin k → β} {acct : EnclosedAccount k}
    (kind : EnclosedDivKind k) (hG : acct.G_div.edges ⊆ inp.G.edges)
    (hfrag : DenseGrantsFrag K inp.j inp.G inp.reader blk acct.grants)
    (hE : acct.E.length ≤ divSlotCap K inp.j) :
    OracleDenseLoop.HeldBound C_w inp (.earlyDivision acct kind) := by
  have h25 := k25_of_cutoff hinp.K_cutoff
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hinj : Function.Injective inp.reader := by
    intro a b h
    rw [hinp.root_reader hroot a, hinp.root_reader hroot b] at h
    exact inp.buyers.injective h
  have hwt : ∀ l, wt inp.G inp.reader l = inp.G.titleDeg l + 1 :=
    fun l => wt_of_not_priv (not_isPrivT_of_injective hinj)
  refine ⟨?_, ?_⟩
  · -- the grants on the pruned graph
    have hsum : ∑ e ∈ acct.G_div.edges, (acct.grants e.2).length ≤
        ∑ l, (acct.grants l).length * inp.G.titleDeg l := by
      rw [← sum_edges_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => Nat.zero_le _)
    have hdeg : ∀ l, inp.G.titleDeg l ≤ k + 1 := by
      intro l
      unfold BipOpenGraph.titleDeg BipOpenGraph.readers
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hb := sum_len_mul_le h25 hinp.k_le hj1 hinp.j_le hfrag (fun l => inp.G.titleDeg l)
      (fun l => by rw [hwt]; omega) hdeg
    have hdiv := k_mul_divSlotCap_le hinp.K_cutoff hinp.k_le hinp.j_le
    have hEr : ((2 * k * (acct.E.length + 1) : ℕ) : ℝ) ≤
        ((2 * k * (divSlotCap K inp.j + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.succ_le_succ hE)
    have hcost : (OracleDenseLoop.accountReadCost acct : ℝ) ≤
        2 * ((∑ l, (acct.grants l).length * inp.G.titleDeg l : ℕ) : ℝ) +
          ((2 * k * (acct.E.length + 1) : ℕ) : ℝ) := by
      unfold OracleDenseLoop.accountReadCost
      have : ((∑ e ∈ acct.G_div.edges, (acct.grants e.2).length : ℕ) : ℝ) ≤
          ((∑ l, (acct.grants l).length * inp.G.titleDeg l : ℕ) : ℝ) := by exact_mod_cast hsum
      push_cast at this ⊢
      linarith
    have hA := budgetA_nonneg' K (inp.j - 1)
    have hW : C_w * GlobalComplexity.budgetA K (inp.j - 1) ≤ levelWorkBudget C_w K inp.j := by
      rw [levelWorkBudget_eq_budgetA]
      have hC : 0 ≤ C_w := le_trans (by unfold C_w_h1 Dcoef; norm_num) hCw
      have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
      have : C_w * GlobalComplexity.budgetA K (inp.j - 1) ≤
          C_w * (128 : ℝ) ^ (inp.j - 1) * GlobalComplexity.budgetA K (inp.j - 1) := by
        have := mul_le_mul_of_nonneg_left h128 (mul_nonneg hC hA)
        nlinarith
      exact this
    have hCA : C_w_h1 * GlobalComplexity.budgetA K (inp.j - 1) ≤
        C_w * GlobalComplexity.budgetA K (inp.j - 1) := mul_le_mul_of_nonneg_right hCw hA
    unfold C_w_h1 at hCA
    linarith
  · exact (Nat.succ_le_succ hE).trans
      (divSlotCap_add_one_le_atoms_cap hinp.K_cutoff hinp.K_lt inp.j)

end FragUse
/-! ### One dense level preserves the invariant -/

section Preserve

variable {n K k : ℕ}

/-- The degrees lost between two graphs sum to the lost edges. -/
lemma sum_titleDeg_sub {G G' : BipOpenGraph (Fin k) (Fin k)} (h : G'.edges ⊆ G.edges) :
    ∑ l, (G.titleDeg l - G'.titleDeg l) = G.numEdges - G'.numEdges := by
  rw [Finset.sum_tsub_distrib _ (fun l _ => GlobalComplexity.titleDeg_le_of_subset h l),
    BipOpenGraph.sum_titleDeg, BipOpenGraph.sum_titleDeg]

lemma sum_list_comm_on (steps : List (ChildStep n K k)) (S : Finset (Fin k))
    (f : ChildStep n K k → Fin k → ℕ) :
    ∑ l ∈ S, (steps.map fun s => f s l).sum = (steps.map fun s => ∑ l ∈ S, f s l).sum := by
  induction steps with
  | nil => simp
  | cons s rest ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- **One child, seen from the parent (Appendix H.2).** A child's ordinary pieces at the titles
that stay public in the child partition, weighted by the parent's degrees, cost at most its own
weighted count, plus the edges the parent lost before the child started, plus the titles that the
child saw as private. -/
lemma step_pub_weight_le {K j : ℕ} {G Gs : BipOpenGraph (Fin k) (Fin k)} {rd' : Fin k → Fin n}
    {β : Type*} [DecidableEq β] {blk' : Fin k → β} {gs : Fin k → List CakeSlot}
    {os es : Fin k → ℕ} (hW : FragWitness K (j + 1) Gs rd' blk' gs os es)
    (hsub : Gs.edges ⊆ G.edges)
    (hshrink : (G.numEdges : ℝ) - (Gs.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hpub : ((∑ l ∈ PubTitles G rd', (G.titleDeg l + 1) : ℕ) : ℝ) ≤
      603 * GlobalComplexity.budgetA K j) :
    ((∑ l ∈ PubTitles G rd', os l * (G.titleDeg l + 1) : ℕ) : ℝ) ≤
      Dcoef * GlobalComplexity.budgetA K j +
        (Ocap K (j + 1) : ℝ) * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) +
        17 * (603 * GlobalComplexity.budgetA K j) := by
  have hpt : ∀ l, os l * (G.titleDeg l + 1) ≤ os l * wt Gs rd' l +
      Ocap K (j + 1) * (G.titleDeg l - Gs.titleDeg l) + (P0 + 1) * (G.titleDeg l + 1) := by
    intro l
    by_cases hp : IsPrivT Gs rd' l
    · have := Nat.mul_le_mul_right (G.titleDeg l + 1) (hW.o_priv l hp)
      omega
    · rw [wt_of_not_priv hp]
      have hdeg := GlobalComplexity.titleDeg_le_of_subset hsub l
      have h1 : os l * (G.titleDeg l + 1) =
          os l * (Gs.titleDeg l + 1) + os l * (G.titleDeg l - Gs.titleDeg l) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 := Nat.mul_le_mul_right (G.titleDeg l - Gs.titleDeg l) (hW.o_le l)
      omega
  have hsum : ∑ l ∈ PubTitles G rd', os l * (G.titleDeg l + 1) ≤
      ∑ l, os l * wt Gs rd' l + Ocap K (j + 1) * (G.numEdges - Gs.numEdges) +
        (P0 + 1) * ∑ l ∈ PubTitles G rd', (G.titleDeg l + 1) := by
    calc ∑ l ∈ PubTitles G rd', os l * (G.titleDeg l + 1)
        ≤ ∑ l ∈ PubTitles G rd', (os l * wt Gs rd' l +
            Ocap K (j + 1) * (G.titleDeg l - Gs.titleDeg l) + (P0 + 1) * (G.titleDeg l + 1)) :=
          Finset.sum_le_sum fun l _ => hpt l
      _ = ∑ l ∈ PubTitles G rd', (os l * wt Gs rd' l +
            Ocap K (j + 1) * (G.titleDeg l - Gs.titleDeg l)) +
            (P0 + 1) * ∑ l ∈ PubTitles G rd', (G.titleDeg l + 1) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ l, (os l * wt Gs rd' l + Ocap K (j + 1) * (G.titleDeg l - Gs.titleDeg l)) +
            (P0 + 1) * ∑ l ∈ PubTitles G rd', (G.titleDeg l + 1) :=
          Nat.add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)) _
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_titleDeg_sub hsub]
  have hle : Gs.numEdges ≤ G.numEdges := Finset.card_le_card hsub
  have hcast : (((G.numEdges - Gs.numEdges : ℕ)) : ℝ) = (G.numEdges : ℝ) - (Gs.numEdges : ℝ) := by
    push_cast [Nat.cast_sub hle]; ring
  have hw := hW.wsum
  rw [Nat.add_sub_cancel] at hw
  have hsumR : ((∑ l ∈ PubTitles G rd', os l * (G.titleDeg l + 1) : ℕ) : ℝ) ≤
      ((∑ l, os l * wt Gs rd' l : ℕ) : ℝ) +
        (Ocap K (j + 1) : ℝ) * ((G.numEdges - Gs.numEdges : ℕ) : ℝ) +
        17 * ((∑ l ∈ PubTitles G rd', (G.titleDeg l + 1) : ℕ) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hsum
    unfold P0 at this
    push_cast at this ⊢
    linarith
  rw [hcast] at hsumR
  have hO : (0 : ℝ) ≤ (Ocap K (j + 1) : ℝ) := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hshrink hO
  linarith

/-- **One dense level preserves the fragmentation invariant (Appendices H.1 and H.2).**

At a dense level `1 ≤ j ≤ H` with graph `G`, incoming partition `rd`, child partition `rd'` and
enclosing joint partition `blk`, suppose that
* the child partition is coarser than the incoming one, and the weights of both partitions fit the
  audience bounds of their levels (`sum_wt_le_budget`, `sum_pubTitles_deg_le`);
* the layout has at most `128^3` children, each started after fewer than `A_H` edges were lost,
  reading through `rd'`, and returning grants that satisfy the invariant at level `j + 1` for the
  refined joint partition `refineBlk G rd' blk`;
* `recut` is the pooled recut of the children's grants (`RecutPost`), and the level's own pieces
  `pl` and `ex` give each title at most `P0` pieces with at most `R0 K` runs over the joint blocks.

Then the call's grants `pl ++ recut ++ ex` satisfy the invariant at level `j`. -/
theorem denseGrantsFrag_recut {K j : ℕ} (hj1 : 1 ≤ j) (hjH : j ≤ GlobalComplexity.levelsH K)
    {G : BipOpenGraph (Fin k) (Fin k)} {rd rd' : Fin k → Fin n}
    (hco : ∀ a b, rd a = rd b → rd' a = rd' b)
    (hwt : ((∑ l, wt G rd l : ℕ) : ℝ) ≤ 603 * GlobalComplexity.budgetA K (j - 1))
    (hpub : ((∑ l ∈ PubTitles G rd', (G.titleDeg l + 1) : ℕ) : ℝ) ≤
      603 * GlobalComplexity.budgetA K j)
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (steps : List (ChildStep n K k)) (hlen : steps.length ≤ 128 ^ 3)
    (hstepG : ∀ s ∈ steps, s.input.G.edges ⊆ G.edges ∧
      (G.numEdges : ℝ) - (s.input.G.numEdges : ℝ) ≤
        GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hstepRd : ∀ s ∈ steps, ∀ a, s.input.reader a = rd' a)
    (hstepFrag : ∀ s ∈ steps,
      DenseOutFrag K (j + 1) s.input.G s.input.reader (refineBlk G rd' blk) s.out)
    (hL : GrantsPW (OracleDenseAuditG3.listGrants steps))
    {V : Fin n → CakeValuation} {recut : Fin k → List CakeSlot}
    (hrec : RecutPost V G rd' blk (OracleDenseAuditG3.listGrants steps) recut)
    (pl ex : Fin k → List CakeSlot)
    (hout : GrantsPW fun l => pl l ++ (recut l ++ ex l))
    (hPElen : ∀ l, (pl l).length + (ex l).length ≤ P0)
    (hPEruns : blockRuns blk (fun l => pl l ++ ex l) ≤ R0 K) :
    DenseGrantsFrag K j G rd blk (fun l => pl l ++ (recut l ++ ex l)) := by
  classical
  set L := OracleDenseAuditG3.listGrants steps with hLdef
  set blk' := refineBlk G rd' blk with hblk'
  set H := GlobalComplexity.levelsH K with hH
  -- the children's witnesses
  have hfr : ∀ s ∈ steps, ∃ o e : Fin k → ℕ,
      FragWitness K (j + 1) s.input.G rd' blk' (OracleDenseAuditG3.outGrants s.out) o e := by
    intro s hs
    have h := hstepFrag s hs
    have hr : s.input.reader = rd' := funext (hstepRd s hs)
    unfold DenseOutFrag DenseGrantsFrag at h
    rw [hr] at h
    exact h
  choose! os es hos using hfr
  -- the output, split into the level's own pieces and the recut
  have hperm : ∀ l, (pl l ++ (recut l ++ ex l)).Perm ((pl l ++ ex l) ++ recut l) := by
    intro l
    rw [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  obtain ⟨hPE, hR, hPER⟩ := (hout.perm hperm).split
  -- the decomposition
  set o : Fin k → ℕ := fun l => (pl l).length + (ex l).length +
    (if l ∈ PrivTitles G rd' then 1 else (steps.map fun s => os s l).sum) with ho
  set e : Fin k → ℕ := fun l =>
    if l ∈ PrivTitles G rd' then (recut l).length - 1 else (steps.map fun s => es s l).sum with he
  have hlenL : ∀ l, (L l).length ≤ (steps.map fun s => os s l).sum + (steps.map fun s => es s l).sum := by
    intro l
    rw [hLdef, length_listGrants, ← List.sum_map_add]
    exact List.sum_le_sum fun s hs => (hos s hs).len_le l
  have hosum : ∀ l, (steps.map fun s => os s l).sum ≤ 128 ^ 3 * Ocap K (j + 1) :=
    fun l => (list_sum_le_length_mul steps _ _ fun s hs => (hos s hs).o_le l).trans
      (Nat.mul_le_mul_right _ hlen)
  refine ⟨o, e, ⟨fun l => ?_, fun l => ?_, fun l hl => ?_, ?_, ?_, ?_⟩⟩
  · -- lengths
    simp only [List.length_append, ho, he]
    split_ifs with hp
    · omega
    · rw [hrec.pub l hp]
      have := hlenL l
      omega
  · -- ordinary pieces per title
    have hstep := Ocap_step (K := K) hjH
    have hP := P0_succ_le_Ocap K j
    have := hPElen l
    simp only [ho]
    split_ifs
    · omega
    · have := hosum l; omega
  · -- private titles
    have hp : l ∈ PrivTitles G rd' := mem_PrivTitles.mpr (isPrivT_of_coarse hco hl)
    have := hPElen l
    simp only [ho, hp, ↓reduceIte]
    omega
  · -- weighted ordinary pieces
    have hpt : ∀ l, o l * wt G rd l ≤ (P0 + 1) * wt G rd l +
        (if l ∈ PubTitles G rd' then (steps.map fun s => os s l).sum * (G.titleDeg l + 1) else 0) := by
      intro l
      have h1 := hPElen l
      have h2 := wt_le_deg G rd l
      simp only [ho]
      by_cases hp : l ∈ PrivTitles G rd'
      · have hnp : l ∉ PubTitles G rd' := fun h => (mem_PubTitles.mp h) (mem_PrivTitles.mp hp)
        simp only [hp, hnp, ↓reduceIte, add_zero]
        have := Nat.mul_le_mul_right (wt G rd l) (Nat.succ_le_succ h1)
        nlinarith
      · have hpp : l ∈ PubTitles G rd' := mem_PubTitles.mpr fun h => hp (mem_PrivTitles.mpr h)
        simp only [hp, hpp, ↓reduceIte]
        have h3 := Nat.mul_le_mul_left ((steps.map fun s => os s l).sum) h2
        have h4 := Nat.mul_le_mul_right (wt G rd l) h1
        nlinarith
    have hsum : ∑ l, o l * wt G rd l ≤ (P0 + 1) * ∑ l, wt G rd l +
        (steps.map fun s => ∑ l ∈ PubTitles G rd', os s l * (G.titleDeg l + 1)).sum := by
      calc ∑ l, o l * wt G rd l
          ≤ ∑ l, ((P0 + 1) * wt G rd l + (if l ∈ PubTitles G rd' then
              (steps.map fun s => os s l).sum * (G.titleDeg l + 1) else 0)) :=
            Finset.sum_le_sum fun l _ => hpt l
        _ = (P0 + 1) * ∑ l, wt G rd l + ∑ l ∈ PubTitles G rd',
              (steps.map fun s => os s l).sum * (G.titleDeg l + 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
        _ = _ := by
            rw [← sum_list_comm_on]
            congr 1
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [List.sum_map_mul_right]
    have hsumR : ((∑ l, o l * wt G rd l : ℕ) : ℝ) ≤ 17 * ((∑ l, wt G rd l : ℕ) : ℝ) +
        (steps.map fun s => ((∑ l ∈ PubTitles G rd', os s l * (G.titleDeg l + 1) : ℕ) : ℝ)).sum := by
      have h := (Nat.cast_le (α := ℝ)).mpr hsum
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_list_sum, List.map_map] at h
      have h17 : ((P0 + 1 : ℕ) : ℝ) = 17 := by unfold P0; norm_num
      rw [h17] at h
      exact h
    have hsteps := list_sum_le_length_mul_real steps
      (fun s => ((∑ l ∈ PubTitles G rd', os s l * (G.titleDeg l + 1) : ℕ) : ℝ)) _
      (fun s hs => step_pub_weight_le (hos s hs) (hstepG s hs).1 (hstepG s hs).2 hpub)
    have hlenR : (steps.length : ℝ) ≤ 128 ^ 3 := by exact_mod_cast hlen
    have hAj := budgetA_succ_eq K hj1
    have hA0 := budgetA_nonneg' K (j - 1)
    have hAH := budgetA_nonneg' K H
    have hO := Ocap_mul_budgetA_H_le (K := K) hj1 hjH
    have hX : (0 : ℝ) ≤ Dcoef * GlobalComplexity.budgetA K j +
        (Ocap K (j + 1) : ℝ) * GlobalComplexity.budgetA K H +
        17 * (603 * GlobalComplexity.budgetA K j) := by
      have := budgetA_nonneg' K j
      unfold Dcoef; positivity
    have hsteps' := hsteps.trans (mul_le_mul_of_nonneg_right hlenR hX)
    rw [hAj] at hsteps'
    unfold Dcoef at hsteps' ⊢
    nlinarith
  · -- extra pieces
    have hsplit : ∑ l, e l = ∑ l ∈ PrivTitles G rd', ((recut l).length - 1) +
        ∑ l ∈ Finset.univ.filter (fun l => l ∉ PrivTitles G rd'),
          (steps.map fun s => es s l).sum := by
      simp only [he]
      rw [Finset.sum_ite]
      congr 1
      congr 1
      ext l; simp
    have h1 := hrec.extra_le
    have h2 := blockRuns_listGrants_le blk' steps hL
    have h3 : (steps.map fun s => blockRuns blk' (OracleDenseAuditG3.outGrants s.out)).sum ≤
        128 ^ 3 * Rcap K (j + 1) :=
      (list_sum_le_length_mul steps _ _ fun s hs => (hos s hs).runs).trans
        (Nat.mul_le_mul_right _ hlen)
    have h4 : ∑ l ∈ Finset.univ.filter (fun l => l ∉ PrivTitles G rd'),
        (steps.map fun s => es s l).sum ≤ 128 ^ 3 * Ecap K (j + 1) := by
      calc _ ≤ ∑ l, (steps.map fun s => es s l).sum :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ = (steps.map fun s => ∑ l, es s l).sum := by
            rw [← sum_list_comm_on steps Finset.univ es]
        _ ≤ steps.length * Ecap K (j + 1) :=
            list_sum_le_length_mul steps _ _ fun s hs => (hos s hs).esum
        _ ≤ 128 ^ 3 * Ecap K (j + 1) := Nat.mul_le_mul_right _ hlen
    have h5 := Ecap_step (K := K) hjH
    rw [hsplit]
    nlinarith
  · -- runs over the joint blocks
    have h1 : blockRuns blk (fun l => pl l ++ (recut l ++ ex l)) ≤
        blockRuns blk (fun l => pl l ++ ex l) + blockRuns blk recut := by
      refine blockRuns_le_of_union blk (fun l => ?_) hPE hR hPER
      simp only [TK.slotListSet_append]
      ext x; simp only [Set.mem_union]; tauto
    have h2 : blockRuns blk recut = blockRuns blk L := blockRuns_congr blk hrec.union_blk
    have h3 : blockRuns blk L ≤ blockRuns blk' L :=
      blockRuns_le_of_refine blk blk' Prod.fst (fun _ => rfl) hL
    have h4 : blockRuns blk' L ≤
        (steps.map fun s => blockRuns blk' (OracleDenseAuditG3.outGrants s.out)).sum :=
      blockRuns_listGrants_le blk' steps hL
    have h5 : (steps.map fun s => blockRuns blk' (OracleDenseAuditG3.outGrants s.out)).sum ≤
        128 ^ 3 * Rcap K (j + 1) :=
      (list_sum_le_length_mul steps _ _ fun s hs => (hos s hs).runs).trans
        (Nat.mul_le_mul_right _ hlen)
    have h6 := Rcap_step (K := K) hjH
    omega

end Preserve
/-! ## Part 6: Glue to the layout loop and to a stopped layout -/

/-! ### Every child of a layout starts after fewer than `A_H` lost edges -/

section Leaves

variable {n : ℕ}

/-- Every leaf of a query tree satisfies `P`, whatever the answers. -/
inductive AllLeaves {α : Type} (P : α → Prop) : RWTree n α → Prop
  | pure {x : α} : P x → AllLeaves P (.pure x)
  | eval {i : Fin n} {a b : ℝ} {k : ℝ → RWTree n α} :
      (∀ r, AllLeaves P (k r)) → AllLeaves P (.eval i a b k)
  | cut {i : Fin n} {a t : ℝ} {k : ℝ → RWTree n α} :
      (∀ r, AllLeaves P (k r)) → AllLeaves P (.cut i a t k)

lemma allLeaves_true {α : Type} : ∀ t : RWTree n α, AllLeaves (fun _ => True) t
  | .pure _ => .pure trivial
  | .eval _ _ _ k => .eval fun r => allLeaves_true (k r)
  | .cut _ _ _ k => .cut fun r => allLeaves_true (k r)

lemma AllLeaves.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {t : RWTree n α}
    {f : α → RWTree n β} (h : AllLeaves P t) (hf : ∀ x, P x → AllLeaves Q (f x)) :
    AllLeaves Q (t.bind f) := by
  induction h with
  | pure hp => exact hf _ hp
  | eval _ ih => exact .eval fun r => ih r
  | cut _ ih => exact .cut fun r => ih r

lemma AllLeaves.map {α β : Type} {P : α → Prop} {Q : β → Prop} {t : RWTree n α} {f : α → β}
    (h : AllLeaves P t) (hf : ∀ x, P x → Q (f x)) : AllLeaves Q (t.map f) := by
  unfold RWTree.map
  exact h.bind fun x hx => .pure (hf x hx)

/-- A property of every leaf holds along every run. -/
lemma specDep_and_leaves {α : Type} {V : Fin n → CakeValuation} {post : α → ℕ → Prop}
    {P : α → Prop} {t : RWTree n α} (hs : SpecDep V post t) (hl : AllLeaves P t) :
    SpecDep V (fun x m => post x m ∧ P x) t := by
  induction hs with
  | pure hp => cases hl with | pure h => exact .pure ⟨hp, h⟩
  | eval ha hab hb _ ih => cases hl with | eval h => exact .eval ha hab hb (ih (h _))
  | cut ha ha1 ht0 ht1 _ ih =>
      cases hl with | cut h => exact .cut ha ha1 ht0 ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (h b)

end Leaves

section LoopShrink

variable {n K k : ℕ}

/-- The children that `loopFrom` starts from an entrance that lost at most `A_H` edges all lost at
most `A_H` edges: a child continues the list only while the layout has not stopped. -/
theorem loopFrom_shrink (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    (inp : EnclosedLevelInput n K k) :
    ∀ (f : ℕ) (cur : EnclosedLevelInput n K k),
      (inp.G.numEdges : ℝ) - (cur.G.numEdges : ℝ) ≤
        GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) →
      AllLeaves (fun L : List (ChildStep n K k) => ∀ s ∈ L,
          (inp.G.numEdges : ℝ) - (s.input.G.numEdges : ℝ) ≤
            GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
        (OracleDenseLoop.loopFrom child inp f cur) := by
  classical
  intro f
  induction f with
  | zero => intro cur _; exact .pure fun s hs => by simp at hs
  | succ f ih =>
      intro cur hcur
      have hsingle : ∀ (o : EnclosedLevelOutcome k) (q : ℕ),
          AllLeaves (fun L : List (ChildStep n K k) => ∀ s ∈ L,
            (inp.G.numEdges : ℝ) - (s.input.G.numEdges : ℝ) ≤
              GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
            (RWTree.pure (n := n) [⟨cur, o, q⟩]) := by
        intro o q
        refine .pure fun s hs => ?_
        rw [List.mem_singleton] at hs
        subst hs
        exact hcur
      unfold OracleDenseLoop.loopFrom
      refine (allLeaves_true _).bind fun p _ => ?_
      obtain ⟨out, q⟩ := p
      split
      · exact hsingle _ _
      · rename_i hns
        cases out with
        | continued g T G' M' newA =>
            dsimp only
            refine AllLeaves.eval fun vW' => ?_
            refine (ih _ ?_).map fun L hL s hs => ?_
            · have hst : ¬ OracleDenseLoop.StopsLayout inp ⟨cur, .continued g T G' M' newA, q⟩ :=
                fun h => hns (Or.inl h)
              simp only [OracleDenseLoop.StopsLayout, not_or] at hst
              have h4 := hst.2.2.2
              change ¬ (GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) ≤
                (inp.G.numEdges : ℝ) - (G'.numEdges : ℝ)) at h4
              change (inp.G.numEdges : ℝ) - (G'.numEdges : ℝ) ≤ _
              linarith [not_le.mp h4]
            · rcases List.mem_cons.mp hs with rfl | hs'
              · exact hcur
              · exact hL s hs'
        | completed g M => exact hsingle _ _
        | earlyDivision acct kind => exact hsingle _ _
        | discrepancy D i₁ i₂ => exact hsingle _ _

/-- **Companion to `runOneLayoutLoop_spec`.** When a layout starts on the call's own graph, every
child of its list starts after fewer than `A_H` edges have disappeared from that graph
(Appendix H.2). -/
theorem runOneLayoutLoop_shrink
    (child : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    {inp start : EnclosedLevelInput n K k} (hstart : start.G = inp.G)
    {V : Fin n → CakeValuation} {post : List (ChildStep n K k) → ℕ → Prop}
    (hs : SpecDep V post (OracleDenseLoop.runOneLayoutLoop child inp start)) :
    SpecDep V (fun L m => post L m ∧ ∀ s ∈ L,
        (inp.G.numEdges : ℝ) - (s.input.G.numEdges : ℝ) ≤
          GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
      (OracleDenseLoop.runOneLayoutLoop child inp start) := by
  refine specDep_and_leaves hs (loopFrom_shrink child inp _ start ?_)
  rw [hstart, sub_self]
  exact budgetA_nonneg' K _

end LoopShrink

/-! ### The recut of a stopped layout -/

section LayoutRecut

variable {n K k : ℕ}

/-- Along a layout, every child's graph lies in the first child's graph. -/
theorem chain_graphs_all {C_w : ℝ} {V : Fin n → CakeValuation} :
    ∀ (s : ChildStep n K k) (rest : List (ChildStep n K k)),
      OracleDenseAuditG3.FeedsChain (s :: rest) → (∀ t ∈ s :: rest, t.out.Sem C_w V t.input) →
      ∀ t ∈ s :: rest, t.input.G.edges ⊆ s.input.G.edges
  | s, [], _, _, t, ht => by rw [List.mem_singleton] at ht; subst ht; exact subset_rfl
  | s, s' :: rest, hch, hsem, t, ht => by
      obtain ⟨g, T, G', M', newA, hout, -, -, -, -, -, -, hG, -⟩ :=
        OracleDenseAuditG3.feeds_cont hch.1
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact subset_rfl
      · have ih := chain_graphs_all s' rest hch.2
          (fun u hu => hsem u (List.mem_cons_of_mem s hu)) t ht'
        have hs := hsem s List.mem_cons_self
        rw [hout] at hs
        rw [hG] at ih
        exact ih.trans hs.2.2.1

/-- What a valid layout record gives the recut: the children's grants and the last child's held
pieces cover the layout's working slot, and every child reads through the layout's readers. -/
lemma layout_facts {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp child : EnclosedLevelInput n K k} {s : ChildStep n K k} {rest : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp child (s :: rest)) :
    s.input = child ∧ OracleDenseAuditG3.FeedsChain (s :: rest) ∧
      (∀ t ∈ s :: rest, t.out.Sem C_w V t.input) ∧
      OracleDenseAuditG3.SetCover child.W_slot.toSet (OracleDenseAuditG3.listGrants (s :: rest))
        (OracleDenseAuditG3.outRest ((s :: rest).getLast (List.cons_ne_nil _ _)).input.W_slot
          ((s :: rest).getLast (List.cons_ne_nil _ _)).out) := by
  obtain ⟨s', rest', heq, hstart⟩ := hrec.head
  obtain ⟨rfl, rfl⟩ := List.cons.inj heq
  have hch := OracleDenseAuditG3.feedsChain_of_indexed _ hrec.chained
  have hsem : ∀ t ∈ s :: rest, t.out.Sem C_w V t.input := fun t ht => (hrec.valid t ht).2.2
  have hcov := OracleDenseAuditG3.chain_cover s rest hch hsem
  rw [hstart] at hcov
  exact ⟨hstart, hch, hsem, hcov⟩

/-- **The pooled recut of a stopped layout (Appendix H.1).** The recut grants and the last child's
held pieces cover the working slot, every open reader sees in its child class measure exactly the
old value of the title's grants, and the cells are recut as `RecutPost` says. -/
theorem recutStoppedLayoutPriv_spec {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp child : EnclosedLevelInput n K k} {s : ChildStep n K k} {rest : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp child (s :: rest)) {β : Type*} [DecidableEq β]
    (blk : Fin k → β) :
    RWTree.Spec V (fun recut =>
        OracleDenseAuditG3.SetCover child.W_slot.toSet recut
          (OracleDenseAuditG3.outRest ((s :: rest).getLast (List.cons_ne_nil _ _)).input.W_slot
            ((s :: rest).getLast (List.cons_ne_nil _ _)).out) ∧
        (∀ i l, (i, l) ∈ child.G.edges →
          (V (child.reader i)).val (TK.slotListSet (recut l)) =
            OracleDenseAuditG3.listVal (V (child.reader i))
              (OracleDenseAuditG3.listGrants (s :: rest) l)) ∧
        RecutPost V child.G child.reader blk (OracleDenseAuditG3.listGrants (s :: rest)) recut)
      (recutCost child.G child.reader blk (OracleDenseAuditG3.listGrants (s :: rest)))
      (recutStoppedLayoutPriv child.G child.reader blk
        (OracleDenseAuditG3.listGrants (s :: rest))) := by
  obtain ⟨-, -, -, hcov⟩ := layout_facts hrec
  have hL := GrantsPW.ofSetCover hcov
  refine RWTree.Spec.mono_post (fun recut hp => ⟨hp.setCover hcov, fun i l hil => hp.val_eq hL hil,
    hp⟩) (recutStoppedLayoutPriv_tree_spec V _ _ blk _ hL)

/-- Constant of the recut's query bound. -/
noncomputable def C_recut : ℝ := 3

/-- **Queries of the recut (spec item 3).** When the children's grants satisfy the invariant at
level `j + 1`, the recut asks at most `3 A_{j-1}` queries. -/
theorem recutCost_le_budget {K j : ℕ} (hK : K_0_cutoff TK.C_star_trial ≤ K) (hkK : k ≤ K)
    (hj1 : 1 ≤ j) (hjH : j ≤ GlobalComplexity.levelsH K) {G : BipOpenGraph (Fin k) (Fin k)}
    {rd' : Fin k → Fin n} {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (steps : List (ChildStep n K k)) (hlen : steps.length ≤ 128 ^ 3)
    (hstepFrag : ∀ s ∈ steps,
      DenseOutFrag K (j + 1) s.input.G s.input.reader (refineBlk G rd' blk) s.out)
    (hL : GrantsPW (OracleDenseAuditG3.listGrants steps)) :
    (recutCost G rd' blk (OracleDenseAuditG3.listGrants steps) : ℝ) ≤
      C_recut * GlobalComplexity.budgetA K (j - 1) := by
  set L := OracleDenseAuditG3.listGrants steps
  set blk' := refineBlk G rd' blk
  have h25 := k25_of_cutoff hK
  have h1 := recutCost_le (G := G) (rd := rd') (blk := blk) L
  -- pieces of the children's grants
  have hpieces : ∀ s ∈ steps, ((∑ l, (OracleDenseAuditG3.outGrants s.out l).length : ℕ) : ℝ) ≤
      Dcoef * GlobalComplexity.budgetA K j + (Ecap K (j + 1) : ℝ) := by
    intro s hs
    obtain ⟨o, e, hW⟩ := hstepFrag s hs
    have hn : ∑ l, (OracleDenseAuditG3.outGrants s.out l).length ≤
        ∑ l, o l * wt s.input.G s.input.reader l + ∑ l, e l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      have h1 := hW.len_le l
      have h2 := Nat.mul_le_mul_left (o l) (one_le_wt s.input.G s.input.reader l)
      omega
    have hw := hW.wsum
    rw [Nat.add_sub_cancel] at hw
    have he : ((∑ l, e l : ℕ) : ℝ) ≤ (Ecap K (j + 1) : ℝ) := by exact_mod_cast hW.esum
    have hnR : ((∑ l, (OracleDenseAuditG3.outGrants s.out l).length : ℕ) : ℝ) ≤
        ((∑ l, o l * wt s.input.G s.input.reader l : ℕ) : ℝ) + ((∑ l, e l : ℕ) : ℝ) := by
      exact_mod_cast hn
    linarith
  have hsumL : ∑ l ∈ PrivTitles G rd', (L l).length ≤
      (steps.map fun s => ∑ l, (OracleDenseAuditG3.outGrants s.out l).length).sum := by
    calc ∑ l ∈ PrivTitles G rd', (L l).length ≤ ∑ l, (L l).length :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by
          simp only [L, length_listGrants]
          exact sum_list_comm_on steps Finset.univ _
  have hsumR : ((∑ l ∈ PrivTitles G rd', (L l).length : ℕ) : ℝ) ≤
      128 ^ 3 * (Dcoef * GlobalComplexity.budgetA K j + (Ecap K (j + 1) : ℝ)) := by
    have h2 := (Nat.cast_le (α := ℝ)).mpr hsumL
    rw [Nat.cast_list_sum, List.map_map] at h2
    have h3 := list_sum_le_length_mul_real steps _ _ hpieces
    have hlenR : (steps.length : ℝ) ≤ 128 ^ 3 := by exact_mod_cast hlen
    have hX : (0 : ℝ) ≤ Dcoef * GlobalComplexity.budgetA K j + (Ecap K (j + 1) : ℝ) := by
      have := budgetA_nonneg' K j; unfold Dcoef; positivity
    have h4 := mul_le_mul_of_nonneg_right hlenR hX
    exact h2.trans (le_of_eq_of_le rfl (h3.trans h4))
  have hruns : blockRuns blk' L ≤ 128 ^ 3 * Rcap K (j + 1) :=
    (blockRuns_listGrants_le blk' steps hL).trans
      ((list_sum_le_length_mul steps _ _ fun s hs => (hstepFrag s hs).choose_spec.choose_spec.runs).trans
        (Nat.mul_le_mul_right _ hlen))
  have hE := Ecap_step (K := K) hjH
  have hEj := K_succ_mul_Ecap_le h25 hj1 (by omega : j ≤ GlobalComplexity.levelsH K + 1)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by have := (Nat.cast_nonneg (α := ℝ) K); linarith
  have hE0 : (0 : ℝ) ≤ (Ecap K j : ℝ) := Nat.cast_nonneg _
  have hEle : (Ecap K j : ℝ) ≤ 1 / 2 * GlobalComplexity.budgetA K (j - 1) := by nlinarith
  have hER : (128 : ℝ) ^ 3 * ((Ecap K (j + 1) : ℝ) + (Rcap K (j + 1) : ℝ)) ≤ (Ecap K j : ℝ) := by
    exact_mod_cast hE
  have hrunsR : (blockRuns blk' L : ℝ) ≤ 128 ^ 3 * (Rcap K (j + 1) : ℝ) := by exact_mod_cast hruns
  have hkA : (k : ℝ) ≤ GlobalComplexity.budgetA K (j - 1) :=
    le_trans (by exact_mod_cast hkK) (K_le_budgetA h25 (by omega))
  have hAj := budgetA_succ_eq K hj1
  have hA0 := budgetA_nonneg' K (j - 1)
  have h1R : (recutCost G rd' blk L : ℝ) ≤ ((∑ l ∈ PrivTitles G rd', (L l).length : ℕ) : ℝ) +
      (blockRuns blk' L : ℝ) + (k : ℝ) := by exact_mod_cast h1
  rw [hAj] at hsumR
  unfold C_recut
  unfold Dcoef at hsumR
  nlinarith

/-- **The invariant after the recut of a stopped layout.** This assembles
`denseGrantsFrag_recut` from a valid layout record of the call `inp` started at the valid child
entrance `child` on the same graph, with a child partition coarser than the incoming one. -/
theorem denseGrantsFrag_of_layout {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp child : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hchild : child.Valid j₀ V)
    (hchildj : child.j = inp.j + 1) (hchildG : child.G = inp.G)
    (hco : ∀ a b, inp.reader a = inp.reader b → child.reader a = child.reader b)
    {s : ChildStep n K k} {rest : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp child (s :: rest))
    (hshrink : ∀ t ∈ s :: rest, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hstepFrag : ∀ t ∈ s :: rest, DenseOutFrag K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G child.reader blk) t.out)
    {recut : Fin k → List CakeSlot}
    (hpost : RecutPost V child.G child.reader blk (OracleDenseAuditG3.listGrants (s :: rest)) recut)
    (pl ex : Fin k → List CakeSlot) (hout : GrantsPW fun l => pl l ++ (recut l ++ ex l))
    (hPElen : ∀ l, (pl l).length + (ex l).length ≤ P0)
    (hPEruns : blockRuns blk (fun l => pl l ++ ex l) ≤ R0 K) :
    DenseGrantsFrag K inp.j inp.G inp.reader blk (fun l => pl l ++ (recut l ++ ex l)) := by
  obtain ⟨hstart, hch, hsem, hcov⟩ := layout_facts hrec
  rw [hchildG] at hpost
  have hpub := sum_pubTitles_deg_le hchild
  rw [hchildG, hchildj, Nat.add_sub_cancel] at hpub
  refine denseGrantsFrag_recut (hinp.j₀_pos.trans hinp.j₀_le) hdense hco (sum_wt_le_budget hinp)
    hpub blk (s :: rest) hrec.length_le (fun t ht => ⟨?_, hshrink t ht⟩) (fun t ht a => ?_)
    hstepFrag (GrantsPW.ofSetCover hcov) hpost pl ex hout hPElen hPEruns
  · have := chain_graphs_all s rest hch hsem t ht
    rw [hstart, hchildG] at this
    exact this
  · have := (OracleDenseAuditG3.chain_frame s rest hch t ht).2.2.2.2 a
    rw [hstart] at this
    exact this

end LayoutRecut
/-! ## Part 7: The break caps of `TrialDenseScale` fit the level budget -/

section BreakCap

variable {K k : ℕ}

/-- The stock term of a break cap: `(k + 1)(2000 m_a + 500) ≤ 2000 A_a + 7000 K`. -/
lemma stock_term_le (hK : 25600 ^ 50 ≤ K) (hkK : k ≤ K) (a : ℕ) :
    (((k + 1) * (2000 * m_stock K a + 500) : ℕ) : ℝ) ≤
      2000 * GlobalComplexity.budgetA K a + 7000 * (K : ℝ) := by
  have hK1 := one_le_K_of hK
  have hT := scaleT_pos_real a
  have hT1 : (1 : ℝ) ≤ (GlobalComplexity.scaleT a : ℝ) := by
    exact_mod_cast GlobalComplexity.one_le_scaleT a
  have hm : (m_stock K a : ℝ) ≤ (K : ℝ) / (GlobalComplexity.scaleT a : ℝ) + 1 := stockM_le K a
  have hkR : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hk : (k : ℝ) + 1 ≤ (K : ℝ) + 1 := by linarith
  have hKT : (K : ℝ) / (GlobalComplexity.scaleT a : ℝ) ≤ K := div_le_self (by positivity) hT1
  have hA : GlobalComplexity.budgetA K a = (K : ℝ) * ((K : ℝ) / (GlobalComplexity.scaleT a : ℝ)) := by
    unfold GlobalComplexity.budgetA; ring
  have hm0 : (0 : ℝ) ≤ (m_stock K a : ℝ) := Nat.cast_nonneg _
  push_cast
  calc ((k : ℝ) + 1) * (2000 * (m_stock K a : ℝ) + 500)
      ≤ ((K : ℝ) + 1) * (2000 * ((K : ℝ) / (GlobalComplexity.scaleT a : ℝ) + 1) + 500) := by
        apply mul_le_mul hk (by linarith) (by positivity) (by positivity)
    _ = 2000 * ((K : ℝ) * ((K : ℝ) / (GlobalComplexity.scaleT a : ℝ))) +
          2000 * ((K : ℝ) / (GlobalComplexity.scaleT a : ℝ)) + 2500 * (K : ℝ) + 2500 := by ring
    _ ≤ 2000 * GlobalComplexity.budgetA K a + 7000 * (K : ℝ) := by rw [hA]; linarith

/-- The block term of a break cap is negligible: `7000 K + 40 ⋅ 128^3 K 128^{9H} ≤ 1000 A_a`. -/
lemma block_term_le (hK : 25600 ^ 50 ≤ K) {a : ℕ} (ha : a ≤ GlobalComplexity.levelsH K) :
    7000 * (K : ℝ) + 40 * 128 ^ 3 * ((K : ℝ) * (128 : ℝ) ^ (9 * GlobalComplexity.levelsH K)) ≤
      1000 * GlobalComplexity.budgetA K a := by
  have hKp := K_pos_of hK
  have hK1 := one_le_K_of hK
  have hA := rpow_45_le_budgetA (j := a + 1) hK (by omega)
  rw [Nat.add_sub_cancel] at hA
  have h9 : (128 : ℝ) ^ (9 * GlobalComplexity.levelsH K) ≤ (K : ℝ) ^ ((9 : ℝ) / 25) := by
    have h1 := pow128_levelsH_le hK
    rw [pow_mul']
    calc ((128 : ℝ) ^ GlobalComplexity.levelsH K) ^ 9
        ≤ ((1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25)) ^ 9 := pow_le_pow_left₀ (by positivity) h1 9
      _ ≤ ((K : ℝ) ^ ((1 : ℝ) / 25)) ^ 9 := by
          apply pow_le_pow_left₀ (by positivity)
          have : (0 : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 25) := by positivity
          linarith
      _ = (K : ℝ) ^ ((9 : ℝ) / 25) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hKp.le]; norm_num
  have hbig : (7000 + 40 * 128 ^ 3 : ℝ) ≤ 1000 * (K : ℝ) ^ ((11 : ℝ) / 25) := by
    have h1 : ((25600 : ℝ) ^ 50) ^ ((11 : ℝ) / 25) ≤ (K : ℝ) ^ ((11 : ℝ) / 25) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hK) (by norm_num)
    have h2 : ((25600 : ℝ) ^ 50) ^ ((11 : ℝ) / 25) = (25600 : ℝ) ^ (22 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h1
    have h3 : (7000 + 40 * 128 ^ 3 : ℝ) ≤ 1000 * (25600 : ℝ) ^ (22 : ℕ) := by norm_num
    linarith
  have hK34 : (K : ℝ) ≤ (K : ℝ) ^ ((34 : ℝ) / 25) := by
    calc (K : ℝ) = (K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (K : ℝ) ^ ((34 : ℝ) / 25) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
  have hsplit1 : (K : ℝ) * (K : ℝ) ^ ((9 : ℝ) / 25) = (K : ℝ) ^ ((34 : ℝ) / 25) := by
    rw [show (34 : ℝ) / 25 = 1 + 9 / 25 by norm_num, Real.rpow_add hKp, Real.rpow_one]
  have hsplit2 : (K : ℝ) ^ ((9 : ℝ) / 5) = (K : ℝ) ^ ((34 : ℝ) / 25) * (K : ℝ) ^ ((11 : ℝ) / 25) := by
    rw [← Real.rpow_add hKp]; norm_num
  have hX : (K : ℝ) * (128 : ℝ) ^ (9 * GlobalComplexity.levelsH K) ≤ (K : ℝ) ^ ((34 : ℝ) / 25) := by
    rw [← hsplit1]; exact mul_le_mul_of_nonneg_left h9 hKp.le
  have h34 : (0 : ℝ) ≤ (K : ℝ) ^ ((34 : ℝ) / 25) := by positivity
  calc 7000 * (K : ℝ) + 40 * 128 ^ 3 * ((K : ℝ) * (128 : ℝ) ^ (9 * GlobalComplexity.levelsH K))
      ≤ (7000 + 40 * 128 ^ 3) * (K : ℝ) ^ ((34 : ℝ) / 25) := by nlinarith
    _ ≤ 1000 * (K : ℝ) ^ ((11 : ℝ) / 25) * (K : ℝ) ^ ((34 : ℝ) / 25) :=
        mul_le_mul_of_nonneg_right hbig h34
    _ = 1000 * (K : ℝ) ^ ((9 : ℝ) / 5) := by rw [hsplit2]; ring
    _ ≤ 1000 * GlobalComplexity.budgetA K a := by linarith

/-- The pass term: `(k + 1) 2 T_H P_{j+1} ≤ 40 K 128^{9H}`. -/
lemma pass_term_le (hK : 25600 ^ 50 ≤ K) (hkK : k ≤ K) (j : ℕ) :
    (((k + 1) * (2 * T_scale (H_levels K) * grantPassCap K (j + 1)) : ℕ) : ℝ) ≤
      40 * ((K : ℝ) * (128 : ℝ) ^ (9 * GlobalComplexity.levelsH K)) := by
  have hK1 := one_le_K_of hK
  have hpass : grantPassCap K (j + 1) ≤ 10 * 128 ^ (4 * GlobalComplexity.levelsH K) := by
    unfold grantPassCap
    refine Nat.mul_le_mul_left 10 ?_
    calc (1 + 2 * 128 ^ 3) ^ (H_levels K + 1 - (j + 1)) ≤ (128 ^ 4) ^ (H_levels K + 1 - (j + 1)) :=
          Nat.pow_le_pow_left (by norm_num) _
      _ = 128 ^ (4 * (H_levels K + 1 - (j + 1))) := by rw [← pow_mul]
      _ ≤ 128 ^ (4 * GlobalComplexity.levelsH K) :=
          Nat.pow_le_pow_right (by norm_num) (by
            change 4 * (GlobalComplexity.levelsH K + 1 - (j + 1)) ≤ 4 * GlobalComplexity.levelsH K
            omega)
  have hT : T_scale (H_levels K) = 128 ^ (5 * GlobalComplexity.levelsH K) := rfl
  have hn : (k + 1) * (2 * T_scale (H_levels K) * grantPassCap K (j + 1)) ≤
      (k + 1) * (20 * 128 ^ (9 * GlobalComplexity.levelsH K)) := by
    refine Nat.mul_le_mul_left _ ?_
    rw [hT]
    calc 2 * 128 ^ (5 * GlobalComplexity.levelsH K) * grantPassCap K (j + 1)
        ≤ 2 * 128 ^ (5 * GlobalComplexity.levelsH K) * (10 * 128 ^ (4 * GlobalComplexity.levelsH K)) :=
          Nat.mul_le_mul_left _ hpass
      _ = 20 * 128 ^ (9 * GlobalComplexity.levelsH K) := by
          rw [show 9 * GlobalComplexity.levelsH K = 5 * GlobalComplexity.levelsH K +
            4 * GlobalComplexity.levelsH K by ring, pow_add]; ring
  have hk : (k : ℝ) + 1 ≤ 2 * (K : ℝ) := by
    have : (k : ℝ) ≤ K := by exact_mod_cast hkK
    linarith
  have hnR : (((k + 1) * (2 * T_scale (H_levels K) * grantPassCap K (j + 1)) : ℕ) : ℝ) ≤
      ((k : ℝ) + 1) * (20 * (128 : ℝ) ^ (9 * GlobalComplexity.levelsH K)) := by
    have := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast at this ⊢
    exact this
  have hP : (0 : ℝ) ≤ (128 : ℝ) ^ (9 * GlobalComplexity.levelsH K) := by positivity
  nlinarith

lemma grantBreakCapAux_le (hK : 25600 ^ 50 ≤ K) (hkK : k ≤ K) :
    ∀ fuel, fuel ≤ GlobalComplexity.levelsH K →
      (((k + 1) * grantBreakCapAux K fuel : ℕ) : ℝ) ≤
        10000 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K - fuel)
  | 0, _ => by
      rw [grantBreakCapAux, Nat.sub_zero]
      have h1 := stock_term_le hK hkK (H_levels K)
      have h2 := block_term_le hK (le_refl (GlobalComplexity.levelsH K))
      have h3 : (0 : ℝ) ≤ (K : ℝ) * (128 : ℝ) ^ (9 * GlobalComplexity.levelsH K) := by positivity
      have hA := budgetA_nonneg' K (GlobalComplexity.levelsH K)
      change (((k + 1) * (2000 * m_stock K (H_levels K) + 500) : ℕ) : ℝ) ≤ _ at h1
      change _ ≤ 10000 * GlobalComplexity.budgetA K (H_levels K)
      change _ ≤ 1000 * GlobalComplexity.budgetA K (H_levels K) at h2
      linarith
  | fuel + 1, hf => by
      have ih := grantBreakCapAux_le hK hkK fuel (by omega)
      rw [grantBreakCapAux]
      set H := GlobalComplexity.levelsH K with hH
      have hHH : H_levels K = H := rfl
      rw [hHH]
      have hj : H - fuel - 1 = H - (fuel + 1) := by omega
      rw [hj]
      have h1 := stock_term_le hK hkK (H - (fuel + 1))
      have h2 := block_term_le hK (a := H - (fuel + 1)) (by omega)
      have h3 := pass_term_le (K := K) (k := k) hK hkK (H - fuel)
      rw [hHH] at h3
      have hAs : GlobalComplexity.budgetA K (H - fuel) =
          GlobalComplexity.budgetA K (H - (fuel + 1)) / 128 ^ 5 := by
        rw [budgetA_succ_eq K (show 1 ≤ H - fuel by omega)]
        congr 2
      rw [hAs] at ih
      have hA := budgetA_nonneg' K (H - (fuel + 1))
      have hdist : (((k + 1) * (2000 * m_stock K (H - (fuel + 1)) + 500 + 128 ^ 3 *
          (2 * T_scale H * grantPassCap K (H - fuel + 1) + grantBreakCapAux K fuel)) : ℕ) : ℝ) =
          (((k + 1) * (2000 * m_stock K (H - (fuel + 1)) + 500) : ℕ) : ℝ) +
          128 ^ 3 * (((k + 1) * (2 * T_scale H * grantPassCap K (H - fuel + 1)) : ℕ) : ℝ) +
          128 ^ 3 * (((k + 1) * grantBreakCapAux K fuel : ℕ) : ℝ) := by
        push_cast; ring
      rw [hdist]
      have h3' : (128 : ℝ) ^ 3 * (((k + 1) * (2 * T_scale H * grantPassCap K (H - fuel + 1)) : ℕ) : ℝ)
          ≤ 128 ^ 3 * (40 * ((K : ℝ) * (128 : ℝ) ^ (9 * H))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have ih' : (128 : ℝ) ^ 3 * (((k + 1) * grantBreakCapAux K fuel : ℕ) : ℝ) ≤
          128 ^ 3 * (10000 * (GlobalComplexity.budgetA K (H - (fuel + 1)) / 128 ^ 5)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have h3pos : (0 : ℝ) ≤ (K : ℝ) * (128 : ℝ) ^ (9 * H) := by positivity
      nlinarith

/-- **The break caps fit the level budget.** `(k + 1) B_j ≤ 10000 A_{j-1}` for the break cap
`grantBreakCap K j` of `TrialDenseScale.GrantsFragmentationOK`. -/
theorem k_mul_grantBreakCap_le (hK : K_0_cutoff TK.C_star_trial ≤ K) (hkK : k ≤ K) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    (((k + 1) * grantBreakCap K j : ℕ) : ℝ) ≤ 10000 * GlobalComplexity.budgetA K (j - 1) := by
  unfold grantBreakCap
  have h := grantBreakCapAux_le (k25_of_cutoff hK) hkK (H_levels K + 1 - j)
    (by change GlobalComplexity.levelsH K + 1 - j ≤ GlobalComplexity.levelsH K; omega)
  have he : GlobalComplexity.levelsH K - (H_levels K + 1 - j) = j - 1 := by
    change GlobalComplexity.levelsH K - (GlobalComplexity.levelsH K + 1 - j) = j - 1; omega
  rw [he] at h
  exact h

end BreakCap
/-! ## Part 8: Per-class private titles and per-title lengths -/

section Extras

variable {n k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n}

open Classical in
/-- The private titles `PrivTitles_c` of the class `c` read through `r`. -/
noncomputable def privTitlesOf (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) (r : Fin n) :
    Finset (Fin k) :=
  Finset.univ.filter fun l => prv G rd l = some r

lemma mem_privTitlesOf {l : Fin k} {r : Fin n} :
    l ∈ privTitlesOf G rd r ↔ IsPrivT G rd l ∧ ∀ a ∈ G.readers l, rd a = r := by
  classical
  unfold privTitlesOf
  rw [Finset.mem_filter]
  refine ⟨fun h => prv_eq_some h.2, fun ⟨hp, hall⟩ => ⟨Finset.mem_univ _, ?_⟩⟩
  obtain ⟨a, ha⟩ := hp.1
  rw [prv_of_priv hp ha, hall a ha]

/-- The private titles of different classes are disjoint. -/
lemma privTitlesOf_disjoint {r r' : Fin n} (h : r ≠ r') :
    Disjoint (privTitlesOf G rd r) (privTitlesOf G rd r') := by
  rw [Finset.disjoint_left]
  intro l h1 h2
  obtain ⟨⟨⟨a, ha⟩, -⟩, hr⟩ := mem_privTitlesOf.mp h1
  obtain ⟨-, hr'⟩ := mem_privTitlesOf.mp h2
  exact h ((hr a ha).symm.trans (hr' a ha))

/-- Only nonsingleton classes have private titles. -/
lemma isNS_of_mem_privTitlesOf {l : Fin k} {r : Fin n} (h : l ∈ privTitlesOf G rd r) :
    IsNS rd r := by
  classical
  unfold privTitlesOf at h
  exact isNS_of_prv (Finset.mem_filter.mp h).2

open Classical in
/-- The public titles are the titles outside `⋃_{c nonsingleton} PrivTitles_c`. -/
theorem PubTitles_eq : PubTitles G rd =
    Finset.univ \ (Finset.univ.filter (IsNS rd)).biUnion (privTitlesOf G rd) := by
  ext l
  rw [mem_PubTitles, Finset.mem_sdiff, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro hp ⟨r, -, hl⟩
    exact hp (mem_privTitlesOf.mp hl).1
  · intro h hp
    obtain ⟨a, ha⟩ := hp.1
    refine h ⟨rd a, ?_, mem_privTitlesOf.mpr ⟨hp, fun b hb => ?_⟩⟩
    · exact isNS_of_prv (prv_of_priv hp ha)
    · obtain ⟨-, r, -, hall⟩ := hp
      rw [hall b hb, hall a ha]

end Extras

section Lengths

variable {n K k : ℕ}

/-- The ordinary cap is negligible: `O_j ≤ A_{j-1} / 2`. -/
lemma Ocap_le_budgetA {j : ℕ} (hK : 25600 ^ 50 ≤ K) (hj1 : 1 ≤ j)
    (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    (Ocap K j : ℝ) ≤ 1 / 2 * GlobalComplexity.budgetA K (j - 1) := by
  have hKp := K_pos_of hK
  have hA := rpow_45_le_budgetA hK hj
  have hd : depth K j ≤ GlobalComplexity.levelsH K := by unfold depth; omega
  have hpow : (128 : ℝ) ^ (4 * depth K j) ≤ (K : ℝ) ^ ((4 : ℝ) / 25) := by
    have h1 := pow128_levelsH_le hK
    calc (128 : ℝ) ^ (4 * depth K j) ≤ (128 : ℝ) ^ (4 * GlobalComplexity.levelsH K) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((128 : ℝ) ^ GlobalComplexity.levelsH K) ^ 4 := by rw [← pow_mul, mul_comm]
      _ ≤ ((1 / 2 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 25)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ ≤ ((K : ℝ) ^ ((1 : ℝ) / 25)) ^ 4 := by
          apply pow_le_pow_left₀ (by positivity)
          have : (0 : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 25) := by positivity
          linarith
      _ = (K : ℝ) ^ ((4 : ℝ) / 25) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hKp.le]; norm_num
  have hO : (Ocap K j : ℝ) = 17 * (128 : ℝ) ^ (4 * depth K j) := by
    unfold Ocap Qm P0; rw [pow_mul]; push_cast; norm_num
  have hbig : (34 : ℝ) ≤ (K : ℝ) ^ ((41 : ℝ) / 25) := by
    have h1 : (K : ℝ) ≤ (K : ℝ) ^ ((41 : ℝ) / 25) := by
      calc (K : ℝ) = (K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (K : ℝ) ^ ((41 : ℝ) / 25) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_K_of hK) (by norm_num)
    have h2 : (34 : ℝ) ≤ (K : ℝ) := by
      have : (34 : ℕ) ≤ K := le_trans (by norm_num) hK
      exact_mod_cast this
    linarith
  have hsplit : (K : ℝ) ^ ((9 : ℝ) / 5) = (K : ℝ) ^ ((4 : ℝ) / 25) * (K : ℝ) ^ ((41 : ℝ) / 25) := by
    rw [← Real.rpow_add hKp]; norm_num
  have h4 : (0 : ℝ) ≤ (K : ℝ) ^ ((4 : ℝ) / 25) := by positivity
  rw [hO]
  nlinarith

/-- **Per-title lengths (spec item 4).** Under the invariant, every title holds at most `A_{j-1}`
pieces. -/
theorem length_le_budgetA_of_frag {K j : ℕ} (hK : 25600 ^ 50 ≤ K) (hj1 : 1 ≤ j)
    (hj : j ≤ GlobalComplexity.levelsH K + 1) {β : Type*} [DecidableEq β]
    {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n} {blk : Fin k → β}
    {g : Fin k → List CakeSlot} (hfrag : DenseGrantsFrag K j G rd blk g) (l : Fin k) :
    ((g l).length : ℝ) ≤ GlobalComplexity.budgetA K (j - 1) := by
  obtain ⟨o, e, hW⟩ := hfrag
  have h1 : (g l).length ≤ Ocap K j + Ecap K j := by
    have := hW.len_le l
    have := hW.o_le l
    have : e l ≤ ∑ l, e l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have := hW.esum
    omega
  have h1R : ((g l).length : ℝ) ≤ (Ocap K j : ℝ) + (Ecap K j : ℝ) := by exact_mod_cast h1
  have hO := Ocap_le_budgetA hK hj1 hj
  have hE := K_succ_mul_Ecap_le hK hj1 hj
  have hE0 : (0 : ℝ) ≤ (Ecap K j : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- In the precision units of the phase, every title holds fewer than `N^3` pieces. -/
theorem length_lt_N_prec_cube {K j : ℕ} (hK : 25600 ^ 50 ≤ K) (hK2 : K < 2 * k) (hj1 : 1 ≤ j)
    (hj : j ≤ GlobalComplexity.levelsH K + 1) {β : Type*} [DecidableEq β]
    {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n} {blk : Fin k → β}
    {g : Fin k → List CakeSlot} (hfrag : DenseGrantsFrag K j G rd blk g) (l : Fin k) :
    ((g l).length : ℝ) < (N_prec k) ^ 3 := by
  have h1 := length_le_budgetA_of_frag hK hj1 hj hfrag l
  have hA : GlobalComplexity.budgetA K (j - 1) ≤ (K : ℝ) ^ 2 := by
    unfold GlobalComplexity.budgetA
    exact div_le_self (by positivity) (by exact_mod_cast GlobalComplexity.one_le_scaleT _)
  have hk1 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by
      have : 0 < K := lt_of_lt_of_le (by positivity) hK
      omega
    exact_mod_cast this
  have hKk : (K : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hK2
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hsq : (K : ℝ) ^ 2 < 4 * (k : ℝ) ^ 2 := by nlinarith
  unfold N_prec
  have : 4 * (k : ℝ) ^ 2 ≤ (1000 * (k : ℝ)) ^ 3 := by nlinarith
  linarith

end Lengths

end LeanCubic.UpperBound.OracleDenseH1Recut
