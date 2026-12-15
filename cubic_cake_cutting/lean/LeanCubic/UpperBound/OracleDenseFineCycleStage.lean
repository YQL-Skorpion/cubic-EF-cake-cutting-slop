import LeanCubic.UpperBound.OracleDenseFineRootNonNeutral
import LeanCubic.UpperBound.OracleDenseFineNeutral

/-!
# The cycle stage of the fine nonneutral regime at a root dense entrance

`OracleDenseFineRootNonNeutral` chooses between the cycle regime and the one-piece regime at a
genuine dense entrance with fine stock, and it pays both exits under hypotheses that it could not
yet discharge. This module supplies what those exits need from the scale schedule, the precision
table and the checks of Section F.4. We want every branch of the cycle regime to end in a verified
outcome, or in a signed pair that the unfunded calibrated exit cannot meet, or in verified
nominations that make the calibrated exit pay. We also want the bank of the one-piece exit to
follow from the facts that Section F.5 states about it.

## What the module proves

1. *The scale and the reference buyer* (Part 1). Above the population cutoff, the scale
   conditions hold at `d_j` on every dense level (`scaleConditions_dense`, `scaleConditions_inp`).
   A dense level has more than `500 A_j` edges, so some buyer of a retained heavy component has at
   least `12 d_j + 2 K / d_j` heavy neighbors (`exists_heavy_ref_buyer`), and so does a buyer of
   largest heavy degree (`heavyArgmax`, `heavyArgmax_deg`). When the reference buyer is this
   buyer, the degree hypothesis of `exists_rootHeads` holds (`rootHeavyDeg_of_argmax`), and the
   candidate heads exist (`exists_argmaxHeads`).
2. *The precision of the cycle regime* (Part 2), from the table of Section G.4 with `x = N^{-83}`:
   `e_out = x^9`, `e_in = x^{10}`, `u_fee = e_in / N^6`, `h_D = u_fee / N^8` and
   `λ = u_fee / (8 k)`, against the fine trigger `t_F = x^{16}`. We prove the inequalities that the
   branches use: `10³ k⁴ e_in ≤ e_out`, `2 t_F ≤ e_out`, `16 t_F < e_in`, `u_fee ≤ e_in / 40`,
   `h_D c ≤ λ c / 8`, and `2 t_F c < λ c / (32 P)` for a signed-list factor `P ≤ N²`.
3. *The verdict on a signed pair* (Part 3). Every row reads the two pieces. A row that misses the
   anchor `K_tax |v_i(X) - v_i(Y)| ≤ F σ_i(W) / (200 k)` gives a verified discrepancy, since the
   anchor is far above `2 N^{-18000}` (`two_δt_ktax_le`, `classify_spec`). Otherwise every row's
   demand fits the anchor, as a signed demand of Section F.5 requires.
4. *The face-debit marks and the low window* (Part 4). The witness of each angle marks two targets
   on the working slot, and the interval between the marks is worth the difference of the targets
   to her (`faceStep_spec`, `faceIvl_val`). The reference buyer reads every interval and the
   calibration prefix `Z`. An interval below `u_fee v_r(Z)` goes through the low-window check and
   the verdict, so the stage returns a verified discrepancy, a signed pair of equal reference
   value that the witness separates by `e_in c_w / 8` and that fits the anchor, or the passing
   marks (`lowStage_spec`). Such a signed pair cannot meet the unfunded exit
   (`lowWit_unfunded_absurd`).
5. *The high window at a dense level* (Part 5). We run the separated high-window check of
   Section A.3 with the measures of the rows as readers (`highWinD_spec`) and follow it with the
   verdict (`highStage_spec`). Its signed pair cannot meet the unfunded exit
   (`highWit_unfunded_absurd`).
6. *The nominations* (Parts 6 to 8). One gap of a cycle carries a `1 / L` share of its alternating
   sum (`exists_nom`, `exists_nom_of_len`), and on a cycle aligned with a matching each gap is a row
   gap at the nominated edge (`cycGap_of_aligned`). A row gap above the threshold plus the summed
   shortfall is a forcing loss (`forcingLoss_of_rowGap`), so such an edge leaves the kept graph
   (`nom_not_kept`, `pass_not_kept`) and the calibrated exit of the cycle regime pays
   (`cycleExit_done_of_gaps`). The check of the nominations reads every true gap and sends a
   failed one through the high-window stage (`nomStage_spec`).
7. *The bank of the one-piece placement* (Part 9). With the bank ratio
   `c_i ≤ (x^6 + ω) B_i` and an attaining gain `|z_u| ≥ g₀ = 1 / (2 K_tax)` of Section F.5, the
   scale of `e_in`, the reserve inside the bank and the payment floor follow (`opBank_of_bank`),
   and the one-piece exit returns a verified outcome with the guarantee of the audit
   (`runOnePieceExit_done_G4`). With `e_out = x^9` the regime is out of reach of the unfunded exit
   (`onePiece_unfunded_absurd_G4`).

## Choices that differ from the prompt

* *The angle tolerance* is `e_in = x^{10} = N^{-830}`, as in the table of Section G.4, and not
  `N^{-498}`. The prompt's value is larger than `e_out = N^{-747}`, while Sections E.3 and F.5 need
  `e_in ≪ k^{-4} e_out`. So, `u_fee = N^{-836}` and `h_D = N^{-844}`.
* *The targets of the face-debit marks* are inputs of `lowStage`, with `0 ≤ t ≤ v_w(W)` as
  hypotheses. The stock bounds the arms in the reference row only, and the preliminary stage posts
  no face debits, so the targets `F + δ - v_w(P_s)` of the prompt need not lie in `[0, 2 δ]`.
* *The verdict reads every row*, not only the witness, so that a pair without a verdict fits the
  anchor in every row.
* *The pool of the one-piece exit* stays the single slot of `OracleDenseFineRootNonNeutral`. We do
  not build a pool `[C_0, R]`.

## What the module does not build

* *The orientation and the boost.* We do not choose the orientation of the cycles from the
  face-debit marks, and we do not prove that each cycle's alternating sum in the reference buyer's
  model reaches `u_fee v_r(Z) / 2` after the trial erases its refunds. These enter
  `nomStage_spec` as the leads `λ v_r(Z) ≤ v_r(L_x) - v_r(R_x)`.
* *The comparison lists of the stopped layout.* `nomStage` takes the lists `L_x`, `R_x` of each
  nomination as inputs. That their difference in row `i` is the row gap of the actual table at the
  nominated edge (`pass_not_kept`), and that the thresholds exceed the exit's threshold plus the
  summed shortfall, are hypotheses.
* *The funded signed exchange of a signed pair*, on the working slot and the host of `Z` parked at
  the depot in layout `1` (Proposition 3.3.4). The stages return the pair with its guarantees.
* *The remaining facts of Section F.5.* The bank ratio, the attaining gain and the affordable
  matching of the one-piece exit, and `OPExitIn.Valid`, are hypotheses.
* *The membership facts of the root entrance*: that the witnesses and the nominated rows lie in
  the calibration's participating set with positive reserve, which `lowStage_spec` and
  `nomStage_spec` take as `0 < c_w`, `v_w(Z) ≤ 5 c_w` and `c_i ≤ v_i(Z)`.
-/

namespace LeanCubic.UpperBound.OracleDenseFineCycleStage

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: The scale conditions and a heavy reference buyer at a dense level

Before we use Lemma E.1 or Proposition 3.3.5 at a dense level `j`, we want the large-population
scale conditions at the heavy cutoff `d_j = ⌊K / T_j⌋`. Above the population cutoff they hold at
every dense level (`scaleConditions_dense`). We also want a reference buyer whose heavy degree
leaves room for the `12 d_j` candidate heads of Section E.2. A dense entrance has more than
`500 A_j` edges, so some buyer has more than `100 K / T_j` heavy neighbors in a retained heavy
component (`BipOpenGraph.exists_retained_reference_buyer`), and since `K / d_j ≤ d_j / 10⁴` this is
more than `12 d_j + 2 K / d_j` (`exists_heavy_ref_buyer`). A buyer of largest heavy degree
(`heavyArgmax`) then has this property too. -/

section Scale

/-- The scale inequalities at level `j ≤ H`, copied from the master cutoff theorem with the
explicit cutoff `K_0_cutoff`. -/
theorem scale_core {C_star : ℝ} {K j : ℕ} (hK_num : 25600 ^ 50 ≤ K)
    (hK_C : (⌈2 * C_star⌉₊ + 2) ^ 10 ≤ K) (hjH : j ≤ H_levels K) :
    (K : ℝ) ^ ((4 : ℝ) / 5) ≤ (d_heavy K j : ℝ) ∧
      (K : ℝ) / (d_heavy K j : ℝ) ≤ (d_heavy K j : ℝ) / 10000 ∧
      C_star * (K : ℝ) / ((d_heavy K j : ℝ) ^ 2) + 1 / (2 * (K : ℝ) ^ 2) ≤
        (K : ℝ) ^ (- (1 : ℝ) / 2) := by
  have hK1_nat : 1 ≤ K := le_trans (by norm_num : 1 ≤ 25600 ^ 50) hK_num
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1_nat
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le zero_lt_one hK1
  have hdH : (K : ℝ) ^ ((4 : ℝ) / 5) ≤ (d_heavy K (H_levels K) : ℝ) :=
    rpow_four_fifths_le_d_heavy_H hK_num
  have hdj : (K : ℝ) ^ ((4 : ℝ) / 5) ≤ (d_heavy K j : ℝ) :=
    le_trans hdH (Nat.cast_le.mpr (d_heavy_anti hjH))
  have hdj_pos : (0 : ℝ) < (d_heavy K j : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hK_pos _) hdj
  have hdj_sq : (K : ℝ) ^ ((8 : ℝ) / 5) ≤ (d_heavy K j : ℝ) ^ 2 := by
    calc (K : ℝ) ^ ((8 : ℝ) / 5)
        = ((K : ℝ) ^ ((4 : ℝ) / 5)) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
      _ ≤ (d_heavy K j : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hdj 2
  refine ⟨hdj, ?_, ?_⟩
  · have hK35 : (10000 : ℝ) ≤ (K : ℝ) ^ ((3 : ℝ) / 5) := by
      have hbase : ((25600 : ℝ) ^ (50 : ℕ)) ≤ (K : ℝ) := by exact_mod_cast hK_num
      have hr := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 5)
      rw [← Real.rpow_natCast (25600 : ℝ) 50,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 25600)] at hr
      have hnum : (10000 : ℝ) ≤ (25600 : ℝ) ^ ((50 : ℝ) * ((3 : ℝ) / 5)) := by
        have : (50 : ℝ) * ((3 : ℝ) / 5) = ((30 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]; norm_num
      exact le_trans hnum hr
    have h10000K : 10000 * (K : ℝ) ≤ (d_heavy K j : ℝ) ^ 2 := by
      calc 10000 * (K : ℝ)
          ≤ (K : ℝ) ^ ((3 : ℝ) / 5) * (K : ℝ) := mul_le_mul_of_nonneg_right hK35 hK_pos.le
        _ = (K : ℝ) ^ ((3 : ℝ) / 5) * (K : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (K : ℝ) ^ ((8 : ℝ) / 5) := by rw [← Real.rpow_add hK_pos]; norm_num
        _ ≤ (d_heavy K j : ℝ) ^ 2 := hdj_sq
    rw [div_le_div_iff₀ hdj_pos (by norm_num : (0 : ℝ) < 10000)]
    linarith
  · have hK10 : 2 * C_star ≤ (K : ℝ) ^ ((1 : ℝ) / 10) := by
      have hbase : (((⌈2 * C_star⌉₊ + 2 : ℕ) : ℝ) ^ (10 : ℕ)) ≤ (K : ℝ) := by
        exact_mod_cast hK_C
      have hr := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 10)
      rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity)] at hr
      norm_num at hr
      have hceil : 2 * C_star ≤ (⌈2 * C_star⌉₊ : ℝ) := Nat.le_ceil _
      linarith
    have hrp_pos : 0 < (K : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hK_pos _
    have hterm1 : C_star * (K : ℝ) / ((d_heavy K j : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 2) := by
      have hdecomp : (K : ℝ) ^ ((8 : ℝ) / 5) =
          (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 10) * (K : ℝ) ^ ((1 : ℝ) / 2) := by
        symm
        calc (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 10) * (K : ℝ) ^ ((1 : ℝ) / 2)
            = (K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 10) * (K : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [Real.rpow_one]
          _ = (K : ℝ) ^ ((8 : ℝ) / 5) := by
                rw [← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
                norm_num
      have hprod : 2 * C_star * (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 2) ≤ (d_heavy K j : ℝ) ^ 2 := by
        calc 2 * C_star * (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 2)
            = (K : ℝ) * (2 * C_star) * (K : ℝ) ^ ((1 : ℝ) / 2) := by ring
          _ ≤ (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 10) * (K : ℝ) ^ ((1 : ℝ) / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hK_pos.le _)
              exact mul_le_mul_of_nonneg_left hK10 hK_pos.le
          _ = (K : ℝ) ^ ((8 : ℝ) / 5) := hdecomp.symm
          _ ≤ (d_heavy K j : ℝ) ^ 2 := hdj_sq
      rw [div_le_div_iff₀ (sq_pos_of_pos hdj_pos) hrp_pos]
      linarith
    have hterm2 : 1 / (2 * (K : ℝ) ^ 2) ≤ (1 / 2 : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 2) := by
      have hrp_le_sq : (K : ℝ) ^ ((1 : ℝ) / 2) ≤ (K : ℝ) ^ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num : (1 : ℝ) / 2 ≤ 2)
        simpa using this
      rw [div_le_div_iff₀ (by positivity) hrp_pos]
      linarith
    have hneg : (1 : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 2) = (K : ℝ) ^ (- (1 : ℝ) / 2) := by
      rw [one_div, neg_div, Real.rpow_neg hK_pos.le]
    calc C_star * (K : ℝ) / ((d_heavy K j : ℝ) ^ 2) + 1 / (2 * (K : ℝ) ^ 2)
        ≤ (1 / 2 : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 2) + (1 / 2 : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 2) :=
          add_le_add hterm1 hterm2
      _ = (1 : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 2) := by ring
      _ = (K : ℝ) ^ (- (1 : ℝ) / 2) := hneg

/-- **The scale conditions hold at every dense level** above the population cutoff
(Section 3.2(a)): `ScaleConditions C_* K d_j` for `1 ≤ j ≤ H`. -/
theorem scaleConditions_dense {K j : ℕ} (hK : K_0_cutoff TK.C_star_trial ≤ K)
    (hjH : j ≤ GlobalComplexity.levelsH K) :
    ScaleConditions TK.C_star_trial K (GlobalComplexity.cutoffD K j) := by
  have hK_num : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hK
  have hK_C : (⌈2 * TK.C_star_trial⌉₊ + 2) ^ 10 ≤ K := le_trans (le_max_right _ _) hK
  have hK1_nat : 1 ≤ K := le_trans (by norm_num : 1 ≤ 25600 ^ 50) hK_num
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1_nat
  obtain ⟨hdj, hineq2, hineq3⟩ := scale_core (C_star := TK.C_star_trial) hK_num hK_C hjH
  have hd : GlobalComplexity.cutoffD K j = d_heavy K j := rfl
  rw [hd]
  set d := d_heavy K j
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hK_pos _) hdj
  refine ⟨hK1_nat, ?_, hdj, hineq2, ?_⟩
  · -- `d² ≥ 10⁴ K ≥ 10⁶`
    have h1 : 10000 * (K : ℝ) ≤ (d : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 10000)] at hineq2
      nlinarith
    have h2 : (1000000 : ℝ) ≤ (K : ℝ) := by
      have : ((25600 ^ 50 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_num
      have h3 : (1000000 : ℝ) ≤ ((25600 ^ 50 : ℕ) : ℝ) := by norm_num
      linarith
    have h3 : (1000 : ℝ) ≤ (d : ℝ) := by nlinarith
    exact_mod_cast h3
  · have hsq : Real.sqrt (K : ℝ) = (K : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    rw [hsq, one_div ((K : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_neg hK_pos.le, ← neg_div]
    exact hineq3

/-- At a dense level of a valid call, the scale conditions hold at `d_j`. -/
theorem scaleConditions_inp {n K k j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    ScaleConditions TK.C_star_trial K (GlobalComplexity.cutoffD K inp.j) :=
  scaleConditions_dense hinp.K_cutoff hdense

/-- `2 ⌊K / d⌋ + 1 ≤ 88 d` under the scale conditions. -/
lemma two_K_div_le {C_star : ℝ} {K d : ℕ} (hs : ScaleConditions C_star K d) :
    2 * K / d + 1 ≤ 88 * d := by
  have hd : (1000 : ℝ) ≤ d := by exact_mod_cast hs.2.1
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 : ((2 * K / d : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) / d := Nat.cast_div_le
  have h2 : ((2 * K : ℕ) : ℝ) / d = 2 * ((K : ℝ) / d) := by push_cast; ring
  have h3 := hs.2.2.2.1
  have h4 : ((2 * K / d : ℕ) : ℝ) + 1 ≤ 88 * (d : ℝ) := by
    have : (d : ℝ) / 10000 ≤ d := by linarith
    linarith
  exact_mod_cast h4

variable {k : ℕ}

/-- **A heavy reference buyer exists at a dense level** (Sections 3.3 and E.2). If
`|G| > 500 A_j` with `k ≤ K` buyers and titles, then some buyer `r₀` lies in a retained heavy
component and has at least `12 d_j + 2 K / d_j` heavy neighbors, where `d_j = ⌊K / T_j⌋`. -/
theorem exists_heavy_ref_buyer {K j : ℕ} (G : BipOpenGraph (Fin k) (Fin k))
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hkK : k ≤ K)
    (hjH : j ≤ GlobalComplexity.levelsH K)
    (hdense : 500 * GlobalComplexity.budgetA K j < (G.numEdges : ℝ)) :
    ∃ r₀ : Fin k,
      12 * GlobalComplexity.cutoffD K j + 2 * K / GlobalComplexity.cutoffD K j ≤
        G.heavyBuyerDeg (GlobalComplexity.cutoffD K j) r₀ ∧
      G.IsRetainedComp (GlobalComplexity.cutoffD K j)
        (100 * (K : ℝ) / (GlobalComplexity.scaleT j : ℝ))
        (G.heavyCompOf (GlobalComplexity.cutoffD K j) (Sum.inl r₀)) := by
  have hB : Fintype.card (Fin k) ≤ K := by rw [Fintype.card_fin]; exact hkK
  have hd' : 500 * (K : ℝ) ^ 2 / (GlobalComplexity.scaleT j : ℝ) < (G.edges.card : ℝ) := by
    have e : 500 * GlobalComplexity.budgetA K j =
        500 * (K : ℝ) ^ 2 / (GlobalComplexity.scaleT j : ℝ) := by
      unfold GlobalComplexity.budgetA; ring
    rw [← e]; exact hdense
  obtain ⟨C, r, hret, hrC, hdeg, -⟩ := G.exists_retained_reference_buyer hB hB hd'
  have hs := scaleConditions_dense hK hjH
  have hdeg' : 100 * (K : ℝ) / (GlobalComplexity.scaleT j : ℝ) <
      (G.heavyBuyerDeg (GlobalComplexity.cutoffD K j) r : ℝ) := hdeg
  have h := BipOpenGraph.candHeads_degree_of_scale (d := GlobalComplexity.cutoffD K j) rfl hdeg'
    (two_K_div_le hs)
  refine ⟨r, by omega, ?_⟩
  have hrC' : G.heavyCompOf (GlobalComplexity.cutoffD K j) (Sum.inl r) = C :=
    BipOpenGraph.mem_compBuyers.mp hrC
  rw [hrC']
  exact hret

/-- A buyer of largest heavy degree at cutoff `d`. -/
noncomputable def heavyArgmax (G : BipOpenGraph (Fin k) (Fin k)) (d : ℕ) (hk : 0 < k) : Fin k :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin k)) (G.heavyBuyerDeg d)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩).choose

lemma heavyArgmax_max (G : BipOpenGraph (Fin k) (Fin k)) (d : ℕ) (hk : 0 < k) (i : Fin k) :
    G.heavyBuyerDeg d i ≤ G.heavyBuyerDeg d (heavyArgmax G d hk) :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin k)) (G.heavyBuyerDeg d)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ _)

/-- **The buyer of largest heavy degree has room for the candidate heads.** -/
theorem heavyArgmax_deg {K j : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) (hk : 0 < k)
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hkK : k ≤ K)
    (hjH : j ≤ GlobalComplexity.levelsH K)
    (hdense : 500 * GlobalComplexity.budgetA K j < (G.numEdges : ℝ)) :
    12 * GlobalComplexity.cutoffD K j + 2 * K / GlobalComplexity.cutoffD K j ≤
      G.heavyBuyerDeg (GlobalComplexity.cutoffD K j)
        (heavyArgmax G (GlobalComplexity.cutoffD K j) hk) := by
  obtain ⟨r₀, h, -⟩ := exists_heavy_ref_buyer G hK hkK hjH hdense
  exact h.trans (heavyArgmax_max G _ hk r₀)

variable {n K : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **At a dense level of a valid call, the buyer of largest heavy degree has `12 d_j` candidate
heads**, each with at least `d_j / 2` nonpendant readers (Section E.2). -/
theorem exists_argmaxHeads (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hk : 0 < k) :
    ∃ cand : Finset (Fin k), cand.card = 12 * GlobalComplexity.cutoffD K inp.j ∧
      cand ⊆ inp.G.heavyNbrs (GlobalComplexity.cutoffD K inp.j)
        (heavyArgmax inp.G (GlobalComplexity.cutoffD K inp.j) hk) ∧
      ∀ h ∈ cand, GlobalComplexity.cutoffD K inp.j ≤
        2 * (inp.G.nonpendantReaders (GlobalComplexity.cutoffD K inp.j) h).card := by
  have hB : Fintype.card (Fin k) ≤ K := by rw [Fintype.card_fin]; exact hinp.k_le
  obtain ⟨cand, hcard, hsub, -, hall⟩ := inp.G.exists_candHeads hB
    (heavyArgmax inp.G (GlobalComplexity.cutoffD K inp.j) hk)
    (heavyArgmax_deg inp.G hk hinp.K_cutoff hinp.k_le hdense (hinp.dense hdense))
  exact ⟨cand, hcard, hsub, fun h hh => (hall h hh).2.2.2.2.1⟩

/-- **The root heads exist when the reference buyer has the largest heavy degree.** This
discharges the degree hypothesis of `OracleDenseFineRootNonNeutral.exists_rootHeads`. -/
theorem rootHeavyDeg_of_argmax (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hk : 0 < k)
    (href : inp.r_ref = heavyArgmax inp.G (GlobalComplexity.cutoffD K inp.j) hk) :
    12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref := by
  rw [href]
  exact heavyArgmax_deg inp.G hk hinp.K_cutoff hinp.k_le hdense (hinp.dense hdense)

end Scale

/-! ## Part 2: The precision of the cycle regime (Section G.4)

We fix the tolerances of the cycle regime as powers of `x = N^{-83}`, following the table of
Section G.4. The neutral-back tolerance is `e_out = e_back = x^9`, the angle tolerance is the
smaller `e_in = x^{10}`, and the fine trigger is `t_F = x^{16}` (`OracleDenseFineNeutral.tF`). For a
nonneutral angle, the window fee is `u_fee = e_in / N^6` and the required true gap of a nomination
is `h_D = u_fee / N^8`. The high-window check runs at `λ = u_fee / (8 k)`.

What we need from these numbers is a short list of inequalities. The pendant property of
Section E.3 needs `e_in ≤ e_out`, and in fact `10³ k⁴ e_in ≤ e_out`. The unfunded calibrated exit
pays every demand up to `2 t_F c_i`, so the one-piece regime and the low window must exceed this,
`2 t_F ≤ e_out` and `16 t_F < e_in`. The low-window check needs `u_fee ≤ e_in / 40`. Finally, the
pair of a failed high-window check differs by at least `λ c_i / (32 P)`, and as long as the
signed-list factor `P` stays below `N²`, this is still far above `2 t_F c_i`. -/

section Precision

open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos yp_add yp_anti yp_le_one c_yp_le yp_def)

variable {k : ℕ}

/-- The neutral-back tolerance `e_out = x^9 = N^{-747}`. -/
noncomputable def eOut (k : ℕ) : ℝ := yp k 747
/-- The angle tolerance `e_in = x^{10} = N^{-830}`. -/
noncomputable def eIn (k : ℕ) : ℝ := yp k 830
/-- The window fee `u_fee = e_in / N^6 = N^{-836}`. -/
noncomputable def uFee (k : ℕ) : ℝ := yp k 836
/-- The required true gap of a nomination, `h_D = u_fee / N^8 = N^{-844}`. -/
noncomputable def hD (k : ℕ) : ℝ := yp k 844
/-- The level of the high-window check, `λ = u_fee / (8 k)`. -/
noncomputable def lamHi (k : ℕ) : ℝ := uFee k / (8 * k)

lemma eOut_eq_eBack (k : ℕ) : eOut k = OracleDenseFineNeutral.eBack k := rfl

lemma uFee_eq (k : ℕ) : uFee k = eIn k * yp k 6 := by unfold uFee eIn; rw [← yp_add]

lemma hD_eq (k : ℕ) : hD k = uFee k * yp k 8 := by unfold hD uFee; rw [← yp_add]

lemma eOut_pos (hk : 1 ≤ k) : 0 < eOut k := yp_pos hk _
lemma eIn_pos (hk : 1 ≤ k) : 0 < eIn k := yp_pos hk _
lemma uFee_pos (hk : 1 ≤ k) : 0 < uFee k := yp_pos hk _
lemma hD_pos (hk : 1 ≤ k) : 0 < hD k := yp_pos hk _
lemma tF_pos (hk : 1 ≤ k) : 0 < OracleDenseFineNeutral.tF k := yp_pos hk _

lemma uFee_le_one (hk : 1 ≤ k) : uFee k ≤ 1 := yp_le_one hk _

/-- `k N^{-1} = 1 / 1000`. -/
lemma k_mul_yp_one (hk : 1 ≤ k) : (k : ℝ) * yp k 1 = 1 / 1000 := by
  rw [yp_def, pow_one]
  exact OracleDenseAuditF5.k_mul_y hk

/-- `k^a N^{-a-b} ≤ N^{-b} / 1000^a`, in the form we use: `c k^a N^{-(a+b)} ≤ N^{-b}` for
`c ≤ 1000^a`. -/
lemma kpow_yp_le (hk : 1 ≤ k) (a b : ℕ) :
    (1000 : ℝ) ^ a * (k : ℝ) ^ a * yp k (a + b) = yp k b := by
  rw [yp_add, show (1000 : ℝ) ^ a * (k : ℝ) ^ a * (yp k a * yp k b) =
    ((1000 : ℝ) * ((k : ℝ) * yp k 1)) ^ a * yp k b by
      rw [mul_pow, mul_pow, yp_def, yp_def, yp_def, ← pow_mul, one_mul]; ring]
  rw [k_mul_yp_one hk]
  norm_num

/-- **The two angle tolerances are far apart**: `10³ k⁴ e_in ≤ e_out` (Section E.3). -/
lemma eIn_le_eOut (hk : 1 ≤ k) : 1000 * (k : ℝ) ^ 4 * eIn k ≤ eOut k := by
  have e := kpow_yp_le hk 4 826
  have h1 : 1000 * yp k 826 ≤ yp k 747 := c_yp_le hk (by norm_num) le_rfl
  have h2 := yp_pos hk 830
  unfold eIn eOut
  have hk4 : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
  calc 1000 * (k : ℝ) ^ 4 * yp k 830
      = (1000 * ((1000 : ℝ) ^ 4 * (k : ℝ) ^ 4 * yp k (4 + 826))) / (1000 : ℝ) ^ 4 := by
        norm_num; ring
    _ = 1000 * yp k 826 / (1000 : ℝ) ^ 4 := by rw [e]
    _ ≤ yp k 747 := by
        rw [div_le_iff₀ (by norm_num)]
        have := yp_pos hk 747
        nlinarith

lemma eIn_le_eOut' (hk : 1 ≤ k) : eIn k ≤ eOut k := yp_anti hk (by norm_num)

/-- **The one-piece regime is out of reach of the unfunded exit**: `2 t_F ≤ e_out`. -/
lemma two_tF_le_eOut (hk : 1 ≤ k) : 2 * OracleDenseFineNeutral.tF k ≤ eOut k :=
  c_yp_le hk (by norm_num) (by norm_num)

/-- **A low-window pair is out of reach of the unfunded exit**: `16 t_F < e_in`. -/
lemma sixteen_tF_lt_eIn (hk : 1 ≤ k) : 16 * OracleDenseFineNeutral.tF k < eIn k := by
  have h1 : 17 * OracleDenseFineNeutral.tF k ≤ eIn k := c_yp_le hk (by norm_num) (by norm_num)
  have h2 := tF_pos hk
  linarith

/-- **The window fee fits the low-window check**: `u_fee ≤ e_in / 40`. -/
lemma uFee_le_eIn (hk : 1 ≤ k) : uFee k ≤ eIn k / 40 := by
  have h : 40 * uFee k ≤ eIn k := c_yp_le hk (by norm_num) (by norm_num)
  linarith

lemma hD_le_uFee (hk : 1 ≤ k) : hD k ≤ uFee k := yp_anti hk (by norm_num)

lemma lamHi_pos (hk : 1 ≤ k) : 0 < lamHi k := by
  unfold lamHi
  have : (0 : ℝ) < k := by exact_mod_cast hk
  exact div_pos (uFee_pos hk) (by positivity)

lemma lamHi_le_one (hk : 1 ≤ k) : lamHi k ≤ 1 := by
  unfold lamHi
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_one (by positivity)]
  have := uFee_le_one hk
  linarith

/-- **A pair of a failed high-window check is out of reach of the unfunded exit.** With the
signed-list factor `1 ≤ P ≤ N²`, the separation `λ c / (32 P)` exceeds `2 t_F c`. -/
lemma highGap_gt (hk : 1 ≤ k) {P c : ℝ} (hP1 : 1 ≤ P) (hP : P * yp k 2 ≤ 1) (hc : 0 < c) :
    2 * OracleDenseFineNeutral.tF k * c < lamHi k * c / (32 * P) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  -- `2 t_F (32 P) (8 k) < u_fee`
  have e1 : OracleDenseFineNeutral.tF k = yp k 1 * yp k 2 * yp k 1325 := by
    unfold OracleDenseFineNeutral.tF; rw [← yp_add, ← yp_add]
  have h1 : (k : ℝ) * yp k 1 = 1 / 1000 := k_mul_yp_one hk
  have h2 : 1000 * yp k 1325 ≤ uFee k := c_yp_le hk (by norm_num) le_rfl
  have h3 := yp_pos hk 1325
  have h4 := yp_pos hk 2
  have hkey : 2 * OracleDenseFineNeutral.tF k * (32 * P) * (8 * k) < uFee k := by
    rw [e1]
    have : 2 * (yp k 1 * yp k 2 * yp k 1325) * (32 * P) * (8 * k) =
        512 * ((k : ℝ) * yp k 1) * (P * yp k 2) * yp k 1325 := by ring
    rw [this, h1]
    nlinarith
  unfold lamHi
  rw [lt_div_iff₀ (by positivity), div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  nlinarith

/-- The high-window factor of a list of length `t ≤ N` fits `N²`: `(6 (t + 1) + 4) N^{-2} ≤ 1`. -/
lemma listFactor_le (hk : 1 ≤ k) {t : ℕ} (ht : t ≤ 1000 * k) :
    ((6 * ((t + 1 : ℕ) : ℝ) + 4)) * yp k 2 ≤ 1 := by
  have e : yp k 2 = yp k 1 * yp k 1 := by rw [← yp_add]
  have h1 : (k : ℝ) * yp k 1 = 1 / 1000 := k_mul_yp_one hk
  have h0 := yp_pos hk 1
  have ht' : (t : ℝ) ≤ 1000 * k := by exact_mod_cast ht
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hy : yp k 1 ≤ 1 / 1000 := by nlinarith
  rw [e]
  push_cast
  -- `(6 t + 10) y² ≤ (6000 k + 10) y² ≤ 6 y + 10 y² ≤ 1`
  have hty : (t : ℝ) * yp k 1 ≤ 1 := by nlinarith
  nlinarith

end Precision

/-! ## Part 3: A signed pair against the anchor

The low-window and the high-window checks of Section F.4 both end with a signed pair `(X, Y)` of
equal reference value. We want to know whether such a pair is a verified outcome right away, or a
signed demand that the anchor of Section F.5 can fund. So, every row reads `X` and `Y`
(`classify`). If some row `i` separates them by more than the anchor allows,
`K_tax |v_i(X) - v_i(Y)| > F σ_i(W) / (200 k)`, then this separation is far above `2 N^{-18000}`,
and the arm that separates `i` from the reference buyer more is a verified discrepancy
(`signedPick_sem`). Otherwise every row's demand fits the anchor, which is exactly what a signed
demand of Section F.5 needs. -/

section Classify

open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos yp_add yp_le_one c_yp_le yp_def)

variable {n K k : ℕ}

/-- The anchor of Section F.5 is far above the discrepancy threshold:
`2 N^{-18000} K_tax ≤ F / (200 k)`. -/
lemma two_δt_ktax_le (hk : 1 ≤ k) :
    2 * OracleDensePrelim.δt k * OracleDenseF1Transfer.KtaxF k ≤
      OracleDenseAuditF5.Fm k / (200 * k) := by
  rw [OracleDensePrelimV2.AF5_Fm_eq, OracleDenseC2Prelim.Fm_eq_yp, OracleDenseC2Prelim.δt_eq_yp]
  unfold OracleDenseF1Transfer.KtaxF
  rw [OracleDensePrelimV2.ypow_eq_yp]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1245 := yp_pos hk 1245
  have e1 : yp k 18000 = yp k 1 * yp k 17999 := by rw [← yp_add]
  have e2 : yp k 1248 = yp k 3 * yp k 1245 := by rw [← yp_add]
  have h1 : (k : ℝ) * yp k 1 = 1 / 1000 := k_mul_yp_one hk
  have h2 : yp k 17999 ≤ yp k 1248 := OracleDenseC2Prelim.yp_anti hk (by norm_num)
  rw [le_div_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ h1245,
    ← e2, e1]
  have h3 := yp_pos hk 17999
  nlinarith

open Classical in
/-- The verdict on a signed pair from the readings `xv, yv` of `X` and `Y` in every row: a
discrepancy if some row misses the anchor, `none` otherwise. -/
noncomputable def pickBig (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (X Y : CakeSlot)
    (xv yv : Fin k → ℝ) : Option (EnclosedLevelOutcome k) :=
  if h : ∃ i, OracleDenseAuditF5.Fm k / (200 * k) * sv i <
      OracleDenseF1Transfer.KtaxF k * |xv i - yv i| then
    some (signedPick inp X Y h.choose (xv h.choose / sv h.choose) (yv h.choose / sv h.choose)
      (xv inp.r_ref / sv inp.r_ref) (yv inp.r_ref / sv inp.r_ref))
  else none

/-- **Read a signed pair in every row and compare it with the anchor.** -/
noncomputable def classify (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (X Y : CakeSlot) :
    RWTree n (Option (EnclosedLevelOutcome k)) :=
  (OracleDenseStockPrelim.readRows inp.reader fun _ => X).bind fun xv =>
    (OracleDenseStockPrelim.readRows inp.reader fun _ => Y).map fun yv => pickBig inp sv X Y xv yv

/-- What a verdict guarantees: a verdict is a verified discrepancy, and without one every row's
demand fits the anchor. -/
def ClassPost (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (sv : Fin k → ℝ) (X Y : CakeSlot) (o : Option (EnclosedLevelOutcome k)) : Prop :=
  (∀ d ∈ o, d.Sem C_w V inp ∧ ∃ D i₁ i₂, d = .discrepancy D i₁ i₂) ∧
    (o = none → ∀ i, OracleDenseF1Transfer.KtaxF k * |inp.mval V i X.toSet - inp.mval V i Y.toSet|
      ≤ OracleDenseAuditF5.Fm k / (200 * k) * sv i)

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Specification of the verdict**, in `2 k` queries. The pair lies in the working slot and the
reference buyer values its two pieces equally. -/
theorem classify_spec (C_w : ℝ) (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {X Y : CakeSlot}
    (hX : X.toSet ⊆ inp.W_slot.toSet) (hY : Y.toSet ⊆ inp.W_slot.toSet)
    (heq : inp.mval V inp.r_ref X.toSet = inp.mval V inp.r_ref Y.toSet) :
    RWTree.Spec V (ClassPost C_w V inp sv X Y) (k + k) (classify inp sv X Y) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold classify
  refine (OracleDenseStockPrelim.readRows_spec V inp.reader _).bind fun xv hxv => ?_
  refine (OracleDenseStockPrelim.readRows_spec V inp.reader _).map fun yv hyv => ?_
  have hx : ∀ i, xv i = inp.mval V i X.toSet := hxv
  have hy : ∀ i, yv i = inp.mval V i Y.toSet := hyv
  unfold pickBig
  split_ifs with hbig
  · refine ⟨fun d hd => ?_, fun h => absurd h (by simp)⟩
    rw [Option.mem_def, Option.some_inj] at hd
    subst hd
    refine ⟨?_, signedPick_disc _ _ _ _ _ _ _ _⟩
    set i := hbig.choose
    have hi := hbig.choose_spec
    have hW : 0 < sv i := by rw [hsv]; exact hinp.mval_pos i
    have hKt : 0 < OracleDenseF1Transfer.KtaxF k :=
      lt_of_lt_of_le one_pos (OracleDensePrelimV2.KtaxF_ge_one hk1)
    rw [hx, hy, hx, hy, hsv, hsv]
    refine signedPick_sem hX hY heq ?_
    rw [← sub_div, abs_div, abs_of_pos (hinp.mval_pos i), le_div_iff₀ (hinp.mval_pos i)]
    have h2 := two_δt_ktax_le hk1
    rw [hx, hy, hsv] at hi
    have hFm : 0 < OracleDenseAuditF5.Fm k / (200 * k) := by
      unfold OracleDenseAuditF5.Fm
      have := OracleDenseAuditF5.ypow_pos hk1 3
      have : (0 : ℝ) < k := by exact_mod_cast hk1
      positivity
    have hWi := hinp.mval_pos i
    -- `2 δt K_tax W_i ≤ F W_i / (200 k) < K_tax |x - y|`
    have h3 : 2 * OracleDensePrelim.δt k * OracleDenseF1Transfer.KtaxF k *
        inp.mval V i inp.W_slot.toSet ≤
        OracleDenseAuditF5.Fm k / (200 * k) * inp.mval V i inp.W_slot.toSet :=
      mul_le_mul_of_nonneg_right h2 hWi.le
    by_contra hlt
    push Not at hlt
    have h4 : OracleDenseF1Transfer.KtaxF k *
        |inp.mval V i X.toSet - inp.mval V i Y.toSet| <
        OracleDenseF1Transfer.KtaxF k *
          (2 * OracleDensePrelim.δt k * inp.mval V i inp.W_slot.toSet) :=
      mul_lt_mul_of_pos_left hlt hKt
    nlinarith
  · refine ⟨fun d hd => by simp at hd, fun _ i => ?_⟩
    push Not at hbig
    have := hbig i
    rw [hx, hy] at this
    exact this

end Classify

/-! ## Part 4: The face-debit marks and the low window of the cycle regime

In each angle `x` of the cycle regime (Section F.4, "Fine nonneutral cycles"), the witness
`w = w_x` posts the two face debits of her pair `s = s_x` on the working slot `W`. In units of the
working slot, these are `F + δ - v_w(P_s)` and `F + δ - v_w(Q_s)`, so the interval `I_x` between
the two marks is worth `|v_w(P_s) - v_w(Q_s)| > e_in c_w` to her (`faceIvl_val`). We want to know
whether the working slot sees `I_x` at a usable length. So, the reference buyer reads every
`I_x` and the calibration prefix `Z`, and we compare `v_r(I_x)` with `u_fee v_r(Z)`
(`lowStage`).

* If some `I_x` falls below `u_fee v_r(Z)`, the slot and the witness disagree. The low-window
  check gives a signed pair `X = I_x`, `Y ⊆ Z` of equal reference value, which the witness
  separates by at least `e_in c_w / 8` (`lowWinD_spec`). The verdict of Part 3 turns it into a
  verified discrepancy or a signed demand that fits the anchor.
* Otherwise every interval passes, and the stage returns the marks and the reference readings.

The stage asks `3 c' + 1` queries for the marks and the reference readings, and at most
`2 ⌊log₂(1 / u)⌋ + 11 + 2 k` more for a failed window. -/

section LowStage

open LeanCubic.UpperBound.OracleDenseC2Prelim (c2Bank c2Bank_normVal)
open LeanCubic.UpperBound.OracleLastFineLayout (ivl ivl_sub val_ivl runFun spec_runFun)

variable {n K k : ℕ}

/-- **The face-debit marks of one angle.** The witness `w` marks the targets `tA` and `tB` on `W`
(in units of the working slot, given her recorded value `wW` of `W`), and the reference buyer
reads the interval between the marks. -/
noncomputable def faceStep (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (W : CakeSlot)
    (wW : ℝ) (w : Fin k) (tA tB : ℝ) : RWTree n (ℝ × ℝ × ℝ) :=
  ((c2Bank inp sv).markNormTarget w W wW tA).bind fun pA =>
    ((c2Bank inp sv).markNormTarget w W wW tB).bind fun pB =>
      ((c2Bank inp sv).evalNormSlot inp.r_ref (ivl W pA pB)).map fun m => (pA, pB, m)

/-- What the marks of one angle record. -/
def FacePost (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ)
    (W : CakeSlot) (w : Fin k) (tA tB : ℝ) (v : ℝ × ℝ × ℝ) : Prop :=
  (c2Bank inp sv).MarkPost V w W tA v.1 ∧ (c2Bank inp sv).MarkPost V w W tB v.2.1 ∧
    v.2.2 = (c2Bank inp sv).normVal V inp.r_ref (ivl W v.1 v.2.1).toSet

theorem faceStep_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (sv : Fin k → ℝ) (W : CakeSlot) {wW : ℝ} (w : Fin k) {tA tB : ℝ}
    (hwW : wW = (c2Bank inp sv).normVal V w W.toSet) (hA : 0 ≤ tA ∧ tA ≤ wW)
    (hB : 0 ≤ tB ∧ tB ≤ wW) :
    RWTree.Spec V (FacePost V inp sv W w tA tB) 3 (faceStep inp sv W wW w tA tB) := by
  unfold faceStep
  refine ((c2Bank inp sv).spec_markNormTarget V w W hwW hA.1 hA.2).bind (q₂ := 2)
    fun pA hpA => ?_
  refine ((c2Bank inp sv).spec_markNormTarget V w W hwW hB.1 hB.2).bind (q₂ := 1)
    fun pB hpB => ?_
  exact ((c2Bank inp sv).spec_evalNormSlot V inp.r_ref _).map fun m hm => ⟨hpA, hpB, hm⟩

/-- **The interval between the two marks** is worth `|tA - tB|` to the witness, in units of the
working slot. -/
lemma faceIvl_val {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {sv : Fin k → ℝ}
    {W : CakeSlot} {w : Fin k} {tA tB : ℝ} {v : ℝ × ℝ × ℝ}
    (h : FacePost V inp sv W w tA tB v) :
    (c2Bank inp sv).normVal V w (ivl W v.1 v.2.1).toSet = |tA - tB| := by
  obtain ⟨⟨hA1, hA2, hA3, -⟩, ⟨hB1, hB2, hB3, -⟩, -⟩ := h
  have hraw := (c2Bank inp sv).hRawPos w
  unfold EntranceBank.normVal at hA3 hB3 ⊢
  rw [val_ivl _ W ⟨hA1, hA2⟩ ⟨hB1, hB2⟩, ← hA3, ← hB3, ← sub_div, abs_div, abs_of_pos hraw]

/-- The outcome of the low-window stage: a verified discrepancy, a signed pair of angle `x` that
fits the anchor, or the passing marks with the reference reading of `Z`. -/
inductive LowOut (c' k : ℕ)
  | disc (o : EnclosedLevelOutcome k)
  | wit (x : Fin c') (X Y : CakeSlot)
  | pass (marks : Fin c' → ℝ × ℝ × ℝ) (hZ : ℝ)

open Classical in
/-- **The low-window stage of the cycle regime.** Mark the face debits of every angle on `W`,
read the intervals and the calibration prefix `Z` in the reference measure, and run the
low-window check on an interval below `u v_r(Z)`, if there is one. -/
noncomputable def lowStage (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (W Z : CakeSlot)
    (wW : Fin k → ℝ) {c' : ℕ} (w : Fin c' → Fin k) (tA tB : Fin c' → ℝ) (u : ℝ) :
    RWTree n (LowOut c' k) :=
  (runFun fun x => faceStep inp sv W (wW (w x)) (w x) (tA x) (tB x)).bind fun mk =>
    ((c2Bank inp sv).evalNormSlot inp.r_ref Z).bind fun hZ =>
      if h : ∃ x, (mk x).2.2 < u * hZ then
        (lowWinD inp (w h.choose) Z (ivl W (mk h.choose).1 (mk h.choose).2.1) u).bind fun XY =>
          (classify inp sv XY.1 XY.2).map fun o => match o with
            | some d => .disc d
            | none => .wit h.choose XY.1 XY.2
      else .pure (.pass mk hZ)

/-- The query budget of the low-window stage. -/
noncomputable def lowStageCost (k c' : ℕ) (u : ℝ) : ℕ :=
  3 * c' + 1 + (2 * lowWindowScale u + 11 + (k + k))

/-- **What the low-window stage guarantees.** A discrepancy is verified. A signed pair of angle
`x` has `X` between the marks of `x` in `W`, `Y` inside `Z`, the two disjoint and of equal
reference value, with the witness's separation at least `ε c_w / 8`, and every row's demand fits
the anchor. Passing marks record the face debits, and every interval is worth at least `u v_r(Z)`
to the reference buyer. -/
def LowPost (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (sv : Fin k → ℝ) (W Z : CakeSlot) {c' : ℕ} (w : Fin c' → Fin k) (tA tB : Fin c' → ℝ)
    (u ε : ℝ) (c : Fin k → ℝ) : LowOut c' k → Prop
  | .disc o => o.Sem C_w V inp ∧ ∃ D i₁ i₂, o = .discrepancy D i₁ i₂
  | .wit x X Y => X.toSet ⊆ W.toSet ∧ Y.toSet ⊆ Z.toSet ∧ Disjoint X.toSet Y.toSet ∧
      inp.mval V inp.r_ref X.toSet = inp.mval V inp.r_ref Y.toSet ∧
      ε * c (w x) / 8 ≤ inp.mval V (w x) X.toSet - inp.mval V (w x) Y.toSet ∧
      ∀ i, OracleDenseF1Transfer.KtaxF k * |inp.mval V i X.toSet - inp.mval V i Y.toSet| ≤
        OracleDenseAuditF5.Fm k / (200 * k) * sv i
  | .pass mk hZ => hZ = (c2Bank inp sv).normVal V inp.r_ref Z.toSet ∧
      ∀ x, FacePost V inp sv W (w x) (tA x) (tB x) (mk x) ∧ u * hZ ≤ (mk x).2.2

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Specification of the low-window stage.** The working slot `W` and the host `Zhost` of the
calibration prefix are disjoint parts of the working slot of the call. For every angle, the
targets lie between `0` and the witness's value of `W`, the interval is worth at least `ε c_w`
(as `|tA - tB| sv_w ≥ ε c_w`), and the witness values `Z` at most `5 c_w`. -/
theorem lowStage_spec (C_w : ℝ) (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {W Z Zhost : CakeSlot}
    (hWs : W.toSet ⊆ inp.W_slot.toSet) (hZs : Zhost.toSet ⊆ inp.W_slot.toSet)
    (hWZ : Disjoint W.toSet Zhost.toSet) (hZ : Z.toSet ⊆ Zhost.toSet)
    {wW : Fin k → ℝ} (hwW : ∀ a, wW a = (c2Bank inp sv).normVal V a W.toSet)
    {c' : ℕ} {w : Fin c' → Fin k} {tA tB : Fin c' → ℝ}
    (hA : ∀ x, 0 ≤ tA x ∧ tA x ≤ wW (w x)) (hB : ∀ x, 0 ≤ tB x ∧ tB x ≤ wW (w x))
    {u ε : ℝ} {c : Fin k → ℝ} (hc : ∀ x, 0 < c (w x))
    (hZr : 0 < inp.mval V inp.r_ref Z.toSet)
    (hZw : ∀ x, inp.mval V (w x) Z.toSet ≤ 5 * c (w x))
    (hu0 : 0 < u) (hu1 : u ≤ 1) (huε : u ≤ ε / 40)
    (hgap : ∀ x, ε * c (w x) ≤ |tA x - tB x| * sv (w x)) :
    RWTree.Spec V (LowPost C_w V inp sv W Z w tA tB u ε c) (lowStageCost k c' u)
      (lowStage inp sv W Z wW w tA tB u) := by
  classical
  have hpos : ∀ a, 0 < sv a := fun a => by rw [hsv]; exact hinp.mval_pos a
  have hnorm : ∀ a S, (c2Bank inp sv).normVal V a S = inp.mval V a S / sv a := fun a S => by
    rw [c2Bank_normVal hsv hpos, hsv]
  unfold lowStage lowStageCost
  have hfaces := spec_runFun (V := V)
    (fun x v => FacePost V inp sv W (w x) (tA x) (tB x) v) (fun _ => 3)
    (fun x => faceStep inp sv W (wW (w x)) (w x) (tA x) (tB x))
    (fun x => faceStep_spec V inp sv W (w x) (hwW (w x)) (hA x) (hB x))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hfaces
  rw [show 3 * c' + 1 + (2 * lowWindowScale u + 11 + (k + k)) =
    c' * 3 + (1 + (2 * lowWindowScale u + 11 + (k + k))) by ring]
  refine hfaces.bind fun mk hmk => ?_
  refine ((c2Bank inp sv).spec_evalNormSlot V inp.r_ref Z).bind fun hZv hhZ => ?_
  split_ifs with hlow
  · set x := hlow.choose
    have hx := hlow.choose_spec
    set I := ivl W (mk x).1 (mk x).2.1 with hI
    obtain ⟨hfA, hfB, hm⟩ := hmk x
    have hIW : I.toSet ⊆ W.toSet := ivl_sub _ _ _
    -- the witness's value of the interval
    have hIw : ε * c (w x) ≤ (V (inp.reader (w x))).val I.toSet := by
      have h1 := faceIvl_val (hmk x)
      rw [hnorm, div_eq_iff (hpos _).ne'] at h1
      have h2 := hgap x
      show ε * c (w x) ≤ inp.mval V (w x) I.toSet
      rw [h1]; exact h2
    -- the reference value of the interval
    have hIr : (V (inp.reader inp.r_ref)).val I.toSet ≤
        u * (V (inp.reader inp.r_ref)).val Z.toSet := by
      rw [hm, hhZ, hnorm, hnorm] at hx
      have hr := hpos inp.r_ref
      rw [div_lt_iff₀ hr, mul_assoc, div_mul_cancel₀ _ hr.ne'] at hx
      exact hx.le
    have hlw := lowWinD_spec (inp := inp) (V := V) (w x) hIW hWZ hZ (hc x) hZr (hZw x) hu0 hu1
      huε hIw hIr
    refine hlw.bind fun XY ⟨hX1, hY, hdisj, heq, hsep⟩ => ?_
    have hXs : XY.1.toSet ⊆ inp.W_slot.toSet := by rw [hX1]; exact hIW.trans hWs
    have hYs : XY.2.toSet ⊆ inp.W_slot.toSet := (hY.trans hZ).trans hZs
    refine (classify_spec C_w hinp hsv hXs hYs heq).map fun o ⟨hsome, hnone⟩ => ?_
    cases o with
    | some d => exact hsome d rfl
    | none =>
        refine ⟨by rw [hX1]; exact hIW, hY, hdisj, heq, hsep, hnone rfl⟩
  · push Not at hlow
    exact .pure ⟨hhZ, fun x => ⟨hmk x, hlow x⟩⟩

/-- **A signed pair of the low window cannot reach the unfunded calibrated exit** with the
precision of Section G.4: there every recorded discrepancy is at most `2 t_F c_w`, while the pair
differs by at least `e_in c_w / 8`. -/
theorem lowWit_unfunded_absurd (hk : 1 ≤ k) {x y c D : ℝ} (hc : 0 < c)
    (hgap : eIn k * c / 8 ≤ x - y) (hD : |x - y| ≤ D)
    (hcal : D ≤ 2 * OracleDenseFineNeutral.tF k * c) : False :=
  signed_unfunded_absurd hc hgap hD hcal (sixteen_tF_lt_eIn hk)

end LowStage

/-! ## Part 5: The high-window check of a nominated edge

When every interval passes the low window, each cycle nominates an edge `(i, l)` whose gap in
the reference buyer's model is large, but the incoming measure of row `i` may not confirm it.
Section F.4 then applies the high-window check of Section A.3 with `λ = u_fee / (8 k)` to the
comparison lists `L` and `R` inside the working slot `W`, which the reference buyer separates by
at least `λ v_r(Z)` while row `i` separates them by at most `λ c_i / 8`. We run it at the dense
level, where the readers of the rows are the measures themselves (`highWinD`). Its pair has equal
reference value, lies in two disjoint hosts among the spare, `W` and the host of `Z`, and row `i`
separates it by at least `λ c_i / (32 P)` (`highWinD_spec`). As in Part 3, the verdict turns it into
a verified discrepancy or a signed demand that fits the anchor (`highStage`). With the precision
of Section G.4, such a demand cannot reach the unfunded calibrated exit
(`highWit_unfunded_absurd`). -/

section HighStage

open LeanCubic.UpperBound.OracleLastFineLayout (segSlot segSlot_subset_slot segSlot_val_cake
  val_cake_slotSeg sum_val_cake_slotSeg slotSeg_mono slot_disj_self cake_restrict_toSet)

variable {n K k : ℕ}

/-- **The high-window check at a dense level**: the reference buyer and row `i` read the unit
chart, and the separated check runs on the comparison lists `Lr`, `Rr` with the window on `Z`. -/
noncomputable def highWinD (inp : EnclosedLevelInput n K k) (i : Fin k)
    (W Zhost spare Z : CakeSlot) (Lr Rr : List CakeSlot) (lam : ℝ) :
    RWTree n (CakeSlot × CakeSlot) :=
  (RWTree.askEval (inp.reader inp.r_ref) 0 1).bind fun vμ =>
    (RWTree.askEval (inp.reader i) 0 1).bind fun vv =>
      (highWindowCalibrationSeparated Chart.cake (inp.reader inp.r_ref) (inp.reader i) [vμ] [vv]
          [OracleLastStep2c.slotSeg W, OracleLastStep2c.slotSeg Zhost]
          (OracleLastStep2c.slotSeg spare) (OracleLastStep2c.slotSeg Z)
          (Lr.map OracleLastStep2c.slotSeg) (Rr.map OracleLastStep2c.slotSeg) lam).map
        fun LR => (segSlot LR.1, segSlot LR.2)

/-- The query budget of the high-window check on lists of total length `t`. -/
noncomputable def highCostD (lam : ℝ) (t : ℕ) : ℕ := 2 * highWindowScale lam + 9 * (t + 1) + 26

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Specification of the dense high-window check** (Section A.3). The hosts `W`, `Zhost` and
`spare` are pairwise disjoint, the spare is worth at least half of each other host to the
reference buyer, the comparison lists lie in `W`, and `Z ⊆ Zhost` is worth at least `c` to row
`i`. If the reference buyer separates the lists by at least `λ v_r(Z)` while row `i` separates
them by at most `λ c / 8`, the check returns two pieces in disjoint hosts, of equal reference
value, which row `i` separates by at least `λ c / (32 P)` for every `P ≥ 6 (|L| + |R| + 1) + 4`. -/
theorem highWinD_spec (i : Fin k) {lam c : ℝ} (W Zhost spare Z : CakeSlot)
    (h1Z : Disjoint W.toSet Zhost.toSet) (h1s : Disjoint W.toSet spare.toSet)
    (hZs : Disjoint Zhost.toSet spare.toSet) (hZ : Z.toSet ⊆ Zhost.toSet)
    (hfit1 : inp.mval V inp.r_ref W.toSet / 2 ≤ inp.mval V inp.r_ref spare.toSet)
    (hfitZ : inp.mval V inp.r_ref Zhost.toSet / 2 ≤ inp.mval V inp.r_ref spare.toSet)
    (Lr Rr : List CakeSlot) (hL : ∀ S ∈ Lr, S.toSet ⊆ W.toSet) (hR : ∀ S ∈ Rr, S.toSet ⊆ W.toSet)
    (hc : 0 < c) (hZr : 0 < inp.mval V inp.r_ref Z.toSet) (hZi : c ≤ inp.mval V i Z.toSet)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hlead : lam * inp.mval V inp.r_ref Z.toSet ≤
      (Lr.map fun S => inp.mval V inp.r_ref S.toSet).sum -
        (Rr.map fun S => inp.mval V inp.r_ref S.toSet).sum)
    (hsmall : (Lr.map fun S => inp.mval V i S.toSet).sum -
      (Rr.map fun S => inp.mval V i S.toSet).sum ≤ lam * c / 8) :
    RWTree.Spec V (fun XY : CakeSlot × CakeSlot =>
        (∃ c₁ ∈ [spare, W, Zhost], ∃ c₂ ∈ [spare, W, Zhost], Disjoint c₁.toSet c₂.toSet ∧
          XY.1.toSet ⊆ c₁.toSet ∧ XY.2.toSet ⊆ c₂.toSet) ∧
        inp.mval V inp.r_ref XY.1.toSet = inp.mval V inp.r_ref XY.2.toSet ∧
        ∀ P : ℝ, 6 * ((Lr.length + Rr.length + 1 : ℕ) : ℝ) + 4 ≤ P →
          lam * c / (32 * P) ≤ |inp.mval V i XY.1.toSet - inp.mval V i XY.2.toSet|)
      (highCostD lam (Lr.length + Rr.length)) (highWinD inp i W Zhost spare Z Lr Rr lam) := by
  unfold highWinD highCostD
  have hW := Chart.cake_valid
  set sg := OracleLastStep2c.slotSeg
  set vr := V (inp.reader inp.r_ref)
  set vi := V (inp.reader i)
  have hres : ∀ S : CakeSlot, (Chart.cake.restrict (sg S)).toSet = (sg S).toSet := fun S =>
    cake_restrict_toSet (OracleLastStep2c.slotSeg_valid S)
  have hLv : ∀ b ∈ Lr.map sg, b.Valid := fun b hb => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hb; exact OracleLastStep2c.slotSeg_valid S
  have hRv : ∀ b ∈ Rr.map sg, b.Valid := fun b hb => by
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp hb; exact OracleLastStep2c.slotSeg_valid S
  have hhosts : ∀ H₁ ∈ [sg W, sg Zhost], ∀ H₂ ∈ [sg W, sg Zhost], H₁ ≠ H₂ →
      Disjoint (Chart.cake.restrict H₁).toSet (Chart.cake.restrict H₂).toSet := by
    intro H₁ h₁ H₂ h₂ hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact absurd rfl hne
    · rw [hres, hres]; exact OracleLastStep2c.slotSeg_disjoint h1Z
    · rw [hres, hres]; exact OracleLastStep2c.slotSeg_disjoint h1Z.symm
    · exact absurd rfl hne
  have hspd : ∀ H ∈ [sg W, sg Zhost],
      Disjoint (Chart.cake.restrict H).toSet (Chart.cake.restrict (sg spare)).toSet := by
    intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl <;> rw [hres, hres]
    · exact OracleLastStep2c.slotSeg_disjoint h1s
    · exact OracleLastStep2c.slotSeg_disjoint hZs
  have hspf : ∀ H ∈ [sg W, sg Zhost],
      vr.val (Chart.cake.restrict H).toSet / 2 ≤ vr.val (Chart.cake.restrict (sg spare)).toSet := by
    intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl <;> rw [val_cake_slotSeg, val_cake_slotSeg]
    · exact hfit1
    · exact hfitZ
  have hin : ∀ b ∈ sg Z :: (Lr.map sg ++ Rr.map sg), ∃ H ∈ [sg W, sg Zhost],
      b.toSet ⊆ H.toSet := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨sg Zhost, by simp, slotSeg_mono hZ⟩
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hb; exact ⟨sg W, by simp, slotSeg_mono (hL S hS)⟩
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hb; exact ⟨sg W, by simp, slotSeg_mono (hR S hS)⟩
  rw [show 2 * highWindowScale lam + 9 * (Lr.length + Rr.length + 1) + 26 =
    1 + (1 + (2 * highWindowScale lam + 9 * (Lr.length + Rr.length + 1) + 24)) by ring]
  refine (RWTree.Spec.askEval _ (le_refl 0) zero_le_one le_rfl).bind fun vμ hvμ => ?_
  refine (RWTree.Spec.askEval _ (le_refl 0) zero_le_one le_rfl).bind fun vv hvv => ?_
  have hspec := highWindowCalibrationSeparated_spec V Chart.cake hW (inp.reader inp.r_ref)
    (inp.reader i) [vμ] [vv] [sg W, sg Zhost] (sg spare) (sg Z) (Lr.map sg) (Rr.map sg) c lam
    (by rw [hvμ, cake_wvals]) (by rw [hvv, cake_wvals]) (OracleLastStep2c.slotSeg_valid _)
    (OracleLastStep2c.slotSeg_valid _) hLv hRv hhosts hspd hspf hin hc
    (by rw [val_cake_slotSeg]; exact hZr) (by rw [val_cake_slotSeg]; exact hZi) hlam0 hlam1
    (by rw [sum_val_cake_slotSeg, sum_val_cake_slotSeg, val_cake_slotSeg]; exact hlead)
    (by rw [sum_val_cake_slotSeg, sum_val_cake_slotSeg]; exact hsmall)
  dsimp only at hspec
  simp only [List.length_map] at hspec
  refine hspec.map fun LR hLR => ?_
  obtain ⟨hv1, hv2, -, -, ⟨H₁, hH₁, H₂, hH₂, hd12, hs1, hs2⟩, -, hμ, hgap⟩ := hLR
  have hcands : ∀ H ∈ sg spare :: [sg W, sg Zhost], ∃ c₀ ∈ [spare, W, Zhost], H = sg c₀ := by
    intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl
    · exact ⟨spare, by simp, rfl⟩
    · exact ⟨W, by simp, rfl⟩
    · exact ⟨Zhost, by simp, rfl⟩
  have hpair : ∀ c₁ ∈ [spare, W, Zhost], ∀ c₂ ∈ [spare, W, Zhost],
      Disjoint (sg c₁).toSet (sg c₂).toSet → Disjoint c₁.toSet c₂.toSet := by
    intro c₁ h₁ c₂ h₂ hd
    by_cases heq : c₁ = c₂
    · subst heq; exact slot_disj_self hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      have hs : Disjoint spare.toSet W.toSet := h1s.symm
      have hz : Disjoint spare.toSet Zhost.toSet := hZs.symm
      have hz1 : Disjoint Zhost.toSet W.toSet := h1Z.symm
      rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;> rw [h₁, h₂] at heq ⊢
      all_goals first | exact absurd rfl heq | assumption
  obtain ⟨c₁, hc₁, rfl⟩ := hcands H₁ hH₁
  obtain ⟨c₂, hc₂, rfl⟩ := hcands H₂ hH₂
  refine ⟨⟨c₁, hc₁, c₂, hc₂, hpair c₁ hc₁ c₂ hc₂ (by rw [hres, hres] at hd12; exact hd12),
    segSlot_subset_slot hv1 hs1, segSlot_subset_slot hv2 hs2⟩, ?_, fun P hP => ?_⟩
  · show vr.val (segSlot LR.1).toSet = vr.val (segSlot LR.2).toSet
    rw [segSlot_val_cake _ hv1, segSlot_val_cake _ hv2, hμ]
  · show lam * c / (32 * P) ≤ |vi.val (segSlot LR.1).toSet - vi.val (segSlot LR.2).toSet|
    rw [segSlot_val_cake _ hv1, segSlot_val_cake _ hv2]
    exact hgap P hP

/-- The outcome of the high-window stage: a verified discrepancy, or a signed pair that fits the
anchor. -/
inductive HighOut (k : ℕ)
  | disc (o : EnclosedLevelOutcome k)
  | wit (X Y : CakeSlot)

/-- **The high-window stage**: the check, then the verdict of Part 3. -/
noncomputable def highStage (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) (i : Fin k)
    (W Zhost spare Z : CakeSlot) (Lr Rr : List CakeSlot) (lam : ℝ) : RWTree n (HighOut k) :=
  (highWinD inp i W Zhost spare Z Lr Rr lam).bind fun XY =>
    (classify inp sv XY.1 XY.2).map fun o => match o with
      | some d => .disc d
      | none => .wit XY.1 XY.2

/-- What the high-window stage guarantees. -/
def HighPost (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (sv : Fin k → ℝ) (i : Fin k) (W Zhost spare : CakeSlot) (t : ℕ) (lam c : ℝ) :
    HighOut k → Prop
  | .disc o => o.Sem C_w V inp ∧ ∃ D i₁ i₂, o = .discrepancy D i₁ i₂
  | .wit X Y => (∃ c₁ ∈ [spare, W, Zhost], ∃ c₂ ∈ [spare, W, Zhost],
        Disjoint c₁.toSet c₂.toSet ∧ X.toSet ⊆ c₁.toSet ∧ Y.toSet ⊆ c₂.toSet) ∧
      inp.mval V inp.r_ref X.toSet = inp.mval V inp.r_ref Y.toSet ∧
      (∀ P : ℝ, 6 * ((t + 1 : ℕ) : ℝ) + 4 ≤ P →
        lam * c / (32 * P) ≤ |inp.mval V i X.toSet - inp.mval V i Y.toSet|) ∧
      ∀ a, OracleDenseF1Transfer.KtaxF k * |inp.mval V a X.toSet - inp.mval V a Y.toSet| ≤
        OracleDenseAuditF5.Fm k / (200 * k) * sv a

/-- **Specification of the high-window stage**, within `highCostD λ (|L| + |R|) + 2 k` queries. The
three hosts lie in the working slot of the call. -/
theorem highStage_spec (C_w : ℝ) (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (i : Fin k) {lam c : ℝ}
    (W Zhost spare Z : CakeSlot) (hWs : W.toSet ⊆ inp.W_slot.toSet)
    (hZhs : Zhost.toSet ⊆ inp.W_slot.toSet) (hss : spare.toSet ⊆ inp.W_slot.toSet)
    (h1Z : Disjoint W.toSet Zhost.toSet) (h1s : Disjoint W.toSet spare.toSet)
    (hZs : Disjoint Zhost.toSet spare.toSet) (hZ : Z.toSet ⊆ Zhost.toSet)
    (hfit1 : inp.mval V inp.r_ref W.toSet / 2 ≤ inp.mval V inp.r_ref spare.toSet)
    (hfitZ : inp.mval V inp.r_ref Zhost.toSet / 2 ≤ inp.mval V inp.r_ref spare.toSet)
    (Lr Rr : List CakeSlot) (hL : ∀ S ∈ Lr, S.toSet ⊆ W.toSet) (hR : ∀ S ∈ Rr, S.toSet ⊆ W.toSet)
    (hc : 0 < c) (hZr : 0 < inp.mval V inp.r_ref Z.toSet) (hZi : c ≤ inp.mval V i Z.toSet)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hlead : lam * inp.mval V inp.r_ref Z.toSet ≤
      (Lr.map fun S => inp.mval V inp.r_ref S.toSet).sum -
        (Rr.map fun S => inp.mval V inp.r_ref S.toSet).sum)
    (hsmall : (Lr.map fun S => inp.mval V i S.toSet).sum -
      (Rr.map fun S => inp.mval V i S.toSet).sum ≤ lam * c / 8) :
    RWTree.Spec V (HighPost C_w V inp sv i W Zhost spare (Lr.length + Rr.length) lam c)
      (highCostD lam (Lr.length + Rr.length) + (k + k))
      (highStage inp sv i W Zhost spare Z Lr Rr lam) := by
  unfold highStage
  refine (highWinD_spec i W Zhost spare Z h1Z h1s hZs hZ hfit1 hfitZ Lr Rr hL hR hc hZr hZi hlam0
    hlam1 hlead hsmall).bind fun XY ⟨hhost, heq, hsep⟩ => ?_
  have hsub : ∀ c₀ ∈ [spare, W, Zhost], c₀.toSet ⊆ inp.W_slot.toSet := by
    intro c₀ hc₀
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₀
    rcases hc₀ with rfl | rfl | rfl
    · exact hss
    · exact hWs
    · exact hZhs
  obtain ⟨c₁, hc₁, c₂, hc₂, hd, hX, hY⟩ := hhost
  refine (classify_spec C_w hinp hsv (hX.trans (hsub c₁ hc₁)) (hY.trans (hsub c₂ hc₂)) heq).map
    fun o ⟨hsome, hnone⟩ => ?_
  cases o with
  | some d => exact hsome d rfl
  | none => exact ⟨⟨c₁, hc₁, c₂, hc₂, hd, hX, hY⟩, heq, hsep, hnone rfl⟩

/-- **A signed pair of the high window cannot reach the unfunded calibrated exit** with the
precision of Section G.4, as long as the comparison lists have at most `N - 1` pieces: there every
recorded discrepancy is at most `2 t_F c_i`, while the pair differs by at least
`λ c_i / (32 P)` with `λ = u_fee / (8 k)` and `P = 6 (t + 1) + 4 ≤ N²`. -/
theorem highWit_unfunded_absurd (hk : 1 ≤ k) {t : ℕ} (ht : t ≤ 1000 * k) {x y c D : ℝ}
    (hc : 0 < c)
    (hsep : ∀ P : ℝ, 6 * ((t + 1 : ℕ) : ℝ) + 4 ≤ P → lamHi k * c / (32 * P) ≤ |x - y|)
    (hD : |x - y| ≤ D) (hcal : D ≤ 2 * OracleDenseFineNeutral.tF k * c) : False := by
  set P : ℝ := 6 * ((t + 1 : ℕ) : ℝ) + 4
  have hP1 : 1 ≤ P := by
    have : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [P]; linarith
  have h1 := hsep P le_rfl
  have h2 := highGap_gt hk hP1 (listFactor_le hk ht) hc
  linarith

end HighStage

/-! ## Part 6: The nominated edges of the cycles

We now turn to the cycles that pass the low window. In the reference buyer's model, each of them
has a large alternating sum, and we want one edge per cycle whose own gap is large. A cycle `C`
visits buyers `b_0, …, b_{L-1}` and titles `t_0, …, t_{L-1}`, and buyer `b_{u+1}` reads both her
forward title `t_{u+1}` and her backward title `t_u`. Her gap compares the two (`cycGap`), and the
alternating sum of the cycle is the sum of these gaps (`cycSum`, `cycSum_eq`). Since a cycle has
`L` gaps, one of them carries at least a `1 / L` share of the sum (`exists_nom`). This is the
pigeonhole step of Section F.4: a cycle with alternating sum at least `u_fee H_Z / 2` and length at
most `2 k` nominates an edge with gap at least `u_fee H_Z / (4 k)`. When the forward titles are
the titles of a matching `M`, every gap is a row gap `T_i(M i) - T_i(l)` at the backward edge
`(i, l)` (`cycGap_of_aligned`). -/

section Nominate

variable {k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}

/-- The gap of buyer `b_{u+1}` of cycle `C`: her forward title against her backward title. -/
def cycGap (T : Fin k → Fin k → ℝ) (C : AltCycle G) (u : Fin C.len) : ℝ :=
  T (C.buyer (C.next u)) (C.title (C.next u)) - T (C.buyer (C.next u)) (C.title u)

/-- The alternating sum of a cycle on table `T`. -/
def cycSum (T : Fin k → Fin k → ℝ) (C : AltCycle G) : ℝ := ∑ u, cycGap T C u

/-- The alternating sum is the forward sum minus the backward sum. -/
lemma cycSum_eq (T : Fin k → Fin k → ℝ) (C : AltCycle G) :
    cycSum T C = ∑ u, T (C.buyer u) (C.title u) - ∑ u, T (C.buyer (C.next u)) (C.title u) := by
  unfold cycSum cycGap
  rw [Finset.sum_sub_distrib]
  congr 1
  exact Equiv.sum_comp C.next (fun u => T (C.buyer u) (C.title u))

/-- The nominated edge of position `u`: the backward edge of buyer `b_{u+1}`. -/
def nomEdge (C : AltCycle G) (u : Fin C.len) : Fin k × Fin k := (C.buyer (C.next u), C.title u)

lemma nomEdge_mem (C : AltCycle G) (u : Fin C.len) : nomEdge C u ∈ C.edgeSet :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)

/-- **Pigeonhole on a cycle**: some gap carries at least a `1 / L` share of the alternating sum. -/
theorem exists_nom (T : Fin k → Fin k → ℝ) (C : AltCycle G) {S : ℝ} (hS : S ≤ cycSum T C) :
    ∃ u, S / C.len ≤ cycGap T C u := by
  by_contra hno
  push Not at hno
  have hL : (0 : ℝ) < C.len := by have := C.hlen; exact_mod_cast this
  have h1 : cycSum T C < ∑ _u : Fin C.len, S / C.len := by
    unfold cycSum
    have hne : (Finset.univ : Finset (Fin C.len)).Nonempty := ⟨⟨0, C.hlen⟩, Finset.mem_univ _⟩
    exact Finset.sum_lt_sum_of_nonempty hne fun u _ => hno u
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hL.ne'] at h1
  linarith

/-- With cycle length at most `2 k`, a share of `1 / (2 k)` suffices. -/
theorem exists_nom_of_len (T : Fin k → Fin k → ℝ) (C : AltCycle G) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : S ≤ cycSum T C) (hlen : C.len ≤ 2 * k) :
    ∃ u, S / (2 * k) ≤ cycGap T C u := by
  obtain ⟨u, hu⟩ := exists_nom T C hS
  refine ⟨u, le_trans ?_ hu⟩
  have hL : (0 : ℝ) < C.len := by have := C.hlen; exact_mod_cast this
  have hL' : (C.len : ℝ) ≤ 2 * k := by exact_mod_cast hlen
  exact div_le_div_of_nonneg_left hS0 hL hL'

/-- **Aligned cycles give row gaps.** If the forward titles are the titles of `M`, the gap of
position `u` is the row gap of buyer `b_{u+1}` at her nominated edge. -/
lemma cycGap_of_aligned (T : Fin k → Fin k → ℝ) (C : AltCycle G) (M : Fin k ≃ Fin k)
    (hM : ∀ u, M (C.buyer u) = C.title u) (u : Fin C.len) :
    cycGap T C u = T (nomEdge C u).1 (M (nomEdge C u).1) - T (nomEdge C u).1 (nomEdge C u).2 := by
  unfold cycGap nomEdge
  rw [hM]

end Nominate

/-! ## Part 7: Verified gaps lose their edges

Suppose the check in the incoming measure confirms every nomination: at each nominated edge
`(i, l)` the actual table `T` has a row gap `T_i(M i) - T_i(l)` above the threshold plus the summed
shortfall of a perfect matching `M`. We want these edges to leave the graph that the payment
keeps. Indeed, a perfect matching through `(i, l)` trails `M` by at least this row gap minus the
summed shortfall, since every other row gains at most its shortfall (`forcingLoss_of_rowGap`). So
every nominated edge has forcing loss above the threshold and leaves the kept graph
(`nom_not_kept`). Hence the calibrated exit of the cycle regime pays and returns a verified
outcome with the guarantee of the audit (`cycleExit_done_of_gaps`), which is the success branch
of Section F.4. -/

section LoseNominations

variable {k : ℕ}

/-- **A row gap above the summed shortfall is a forcing loss** (Section F.5, "a matching through a
nominated edge trails the indicated matching by at least the verified row gap minus the sum of the
indicated matching's shortfalls"). -/
theorem forcingLoss_of_rowGap {G : BipOpenGraph (Fin k) (Fin k)}
    (hM : G.perfectMatchings.Nonempty) (T : Fin k → Fin k → ℝ) {M₀ : Fin k ≃ Fin k}
    (hM₀ : G.IsPerfectMatching M₀) {i l : Fin k} {h : ℝ}
    (hgap : h + ∑ a, G.rowShortfall T M₀ a ≤ T i (M₀ i) - T i l) :
    G.HasForcingLossAtLeast hM T h i l := by
  intro M hMem
  obtain ⟨hMp, hMi⟩ := BipOpenGraph.mem_matchingsThrough.mp hMem
  have hMp' : G.IsPerfectMatching M := BipOpenGraph.mem_perfectMatchings.mp hMp
  set sf : Fin k → ℝ := fun a => G.rowShortfall T M₀ a with hsf
  have hsf0 : ∀ a, 0 ≤ sf a := fun a => BipOpenGraph.rowShortfall_nonneg_of_mem T (hM₀ a)
  -- the slack of every row against `M₀`
  set f : Fin k → ℝ := fun a => T a (M₀ a) + sf a - T a (M a) with hf
  have hf0 : ∀ a, 0 ≤ f a := fun a => by
    have := BipOpenGraph.sub_le_rowShortfall T M₀ (hMp' a)
    simp only [hf, hsf]
    linarith
  have hfi : h + ∑ a, sf a ≤ f i := by
    simp only [hf, hMi]
    have := hsf0 i
    linarith
  have hsum : ∑ a, f a = BipOpenGraph.matchingScore T M₀ + ∑ a, sf a -
      BipOpenGraph.matchingScore T M := by
    simp only [hf, BipOpenGraph.matchingScore, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hle : f i ≤ ∑ a, f a :=
    Finset.single_le_sum (fun a _ => hf0 a) (Finset.mem_univ i)
  have hmax : BipOpenGraph.matchingScore T M₀ ≤ G.maxMatchingScore hM T :=
    G.matchingScore_le_maxMatchingScore hM T (BipOpenGraph.mem_perfectMatchings.mpr hM₀)
  linarith

open LeanCubic.UpperBound.OracleDenseProp334 (keptGraph) in
/-- **A verified nomination leaves the kept graph.** -/
theorem nom_not_kept {n K : ℕ} (inp : EnclosedLevelInput n K k)
    (hM : inp.G.perfectMatchings.Nonempty) (T : Fin k → Fin k → ℝ) (thr : ℝ)
    {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀) {e : Fin k × Fin k}
    (hgap : thr + ∑ a, inp.G.rowShortfall T M₀ a ≤ T e.1 (M₀ e.1) - T e.1 e.2) :
    e ∉ (keptGraph inp hM T thr).edges := by
  intro he
  unfold keptGraph at he
  rw [BipOpenGraph.mem_retainedGraph_edges, BipOpenGraph.hasPhysForcingLossAtLeast_matchingScore]
    at he
  exact he.2 (forcingLoss_of_rowGap hM T hM₀ hgap)

open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseProp334 (gTable LPlan LCert ModelOK keptGraph)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)

variable {n K : ℕ} {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
  {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}
  {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The success branch of the cycle regime** (Sections F.4 and F.5). Some orientation `e` of the
calibrated exit has, at every nominated edge of `c' ≥ c_ord d_j` edge-disjoint cycles, a row gap
on its actual table above the threshold plus the summed shortfall of a perfect matching. Then the
calibrated exit returns a verified outcome with the guarantee of the audit, within
`(5/64) levelWorkBudget C_w K j` queries. -/
theorem cycleExit_done_of_gaps (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) {X : CalExitIn n K k} (hX : X.Valid C_w j₀ V inp blk r)
    {d : ℕ} {rb : Fin k} {c' : ℕ} (cyc : Fin c' → AltCycle (inp.G.compSubgraph d rb))
    (hdisj : Pairwise (fun x₁ x₂ : Fin c' => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet))
    (nom : Fin c' → Fin k × Fin k) (hnom : ∀ x, nom x ∈ (cyc x).edgeSet)
    (hcount : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (c' : ℝ))
    (hk : 0 < k)
    (hgaps : ∃ (e : Fin r.v2.lay.S.numForeground → Bool) (M₀ : Fin k ≃ Fin k),
      inp.G.IsPerfectMatching M₀ ∧ ∀ x,
        X.thr + ∑ a, inp.G.rowShortfall (gTable V inp ((calPlacement inp r X hk).hold e)) M₀ a ≤
          gTable V inp ((calPlacement inp r X hk).hold e) (nom x).1 (M₀ (nom x).1) -
            gTable V inp ((calPlacement inp r X hk).hold e) (nom x).1 (nom x).2)
    (hplan : ∀ e, ModelOK inp (OracleDensePrelim.perfectMatchings_nonempty hinp)
        (gTable V inp ((calPlacement inp r X hk).hold e)) X.thr →
      ∃ pl : LPlan k, LCert inp ((calPlacement inp r X hk).bankTrue V inp) pl ∧
        pl.sc = gTable V inp ((calPlacement inp r X hk).hold e)) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, o = .done out ∧ AuditPost C_w V inp blk out)
      (runCalibratedExit inp r X) := by
  obtain ⟨e, M₀, hM₀, hg⟩ := hgaps
  exact cycleExit_done hCw hinp hdense hroot hB hc hr hX cyc hdisj nom hnom hcount hk
    ⟨e, fun x => nom_not_kept inp _ _ X.thr hM₀ (hg x)⟩ hplan

end LoseNominations

/-! ## Part 8: The check of the nominations in the incoming measure

After the trial stops, Section F.4 checks every nomination in the incoming measure. The nominated
row `i` reads the two comparison lists `L_x` and `R_x` of its nomination, and their difference is
the true gap (`gapStep`). We require it to reach a threshold `θ_x`, which is `h_D c_i` in
Section F.4 (`nomStage`).

* If some nomination falls short, its row and the reference buyer disagree on the two lists. The
  reference buyer separates them by at least `λ v_r(Z)`, while row `i` separates them by less than
  `θ_x ≤ λ c_i / 8`, so the high-window stage of Part 5 applies.
* Otherwise every nomination has true gap at least `θ_x`, and the stage returns the gaps.

The stage asks `c' t` queries for the gaps, when every pair of lists has at most `t` pieces, and
at most `highCostD λ t + 2 k` more for a failed nomination. -/

section NomStage

open LeanCubic.UpperBound.OracleLastFineLayout (runFun spec_runFun)

variable {n K k : ℕ}

/-- The true gap of a nomination: row `i` reads the two comparison lists. -/
noncomputable def gapStep (inp : EnclosedLevelInput n K k) (i : Fin k) (L R : List CakeSlot) :
    RWTree n ℝ :=
  (OracleEncBotStep1.readList (inp.reader i) L).bind fun xs =>
    (OracleEncBotStep1.readList (inp.reader i) R).map fun ys => xs.sum - ys.sum

/-- The true gap of row `i` between two lists. -/
noncomputable def listGap (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (i : Fin k)
    (L R : List CakeSlot) : ℝ :=
  (L.map fun S => inp.mval V i S.toSet).sum - (R.map fun S => inp.mval V i S.toSet).sum

theorem gapStep_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (i : Fin k)
    (L R : List CakeSlot) :
    RWTree.Spec V (fun g => g = listGap V inp i L R) (L.length + R.length) (gapStep inp i L R) := by
  unfold gapStep
  refine (OracleEncBotStep1.readList_spec V (inp.reader i) L).bind fun xs hxs => ?_
  refine (OracleEncBotStep1.readList_spec V (inp.reader i) R).map fun ys hys => ?_
  rw [hxs, hys]
  rfl

/-- The outcome of the nomination check: a verified discrepancy, a signed pair of a failed
nomination `x`, or the true gaps of passing nominations. -/
inductive NomOut (c' k : ℕ)
  | disc (o : EnclosedLevelOutcome k)
  | wit (x : Fin c') (X Y : CakeSlot)
  | pass (g : Fin c' → ℝ)

open Classical in
/-- **The check of the nominations.** Read every true gap, and run the high-window stage on a
nomination below its threshold, if there is one. -/
noncomputable def nomStage (inp : EnclosedLevelInput n K k) (sv : Fin k → ℝ) {c' : ℕ}
    (rowOf : Fin c' → Fin k) (Lr Rr : Fin c' → List CakeSlot) (θ : Fin c' → ℝ)
    (W Zhost spare Z : CakeSlot) (lam : ℝ) : RWTree n (NomOut c' k) :=
  (runFun fun x => gapStep inp (rowOf x) (Lr x) (Rr x)).bind fun g =>
    if h : ∃ x, g x < θ x then
      (highStage inp sv (rowOf h.choose) W Zhost spare Z (Lr h.choose) (Rr h.choose) lam).map
        fun o => match o with
          | .disc d => .disc d
          | .wit X Y => .wit h.choose X Y
    else .pure (.pass g)

/-- What the nomination check guarantees. A discrepancy is verified. A signed pair of a failed
nomination `x` has the guarantees of the high-window stage in row `rowOf x`, and the true gap of
`x` is below `θ_x`. Passing gaps are the true gaps, each at least its threshold. -/
def NomPost (C_w : ℝ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (sv : Fin k → ℝ) {c' : ℕ} (rowOf : Fin c' → Fin k) (Lr Rr : Fin c' → List CakeSlot)
    (θ : Fin c' → ℝ) (W Zhost spare : CakeSlot) (lam : ℝ) (c : Fin k → ℝ) :
    NomOut c' k → Prop
  | .disc o => o.Sem C_w V inp ∧ ∃ D i₁ i₂, o = .discrepancy D i₁ i₂
  | .wit x X Y => listGap V inp (rowOf x) (Lr x) (Rr x) < θ x ∧
      HighPost C_w V inp sv (rowOf x) W Zhost spare ((Lr x).length + (Rr x).length) lam
        (c (rowOf x)) (.wit X Y)
  | .pass g => ∀ x, g x = listGap V inp (rowOf x) (Lr x) (Rr x) ∧ θ x ≤ g x

/-- The hosts of the high-window check: three disjoint parts of the working slot, with a spare
worth at least half of each other host to the reference buyer, and a calibration prefix of
positive reference value. -/
structure HostsOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (W Zhost spare Z : CakeSlot) : Prop where
  W_sub : W.toSet ⊆ inp.W_slot.toSet
  Zh_sub : Zhost.toSet ⊆ inp.W_slot.toSet
  sp_sub : spare.toSet ⊆ inp.W_slot.toSet
  WZ : Disjoint W.toSet Zhost.toSet
  Wsp : Disjoint W.toSet spare.toSet
  Zsp : Disjoint Zhost.toSet spare.toSet
  Z_sub : Z.toSet ⊆ Zhost.toSet
  fitW : inp.mval V inp.r_ref W.toSet / 2 ≤ inp.mval V inp.r_ref spare.toSet
  fitZ : inp.mval V inp.r_ref Zhost.toSet / 2 ≤ inp.mval V inp.r_ref spare.toSet
  Zr : 0 < inp.mval V inp.r_ref Z.toSet

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Specification of the nomination check.** Every comparison pair of lists lies in `W` and has at
most `t` pieces. Each nominated row values `Z` at least `c_i > 0`, every threshold is at most
`λ c_i / 8`, and the reference buyer separates the lists of every nomination by at least
`λ v_r(Z)` (the gap of the model, Section F.4). -/
theorem nomStage_spec (C_w : ℝ) (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) {W Zhost spare Z : CakeSlot}
    (hH : HostsOK V inp W Zhost spare Z) {c' : ℕ} {rowOf : Fin c' → Fin k}
    {Lr Rr : Fin c' → List CakeSlot} {θ : Fin c' → ℝ} {lam : ℝ} {c : Fin k → ℝ} {t : ℕ}
    (hlen : ∀ x, (Lr x).length + (Rr x).length ≤ t)
    (hL : ∀ x, ∀ S ∈ Lr x, S.toSet ⊆ W.toSet) (hR : ∀ x, ∀ S ∈ Rr x, S.toSet ⊆ W.toSet)
    (hc : ∀ x, 0 < c (rowOf x)) (hZi : ∀ x, c (rowOf x) ≤ inp.mval V (rowOf x) Z.toSet)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hθ : ∀ x, θ x ≤ lam * c (rowOf x) / 8)
    (hlead : ∀ x, lam * inp.mval V inp.r_ref Z.toSet ≤
      listGap V inp inp.r_ref (Lr x) (Rr x)) :
    RWTree.Spec V (NomPost C_w V inp sv rowOf Lr Rr θ W Zhost spare lam c)
      (c' * t + (highCostD lam t + (k + k))) (nomStage inp sv rowOf Lr Rr θ W Zhost spare Z lam) := by
  classical
  unfold nomStage
  have hgaps := spec_runFun (V := V)
    (fun x g => g = listGap V inp (rowOf x) (Lr x) (Rr x)) (fun x => (Lr x).length + (Rr x).length)
    (fun x => gapStep inp (rowOf x) (Lr x) (Rr x))
    (fun x => gapStep_spec V inp (rowOf x) (Lr x) (Rr x))
  have hsum : ∑ x, ((Lr x).length + (Rr x).length) ≤ c' * t := by
    calc ∑ x, ((Lr x).length + (Rr x).length) ≤ ∑ _x : Fin c', t :=
          Finset.sum_le_sum fun x _ => hlen x
      _ = c' * t := by simp
  refine (hgaps.mono_budget hsum).bind fun g hg => ?_
  split_ifs with hfail
  · set x := hfail.choose
    have hx := hfail.choose_spec
    have hgx : listGap V inp (rowOf x) (Lr x) (Rr x) < θ x := by rw [← hg x]; exact hx
    have hsmall : listGap V inp (rowOf x) (Lr x) (Rr x) ≤ lam * c (rowOf x) / 8 :=
      (hgx.trans_le (hθ x)).le
    have hcost : highCostD lam ((Lr x).length + (Rr x).length) ≤ highCostD lam t := by
      unfold highCostD
      have := hlen x
      have : 9 * ((Lr x).length + (Rr x).length + 1) ≤ 9 * (t + 1) := by omega
      omega
    have hs := highStage_spec C_w hinp hsv (rowOf x) W Zhost spare Z hH.W_sub hH.Zh_sub hH.sp_sub
      hH.WZ hH.Wsp hH.Zsp hH.Z_sub hH.fitW hH.fitZ (Lr x) (Rr x) (hL x) (hR x) (hc x) hH.Zr
      (hZi x) hlam0 hlam1 (hlead x) hsmall
    refine (hs.mono_budget (Nat.add_le_add_right hcost _)).map fun o ho => ?_
    cases o with
    | disc d => exact ho
    | wit X Y => exact ⟨hgx, ho⟩
  · push Not at hfail
    exact .pure fun x => ⟨hg x, hfail x⟩

/-- **The threshold of Section F.4 fits the high window**: `h_D c ≤ λ c / 8` with
`λ = u_fee / (8 k)`. -/
lemma hD_le_lamHi (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c) : hD k * c ≤ lamHi k * c / 8 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : hD k = uFee k * OracleDenseC2Prelim.yp k 8 := hD_eq k
  have h1 : (k : ℝ) * OracleDenseC2Prelim.yp k 1 = 1 / 1000 := k_mul_yp_one hk
  have e2 : OracleDenseC2Prelim.yp k 8 =
      OracleDenseC2Prelim.yp k 1 * OracleDenseC2Prelim.yp k 7 := by
    rw [← OracleDenseC2Prelim.yp_add]
  have h7 := OracleDenseC2Prelim.yp_le_one hk 7
  have h0 := OracleDenseC2Prelim.yp_pos hk 7
  have hu := uFee_pos hk
  -- `64 k h_D ≤ u_fee`
  have hkey : 64 * k * hD k ≤ uFee k := by
    rw [e, e2]
    have : 64 * (k : ℝ) * (uFee k * (OracleDenseC2Prelim.yp k 1 * OracleDenseC2Prelim.yp k 7)) =
        64 * ((k : ℝ) * OracleDenseC2Prelim.yp k 1) * OracleDenseC2Prelim.yp k 7 * uFee k := by
      ring
    rw [this, h1]
    nlinarith
  unfold lamHi
  have e3 : uFee k / (8 * k) * c / 8 = uFee k * c / (64 * k) := by field_simp; ring
  rw [e3, le_div_iff₀ (by positivity)]
  have : hD k * c * (64 * k) = (64 * k * hD k) * c := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hkey hc

/-- **Passing nominations lose their edges at the calibrated exit.** If every passing true gap is
the row gap of the actual table at its nominated edge against a perfect matching `M₀`, and every
threshold exceeds the exit's threshold plus the summed shortfall of `M₀`, then no nominated edge
stays in the kept graph. -/
theorem pass_not_kept (hinp : inp.Valid j₀ V) {c' : ℕ} {rowOf : Fin c' → Fin k}
    {Lr Rr : Fin c' → List CakeSlot} {θ g : Fin c' → ℝ}
    (hpass : ∀ x, g x = listGap V inp (rowOf x) (Lr x) (Rr x) ∧ θ x ≤ g x)
    (T : Fin k → Fin k → ℝ) (thr : ℝ) {M₀ : Fin k ≃ Fin k} (hM₀ : inp.G.IsPerfectMatching M₀)
    (nom : Fin c' → Fin k × Fin k)
    (hT : ∀ x, T (nom x).1 (M₀ (nom x).1) - T (nom x).1 (nom x).2 =
      listGap V inp (rowOf x) (Lr x) (Rr x))
    (hθ : ∀ x, thr + ∑ a, inp.G.rowShortfall T M₀ a ≤ θ x) (x : Fin c') :
    nom x ∉ (OracleDenseProp334.keptGraph inp (OracleDensePrelim.perfectMatchings_nonempty hinp)
      T thr).edges := by
  refine nom_not_kept inp _ T thr hM₀ ?_
  rw [hT x, ← (hpass x).1]
  exact (hθ x).trans (hpass x).2

end NomStage

/-! ## Part 9: The bank of the one-piece placement (Section F.5)

The one-piece exit of `OracleDenseFineRootNonNeutral` pays under the facts that Section F.5
supplies on its bank (`OPBank`). We want to see which of them are bookkeeping and which are facts
of the audit. In Section F.5, "The bank required for the one-piece placement", the restored bank
`B` satisfies `c_i / B_i ≤ (K_tax e_out)^{-1} + ω = x^6 + x^{44}` (`bankRatio`), and an attaining
demand gives a reader `u` of a head with `|z_u| ≥ g₀ = 1 / (2 K_tax)` (`gOP`). With
`e_in = x^{10}`, these two facts give the scale of `e_in` in bank units, the reserve inside the
bank and the payment floor (`opBank_of_bank`). Only the affordable matching of the saved table is
left as a fact of the audit. Then the exit returns a verified outcome with the guarantee of the
audit (`runOnePieceExit_done_G4`). The scale conditions come from Part 1, and with `e_out = x^9`
the regime is out of reach of the unfunded exit (`onePiece_unfunded_absurd_G4`). -/

section OnePieceBankG4

open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos yp_add yp_anti yp_le_one c_yp_le ηS)
open LeanCubic.UpperBound.OracleDenseProp334 (opZ opBase)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseFinePrelim

variable {n K k : ℕ}

/-- The gain of the one-piece placement, `g₀ = 1 / (2 K_tax) = N^{-1245} / 2`. -/
noncomputable def gOP (k : ℕ) : ℝ := yp k 1245 / 2

/-- The bank ratio of Section F.5, `(K_tax e_out)^{-1} + ω = x^6 + x^{44}`. -/
noncomputable def bankRatio (k : ℕ) : ℝ := yp k 498 + yp k 3652

lemma gOP_pos (hk : 1 ≤ k) : 0 < gOP k := by unfold gOP; have := yp_pos hk 1245; positivity

lemma bankRatio_le_one (hk : 1 ≤ k) : bankRatio k ≤ 1 := by
  unfold bankRatio
  have h1 : 1000 * yp k 498 ≤ yp k 0 := c_yp_le hk (by norm_num) le_rfl
  have h2 : 1000 * yp k 3652 ≤ yp k 0 := c_yp_le hk (by norm_num) le_rfl
  have h0 := yp_le_one hk 0
  linarith

/-- **The nonpendant tolerance in bank units**: `e_in (x^6 + ω) ≤ g₀ / 1000`. -/
lemma eIn_bank_le (hk : 1 ≤ k) : eIn k * bankRatio k ≤ gOP k / 1000 := by
  unfold eIn bankRatio gOP
  rw [mul_add, ← yp_add, ← yp_add]
  have h1 : 1000 * yp k 1246 ≤ yp k 1245 := c_yp_le hk (by norm_num) le_rfl
  have h2 : 4 * yp k 1328 ≤ yp k 1246 := c_yp_le hk (by norm_num) (by norm_num)
  have h3 : 4 * yp k 4482 ≤ yp k 1246 := c_yp_le hk (by norm_num) (by norm_num)
  norm_num
  linarith

/-- **The payment floor of the one-piece threshold**:
`k N^{-2000} ≤ g₀ / (10⁴ k) - 2 k (6 η)` with `η = x^{17}`. -/
lemma floor_G4 (hk : 1 ≤ k) :
    (k : ℝ) * OracleDenseAuditF5.ypow k 2000 ≤ gOP k / (10000 * (k : ℝ)) - 2 * k * (6 * ηS k) := by
  rw [OracleDensePrelimV2.ypow_eq_yp]
  unfold gOP ηS
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 := kpow_yp_le hk 2 1998
  have e2 := kpow_yp_le hk 2 1409
  have e3 := kpow_yp_le hk 1 1244
  norm_num at e1 e2 e3
  have h1 : 1000 * yp k 1998 ≤ yp k 1409 := c_yp_le hk (by norm_num) le_rfl
  have h2 : 1000 * yp k 1409 ≤ yp k 1244 := c_yp_le hk (by norm_num) (by norm_num)
  have h3 := yp_pos hk 1998
  -- multiply through by `k` and use `k² N^{-2-b} = 10⁻⁶ N^{-b}`, `k N^{-1-b} = 10⁻³ N^{-b}`
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  have hA : (k : ℝ) * yp k 2000 * (10000 * k) = 10000 * ((k : ℝ) ^ 2 * yp k 2000) := by ring
  have hB : 2 * (k : ℝ) * (6 * yp k 1411) * (10000 * k) =
      120000 * ((k : ℝ) ^ 2 * yp k 1411) := by ring
  have hC : yp k 1245 / 2 = (k * yp k 1245) / (2 * k) := by field_simp
  have hk2 : (k : ℝ) ^ 2 * yp k 2000 = yp k 1998 / 1000000 := by linarith
  have hk2' : (k : ℝ) ^ 2 * yp k 1411 = yp k 1409 / 1000000 := by linarith
  have hk1 : (k : ℝ) * yp k 1245 = yp k 1244 / 1000 := by linarith
  rw [add_mul, hA, hB, hk2, hk2', hC, hk1]
  rw [div_div, le_div_iff₀ (by positivity)]
  have e4 := kpow_yp_le hk 1 1408
  have e5 := kpow_yp_le hk 1 1997
  norm_num at e4 e5
  have h5 : 1000 * yp k 1408 ≤ yp k 1244 := c_yp_le hk (by norm_num) le_rfl
  have h6 : 1000 * yp k 1997 ≤ yp k 1244 := c_yp_le hk (by norm_num) le_rfl
  have h7 := yp_pos hk 1408
  have h8 := yp_pos hk 1997
  linarith

variable {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {r : FinePrelimReady n K k}

/-- **The bank of the one-piece placement from the facts of Section F.5.** If the paying slot
is a bank with `c_i ≤ (x^6 + ω) B_i` in every row, some reader `u` of a head has `|z_u| ≥ g₀`,
and the saved table has an affordable matching, then `OPBank` holds with `e_in = x^{10}` and
`g₀ = 1 / (2 K_tax)`. -/
theorem opBank_of_bank (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {X : OPExitIn n K k}
    {J : Finset (Fin k)} {s₀ : Fin r.v2.lay.S.numForeground}
    (hrun : ∀ i, 0 < inp.mval V i X.run.toSet)
    (hratio : ∀ i, resC r i ≤ bankRatio k * inp.mval V i X.run.toSet)
    (hgain : ∃ h ∈ J, ∃ u ∈ inp.G.readers h,
      gOP k * inp.mval V u X.run.toSet ≤ |pairD r s₀ u|)
    (hafford : ∃ (M₀ : Fin k ≃ Fin k) (t₀ zmax : ℝ), inp.G.IsPerfectMatching M₀ ∧
      (∀ a, inp.G.rowShortfall (opBase V inp [X.run] (opOne r X J s₀)) M₀ a ≤ t₀) ∧
      (∀ a, |opZ V inp [X.run] (opOne r X J s₀) a| ≤ zmax) ∧ 0 ≤ t₀ ∧
      8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * (6 * ηS k)) ≤ 1) :
    OPBank V inp r X J s₀ (eIn k) (gOP k) := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hη : r.v2.P.η = ηS k := hr.v2.P_prec.2.1
  refine ⟨gOP_pos hk1, ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · obtain ⟨h, hh, u, hu, hg⟩ := hgain
    refine ⟨h, hh, u, hu, ?_⟩
    rw [opZ_eq hr, abs_div, abs_of_pos (hrun u), le_div_iff₀ (hrun u)]
    exact hg
  · have h1 := hratio i
    have h2 := eIn_bank_le hk1
    have hc0 := resC_nonneg hinp hr i
    have hW := (hrun i).le
    have he := (eIn_pos hk1).le
    calc eIn k * resC r i ≤ eIn k * (bankRatio k * inp.mval V i X.run.toSet) :=
          mul_le_mul_of_nonneg_left h1 he
      _ = (eIn k * bankRatio k) * inp.mval V i X.run.toSet := by ring
      _ ≤ gOP k / 1000 * inp.mval V i X.run.toSet := mul_le_mul_of_nonneg_right h2 hW
  · rw [← resC_eq hinp hr]
    have h1 := hratio i
    have h2 := bankRatio_le_one hk1
    have hW := (hrun i).le
    nlinarith
  · rw [hη]; exact floor_G4 hk1
  · rw [hη]; exact hafford

variable {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- **The one-piece exit returns a verified outcome with the guarantee of the audit**, with the
precision of Section G.4: the scale conditions hold by Part 1, and the bank comes from the bank
ratio, an attaining gain and an affordable matching of the saved table. -/
theorem runOnePieceExit_done_G4 (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hroot : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (hc : ContigBlk (blk ∘ (stockOrder k).symm))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine) {X : OPExitIn n K k}
    {J : Finset (Fin k)} {s₀ : Fin r.v2.lay.S.numForeground}
    (hX : X.Valid C_w j₀ V inp blk r J s₀) {cand : Finset (Fin k)}
    (hcand : cand ⊆ inp.G.heavyNbrs (GlobalComplexity.cutoffD K inp.j) inp.r_ref)
    {e_out : ℝ} (hreg : OnePieceRegime inp.G (GlobalComplexity.cutoffD K inp.j) cand
      (pairD r) (resC r) (eIn k) e_out s₀ J)
    (hrun : ∀ i, 0 < inp.mval V i X.run.toSet)
    (hratio : ∀ i, resC r i ≤ bankRatio k * inp.mval V i X.run.toSet)
    (hgain : ∃ h ∈ J, ∃ u ∈ inp.G.readers h,
      gOP k * inp.mval V u X.run.toSet ≤ |pairD r s₀ u|)
    (hafford : ∃ (M₀ : Fin k ≃ Fin k) (t₀ zmax : ℝ), inp.G.IsPerfectMatching M₀ ∧
      (∀ a, inp.G.rowShortfall (opBase V inp [X.run] (opOne r X J s₀)) M₀ a ≤ t₀) ∧
      (∀ a, |opZ V inp [X.run] (opOne r X J s₀) a| ≤ zmax) ∧ 0 ≤ t₀ ∧
      8 * (k : ℝ) ^ 2 * (t₀ + 2 * zmax + 2 * (6 * ηS k)) ≤ 1) :
    SpecDep V (fun o q => (q : ℝ) ≤ (5 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        ∃ out, o = .done out ∧ AuditPost C_w V inp blk out)
      (runOnePieceExit inp r X J s₀ (gOP k / (10000 * (k : ℝ)))) :=
  runOnePieceExit_done hCw hinp hdense hroot hB hc hr hfine hX (scaleConditions_inp hinp hdense)
    hcand hreg (opBank_of_bank hinp hr hrun hratio hgain hafford)

/-- **The one-piece regime is out of reach of the unfunded calibrated exit** with
`e_out = x^9` and `t_F = x^{16}`. -/
theorem onePiece_unfunded_absurd_G4 (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) {d : ℕ}
    {cand : Finset (Fin k)} {e_in : ℝ} {s₀ : Fin r.v2.lay.S.numForeground} {J : Finset (Fin k)}
    (hreg : OnePieceRegime inp.G d cand (pairD r) (resC r) e_in (eOut k) s₀ J) (hJ : J.Nonempty)
    (hcal : ∀ i, opAux inp r s₀ J i * r.v2.full.sv i ≤
      2 * OracleDenseFineNeutral.tF k * resC r i) : False := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  exact onePiece_unfunded_absurd hinp hr hreg hJ (two_tF_le_eOut hk1) hcal

end OnePieceBankG4

end LeanCubic.UpperBound.OracleDenseFineCycleStage
