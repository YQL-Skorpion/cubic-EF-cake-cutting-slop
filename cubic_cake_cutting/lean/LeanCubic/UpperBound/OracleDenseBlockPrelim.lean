import LeanCubic.UpperBound.OracleDenseC2Prelim
import LeanCubic.UpperBound.OracleDenseH1Recut
import LeanCubic.UpperBound.OracleDensePlacements
import LeanCubic.UpperBound.OracleDenseNarrowPay
import LeanCubic.UpperBound.OracleDenseG3F5Bridge
import LeanCubic.UpperBound.OracleDensePropBridge
import LeanCubic.UpperBound.OracleEncBotFull

/-!
# Block-sorted titles, the extended fragmentation invariant, and what the dense preliminary
# stage guarantees beyond its interface

Appendix H.1 asks the preliminary stage of a dense level to cut its pieces in the order of the
joint blocks, so that the level's own pieces add only `O(1)` runs per block. This module provides
the pieces of that argument that can be proved from the existing modules, and reads three further
guarantees off the stage of `OracleDenseC2Prelim`.

## What the module proves

1. *Sorting the titles by block* (Part 1). `sortPerm blk` lists the titles block by block, so
   `blk ∘ sortPerm blk` is `ContigBlk` (`contigBlk_sortPerm`).
2. *The extended caps and invariant* (Part 2). Each depot parks at most `ownX K j = 2000 m + 500`
   further pieces (leftover stock and arms). The caps `Rcap2 = Rcap + GR` and `Ecap2 = Ecap + GE`
   follow the recursions of one dense level (`Rcap2_step`, `Ecap2_step`), and
   `(K + 1) Ecap2 K j ≤ 10002 A_{j-1}` (`K_succ_mul_Ecap2_le`). The invariant `DenseGrantsFrag2` has
   the base case of the last scale (`denseGrantsFrag2_last`) and passes through one dense level
   (`denseGrantsFrag2_recut`, `denseGrantsFrag2_of_layout`), and it gives the audience readings
   (`evalRecutLayoutScores_spec2`), the recut cost (`recutCost_le_budget2`, `15 A_{j-1}`), the
   per-title lengths (`length_le_budgetA_of_frag2`, `10003 A_{j-1} < N^3`) and the root bound
   (`heldBound_of_denseOutFrag2_root`, `C_w_h1_ext`).
3. *Relabelling a call* (Part 3). `relabelTitlesInp π` renames the titles of an entrance and
   `relabelTitlesOut π` renames a return back. Validity, `ActivePublicNotRetained` and the class-size
   invariant are unchanged, and a return of the relabelled call is a return of the original call
   (`valid_relabel_iff`, `sem_relabelTitlesOut_iff`, `heldBound_relabelTitlesOut_iff`,
   `blockRuns_relabelTitlesOut`). Progress chains transport because every charged event reads only
   the phase frame, except the certificate drop, and the certificate potential does not see the
   names of the titles (`certPotential_relG`). So any level runner can be run on sorted titles
   (`relabelRun_spec`, `relabelRunner`).
4. *Runs of pieces cut in block order* (Part 4). A family cut consecutively and handed out in an
   order in which the blocks are intervals has one run per block plus one per exception
   (`blockRuns_famGrants_le`). For a layout made of four such families and further pieces,
   `ownPieces_hPE` gives exactly the hypotheses on the level's own pieces of
   `denseGrantsFrag2_of_layout`.
5. *Where the stock puts the home backups* (Part 5). Every stock that `TK.prepareStockMemo` returns
   comes from one sweep of adjacent cuts (`leaves_prepareStockMemo`, `prepareStockMemo_spec_geom`).
   The two home backups of an unpromoted title are adjacent, and so are the backups of titles that
   follow each other in the stock's order `stockPos` (`rawLocal_pair_adj`, `rawLocal_next_adj`).
6. *Further guarantees of the stage of Section C.2* (Part 6). For every run of
   `OracleDenseC2Prelim.runDenseC2Prelim` (`runDenseC2Prelim_spec_ext`):
   * the shell grants are worth exactly `F / k` of the slot to the reference buyer
     (`ready_shell_ref`, which is `F5Base.shell_ref`);
   * every early division holds at most two slots, so `acct.E.length ≤ divSlotCap K j`
     (`done_E_length`);
   * the children of a ready hand-off are children of `OracleDensePrelim.childInput` with new
     tables, so the class-size invariant and `ActivePublicNotRetained` pass to them
     (`ready_child_classSizeInv`, `ready_child_activePublicNotRetained`, `ready_child_coarse`).
   The shell values are semantic. We obtain them by refining the stage's own specification at the
   two shell cuts (`specDep_bind_refine`), so the stage's proof is not repeated.
7. *The stage on sorted titles* (Part 7). `runDenseBlockPrelim π` is the stage on the relabelled
   entrance, with all of the above, and its verified outcomes renamed back are verified outcomes of
   the original call (`runDenseBlockPrelim_spec`).

## Choices that differ from the prompt

* *The extended extra cap.* The prompt suggests `Ecap2 = Ecap + grantBreakCap`. That sum does not
  follow the recursion of the extra pieces: a level's extra pieces are its own further pieces plus
  `128^3` times the extra pieces *and the runs* of its children, so the depot pieces of a level
  enter the extra count of every level above it. We weigh them by depth in `GE`, which still gives
  `(K + 1) Ecap2 ≤ 10002 A_{j-1}`, because `m_j` shrinks by `128^5` per level. The run cap is
  `Rcap2 = Rcap + GR ≤ Rcap + grantBreakCap` (`Rcap2_le`).
* *The base case* is stated for any level (`denseGrantsFrag2_of_own`), with the last scale as a
  corollary.
* *Early divisions* need no narrowing: the only early division of the stage is the pruning exit on
  an entry account with at most two held slots.

## What the module does not build

* *A preliminary stage that cuts in block order.* The stage of `OracleDenseC2Prelim` cuts its bases
  in the order of `Fin k`, its shell grants in the order `shellOrd`, and the stock cuts the home
  backups in the order `stockPos = Fintype.equivFinOfCardEq`, which is an opaque permutation. No
  single relabelling makes all three orders block-contiguous. So `ownPieces_hPE` cannot be applied
  to that stage. A stage that cuts its bases and shells in the order `stockPos` would meet it with
  `π = sortPerm blk ∘ stockPos`, once two further facts are proved: the home backups as one family
  of adjacent pairs (Part 5 gives the adjacency), and a leftover of `O(m)` pieces. The leftover
  `subtractAll [W] (Ulist S)` of `OracleDenseC2Prelim` may have `Θ(k)` pieces in general.
  Counting it needs the adjacency of Part 5 and a component count of `subtractAll`.
* *The stricter Appendix D fit.* `OracleDenseStockPrelim.FitOK` caps the class fit error at
  `F / (400 k)` with `K_taxS = 1`. A tax of `x^{-15}` needs a cap smaller by that factor, and so a new
  fit threshold with Lemma D.1 re-proved at it. The matched-entry part of `b_i`, at most `10 δ_s`,
  is far below the stricter bound; the class fit error is not.
* *Placing the foreground pairs before the base cut, and the calibrated exit with direct swaps.*
  Both change the layout of the stage (arms at their sites, base targets lowered accordingly) and
  need a new swap runner, since `OracleDensePlacements.runSwap` starts from arms at the depot.
-/

namespace LeanCubic.UpperBound.OracleDenseBlockPrelim

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Sorting the titles by block -/

section Contig

variable {k : ℕ} {β : Type*}

/-- The blocks of `blk` are intervals of `Fin k`. -/
def ContigBlk (blk : Fin k → β) : Prop :=
  ∀ i₁ i₂ i₃ : Fin k, i₁ ≤ i₂ → i₂ ≤ i₃ → blk i₁ = blk i₃ → blk i₁ = blk i₂

/-- The blocks of a contiguous block map are intervals: every block's titles lie between its
least and its greatest title. -/
lemma ContigBlk.mem_of_between {blk : Fin k → β} (h : ContigBlk blk) {a b t : Fin k}
    (hab : blk a = blk b) (hat : a ≤ t) (htb : t ≤ b) : blk t = blk a :=
  (h a t b hat htb hab).symm

variable [DecidableEq β]

/-- The first title of the block of `t`. -/
noncomputable def blockHead (blk : Fin k → β) (t : Fin k) : Fin k :=
  (Finset.univ.filter fun u => blk u = blk t).min' ⟨t, by simp⟩

lemma blk_blockHead (blk : Fin k → β) (t : Fin k) : blk (blockHead blk t) = blk t := by
  have h := Finset.min'_mem (Finset.univ.filter fun u => blk u = blk t) ⟨t, by simp⟩
  exact (Finset.mem_filter.mp h).2

lemma blockHead_eq_iff (blk : Fin k → β) (t u : Fin k) :
    blockHead blk t = blockHead blk u ↔ blk t = blk u := by
  constructor
  · intro h
    rw [← blk_blockHead blk t, h, blk_blockHead blk u]
  · intro h
    unfold blockHead
    congr 1
    ext v
    simp [h]

/-- A permutation that lists the titles block by block, each block in the order of its first
title. -/
noncomputable def sortPerm (blk : Fin k → β) : Equiv.Perm (Fin k) :=
  Tuple.sort (blockHead blk)

/-- **After sorting, every block is an interval.** -/
theorem contigBlk_sortPerm (blk : Fin k → β) : ContigBlk (blk ∘ sortPerm blk) := by
  intro i₁ i₂ i₃ h12 h23 h13
  have hmono := Tuple.monotone_sort (blockHead blk)
  have e13 : blockHead blk (sortPerm blk i₁) = blockHead blk (sortPerm blk i₃) :=
    (blockHead_eq_iff blk _ _).mpr h13
  have a12 : blockHead blk (sortPerm blk i₁) ≤ blockHead blk (sortPerm blk i₂) := hmono h12
  have a23 : blockHead blk (sortPerm blk i₂) ≤ blockHead blk (sortPerm blk i₃) := hmono h23
  have e12 : blockHead blk (sortPerm blk i₁) = blockHead blk (sortPerm blk i₂) :=
    le_antisymm a12 (e13 ▸ a23)
  exact (blockHead_eq_iff blk _ _).mp e12

end Contig

/-! ## Part 2: The extended fragmentation caps

At level `j`, the depot parks the leftover of the stock and the foreground arms, at most
`2000 m + 500` further pieces, each adding at most one run over the joint blocks. We give these
pieces their own caps `GR` and `GE`, which follow the recursion of the runs and of the extra
pieces of Appendix H.1, and add them to the caps `Rcap` and `Ecap` of `OracleDenseH1Recut`. -/

section Caps2

/-- The further pieces that the depot of level `j` may hold: `2000 m + 500`, with the stock size
`m = m_{min(j, H)}` (at the last scale, `m_H`). -/
noncomputable def ownX (K j : ℕ) : ℕ :=
  2000 * GlobalComplexity.stockM K (min j (GlobalComplexity.levelsH K)) + 500

/-- The runs that one level's own pieces may add: one per joint block and kind of piece, and one
per further piece at the depot. -/
noncomputable def ownRuns (K j : ℕ) : ℕ := 16 * (Bmax K + 1) + ownX K j

/-- Runs of the further depot pieces of the levels at depth at most `d` (the level at depth `d`
is `H + 1 - d`). -/
noncomputable def GR (K : ℕ) : ℕ → ℕ
  | 0 => ownX K (GlobalComplexity.levelsH K + 1)
  | d + 1 => ownX K (GlobalComplexity.levelsH K - d) + 128 ^ 3 * GR K d

/-- Extra pieces from the further depot pieces of the levels at depth at most `d`. -/
noncomputable def GE (K : ℕ) : ℕ → ℕ
  | 0 => ownX K (GlobalComplexity.levelsH K + 1)
  | d + 1 => ownX K (GlobalComplexity.levelsH K - d) + 128 ^ 3 * (GE K d + GR K d)

/-- Cap on the runs of a layout's grants at level `j`. -/
noncomputable def Rcap2 (K j : ℕ) : ℕ := Rcap K j + GR K (depth K j)

/-- Cap on the extra pieces at level `j`. -/
noncomputable def Ecap2 (K j : ℕ) : ℕ := Ecap K j + GE K (depth K j)

variable {K : ℕ}

lemma depth_eq_succ {j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) :
    depth K j = depth K (j + 1) + 1 := depth_succ hj

lemma levelsH_sub_depth_succ {j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) :
    GlobalComplexity.levelsH K - depth K (j + 1) = j := by
  unfold depth; omega

lemma GR_step {j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) :
    GR K (depth K j) = ownX K j + 128 ^ 3 * GR K (depth K (j + 1)) := by
  rw [depth_eq_succ hj, GR, levelsH_sub_depth_succ hj]

lemma GE_step {j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) :
    GE K (depth K j) = ownX K j + 128 ^ 3 * (GE K (depth K (j + 1)) + GR K (depth K (j + 1))) := by
  rw [depth_eq_succ hj, GE, levelsH_sub_depth_succ hj]

lemma depth_last : depth K (GlobalComplexity.levelsH K + 1) = 0 := by unfold depth; omega

lemma sixteen_Bmax_le_R0 (K : ℕ) : 16 * (Bmax K + 1) ≤ R0 K := by
  unfold R0 P0; nlinarith [Nat.zero_le (GlobalComplexity.stockM K (GlobalComplexity.levelsH K))]

/-- The run cap follows the recursion of one dense level. -/
theorem Rcap2_step {j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) :
    ownRuns K j + 128 ^ 3 * Rcap2 K (j + 1) ≤ Rcap2 K j := by
  unfold Rcap2 ownRuns
  rw [GR_step hj]
  have h1 := Rcap_step (K := K) hj
  have h2 := sixteen_Bmax_le_R0 K
  nlinarith

/-- The extra cap follows the recursion of one dense level. -/
theorem Ecap2_step {j : ℕ} (hj : j ≤ GlobalComplexity.levelsH K) :
    ownX K j + 128 ^ 3 * (Ecap2 K (j + 1) + Rcap2 K (j + 1)) ≤ Ecap2 K j := by
  unfold Ecap2 Rcap2
  rw [GE_step hj]
  have h1 := Ecap_step (K := K) hj
  nlinarith

/-- At the last scale, the caps hold the level's own pieces. -/
theorem Rcap2_last : ownRuns K (GlobalComplexity.levelsH K + 1) ≤
    Rcap2 K (GlobalComplexity.levelsH K + 1) := by
  unfold Rcap2 ownRuns
  rw [depth_last, GR]
  have h1 := R0_le_Rcap K (GlobalComplexity.levelsH K + 1)
  have h2 := sixteen_Bmax_le_R0 K
  omega

theorem Ecap2_last : ownX K (GlobalComplexity.levelsH K + 1) ≤
    Ecap2 K (GlobalComplexity.levelsH K + 1) := by
  unfold Ecap2
  rw [depth_last, GE]
  omega

lemma Rcap_le_Rcap2 (K j : ℕ) : Rcap K j ≤ Rcap2 K j := Nat.le_add_right _ _
lemma Ecap_le_Ecap2 (K j : ℕ) : Ecap K j ≤ Ecap2 K j := Nat.le_add_right _ _

/-! ### Comparison with the break caps of `TrialDenseScale` -/

/-- The stock size decreases from level to level. -/
lemma stockM_anti (K : ℕ) {a b : ℕ} (hab : a ≤ b) :
    GlobalComplexity.stockM K b ≤ GlobalComplexity.stockM K a := by
  unfold GlobalComplexity.stockM
  set T := GlobalComplexity.scaleT a
  set T' := GlobalComplexity.scaleT b
  have hT : 0 < T := GlobalComplexity.scaleT_pos a
  have hT' : 0 < T' := GlobalComplexity.scaleT_pos b
  have hTT : T ≤ T' := by
    unfold T T' GlobalComplexity.scaleT
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  set c := (K + T' - 1) / T'
  have hc : c * T' ≤ K + T' - 1 := Nat.div_mul_le_self _ _
  rcases Nat.eq_zero_or_pos c with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · rw [Nat.le_div_iff_mul_le hT]
    have h1 : (c - 1) * T' ≤ K - 1 := by
      have : (c - 1) * T' + T' = c * T' := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      have hK : 1 ≤ K := by
        by_contra hK
        push Not at hK
        have : K = 0 := by omega
        subst this
        have : c = 0 := by
          unfold c
          rw [Nat.zero_add]
          exact Nat.div_eq_of_lt (by omega)
        omega
      omega
    have h2 : (c - 1) * T ≤ (c - 1) * T' := Nat.mul_le_mul_left _ hTT
    have h3 : c * T = (c - 1) * T + T := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    have hK : 1 ≤ K := by
      by_contra hK
      push Not at hK
      have : K = 0 := by omega
      subst this
      have : c = 0 := by
        unfold c
        rw [Nat.zero_add]
        exact Nat.div_eq_of_lt (by omega)
      omega
    omega

/-- Our run cap for the depot pieces is at most the break cap `grantBreakCap` of
`TrialDenseScale`. -/
theorem GR_le_grantBreakCapAux (K : ℕ) :
    ∀ d, d ≤ GlobalComplexity.levelsH K → GR K d ≤ grantBreakCapAux K d
  | 0, _ => by
      rw [GR, grantBreakCapAux]
      unfold ownX
      have : min (GlobalComplexity.levelsH K + 1) (GlobalComplexity.levelsH K) =
          GlobalComplexity.levelsH K := by omega
      rw [this]
      rfl
  | d + 1, hd => by
      rw [GR, grantBreakCapAux]
      have ih := GR_le_grantBreakCapAux K d (by omega)
      have hH : H_levels K = GlobalComplexity.levelsH K := rfl
      simp only [hH]
      have hm : GlobalComplexity.stockM K (min (GlobalComplexity.levelsH K - d)
          (GlobalComplexity.levelsH K)) ≤ m_stock K (GlobalComplexity.levelsH K - d - 1) := by
        have : min (GlobalComplexity.levelsH K - d) (GlobalComplexity.levelsH K) =
            GlobalComplexity.levelsH K - d := by omega
        rw [this]
        exact stockM_anti K (by omega)
      unfold ownX
      nlinarith

theorem Rcap2_le (K j : ℕ) (hj : 1 ≤ j) :
    Rcap2 K j ≤ Rcap K j + grantBreakCap K j := by
  unfold Rcap2 grantBreakCap
  have : depth K j = H_levels K + 1 - j := rfl
  rw [this]
  exact Nat.add_le_add_left (GR_le_grantBreakCapAux K _
    (by change GlobalComplexity.levelsH K + 1 - j ≤ GlobalComplexity.levelsH K; omega)) _

end Caps2

/-! ### The extended extra cap is negligible -/

section Caps2Bound

variable {K : ℕ}

/-- `x_d = K / T_{H - d}`, the stock scale one level above the level at depth `d`. -/
noncomputable def xs (K d : ℕ) : ℝ :=
  (K : ℝ) / (GlobalComplexity.scaleT (GlobalComplexity.levelsH K - d) : ℝ)

lemma xs_nonneg (K d : ℕ) : 0 ≤ xs K d := by
  unfold xs; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma xs_succ {d : ℕ} (hd : d + 1 ≤ GlobalComplexity.levelsH K) :
    xs K d * 128 ^ 5 = xs K (d + 1) := by
  unfold xs
  have h : GlobalComplexity.levelsH K - d = (GlobalComplexity.levelsH K - (d + 1)) + 1 := by omega
  rw [h, GlobalComplexity.scaleT_succ]
  have hT := scaleT_pos_real (GlobalComplexity.levelsH K - (d + 1))
  push_cast
  field_simp
  norm_num

/-- The depot of a level holds at most `2000 x + 2500` further pieces, with `x = K / T_{j-1}`. -/
lemma ownX_le {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    (ownX K j : ℝ) ≤ 2000 * ((K : ℝ) / (GlobalComplexity.scaleT (j - 1) : ℝ)) + 2500 := by
  unfold ownX
  have hm := stockM_le K (min j (GlobalComplexity.levelsH K))
  have hmono := scaleT_mono (show j - 1 ≤ min j (GlobalComplexity.levelsH K) by omega)
  have hTp := scaleT_pos_real (j - 1)
  have hdiv : (K : ℝ) / (GlobalComplexity.scaleT (min j (GlobalComplexity.levelsH K)) : ℝ) ≤
      (K : ℝ) / (GlobalComplexity.scaleT (j - 1) : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hTp hmono
  push_cast
  linarith

lemma ownX_le_xs {d : ℕ} (hd : d ≤ GlobalComplexity.levelsH K) :
    (ownX K (GlobalComplexity.levelsH K + 1 - d) : ℝ) ≤ 2000 * xs K d + 2500 := by
  have h := ownX_le (K := K) (j := GlobalComplexity.levelsH K + 1 - d) (by omega) (by omega)
  have he : GlobalComplexity.levelsH K + 1 - d - 1 = GlobalComplexity.levelsH K - d := by omega
  rw [he] at h
  exact h

theorem GR_le : ∀ d, d ≤ GlobalComplexity.levelsH K →
    (GR K d : ℝ) ≤ 2001 * xs K d + 2500 * (128 : ℝ) ^ (4 * d)
  | 0, _ => by
      rw [GR]
      have h := ownX_le_xs (K := K) (d := 0) (Nat.zero_le _)
      rw [Nat.sub_zero] at h
      have := xs_nonneg K 0
      simp only [mul_zero, pow_zero]
      linarith
  | d + 1, hd => by
      rw [GR]
      have ih := GR_le d (by omega)
      have hx := xs_succ (K := K) hd
      have hown := ownX_le_xs (K := K) (d := d + 1) hd
      have he : GlobalComplexity.levelsH K + 1 - (d + 1) = GlobalComplexity.levelsH K - d := by omega
      rw [he] at hown
      have hx0 := xs_nonneg K d
      have hp : (128 : ℝ) ^ (4 * (d + 1)) = (128 : ℝ) ^ (4 * d) * 128 ^ 4 := by
        rw [← pow_add]; ring_nf
      have hp0 : (1 : ℝ) ≤ (128 : ℝ) ^ (4 * d) := one_le_pow₀ (by norm_num)
      push_cast
      rw [hp, ← hx]
      nlinarith

theorem GE_le : ∀ d, d ≤ GlobalComplexity.levelsH K →
    (GE K d : ℝ) ≤ 2002 * xs K d + 2500 * ((d : ℝ) + 1) * (128 : ℝ) ^ (4 * d)
  | 0, _ => by
      rw [GE]
      have h := ownX_le_xs (K := K) (d := 0) (Nat.zero_le _)
      rw [Nat.sub_zero] at h
      have := xs_nonneg K 0
      simp only [mul_zero, pow_zero, Nat.cast_zero]
      linarith
  | d + 1, hd => by
      rw [GE]
      have ih := GE_le d (by omega)
      have ihR := GR_le (K := K) d (by omega)
      have hx := xs_succ (K := K) hd
      have hown := ownX_le_xs (K := K) (d := d + 1) hd
      have he : GlobalComplexity.levelsH K + 1 - (d + 1) = GlobalComplexity.levelsH K - d := by omega
      rw [he] at hown
      have hx0 := xs_nonneg K d
      have hp : (128 : ℝ) ^ (4 * (d + 1)) = (128 : ℝ) ^ (4 * d) * 128 ^ 4 := by
        rw [← pow_add]; ring_nf
      have hp0 : (1 : ℝ) ≤ (128 : ℝ) ^ (4 * d) := one_le_pow₀ (by norm_num)
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      push_cast
      rw [hp, ← hx]
      nlinarith

/-- `5000 T_H^2 ≤ K` above the cutoff. -/
lemma scaleT_H_sq_le {K : ℕ} (hK : 25600 ^ 50 ≤ K) :
    5000 * (GlobalComplexity.scaleT (GlobalComplexity.levelsH K) : ℝ) ^ 2 ≤ (K : ℝ) := by
  have hKp := K_pos_of hK
  have hT := scaleT_H_le_rpow hK
  have hT0 := scaleT_pos_real (GlobalComplexity.levelsH K)
  have h2 : (GlobalComplexity.scaleT (GlobalComplexity.levelsH K) : ℝ) ^ 2 ≤
      (K : ℝ) ^ ((2 : ℝ) / 5) := by
    calc (GlobalComplexity.scaleT (GlobalComplexity.levelsH K) : ℝ) ^ 2
        ≤ ((K : ℝ) ^ ((1 : ℝ) / 5)) ^ 2 := pow_le_pow_left₀ hT0.le hT 2
      _ = (K : ℝ) ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hKp.le]; norm_num
  have h3 : (5000 : ℝ) ≤ (K : ℝ) ^ ((3 : ℝ) / 5) := by
    have h1 : ((25600 : ℝ) ^ 50) ^ ((3 : ℝ) / 5) ≤ (K : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hK) (by norm_num)
    have h2 : ((25600 : ℝ) ^ 50) ^ ((3 : ℝ) / 5) = (25600 : ℝ) ^ (30 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h1
    have : (5000 : ℝ) ≤ (25600 : ℝ) ^ (30 : ℕ) := by norm_num
    linarith
  have hsplit : (K : ℝ) = (K : ℝ) ^ ((3 : ℝ) / 5) * (K : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_add hKp]; norm_num
  rw [hsplit]
  have h0 : (0 : ℝ) ≤ (GlobalComplexity.scaleT (GlobalComplexity.levelsH K) : ℝ) ^ 2 := by positivity
  exact mul_le_mul h3 h2 h0 (by positivity)

/-- **The extended extra pieces are negligible.** `(K + 1) E'_j ≤ 10002 A_{j-1}` at every level
`1 ≤ j ≤ H + 1`. -/
theorem K_succ_mul_Ecap2_le {K j : ℕ} (hK : 25600 ^ 50 ≤ K) (hj1 : 1 ≤ j)
    (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    ((K : ℝ) + 1) * (Ecap2 K j : ℝ) ≤ 10002 * GlobalComplexity.budgetA K (j - 1) := by
  set H := GlobalComplexity.levelsH K with hH
  set d := depth K j with hd
  have hdH : d ≤ H := by rw [hd]; unfold depth; omega
  have hjd : H - d = j - 1 := by rw [hd]; unfold depth; omega
  have hE := K_succ_mul_Ecap_le hK hj1 hj
  have hG := GE_le (K := K) d hdH
  have hxs : xs K d = (K : ℝ) / (GlobalComplexity.scaleT (j - 1) : ℝ) := by
    unfold xs; rw [← hH, hjd]
  rw [hxs] at hG
  have hKp := K_pos_of hK
  have hK1 := one_le_K_of hK
  have hTp := scaleT_pos_real (j - 1)
  have hA : GlobalComplexity.budgetA K (j - 1) =
      (K : ℝ) * ((K : ℝ) / (GlobalComplexity.scaleT (j - 1) : ℝ)) := by
    unfold GlobalComplexity.budgetA; ring
  have hx0 : 0 ≤ (K : ℝ) / (GlobalComplexity.scaleT (j - 1) : ℝ) := by positivity
  have hxK : (K : ℝ) / (GlobalComplexity.scaleT (j - 1) : ℝ) ≤ (K : ℝ) :=
    div_le_self hKp.le (by exact_mod_cast GlobalComplexity.one_le_scaleT (j - 1))
  -- `(d + 1) 128^{4d} ≤ T_H`
  have hdT : ((d : ℝ) + 1) * (128 : ℝ) ^ (4 * d) ≤
      (GlobalComplexity.scaleT H : ℝ) := by
    have h1 : d + 1 ≤ 128 ^ d := by
      have h2 := Nat.lt_two_pow_self (n := d)
      have h3 : 2 ^ d ≤ 128 ^ d := Nat.pow_le_pow_left (by norm_num) _
      omega
    have h1r : ((d : ℝ) + 1) ≤ (128 : ℝ) ^ d := by exact_mod_cast h1
    have h4 : (128 : ℝ) ^ d * (128 : ℝ) ^ (4 * d) ≤ (GlobalComplexity.scaleT H : ℝ) := by
      rw [← pow_add]
      unfold GlobalComplexity.scaleT; push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have : (0 : ℝ) ≤ (128 : ℝ) ^ (4 * d) := by positivity
    nlinarith
  -- `K T_H ≤ A_{j-1} / 5000`
  have hKT : 5000 * ((K : ℝ) * (GlobalComplexity.scaleT H : ℝ)) ≤
      GlobalComplexity.budgetA K (j - 1) := by
    have hsq := scaleT_H_sq_le hK
    have hTH := scaleT_pos_real H
    have hmono := scaleT_mono (show j - 1 ≤ H by omega)
    unfold GlobalComplexity.budgetA
    rw [le_div_iff₀ hTp]
    have h1 : 5000 * ((K : ℝ) * (GlobalComplexity.scaleT H : ℝ)) *
        (GlobalComplexity.scaleT (j - 1) : ℝ) ≤
        5000 * ((K : ℝ) * (GlobalComplexity.scaleT H : ℝ)) * (GlobalComplexity.scaleT H : ℝ) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    have h2 : 5000 * ((K : ℝ) * (GlobalComplexity.scaleT H : ℝ)) * (GlobalComplexity.scaleT H : ℝ)
        = (K : ℝ) * (5000 * (GlobalComplexity.scaleT H : ℝ) ^ 2) := by ring
    have h3 : (K : ℝ) * (5000 * (GlobalComplexity.scaleT H : ℝ) ^ 2) ≤ (K : ℝ) * (K : ℝ) :=
      mul_le_mul_of_nonneg_left hsq hKp.le
    nlinarith
  have hKA := K_le_budgetA hK hj
  have hE2 : (Ecap2 K j : ℝ) = (Ecap K j : ℝ) + (GE K d : ℝ) := by
    unfold Ecap2; rw [← hd]; push_cast; ring
  rw [hE2, mul_add]
  have hGE' : ((K : ℝ) + 1) * (GE K d : ℝ) ≤ ((K : ℝ) + 1) *
      (2002 * ((K : ℝ) / (GlobalComplexity.scaleT (j - 1) : ℝ)) +
        2500 * (GlobalComplexity.scaleT H : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 2500 * ((d : ℝ) + 1) * (128 : ℝ) ^ (4 * d) ≤ 2500 * (GlobalComplexity.scaleT H : ℝ) := by
      nlinarith
    linarith
  have hTH0 := scaleT_pos_real H
  have hlast : ((K : ℝ) + 1) * (2002 * ((K : ℝ) / (GlobalComplexity.scaleT (j - 1) : ℝ)) +
        2500 * (GlobalComplexity.scaleT H : ℝ)) ≤
      2002 * GlobalComplexity.budgetA K (j - 1) + 2002 * (K : ℝ) +
        5000 * ((K : ℝ) * (GlobalComplexity.scaleT H : ℝ)) := by
    rw [hA]
    nlinarith
  linarith

/-- The extended extra cap is at most `A_{j-1}`. -/
lemma Ecap2_le_budgetA {K j : ℕ} (hK : 25600 ^ 50 ≤ K) (hj1 : 1 ≤ j)
    (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    (Ecap2 K j : ℝ) ≤ GlobalComplexity.budgetA K (j - 1) := by
  have h := K_succ_mul_Ecap2_le hK hj1 hj
  have hK1 : (10002 : ℝ) ≤ (K : ℝ) + 1 := by
    have : (10002 : ℕ) ≤ K := le_trans (by norm_num) hK
    have : (10002 : ℝ) ≤ (K : ℝ) := by exact_mod_cast this
    linarith
  have hE0 : (0 : ℝ) ≤ (Ecap2 K j : ℝ) := Nat.cast_nonneg _
  have hA := budgetA_nonneg' K (j - 1)
  nlinarith

end Caps2Bound

/-! ### The extended invariant -/

section Frag2Defs

variable {n k : ℕ}

/-- Witness of the extended fragmentation invariant at level `j`: as `FragWitness`, with the caps
`Ecap2` and `Rcap2` that also count the further pieces parked at the depots. -/
structure FragWitness2 (K j : ℕ) {β : Type*} [DecidableEq β] (G : BipOpenGraph (Fin k) (Fin k))
    (rd : Fin k → Fin n) (blk : Fin k → β) (g : Fin k → List CakeSlot) (o e : Fin k → ℕ) :
    Prop where
  len_le : ∀ l, (g l).length ≤ o l + e l
  o_le : ∀ l, o l ≤ Ocap K j
  o_priv : ∀ l, IsPrivT G rd l → o l ≤ P0 + 1
  wsum : ((∑ l, o l * wt G rd l : ℕ) : ℝ) ≤ Dcoef * GlobalComplexity.budgetA K (j - 1)
  esum : ∑ l, e l ≤ Ecap2 K j
  runs : blockRuns blk g ≤ Rcap2 K j

/-- **The extended grant-fragmentation invariant at level `j`.** -/
def DenseGrantsFrag2 (K j : ℕ) {β : Type*} [DecidableEq β] (G : BipOpenGraph (Fin k) (Fin k))
    (rd : Fin k → Fin n) (blk : Fin k → β) (g : Fin k → List CakeSlot) : Prop :=
  ∃ o e : Fin k → ℕ, FragWitness2 K j G rd blk g o e

/-- The extended invariant for the grants of a returned outcome. -/
def DenseOutFrag2 (K j : ℕ) {β : Type*} [DecidableEq β] (G : BipOpenGraph (Fin k) (Fin k))
    (rd : Fin k → Fin n) (blk : Fin k → β) (out : EnclosedLevelOutcome k) : Prop :=
  DenseGrantsFrag2 K j G rd blk (OracleDenseAuditG3.outGrants out)

/-- The invariant of `OracleDenseH1Recut` implies the extended one. -/
theorem denseGrantsFrag2_of_frag {K j : ℕ} {β : Type*} [DecidableEq β]
    {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n} {blk : Fin k → β}
    {g : Fin k → List CakeSlot} (h : DenseGrantsFrag K j G rd blk g) :
    DenseGrantsFrag2 K j G rd blk g := by
  obtain ⟨o, e, hW⟩ := h
  exact ⟨o, e, hW.len_le, hW.o_le, hW.o_priv, hW.wsum, hW.esum.trans (Ecap_le_Ecap2 K j),
    hW.runs.trans (Rcap_le_Rcap2 K j)⟩

lemma denseOutFrag2_discrepancy (K j : ℕ) {β : Type*} [DecidableEq β]
    (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n) (blk : Fin k → β) (D : CakeSlot)
    (i₁ i₂ : Fin k) : DenseOutFrag2 K j G rd blk (.discrepancy D i₁ i₂) :=
  denseGrantsFrag2_of_frag (denseGrantsFrag_nil K j G rd blk)

end Frag2Defs

section Frag2Base

variable {n k K : ℕ}

lemma ownX_le_GR {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    ownX K j ≤ GR K (depth K j) := by
  rcases Nat.lt_or_ge j (GlobalComplexity.levelsH K + 1) with hlt | hge
  · rw [GR_step (show j ≤ GlobalComplexity.levelsH K by omega)]; omega
  · have : j = GlobalComplexity.levelsH K + 1 := by omega
    subst this
    rw [depth_last, GR]

lemma ownX_le_GE {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    ownX K j ≤ GE K (depth K j) := by
  rcases Nat.lt_or_ge j (GlobalComplexity.levelsH K + 1) with hlt | hge
  · rw [GE_step (show j ≤ GlobalComplexity.levelsH K by omega)]; omega
  · have : j = GlobalComplexity.levelsH K + 1 := by omega
    subst this
    rw [depth_last, GE]

lemma ownX_le_Ecap2 {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    ownX K j ≤ Ecap2 K j := (ownX_le_GE hj1 hj).trans (Nat.le_add_left _ _)

lemma ownRuns_le_Rcap2 {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ GlobalComplexity.levelsH K + 1) :
    ownRuns K j ≤ Rcap2 K j := by
  unfold ownRuns Rcap2
  have h1 := ownX_le_GR hj1 hj
  have h2 := R0_le_Rcap K j
  have h3 := sixteen_Bmax_le_R0 K
  omega

/-- **Base case (matching the last scale).** A return whose pieces are at most `P0 = 16`
ordinary pieces per title plus at most `ownX K j` further pieces in total, with at most
`ownRuns K j` runs over the joint blocks, satisfies the extended invariant at any level
`1 ≤ j ≤ H + 1` whose weights fit `603 A_{j-1}`. At `j = H + 1` this is `16` pieces per title,
`2000 m_H + 500` further pieces and `16 (B_* + 1) + 2000 m_H + 500` runs. -/
theorem denseGrantsFrag2_of_own {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ GlobalComplexity.levelsH K + 1)
    {β : Type*} [DecidableEq β] {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n}
    {blk : Fin k → β} {g : Fin k → List CakeSlot} (eo : Fin k → ℕ)
    (hP : ∀ l, (g l).length ≤ P0 + eo l) (heo : ∑ l, eo l ≤ ownX K j)
    (hwt : ((∑ l, wt G rd l : ℕ) : ℝ) ≤ 603 * GlobalComplexity.budgetA K (j - 1))
    (hruns : blockRuns blk g ≤ ownRuns K j) : DenseGrantsFrag2 K j G rd blk g := by
  refine ⟨fun l => (g l).length - eo l, eo, fun l => by omega,
    fun l => ?_, fun l _ => ?_, ?_, heo.trans (ownX_le_Ecap2 hj1 hj),
    hruns.trans (ownRuns_le_Rcap2 hj1 hj)⟩
  · have := hP l; have := P0_le_Ocap K j; omega
  · have := hP l; omega
  · have h1 : (∑ l, ((g l).length - eo l) * wt G rd l) ≤ P0 * ∑ l, wt G rd l := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ (by have := hP l; omega)
    have h1r : ((∑ l, ((g l).length - eo l) * wt G rd l : ℕ) : ℝ) ≤
        16 * ((∑ l, wt G rd l : ℕ) : ℝ) := by
      have : ((∑ l, ((g l).length - eo l) * wt G rd l : ℕ) : ℝ) ≤
          ((P0 * ∑ l, wt G rd l : ℕ) : ℝ) := by exact_mod_cast h1
      unfold P0 at this; push_cast at this ⊢; linarith
    have hA := budgetA_nonneg' K (j - 1)
    unfold Dcoef
    linarith

/-- The base case at the last scale `H + 1`. -/
theorem denseGrantsFrag2_last {β : Type*} [DecidableEq β] {G : BipOpenGraph (Fin k) (Fin k)}
    {rd : Fin k → Fin n} {blk : Fin k → β} {g : Fin k → List CakeSlot} (eo : Fin k → ℕ)
    (hP : ∀ l, (g l).length ≤ 16 + eo l)
    (heo : ∑ l, eo l ≤ 2000 * GlobalComplexity.stockM K (GlobalComplexity.levelsH K) + 500)
    (hwt : ((∑ l, wt G rd l : ℕ) : ℝ) ≤ 603 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hruns : blockRuns blk g ≤
      16 * (Bmax K + 1) + 2000 * GlobalComplexity.stockM K (GlobalComplexity.levelsH K) + 500) :
    DenseGrantsFrag2 K (GlobalComplexity.levelsH K + 1) G rd blk g := by
  have hX : ownX K (GlobalComplexity.levelsH K + 1) =
      2000 * GlobalComplexity.stockM K (GlobalComplexity.levelsH K) + 500 := by
    unfold ownX
    rw [show min (GlobalComplexity.levelsH K + 1) (GlobalComplexity.levelsH K) =
      GlobalComplexity.levelsH K by omega]
  refine denseGrantsFrag2_of_own (by omega) le_rfl eo hP (hX ▸ heo)
    (by rw [Nat.add_sub_cancel]; exact hwt) ?_
  unfold ownRuns; rw [hX]
  exact le_trans hruns (le_of_eq (Nat.add_assoc _ _ _))

end Frag2Base

/-! ### One dense level preserves the extended invariant -/

section Preserve2

variable {n K k : ℕ}

/-- `step_pub_weight_le` for the extended witness (only the ordinary pieces enter). -/
lemma step_pub_weight_le2 {K j : ℕ} {G Gs : BipOpenGraph (Fin k) (Fin k)} {rd' : Fin k → Fin n}
    {β : Type*} [DecidableEq β] {blk' : Fin k → β} {gs : Fin k → List CakeSlot}
    {os es : Fin k → ℕ} (hW : FragWitness2 K (j + 1) Gs rd' blk' gs os es)
    (hsub : Gs.edges ⊆ G.edges)
    (hshrink : (G.numEdges : ℝ) - (Gs.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hpub : ((∑ l ∈ PubTitles G rd', (G.titleDeg l + 1) : ℕ) : ℝ) ≤
      603 * GlobalComplexity.budgetA K j) :
    ((∑ l ∈ PubTitles G rd', os l * (G.titleDeg l + 1) : ℕ) : ℝ) ≤
      Dcoef * GlobalComplexity.budgetA K j +
        (Ocap K (j + 1) : ℝ) * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K) +
        17 * (603 * GlobalComplexity.budgetA K j) := by
  have hW' : FragWitness K (j + 1) Gs rd' blk' (fun _ => []) os (fun _ => 0) :=
    ⟨fun l => by simp, hW.o_le, hW.o_priv, hW.wsum, by simp, by
      have : blockRuns blk' (fun _ : Fin k => ([] : List CakeSlot)) = 0 := by
        unfold blockRuns
        refine Finset.sum_eq_zero fun b _ => ?_
        have : grantUnion (fun _ : Fin k => ([] : List CakeSlot))
            (Finset.univ.filter fun l => blk' l = b) = ∅ := by simp [grantUnion]
        rw [this]
        exact Nat.le_zero.mp (runCount_le List.Pairwise.nil (by simp))
      rw [this]; exact Nat.zero_le _⟩
  exact step_pub_weight_le hW' hsub hshrink hpub

/-- **One dense level preserves the extended invariant (Appendices H.1 and H.2).** As
`denseGrantsFrag_recut`, but the level's own pieces `pl` and `ex` may hold, beyond `P0 = 16`
ordinary pieces per title, at most `ownX K j = 2000 m_j + 500` further pieces in total, and their
runs over the joint blocks are at most `ownRuns K j = 16 (B_* + 1) + 2000 m_j + 500`. -/
theorem denseGrantsFrag2_recut {K j : ℕ} (hj1 : 1 ≤ j) (hjH : j ≤ GlobalComplexity.levelsH K)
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
      DenseOutFrag2 K (j + 1) s.input.G s.input.reader (refineBlk G rd' blk) s.out)
    (hL : GrantsPW (OracleDenseAuditG3.listGrants steps))
    {V : Fin n → CakeValuation} {recut : Fin k → List CakeSlot}
    (hrec : RecutPost V G rd' blk (OracleDenseAuditG3.listGrants steps) recut)
    (pl ex : Fin k → List CakeSlot)
    (hout : GrantsPW fun l => pl l ++ (recut l ++ ex l))
    (eo : Fin k → ℕ) (hPElen : ∀ l, (pl l).length + (ex l).length ≤ P0 + eo l)
    (hPEe : ∑ l, eo l ≤ ownX K j)
    (hPEruns : blockRuns blk (fun l => pl l ++ ex l) ≤ ownRuns K j) :
    DenseGrantsFrag2 K j G rd blk (fun l => pl l ++ (recut l ++ ex l)) := by
  classical
  set L := OracleDenseAuditG3.listGrants steps with hLdef
  set blk' := refineBlk G rd' blk with hblk'
  set H := GlobalComplexity.levelsH K with hH
  have hfr : ∀ s ∈ steps, ∃ o e : Fin k → ℕ,
      FragWitness2 K (j + 1) s.input.G rd' blk' (OracleDenseAuditG3.outGrants s.out) o e := by
    intro s hs
    have h := hstepFrag s hs
    have hr : s.input.reader = rd' := funext (hstepRd s hs)
    unfold DenseOutFrag2 DenseGrantsFrag2 at h
    rw [hr] at h
    exact h
  choose! os es hos using hfr
  have hperm : ∀ l, (pl l ++ (recut l ++ ex l)).Perm ((pl l ++ ex l) ++ recut l) := by
    intro l
    rw [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  obtain ⟨hPE, hR, hPER⟩ := (hout.perm hperm).split
  set q : Fin k → ℕ := fun l => (pl l).length + (ex l).length - eo l with hq
  have hqP : ∀ l, q l ≤ P0 := fun l => by have := hPElen l; simp only [hq]; omega
  set o : Fin k → ℕ := fun l => q l +
    (if l ∈ PrivTitles G rd' then 1 else (steps.map fun s => os s l).sum) with ho
  set e : Fin k → ℕ := fun l => eo l +
    (if l ∈ PrivTitles G rd' then (recut l).length - 1 else (steps.map fun s => es s l).sum) with he
  have hlenL : ∀ l, (L l).length ≤ (steps.map fun s => os s l).sum + (steps.map fun s => es s l).sum := by
    intro l
    rw [hLdef, length_listGrants, ← List.sum_map_add]
    exact List.sum_le_sum fun s hs => (hos s hs).len_le l
  have hosum : ∀ l, (steps.map fun s => os s l).sum ≤ 128 ^ 3 * Ocap K (j + 1) :=
    fun l => (list_sum_le_length_mul steps _ _ fun s hs => (hos s hs).o_le l).trans
      (Nat.mul_le_mul_right _ hlen)
  refine ⟨o, e, ⟨fun l => ?_, fun l => ?_, fun l hl => ?_, ?_, ?_, ?_⟩⟩
  · -- lengths
    simp only [List.length_append, ho, he, hq]
    split_ifs with hp
    · omega
    · rw [hrec.pub l hp]
      have := hlenL l
      omega
  · -- ordinary pieces per title
    have hstep := Ocap_step (K := K) hjH
    have hP := P0_succ_le_Ocap K j
    have := hqP l
    simp only [ho]
    split_ifs
    · omega
    · have := hosum l; omega
  · -- private titles
    have hp : l ∈ PrivTitles G rd' := mem_PrivTitles.mpr (isPrivT_of_coarse hco hl)
    have := hqP l
    simp only [ho, hp, ↓reduceIte]
    omega
  · -- weighted ordinary pieces
    have hpt : ∀ l, o l * wt G rd l ≤ (P0 + 1) * wt G rd l +
        (if l ∈ PubTitles G rd' then (steps.map fun s => os s l).sum * (G.titleDeg l + 1) else 0) := by
      intro l
      have h1 := hqP l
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
      (fun s hs => step_pub_weight_le2 (hos s hs) (hstepG s hs).1 (hstepG s hs).2 hpub)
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
    have hsplit : ∑ l, e l = ∑ l, eo l + (∑ l ∈ PrivTitles G rd', ((recut l).length - 1) +
        ∑ l ∈ Finset.univ.filter (fun l => l ∉ PrivTitles G rd'),
          (steps.map fun s => es s l).sum) := by
      simp only [he]
      rw [Finset.sum_add_distrib, Finset.sum_ite]
      congr 2
      congr 1
      ext l; simp
    have h1 := hrec.extra_le
    have h2 := blockRuns_listGrants_le blk' steps hL
    have h3 : (steps.map fun s => blockRuns blk' (OracleDenseAuditG3.outGrants s.out)).sum ≤
        128 ^ 3 * Rcap2 K (j + 1) :=
      (list_sum_le_length_mul steps _ _ fun s hs => (hos s hs).runs).trans
        (Nat.mul_le_mul_right _ hlen)
    have h4 : ∑ l ∈ Finset.univ.filter (fun l => l ∉ PrivTitles G rd'),
        (steps.map fun s => es s l).sum ≤ 128 ^ 3 * Ecap2 K (j + 1) := by
      calc _ ≤ ∑ l, (steps.map fun s => es s l).sum :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ = (steps.map fun s => ∑ l, es s l).sum := by
            rw [← sum_list_comm_on steps Finset.univ es]
        _ ≤ steps.length * Ecap2 K (j + 1) :=
            list_sum_le_length_mul steps _ _ fun s hs => (hos s hs).esum
        _ ≤ 128 ^ 3 * Ecap2 K (j + 1) := Nat.mul_le_mul_right _ hlen
    have h5 := Ecap2_step (K := K) hjH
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
        128 ^ 3 * Rcap2 K (j + 1) :=
      (list_sum_le_length_mul steps _ _ fun s hs => (hos s hs).runs).trans
        (Nat.mul_le_mul_right _ hlen)
    have h6 := Rcap2_step (K := K) hjH
    unfold ownRuns at hPEruns h6
    omega

/-- **The extended invariant after the recut of a stopped layout.** This assembles
`denseGrantsFrag2_recut` from a valid layout record, as `denseGrantsFrag_of_layout` does. -/
theorem denseGrantsFrag2_of_layout {C_w : ℝ} {j₀ : ℕ} {V : Fin n → CakeValuation}
    {inp child : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hchild : child.Valid j₀ V)
    (hchildj : child.j = inp.j + 1) (hchildG : child.G = inp.G)
    (hco : ∀ a b, inp.reader a = inp.reader b → child.reader a = child.reader b)
    {s : ChildStep n K k} {rest : List (ChildStep n K k)}
    (hrec : LayoutRecord.Valid C_w j₀ V inp child (s :: rest))
    (hshrink : ∀ t ∈ s :: rest, (inp.G.numEdges : ℝ) - (t.input.G.numEdges : ℝ) ≤
      GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (hstepFrag : ∀ t ∈ s :: rest, DenseOutFrag2 K (inp.j + 1) t.input.G t.input.reader
      (refineBlk inp.G child.reader blk) t.out)
    {recut : Fin k → List CakeSlot}
    (hpost : RecutPost V child.G child.reader blk (OracleDenseAuditG3.listGrants (s :: rest)) recut)
    (pl ex : Fin k → List CakeSlot) (hout : GrantsPW fun l => pl l ++ (recut l ++ ex l))
    (eo : Fin k → ℕ) (hPElen : ∀ l, (pl l).length + (ex l).length ≤ P0 + eo l)
    (hPEe : ∑ l, eo l ≤ ownX K inp.j)
    (hPEruns : blockRuns blk (fun l => pl l ++ ex l) ≤ ownRuns K inp.j) :
    DenseGrantsFrag2 K inp.j inp.G inp.reader blk (fun l => pl l ++ (recut l ++ ex l)) := by
  obtain ⟨hstart, hch, hsem, hcov⟩ := layout_facts hrec
  rw [hchildG] at hpost
  have hpub := sum_pubTitles_deg_le hchild
  rw [hchildG, hchildj, Nat.add_sub_cancel] at hpub
  refine denseGrantsFrag2_recut (hinp.j₀_pos.trans hinp.j₀_le) hdense hco (sum_wt_le_budget hinp)
    hpub blk (s :: rest) hrec.length_le (fun t ht => ⟨?_, hshrink t ht⟩) (fun t ht a => ?_)
    hstepFrag (GrantsPW.ofSetCover hcov) hpost pl ex hout eo hPElen hPEe hPEruns
  · have := chain_graphs_all s rest hch hsem t ht
    rw [hstart, hchildG] at this
    exact this
  · have := (OracleDenseAuditG3.chain_frame s rest hch t ht).2.2.2.2 a
    rw [hstart] at this
    exact this

end Preserve2

/-! ### What the extended invariant gives: readings, recut costs, lengths and the root -/

section Frag2Use

variable {n K k : ℕ}

/-- Pieces weighted by a weight of at most `k + 1` cost at most `(Dcoef + 10002) A_{j-1}`. -/
lemma sum_len_mul_le2 {K j : ℕ} {β : Type*} [DecidableEq β] {G : BipOpenGraph (Fin k) (Fin k)}
    {rd : Fin k → Fin n} {blk : Fin k → β} {g : Fin k → List CakeSlot}
    (hK : 25600 ^ 50 ≤ K) (hkK : k ≤ K) (hj1 : 1 ≤ j) (hj : j ≤ GlobalComplexity.levelsH K + 1)
    (hfrag : DenseGrantsFrag2 K j G rd blk g) (w : Fin k → ℕ) (hw : ∀ l, w l ≤ wt G rd l)
    (hwk : ∀ l, w l ≤ k + 1) :
    ((∑ l, (g l).length * w l : ℕ) : ℝ) ≤ (Dcoef + 10002) * GlobalComplexity.budgetA K (j - 1) := by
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
  have hE : ((∑ l, e l : ℕ) : ℝ) ≤ (Ecap2 K j : ℝ) := by exact_mod_cast hW.esum
  have hkE : ((k : ℝ) + 1) * ((∑ l, e l : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * (Ecap2 K j : ℝ) := by
    have hk : (k : ℝ) ≤ K := by exact_mod_cast hkK
    exact mul_le_mul (by linarith) hE (by positivity) (by positivity)
  have hKE := K_succ_mul_Ecap2_le hK hj1 hj
  have hA := budgetA_nonneg' K (j - 1)
  have hw' := hW.wsum
  linarith

/-- **Reading the audiences.** Every title's grants can be read in its incoming class readers with
at most `(Dcoef + 10002) A_{j-1}` queries in total. -/
theorem sum_titleReaders_le_of_frag2 {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {g : Fin k → List CakeSlot}
    (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk g) :
    ((∑ l, (g l).length * (OracleDenseAuditG3.titleReaders inp l).card : ℕ) : ℝ) ≤
      (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) := by
  refine sum_len_mul_le2 (k25_of_cutoff hinp.K_cutoff) hinp.k_le
    (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le hfrag _
    (fun l => card_image_readers_le_wt _ _ l) (fun l => ?_)
  unfold OracleDenseAuditG3.titleReaders
  refine Finset.card_image_le.trans ?_
  unfold BipOpenGraph.readers
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **The audience readings of a recut layout** under the extended invariant: exact, within
`(Dcoef + 10002) A_{j-1}` queries. -/
theorem evalRecutLayoutScores_spec2 {V : Fin n → CakeValuation} {j₀ : ℕ}
    {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V) {β : Type*} [DecidableEq β]
    {blk : Fin k → β} {g : Fin k → List CakeSlot}
    (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk g) :
    SpecDep V (fun tbl q => (∀ l, ∀ S ∈ g l, ∀ r ∈ OracleDenseAuditG3.titleReaders inp l,
        tbl l S r = (V r).val S.toSet) ∧
      (q : ℝ) ≤ (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1))
      (evalRecutLayoutScores inp g) := by
  have hs := spec_runFin (V := V) k
    (fun l tbl => ∀ S ∈ g l, ∀ r ∈ OracleDenseAuditG3.titleReaders inp l, tbl S r = (V r).val S.toSet)
    (fun l => (g l).length * (OracleDenseAuditG3.titleReaders inp l).card)
    (fun l => OracleDenseAuditG3.evalTable (OracleDenseAuditG3.titleReaders inp l) (g l))
    (fun l => OracleDenseAuditG3.evalTable_spec V _ _)
  refine (SpecDep.of_spec hs).mono fun tbl q ⟨htbl, hq⟩ => ⟨htbl, ?_⟩
  have hb := sum_titleReaders_le_of_frag2 hinp hfrag
  have hq' : (q : ℝ) ≤ ((∑ l, (g l).length * (OracleDenseAuditG3.titleReaders inp l).card : ℕ) : ℝ) := by
    exact_mod_cast hq
  linarith

/-- **Per-title lengths.** Under the extended invariant every title holds at most `10003 A_{j-1}`
pieces. -/
theorem length_le_budgetA_of_frag2 {K j : ℕ} (hK : 25600 ^ 50 ≤ K) (hj1 : 1 ≤ j)
    (hj : j ≤ GlobalComplexity.levelsH K + 1) {β : Type*} [DecidableEq β]
    {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n} {blk : Fin k → β}
    {g : Fin k → List CakeSlot} (hfrag : DenseGrantsFrag2 K j G rd blk g) (l : Fin k) :
    ((g l).length : ℝ) ≤ 10003 * GlobalComplexity.budgetA K (j - 1) := by
  obtain ⟨o, e, hW⟩ := hfrag
  have h1 : (g l).length ≤ Ocap K j + Ecap2 K j := by
    have := hW.len_le l
    have := hW.o_le l
    have : e l ≤ ∑ l, e l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have := hW.esum
    omega
  have h1R : ((g l).length : ℝ) ≤ (Ocap K j : ℝ) + (Ecap2 K j : ℝ) := by exact_mod_cast h1
  have hO := Ocap_le_budgetA hK hj1 hj
  have hE := K_succ_mul_Ecap2_le hK hj1 hj
  have hE0 : (0 : ℝ) ≤ (Ecap2 K j : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hA := budgetA_nonneg' K (j - 1)
  nlinarith

/-- In the precision units of the phase, every title holds fewer than `N^3` pieces. -/
theorem length_lt_N_prec_cube2 {K j : ℕ} (hK : 25600 ^ 50 ≤ K) (hK2 : K < 2 * k) (hj1 : 1 ≤ j)
    (hj : j ≤ GlobalComplexity.levelsH K + 1) {β : Type*} [DecidableEq β]
    {G : BipOpenGraph (Fin k) (Fin k)} {rd : Fin k → Fin n} {blk : Fin k → β}
    {g : Fin k → List CakeSlot} (hfrag : DenseGrantsFrag2 K j G rd blk g) (l : Fin k) :
    ((g l).length : ℝ) < (N_prec k) ^ 3 := by
  have h1 := length_le_budgetA_of_frag2 hK hj1 hj hfrag l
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
  have : 10003 * (4 * (k : ℝ) ^ 2) ≤ (1000 * (k : ℝ)) ^ 3 := by nlinarith
  nlinarith

/-- **Queries of the recut under the extended invariant.** When the children's grants satisfy the
extended invariant at level `j + 1`, the recut asks at most `15 A_{j-1}` queries. -/
theorem recutCost_le_budget2 {K j : ℕ} (hK : K_0_cutoff TK.C_star_trial ≤ K) (hkK : k ≤ K)
    (hj1 : 1 ≤ j) (hjH : j ≤ GlobalComplexity.levelsH K) {G : BipOpenGraph (Fin k) (Fin k)}
    {rd' : Fin k → Fin n} {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (steps : List (ChildStep n K k)) (hlen : steps.length ≤ 128 ^ 3)
    (hstepFrag : ∀ s ∈ steps,
      DenseOutFrag2 K (j + 1) s.input.G s.input.reader (refineBlk G rd' blk) s.out)
    (hL : GrantsPW (OracleDenseAuditG3.listGrants steps)) :
    (recutCost G rd' blk (OracleDenseAuditG3.listGrants steps) : ℝ) ≤
      15 * GlobalComplexity.budgetA K (j - 1) := by
  set L := OracleDenseAuditG3.listGrants steps
  set blk' := refineBlk G rd' blk
  have h25 := k25_of_cutoff hK
  have h1 := recutCost_le (G := G) (rd := rd') (blk := blk) L
  have hpieces : ∀ s ∈ steps, ((∑ l, (OracleDenseAuditG3.outGrants s.out l).length : ℕ) : ℝ) ≤
      Dcoef * GlobalComplexity.budgetA K j + (Ecap2 K (j + 1) : ℝ) := by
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
    have he : ((∑ l, e l : ℕ) : ℝ) ≤ (Ecap2 K (j + 1) : ℝ) := by exact_mod_cast hW.esum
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
      128 ^ 3 * (Dcoef * GlobalComplexity.budgetA K j + (Ecap2 K (j + 1) : ℝ)) := by
    have h2 := (Nat.cast_le (α := ℝ)).mpr hsumL
    rw [Nat.cast_list_sum, List.map_map] at h2
    have h3 := list_sum_le_length_mul_real steps _ _ hpieces
    have hlenR : (steps.length : ℝ) ≤ 128 ^ 3 := by exact_mod_cast hlen
    have hX : (0 : ℝ) ≤ Dcoef * GlobalComplexity.budgetA K j + (Ecap2 K (j + 1) : ℝ) := by
      have := budgetA_nonneg' K j; unfold Dcoef; positivity
    have h4 := mul_le_mul_of_nonneg_right hlenR hX
    exact h2.trans (le_of_eq_of_le rfl (h3.trans h4))
  have hruns : blockRuns blk' L ≤ 128 ^ 3 * Rcap2 K (j + 1) :=
    (blockRuns_listGrants_le blk' steps hL).trans
      ((list_sum_le_length_mul steps _ _ fun s hs =>
        (hstepFrag s hs).choose_spec.choose_spec.runs).trans (Nat.mul_le_mul_right _ hlen))
  have hE := Ecap2_step (K := K) hjH
  have hEj := Ecap2_le_budgetA h25 hj1 (by omega : j ≤ GlobalComplexity.levelsH K + 1)
  have hER : (128 : ℝ) ^ 3 * ((Ecap2 K (j + 1) : ℝ) + (Rcap2 K (j + 1) : ℝ)) ≤ (Ecap2 K j : ℝ) := by
    have : 128 ^ 3 * (Ecap2 K (j + 1) + Rcap2 K (j + 1)) ≤ Ecap2 K j := by omega
    exact_mod_cast this
  have hrunsR : (blockRuns blk' L : ℝ) ≤ 128 ^ 3 * (Rcap2 K (j + 1) : ℝ) := by exact_mod_cast hruns
  have hkA : (k : ℝ) ≤ GlobalComplexity.budgetA K (j - 1) :=
    le_trans (by exact_mod_cast hkK) (K_le_budgetA h25 (by omega))
  have hAj := budgetA_succ_eq K hj1
  have hA0 := budgetA_nonneg' K (j - 1)
  have h1R : (recutCost G rd' blk L : ℝ) ≤ ((∑ l ∈ PrivTitles G rd', (L l).length : ℕ) : ℝ) +
      (blockRuns blk' L : ℝ) + (k : ℝ) := by exact_mod_cast h1
  rw [hAj] at hsumR
  unfold Dcoef at hsumR
  have hE0 : (0 : ℝ) ≤ (Ecap2 K (j + 1) : ℝ) := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ (Rcap2 K (j + 1) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Constant of the root bound under the extended invariant. -/
noncomputable def C_w_h1_ext : ℝ := 2 * (Dcoef + 10002) + 3

/-- **The root reads its account within its budget under the extended invariant.** -/
theorem heldBound_of_denseOutFrag2_root {C_w : ℝ} (hCw : C_w_h1_ext ≤ C_w)
    {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k} (hinp : inp.Valid j₀ V)
    (hroot : inp.j = j₀) {β : Type*} [DecidableEq β] {blk : Fin k → β} {acct : EnclosedAccount k}
    (kind : EnclosedDivKind k) (hG : acct.G_div.edges ⊆ inp.G.edges)
    (hfrag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk acct.grants)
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
  · have hsum : ∑ e ∈ acct.G_div.edges, (acct.grants e.2).length ≤
        ∑ l, (acct.grants l).length * inp.G.titleDeg l := by
      rw [← sum_edges_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => Nat.zero_le _)
    have hdeg : ∀ l, inp.G.titleDeg l ≤ k + 1 := by
      intro l
      unfold BipOpenGraph.titleDeg BipOpenGraph.readers
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hb := sum_len_mul_le2 h25 hinp.k_le hj1 hinp.j_le hfrag (fun l => inp.G.titleDeg l)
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
      have hC : 0 ≤ C_w := le_trans (by unfold C_w_h1_ext Dcoef; norm_num) hCw
      have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_left h128 (mul_nonneg hC hA)
      nlinarith
    have hCA : C_w_h1_ext * GlobalComplexity.budgetA K (inp.j - 1) ≤
        C_w * GlobalComplexity.budgetA K (inp.j - 1) := mul_le_mul_of_nonneg_right hCw hA
    unfold C_w_h1_ext at hCA
    linarith
  · exact (Nat.succ_le_succ hE).trans
      (divSlotCap_add_one_le_atoms_cap hinp.K_cutoff hinp.K_lt inp.j)

end Frag2Use

/-! ## Part 3: Relabelling the titles of a call

We rename the titles of a level-`j` call by a permutation `π`: the new title `t` is the old title
`π t`. Rows keep their names, so every reader and every modeled measure stays the same. Everything
that a call promises is stated in terms of the graph, the matching, the scores and the grants, and
each of them is renamed along. So a call on the relabelled entrance, with its return renamed
back, is a valid call on the original entrance (`relabelRun_spec`). We use this to make the joint
blocks of the enclosing partition intervals of `Fin k` before the preliminary stage cuts its pieces
in the order of `Fin k`. -/

/-! ### Renaming the titles of a graph -/

section RelGraph

variable {k : ℕ}

/-- Rename the titles of a graph: the title `t` of `G` becomes `σ t`. -/
def relG (σ : Fin k ≃ Fin k) (G : BipOpenGraph (Fin k) (Fin k)) : BipOpenGraph (Fin k) (Fin k) :=
  ⟨G.edges.map ((Function.Embedding.refl (Fin k)).prodMap σ.toEmbedding)⟩

variable {σ : Fin k ≃ Fin k} {G G₁ G₂ : BipOpenGraph (Fin k) (Fin k)}

lemma mem_relG {a t : Fin k} : (a, t) ∈ (relG σ G).edges ↔ (a, σ.symm t) ∈ G.edges := by
  unfold relG
  simp only [Finset.mem_map, Function.Embedding.prodMap, Function.Embedding.coeFn_mk,
    Prod.map, Function.Embedding.refl_apply, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a', t', h, rfl, rfl⟩
    simpa using h
  · intro h
    exact ⟨a, σ.symm t, h, rfl, by simp⟩

lemma mem_relG_apply {a t : Fin k} : (a, σ t) ∈ (relG σ G).edges ↔ (a, t) ∈ G.edges := by
  rw [mem_relG, Equiv.symm_apply_apply]

lemma mem_relG' {e : Fin k × Fin k} : e ∈ (relG σ G).edges ↔ (e.1, σ.symm e.2) ∈ G.edges := by
  obtain ⟨a, t⟩ := e; exact mem_relG

lemma relG_ext {G G' : BipOpenGraph (Fin k) (Fin k)} (h : ∀ a t, (a, t) ∈ G.edges ↔ (a, t) ∈ G'.edges) :
    G = G' := by
  cases G; cases G'
  congr 1
  ext ⟨a, t⟩
  exact h a t

@[simp] lemma relG_relG_symm : relG σ (relG σ.symm G) = G :=
  relG_ext fun a t => by rw [mem_relG, mem_relG]; simp

@[simp] lemma relG_symm_relG : relG σ.symm (relG σ G) = G :=
  relG_ext fun a t => by rw [mem_relG, mem_relG]; simp

lemma relG_numEdges : (relG σ G).numEdges = G.numEdges := Finset.card_map _

lemma relG_subset_iff : (relG σ G₁).edges ⊆ (relG σ G₂).edges ↔ G₁.edges ⊆ G₂.edges := by
  constructor
  · intro h ⟨a, t⟩ he
    exact mem_relG_apply.mp (h (mem_relG_apply.mpr he))
  · intro h ⟨a, t⟩ he
    exact mem_relG.mpr (h (mem_relG.mp he))

lemma relG_readers (t : Fin k) : (relG σ G).readers (σ t) = G.readers t := by
  ext a; simp only [BipOpenGraph.mem_readers, mem_relG_apply]

lemma relG_titleDeg (t : Fin k) : (relG σ G).titleDeg (σ t) = G.titleDeg t := by
  unfold BipOpenGraph.titleDeg; rw [relG_readers]

lemma relG_neighbors (a : Fin k) : (relG σ G).neighbors a = (G.neighbors a).map σ.toEmbedding := by
  ext t
  simp only [BipOpenGraph.mem_neighbors, Finset.mem_map_equiv, mem_relG]

lemma relG_matching (M : Fin k ≃ Fin k) :
    (relG σ G).IsPerfectMatching (M.trans σ) ↔ G.IsPerfectMatching M := by
  unfold BipOpenGraph.IsPerfectMatching
  simp only [Equiv.trans_apply, mem_relG_apply]

lemma relG_rowShortfall (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (a : Fin k) :
    (relG σ G).rowShortfall (fun a t => A a (σ.symm t)) (M.trans σ) a = G.rowShortfall A M a := by
  unfold BipOpenGraph.rowShortfall
  rw [relG_neighbors]
  by_cases hne : (G.neighbors a).Nonempty
  · have hne' : ((G.neighbors a).map σ.toEmbedding).Nonempty := hne.map
    simp only [hne', hne, ↓reduceDIte]
    rw [Finset.sup'_map]
    congr 1
    funext l
    simp
  · have hne' : ¬ ((G.neighbors a).map σ.toEmbedding).Nonempty := by
      rwa [Finset.map_nonempty]
    simp only [hne', hne, ↓reduceDIte]

/-- The renamed graph is isomorphic to the original. -/
def relG_iso (σ : Fin k ≃ Fin k) (G : BipOpenGraph (Fin k) (Fin k)) :
    G.toSimpleGraph ≃g (relG σ G).toSimpleGraph where
  toEquiv := Equiv.sumCongr (Equiv.refl _) σ
  map_rel_iff' := by
    intro u v
    rcases u with a | t <;> rcases v with b | s <;>
      simp [BipOpenGraph.toSimpleGraph, mem_relG_apply]

lemma relG_elementary_of (h : G.IsElementary) : (relG σ G).IsElementary := by
  refine ⟨(relG_iso σ G).connected_iff.mp h.1, fun e he => ?_⟩
  obtain ⟨M, hM, hMe⟩ := h.2 (e.1, σ.symm e.2) (mem_relG'.mp he)
  refine ⟨M.trans σ, ?_, ?_⟩
  · rw [BipOpenGraph.mem_perfectMatchings] at hM ⊢
    exact (relG_matching M).mpr hM
  · simp only [Equiv.trans_apply]
    rw [hMe]; simp

lemma relG_elementary_iff : (relG σ G).IsElementary ↔ G.IsElementary := by
  refine ⟨fun h => ?_, relG_elementary_of⟩
  have := relG_elementary_of (σ := σ.symm) h
  rwa [relG_symm_relG] at this

lemma embedToPhase_relG {K : ℕ} (inPB inPT : Fin k ↪ Fin K) :
    embedToPhase inPB inPT (relG σ G) = embedToPhase inPB (σ.toEmbedding.trans inPT) G := by
  unfold embedToPhase relG
  congr 1
  rw [Finset.map_map]
  congr 1

end RelGraph

/-! ### The certificate potential does not see the names of the titles -/

section CertRelabel

variable {k : ℕ}

/-- Renaming the variables of the rational function field. -/
noncomputable def ratRename (σ : Fin k ≃ Fin k) : RatFuncField (Fin k) ≃+* RatFuncField (Fin k) :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv ℝ σ).toRingEquiv

lemma ratRename_titleIndet (σ : Fin k ≃ Fin k) (l : Fin k) :
    ratRename σ (titleIndet l) = titleIndet (σ l) := by
  unfold ratRename titleIndet
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1
  simp [MvPolynomial.renameEquiv]

/-- Renaming the coordinates of the equation space. -/
noncomputable def vecRename (σ : Fin k ≃ Fin k) :
    (CertVar (Fin k) (Fin k) → RatFuncField (Fin k)) →+
      (CertVar (Fin k) (Fin k) → RatFuncField (Fin k)) where
  toFun v x := match x with
    | Sum.inl im => ratRename σ (v (Sum.inl im))
    | Sum.inr l => ratRename σ (v (Sum.inr (σ.symm l)))
  map_zero' := by funext x; rcases x with _ | _ <;> simp
  map_add' := by intro v w; funext x; rcases x with _ | _ <;> simp

lemma vecRename_edgeVec (σ : Fin k ≃ Fin k) (e : Fin k × Fin k) :
    vecRename σ (edgeVec e) = edgeVec (e.1, σ e.2) := by
  funext x
  rcases x with ⟨i, m⟩ | l
  · show ratRename σ (edgeVec e (Sum.inl (i, m))) = edgeVec (e.1, σ e.2) (Sum.inl (i, m))
    simp only [edgeVec]
    split_ifs
    · rw [map_pow, ratRename_titleIndet]
    · exact map_zero _
  · show ratRename σ (edgeVec e (Sum.inr (σ.symm l))) = edgeVec (e.1, σ e.2) (Sum.inr l)
    simp only [edgeVec]
    by_cases h : σ.symm l = e.2
    · have h' : l = σ e.2 := by rw [← h]; simp
      subst h'
      simp
    · have h' : l ≠ σ e.2 := fun h' => h (by rw [h']; simp)
      simp only [h, h', ↓reduceIte, map_zero]

lemma vecRename_injective (σ : Fin k ≃ Fin k) (v : CertVar (Fin k) (Fin k) → RatFuncField (Fin k))
    (h : vecRename σ v = 0) : v = 0 := by
  funext x
  rcases x with im | l
  · have := congr_fun h (Sum.inl im)
    exact (map_eq_zero_iff _ (ratRename σ).injective).mp this
  · have := congr_fun h (Sum.inr (σ l))
    simp only [vecRename, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.symm_apply_apply] at this
    exact (map_eq_zero_iff _ (ratRename σ).injective).mp this

lemma vecRename_smul (σ : Fin k ≃ Fin k) (r : RatFuncField (Fin k))
    (v : CertVar (Fin k) (Fin k) → RatFuncField (Fin k)) :
    vecRename σ ((ratRename σ).symm r • v) = r • vecRename σ v := by
  funext x
  rcases x with _ | _ <;> simp [vecRename, map_mul]

/-- Rename the titles of an edge set. -/
def relE (σ : Fin k ≃ Fin k) (I : Finset (Fin k × Fin k)) : Finset (Fin k × Fin k) :=
  I.map ((Function.Embedding.refl (Fin k)).prodMap σ.toEmbedding)

lemma relE_eq (σ : Fin k ≃ Fin k) (I : Finset (Fin k × Fin k)) : relE σ I = (relG σ ⟨I⟩).edges := rfl

lemma mem_relE {σ : Fin k ≃ Fin k} {I : Finset (Fin k × Fin k)} {e : Fin k × Fin k} :
    e ∈ relE σ I ↔ (e.1, σ.symm e.2) ∈ I := by
  rw [relE_eq]; exact mem_relG' (G := ⟨I⟩)

lemma isEdgeSetCertIndependent_relE_of {σ : Fin k ≃ Fin k} {I : Finset (Fin k × Fin k)}
    (h : IsEdgeSetCertIndependent I) : IsEdgeSetCertIndependent (relE σ I) := by
  obtain ⟨hli, M, hM⟩ := h
  refine ⟨?_, ⟨M.trans σ, ?_⟩⟩
  · have h1 := hli.map_of_injective_injective (ratRename σ).symm (vecRename σ)
      (fun r hr => (map_eq_zero_iff _ (ratRename σ).symm.injective).mp hr)
      (vecRename_injective σ) (vecRename_smul σ)
    -- reindex from `I` to `relE σ I`
    let e : I ≃ relE σ I :=
      { toFun := fun x => ⟨(x.1.1, σ x.1.2), mem_relE.mpr (by simp)⟩
        invFun := fun y => ⟨(y.1.1, σ.symm y.1.2), mem_relE.mp y.2⟩
        left_inv := fun x => by ext <;> simp
        right_inv := fun y => by ext <;> simp }
    have h2 : (⇑(vecRename σ) ∘ fun x : I => edgeVec x.1) =
        (fun y : relE σ I => edgeVec y.1) ∘ e := by
      funext x
      simp only [Function.comp_apply]
      rw [vecRename_edgeVec]
      rfl
    rw [h2] at h1
    exact (linearIndependent_equiv e).mp h1
  · rw [BipOpenGraph.mem_perfectMatchings] at hM ⊢
    exact (relG_matching (G := ⟨I⟩) M).mpr hM

lemma isEdgeSetCertIndependent_relE {σ : Fin k ≃ Fin k} {I : Finset (Fin k × Fin k)} :
    IsEdgeSetCertIndependent (relE σ I) ↔ IsEdgeSetCertIndependent I := by
  refine ⟨fun h => ?_, isEdgeSetCertIndependent_relE_of⟩
  have := isEdgeSetCertIndependent_relE_of (σ := σ.symm) h
  have hI : relE σ.symm (relE σ I) = I := by
    rw [relE_eq, relE_eq]
    exact congrArg BipOpenGraph.edges (relG_symm_relG (σ := σ) (G := ⟨I⟩))
  rwa [hI] at this

/-- **The certificate potential does not see the names of the titles.** -/
theorem certPotential_relG (K : ℕ) (σ : Fin k ≃ Fin k) (G : BipOpenGraph (Fin k) (Fin k)) :
    certPotential K (relG σ G) = certPotential K G := by
  classical
  unfold certPotential
  symm
  refine Finset.sum_bij (fun I _ => relE σ I) (fun I hI => ?_) (fun I₁ _ I₂ _ h => ?_)
    (fun J hJ => ?_) (fun I _ => ?_)
  · obtain ⟨hIsub, hIind⟩ := Finset.mem_filter.mp hI
    refine Finset.mem_filter.mpr ⟨?_, ?_, isEdgeSetCertIndependent_relE.mpr hIind.2⟩
    · rw [Finset.mem_powerset] at hIsub ⊢
      exact Finset.map_subset_map.mpr hIsub
    · exact Finset.map_subset_map.mpr hIind.1
  · exact Finset.map_injective _ h
  · obtain ⟨hJsub, hJind⟩ := Finset.mem_filter.mp hJ
    refine ⟨relE σ.symm J, ?_, ?_⟩
    · have hJJ : relE σ (relE σ.symm J) = J := by
        rw [relE_eq, relE_eq]
        exact congrArg BipOpenGraph.edges (relG_relG_symm (σ := σ) (G := ⟨J⟩))
      have hsub : relE σ.symm J ⊆ G.edges := by
        intro e he
        have h1 : (e.1, σ e.2) ∈ J := by simpa using (mem_relE.mp he)
        exact mem_relG_apply.mp (hJind.1 h1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hsub, ?_⟩
      have := hJind.2
      rw [← hJJ] at this
      exact isEdgeSetCertIndependent_relE.mp this
    · rw [relE_eq, relE_eq]
      exact congrArg BipOpenGraph.edges (relG_relG_symm (σ := σ) (G := ⟨J⟩))
  · unfold relE; rw [Finset.card_map]

end CertRelabel

/-! ### Progress chains see only the phase frame -/

section ChainRelabel

variable {k : ℕ}

/-- A charged event between two graphs stays an event when the titles are renamed and the frame
map absorbs the renaming. -/
theorem phaseLeafEvent_relG {c_ord c_sp : ℝ} {K : ℕ} {inPB inPT : Fin k ↪ Fin K}
    {σ : Fin k ≃ Fin k} {G₁ G₂ : BipOpenGraph (Fin k) (Fin k)} {j : ℕ}
    (h : PhaseLeafEvent c_ord c_sp inPB (σ.toEmbedding.trans inPT) G₁ G₂ j) :
    PhaseLeafEvent c_ord c_sp inPB inPT (relG σ G₁) (relG σ G₂) j := by
  have e1 := embedToPhase_relG (σ := σ) (G := G₁) inPB inPT
  have e2 := embedToPhase_relG (σ := σ) (G := G₂) inPB inPT
  cases h with
  | ordinaryBatch1 B hB hc => exact .ordinaryBatch1 B (by rw [e1, e2]; exact hB) hc
  | ordinaryBatchDense B h2 hj hB hc hr =>
      exact .ordinaryBatchDense B h2 hj (by rw [e1, e2]; exact hB) hc (by rw [e1]; exact hr)
  | certDrop h1 h2 =>
      exact .certDrop (by rw [certPotential_relG]; exact h1)
        (by rw [certPotential_relG, certPotential_relG]; exact h2)
  | privatePrice B h1 h2 hB hd hw =>
      exact .privatePrice B h1 h2 (by rw [e1, e2]; exact hB) (by rw [e1]; exact hd)
        (by rw [e1]; exact hw)
  | levelStop h1 h2 hs => exact .levelStop h1 h2 (by rw [e1, e2]; exact hs)
  | cumLossStop h1 h2 hc => exact .cumLossStop h1 h2 (by rw [e1, e2]; exact hc)
  | degreeHalving l h1 h2 => exact .degreeHalving l (by rw [e1]; exact h1) (by rw [e1, e2]; exact h2)
  | sparseLargeBatch h1 h2 =>
      exact .sparseLargeBatch (by rw [e1]; exact h1) (by rw [e1, e2]; exact h2)
  | sparseSmallBatch h1 h2 =>
      exact .sparseSmallBatch (by rw [e1]; exact h1) (by rw [e1, e2]; exact h2)

/-- A progress chain transports along a renaming of the titles. -/
theorem phaseProgressChain_relG {C_w c_ord c_sp : ℝ} {K : ℕ} {inPB inPT : Fin k ↪ Fin K}
    {σ : Fin k ≃ Fin k} {G₁ G₂ : BipOpenGraph (Fin k) (Fin k)} {c : ℝ}
    (h : PhaseProgressChain C_w c_ord c_sp inPB (σ.toEmbedding.trans inPT) G₁ G₂ c) :
    PhaseProgressChain C_w c_ord c_sp inPB inPT (relG σ G₁) (relG σ G₂) c := by
  induction h with
  | refl G => exact .refl _
  | step hsub hev _ ih => exact .step (relG_subset_iff.mpr hsub) (phaseLeafEvent_relG hev) ih

lemma emb_cancel {K : ℕ} (σ : Fin k ≃ Fin k) (e : Fin k ↪ Fin K) :
    σ.symm.toEmbedding.trans (σ.toEmbedding.trans e) = e := by
  ext t; simp

end ChainRelabel

/-! ### The relabelled entrance -/

section RelabelInput

variable {n K k : ℕ}

/-- **The entrance with renamed titles.** The new title `t` is the old title `π t`. Rows, readers,
the working slot and the reference data do not change. -/
def relabelTitlesInp (π : Fin k ≃ Fin k) (inp : EnclosedLevelInput n K k) :
    EnclosedLevelInput n K k :=
  { inp with
    inPT := π.toEmbedding.trans inp.inPT
    G := relG π.symm inp.G
    M₀ := inp.M₀.trans π.symm
    depot := π.symm inp.depot
    A_mod := fun a t => inp.A_mod a (π t) }

variable (π : Fin k ≃ Fin k) (inp : EnclosedLevelInput n K k)

@[simp] lemma rel_j : (relabelTitlesInp π inp).j = inp.j := rfl
@[simp] lemma rel_buyers : (relabelTitlesInp π inp).buyers = inp.buyers := rfl
@[simp] lemma rel_inPB : (relabelTitlesInp π inp).inPB = inp.inPB := rfl
@[simp] lemma rel_inPT : (relabelTitlesInp π inp).inPT = π.toEmbedding.trans inp.inPT := rfl
@[simp] lemma rel_G : (relabelTitlesInp π inp).G = relG π.symm inp.G := rfl
@[simp] lemma rel_M₀ : (relabelTitlesInp π inp).M₀ = inp.M₀.trans π.symm := rfl
@[simp] lemma rel_W : (relabelTitlesInp π inp).W_slot = inp.W_slot := rfl
@[simp] lemma rel_r_ref : (relabelTitlesInp π inp).r_ref = inp.r_ref := rfl
@[simp] lemma rel_vW : (relabelTitlesInp π inp).vW = inp.vW := rfl
@[simp] lemma rel_depot : (relabelTitlesInp π inp).depot = π.symm inp.depot := rfl
@[simp] lemma rel_cls : (relabelTitlesInp π inp).cls = inp.cls := rfl
@[simp] lemma rel_clsRep : (relabelTitlesInp π inp).clsRep = inp.clsRep := rfl
@[simp] lemma rel_c0 : (relabelTitlesInp π inp).c0_bound = inp.c0_bound := rfl
@[simp] lemma rel_A : (relabelTitlesInp π inp).A_mod = fun a t => inp.A_mod a (π t) := rfl
@[simp] lemma rel_reader : (relabelTitlesInp π inp).reader = inp.reader := rfl
@[simp] lemma rel_mval (V : Fin n → CakeValuation) :
    (relabelTitlesInp π inp).mval V = inp.mval V := rfl

/-- Renaming back undoes the renaming. -/
theorem relabelTitlesInp_symm : relabelTitlesInp π.symm (relabelTitlesInp π inp) = inp := by
  cases inp
  simp only [relabelTitlesInp, Equiv.symm_symm, relG_relG_symm, emb_cancel,
    Equiv.apply_symm_apply]
  congr 1
  ext a
  simp

theorem relabelTitlesInp_symm' : relabelTitlesInp π (relabelTitlesInp π.symm inp) = inp := by
  have := relabelTitlesInp_symm π.symm inp
  rwa [Equiv.symm_symm] at this

variable {π inp}

lemma rel_isPrivateTitle (t : Fin k) :
    (relabelTitlesInp π inp).IsPrivateTitle t ↔ inp.IsPrivateTitle (π t) := by
  unfold EnclosedLevelInput.IsPrivateTitle
  simp only [rel_G, rel_cls]
  constructor
  · intro h a b ha hb
    exact h a b (by rw [mem_relG]; simpa using ha) (by rw [mem_relG]; simpa using hb)
  · intro h a b ha hb
    exact h a b (by rw [mem_relG] at ha; simpa using ha) (by rw [mem_relG] at hb; simpa using hb)

lemma rel_activeEdges :
    (relabelTitlesInp π inp).activeEdges = relE π.symm inp.activeEdges := by
  classical
  ext ⟨a, t⟩
  unfold EnclosedLevelInput.activeEdges
  rw [mem_relE]
  simp only [Finset.mem_filter, rel_G, mem_relG, Equiv.symm_symm, rel_isPrivateTitle]

lemma rel_activeEdges_card :
    (relabelTitlesInp π inp).activeEdges.card = inp.activeEdges.card := by
  rw [rel_activeEdges]; unfold relE; exact Finset.card_map _

lemma rel_score (V : Fin n → CakeValuation) (g : Fin k → List CakeSlot) (a t : Fin k) :
    (relabelTitlesInp π inp).score V g a t = inp.score V (fun l => g (π.symm l)) a (π t) := by
  unfold EnclosedLevelInput.score
  simp

/-- Validity passes to the relabelled entrance. -/
theorem valid_relabel {j₀ : ℕ} {V : Fin n → CakeValuation} (h : inp.Valid j₀ V) :
    (relabelTitlesInp π inp).Valid j₀ V where
  K_cutoff := h.K_cutoff
  K_lt := h.K_lt
  k_le := h.k_le
  j₀_pos := h.j₀_pos
  j₀_le := h.j₀_le
  j_le := h.j_le
  dense := fun hj => by
    have := h.dense hj
    simp only [rel_j, rel_G, BipOpenGraph.numEdges] at this ⊢
    rw [show (relG π.symm inp.G).edges.card = inp.G.numEdges from relG_numEdges]
    exact this
  elementary := relG_elementary_iff.mpr h.elementary
  matching := (relG_matching inp.M₀).mpr h.matching
  rep_cls := h.rep_cls
  ref_rep := h.ref_rep
  vW_pos := h.vW_pos
  vW_eq := h.vW_eq
  mval_pos := h.mval_pos
  c0_nonneg := h.c0_nonneg
  c0_deficit := fun a b hab => by
    simp only [rel_A, rel_M₀, Equiv.trans_apply, Equiv.apply_symm_apply, rel_c0]
    exact h.c0_deficit a (π b) (by rw [rel_G, mem_relG] at hab; simpa using hab)
  entrance_shortfall := fun a => by
    have e := relG_rowShortfall (σ := π.symm) (G := inp.G) inp.A_mod inp.M₀ a
    simp only [Equiv.symm_symm] at e
    simp only [rel_G, rel_A, rel_M₀, rel_mval, rel_W]
    rw [e]
    exact h.entrance_shortfall a
  root_identity := h.root_identity
  depot_private := fun hj => by
    obtain ⟨h1, h2⟩ := h.depot_private hj
    refine ⟨fun a ha => h1 a ?_, ?_⟩
    · rw [rel_G, rel_depot, mem_relG_apply] at ha; exact ha
    · simp only [rel_G, rel_depot, rel_j]
      rw [relG_titleDeg]; exact h2
  audience := by
    rw [rel_activeEdges_card]; exact h.audience

/-- **Relabelling keeps validity, in both directions.** -/
theorem valid_relabel_iff {j₀ : ℕ} {V : Fin n → CakeValuation} :
    (relabelTitlesInp π inp).Valid j₀ V ↔ inp.Valid j₀ V := by
  refine ⟨fun h => ?_, valid_relabel⟩
  have := valid_relabel (π := π.symm) h
  rwa [relabelTitlesInp_symm] at this

/-- The active incidences of the relabelled entrance sit outside the retained components exactly
when those of the original entrance do. -/
theorem activePublicNotRetained_relabel_iff :
    OracleEncBotFull.ActivePublicNotRetained K (relabelTitlesInp π inp) ↔
      OracleEncBotFull.ActivePublicNotRetained K inp := by
  unfold OracleEncBotFull.ActivePublicNotRetained
  have hE : embedToPhase (relabelTitlesInp π inp).inPB (relabelTitlesInp π inp).inPT
      (relabelTitlesInp π inp).G = embedToPhase inp.inPB inp.inPT inp.G := by
    simp only [rel_inPB, rel_inPT, rel_G]
    rw [← embedToPhase_relG (σ := π), relG_relG_symm]
  rw [hE, rel_activeEdges, rel_j]
  constructor
  · intro h e he
    have := h (e.1, π.symm e.2) (mem_relE.mpr (by simpa using he))
    simpa using this
  · intro h e he
    have := h (e.1, π e.2) (by simpa using mem_relE.mp he)
    simpa using this

/-- The class-size invariant depends only on the readers. -/
theorem classSizeInv_relabel_iff :
    ClassSizeInv K (relabelTitlesInp π inp) ↔ ClassSizeInv K inp := Iff.rfl

end RelabelInput

/-! ### Renaming the titles of a return -/

section RelabelOut

variable {n K k : ℕ}

/-- Grants indexed by renamed titles: the title `t` receives what `σ.symm t` had. -/
def relGr (σ : Fin k ≃ Fin k) (g : Fin k → List CakeSlot) : Fin k → List CakeSlot :=
  fun t => g (σ.symm t)

/-- A held slot whose refund rates are indexed by renamed titles. -/
def relW (σ : Fin k ≃ Fin k) (e : TK.WeightedSlot (Fin k)) : TK.WeightedSlot (Fin k) :=
  ⟨e.slot, fun t => e.refund (σ.symm t), e.stat⟩

/-- An account with renamed titles. -/
def relAcct (σ : Fin k ≃ Fin k) (acct : EnclosedAccount k) : EnclosedAccount k :=
  ⟨relGr σ acct.grants, acct.E.map (relW σ), relG σ acct.G_div, acct.M_acct.trans σ⟩

/-- A return with renamed titles. -/
def relOut (σ : Fin k ≃ Fin k) : EnclosedLevelOutcome k → EnclosedLevelOutcome k
  | .completed g M => .completed (relGr σ g) (M.trans σ)
  | .continued g T G' M' A => .continued (relGr σ g) T (relG σ G') (M'.trans σ)
      (fun a t => A a (σ.symm t))
  | .earlyDivision acct kind => .earlyDivision (relAcct σ acct) kind
  | .discrepancy D i₁ i₂ => .discrepancy D i₁ i₂

/-- **The return of a relabelled call, renamed back to the original titles.** -/
def relabelTitlesOut (π : Fin k ≃ Fin k) : EnclosedLevelOutcome k → EnclosedLevelOutcome k :=
  relOut π

variable {σ : Fin k ≃ Fin k}

@[simp] lemma relGr_symm (g : Fin k → List CakeSlot) : relGr σ.symm (relGr σ g) = g := by
  funext t; simp [relGr]

@[simp] lemma relW_symm (e : TK.WeightedSlot (Fin k)) : relW σ.symm (relW σ e) = e := by
  cases e; simp [relW]

lemma map_relW_symm (E : List (TK.WeightedSlot (Fin k))) :
    (E.map (relW σ)).map (relW σ.symm) = E := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id E]
  exact List.map_congr_left fun e _ => relW_symm e

@[simp] lemma relAcct_symm (acct : EnclosedAccount k) : relAcct σ.symm (relAcct σ acct) = acct := by
  cases acct
  simp only [relAcct, relGr_symm, map_relW_symm, relG_symm_relG]
  congr 1
  ext a; simp

lemma relOut_symm (out : EnclosedLevelOutcome k) : relOut σ.symm (relOut σ out) = out := by
  cases out with
  | completed g M => simp only [relOut, relGr_symm]; congr 1; ext a; simp
  | continued g T G' M' A =>
      simp only [relOut, relGr_symm, relG_symm_relG, Equiv.symm_symm, Equiv.symm_apply_apply]
      congr 1; ext a; simp
  | earlyDivision acct kind => simp only [relOut, relAcct_symm]
  | discrepancy D i₁ i₂ => rfl

lemma relOut_symm' (out : EnclosedLevelOutcome k) : relOut σ (relOut σ.symm out) = out := by
  have := relOut_symm (σ := σ.symm) out
  rwa [Equiv.symm_symm] at this

/-! #### Covers, held slots and accounts -/

lemma slotListSet_relGr_iUnion (g : Fin k → List CakeSlot) :
    (⋃ b, TK.slotListSet (relGr σ g b)) = ⋃ b, TK.slotListSet (g b) := by
  ext x
  simp only [Set.mem_iUnion, relGr]
  exact ⟨fun ⟨b, h⟩ => ⟨σ.symm b, h⟩, fun ⟨b, h⟩ => ⟨σ b, by simpa using h⟩⟩

lemma slotCover_relGr {W : CakeSlot} {g : Fin k → List CakeSlot} {rest : List CakeSlot}
    (h : SlotCover W g rest) : SlotCover W (relGr σ g) rest where
  grants_pw := fun b => h.grants_pw (σ.symm b)
  rest_pw := h.rest_pw
  grants_disj := fun b₁ b₂ hne => h.grants_disj (fun he => hne (σ.symm.injective he))
  grants_rest_disj := fun b => h.grants_rest_disj (σ.symm b)
  cover := by rw [slotListSet_relGr_iUnion]; exact h.cover

lemma map_slot_relW (E : List (TK.WeightedSlot (Fin k))) :
    (E.map (relW σ)).map TK.WeightedSlot.slot = E.map TK.WeightedSlot.slot := by
  rw [List.map_map]; rfl

lemma wslotSet_relW (E : List (TK.WeightedSlot (Fin k))) :
    TK.wslotSet (E.map (relW σ)) = TK.wslotSet E := by
  unfold TK.wslotSet; rw [map_slot_relW]

lemma wslotResidual_relW (e : TK.WeightedSlot (Fin k)) :
    TK.wslotResidual (relW σ e) = TK.wslotResidual e := by
  unfold TK.wslotResidual relW
  simp only
  congr 1
  exact Equiv.sum_comp σ.symm e.refund

lemma wslotEffVal_relW (v : CakeValuation) (E : List (TK.WeightedSlot (Fin k))) :
    TK.wslotEffVal v (E.map (relW σ)) = TK.wslotEffVal v E := by
  unfold TK.wslotEffVal
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun e _ => by
    simp only [Function.comp_apply]; rw [wslotResidual_relW]; rfl

lemma wslotStatInt_relW (v : CakeValuation) (E : List (TK.WeightedSlot (Fin k))) :
    TK.wslotStatInt v (E.map (relW σ)) = TK.wslotStatInt v E := by
  unfold TK.wslotStatInt
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun e _ => by
    simp only [Function.comp_apply]; rw [wslotResidual_relW]; rfl

lemma wslotRefundVal_relW (v : CakeValuation) (E : List (TK.WeightedSlot (Fin k))) (t : Fin k) :
    TK.wslotRefundVal v (E.map (relW σ)) t = TK.wslotRefundVal v E (σ.symm t) := by
  unfold TK.wslotRefundVal
  rw [List.map_map]
  rfl

variable {inp : EnclosedLevelInput n K k} {V : Fin n → CakeValuation}

lemma effVal_relabel (τ : Fin k ≃ Fin k) (acct : EnclosedAccount k) (a : Fin k) :
    (relAcct τ acct).effVal V (relabelTitlesInp σ inp) a = acct.effVal V inp a := by
  unfold EnclosedAccount.effVal
  simp only [rel_reader, relAcct]
  exact wslotEffVal_relW _ _

lemma effMean_relabel (τ : Fin k ≃ Fin k) (acct : EnclosedAccount k) (a : Fin k) :
    (relAcct τ acct).effMean V (relabelTitlesInp σ inp) a = acct.effMean V inp a := by
  unfold EnclosedAccount.effMean
  rw [effVal_relabel]
  simp only [rel_reader, relAcct]
  rw [wslotStatInt_relW]

lemma score_relabel (g : Fin k → List CakeSlot) (a t : Fin k) :
    (relabelTitlesInp σ inp).score V (relGr σ.symm g) a t = inp.score V g a (σ t) := by
  rw [rel_score]
  congr 1
  funext l
  simp [relGr]

lemma effScore_relabel (acct : EnclosedAccount k) (a t : Fin k) :
    (relAcct σ.symm acct).effScore V (relabelTitlesInp σ inp) a t =
      acct.effScore V inp a (σ t) := by
  unfold EnclosedAccount.effScore
  simp only [relAcct]
  rw [score_relabel, rel_reader, wslotRefundVal_relW, Equiv.symm_symm]

lemma refundTitles_relAcct (τ : Fin k ≃ Fin k) (acct : EnclosedAccount k) :
    (relAcct τ acct).refundTitles = acct.refundTitles.map τ.toEmbedding := by
  classical
  ext l
  unfold EnclosedAccount.refundTitles
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, relAcct,
    List.mem_map]
  constructor
  · rintro ⟨e, ⟨e₀, he₀, rfl⟩, hne⟩
    exact ⟨e₀, he₀, hne⟩
  · rintro ⟨e₀, he₀, hne⟩
    exact ⟨relW τ e₀, ⟨e₀, he₀, rfl⟩, hne⟩

lemma refundTitles_card_relAcct (τ : Fin k ≃ Fin k) (acct : EnclosedAccount k) :
    (relAcct τ acct).refundTitles.card = acct.refundTitles.card := by
  rw [refundTitles_relAcct, Finset.card_map]

/-- An account stays valid when the call and the account are renamed together. -/
theorem acctValid_relabel {acct : EnclosedAccount k} (h : acct.Valid V inp) :
    (relAcct σ.symm acct).Valid V (relabelTitlesInp σ inp) where
  cover := by
    simp only [relAcct, rel_W]
    rw [map_slot_relW]
    exact slotCover_relGr h.cover
  refund_nonneg := by
    intro e he l
    simp only [relAcct, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact h.refund_nonneg e₀ he₀ _
  residual_floor := by
    intro e he
    simp only [relAcct, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    rw [wslotResidual_relW]
    exact h.residual_floor e₀ he₀
  stat_mem := by
    intro e he
    simp only [relAcct, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact h.stat_mem e₀ he₀
  refund_titles := by
    rw [refundTitles_card_relAcct, rel_j]; exact h.refund_titles
  G_div_sub := by
    simp only [relAcct, rel_G]
    exact relG_subset_iff.mpr h.G_div_sub
  matching := (relG_matching acct.M_acct).mpr h.matching
  guarded := by
    intro a b hab hnot
    simp only [rel_G, relAcct, mem_relG, Equiv.symm_symm] at hab hnot
    obtain ⟨w, hw, hgap⟩ := h.guarded a (σ b) hab hnot
    refine ⟨σ.symm w, ?_, ?_⟩
    · simp only [relAcct, mem_relG, Equiv.symm_symm, Equiv.apply_symm_apply]; exact hw
    · simp only [relAcct, rel_j, rel_mval]
      rw [wslotSet_relW, score_relabel, score_relabel, Equiv.apply_symm_apply]
      exact hgap
  shortfall := by
    intro a
    have e := relG_rowShortfall (σ := σ.symm) (G := acct.G_div) (acct.effScore V inp)
      acct.M_acct a
    simp only [Equiv.symm_symm] at e
    have hfun : (relAcct σ.symm acct).effScore V (relabelTitlesInp σ inp) =
        fun a t => acct.effScore V inp a (σ t) := by
      funext a t; exact effScore_relabel acct a t
    rw [effVal_relabel, rel_j]
    show (relG σ.symm acct.G_div).rowShortfall
      ((relAcct σ.symm acct).effScore V (relabelTitlesInp σ inp)) (acct.M_acct.trans σ.symm) a ≤ _
    rw [hfun, e]
    exact h.shortfall a

lemma kindValid_relabel {acct : EnclosedAccount k} {kind : EnclosedDivKind k}
    (h : kind.Valid V inp acct) :
    kind.Valid V (relabelTitlesInp σ inp) (relAcct σ.symm acct) := by
  cases kind with
  | graph =>
      obtain ⟨h1, h2⟩ := h
      refine ⟨fun a => by rw [effVal_relabel]; exact h1 a, ?_⟩
      simp only [relAcct]
      rwa [relG_elementary_iff]
  | null =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
      exact ⟨⟨a, by rw [effVal_relabel]; exact ha⟩, ⟨b, by rw [effVal_relabel]; exact hb⟩⟩
  | measured i₁ i₂ =>
      obtain ⟨h1, h2⟩ := h
      refine ⟨fun a => by rw [effVal_relabel]; exact h1 a, ?_⟩
      rw [effMean_relabel, effMean_relabel]; exact h2

/-- **The guarantees of a return survive the renaming.** -/
theorem sem_relabel {C_w : ℝ} {out : EnclosedLevelOutcome k} (h : out.Sem C_w V inp) :
    (relOut σ.symm out).Sem C_w V (relabelTitlesInp σ inp) := by
  cases out with
  | completed g M =>
      obtain ⟨hcov, hM, hfav⟩ := h
      refine ⟨slotCover_relGr hcov, (relG_matching M).mpr hM, fun a b hab => ?_⟩
      simp only [rel_G, mem_relG, Equiv.symm_symm] at hab
      rw [score_relabel, score_relabel]
      simpa using hfav a (σ b) hab
  | continued g T G' M' A =>
      obtain ⟨hcov, hpos, hsub, hnum, hM, hA, hshort, hgap, charge, hcharge, hchain⟩ := h
      refine ⟨slotCover_relGr hcov, hpos, ?_, ?_, (relG_matching M').mpr hM, ?_, ?_, ?_,
        charge, hcharge, ?_⟩
      · simp only [rel_G]; exact relG_subset_iff.mpr hsub
      · simp only [rel_G, relG_numEdges]; exact hnum
      · intro a b hab
        rw [mem_relG, Equiv.symm_symm] at hab
        rw [score_relabel, Equiv.symm_symm]
        exact hA a (σ b) hab
      · intro a
        have e := relG_rowShortfall (σ := σ.symm) (G := G') A M' a
        rw [e, rel_j]
        exact hshort a
      · intro a b hab hnot
        simp only [rel_G, mem_relG, Equiv.symm_symm] at hab hnot
        rw [score_relabel, score_relabel, rel_j]
        simpa using hgap a (σ b) hab hnot
      · simp only [rel_inPB, rel_inPT, rel_G]
        refine phaseProgressChain_relG (σ := σ.symm) ?_
        rw [emb_cancel]
        exact hchain
  | earlyDivision acct kind =>
      exact ⟨acctValid_relabel h.1, kindValid_relabel h.2⟩
  | discrepancy D i₁ i₂ => exact h

/-- **A return of the relabelled call, renamed back, is a return of the original call**, and
conversely. -/
theorem sem_relabelTitlesOut_iff {C_w : ℝ} {π : Fin k ≃ Fin k} {out : EnclosedLevelOutcome k} :
    (relabelTitlesOut π out).Sem C_w V inp ↔ out.Sem C_w V (relabelTitlesInp π inp) := by
  unfold relabelTitlesOut
  constructor
  · intro h
    have := sem_relabel (σ := π) h
    rwa [relOut_symm] at this
  · intro h
    have := sem_relabel (σ := π.symm) h
    rwa [Equiv.symm_symm, relabelTitlesInp_symm] at this

theorem valid_relabelTitlesOut_iff {C_w : ℝ} {π : Fin k ≃ Fin k} {out : EnclosedLevelOutcome k}
    {q : ℕ} :
    (relabelTitlesOut π out).Valid C_w V inp q ↔ out.Valid C_w V (relabelTitlesInp π inp) q := by
  unfold EnclosedLevelOutcome.Valid
  rw [sem_relabelTitlesOut_iff, rel_j]

lemma accountReadCost_relAcct (τ : Fin k ≃ Fin k) (acct : EnclosedAccount k) :
    OracleDenseLoop.accountReadCost (relAcct τ acct) = OracleDenseLoop.accountReadCost acct := by
  unfold OracleDenseLoop.accountReadCost
  simp only [relAcct, List.length_map]
  congr 2
  unfold relG
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [relGr]

/-- The account-reading bound does not see the names of the titles. -/
theorem heldBound_relabelTitlesOut_iff {C_w : ℝ} {π : Fin k ≃ Fin k}
    {out : EnclosedLevelOutcome k} :
    OracleDenseLoop.HeldBound C_w inp (relabelTitlesOut π out) ↔
      OracleDenseLoop.HeldBound C_w (relabelTitlesInp π inp) out := by
  cases out with
  | earlyDivision acct kind =>
      simp only [relabelTitlesOut, relOut, OracleDenseLoop.HeldBound, accountReadCost_relAcct,
        rel_j]
      simp [relAcct]
  | completed => exact Iff.rfl
  | continued => exact Iff.rfl
  | discrepancy => exact Iff.rfl

lemma outGrants_relOut (τ : Fin k ≃ Fin k) (out : EnclosedLevelOutcome k) :
    OracleDenseAuditG3.outGrants (relOut τ out) = relGr τ (OracleDenseAuditG3.outGrants out) := by
  cases out <;> rfl

/-- Runs over the blocks of `blk` of renamed grants are the runs over the renamed blocks. -/
theorem blockRuns_relGr {β : Type*} [DecidableEq β] (blk : Fin k → β) (τ : Fin k ≃ Fin k)
    (g : Fin k → List CakeSlot) : blockRuns blk (relGr τ g) = blockRuns (blk ∘ τ) g := by
  classical
  unfold blockRuns
  have himg : Finset.univ.image blk = Finset.univ.image (blk ∘ τ) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨t, ht⟩ => ⟨τ.symm t, by simpa using ht⟩, fun ⟨t, ht⟩ => ⟨τ t, ht⟩⟩
  rw [himg]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  ext x
  simp only [mem_grantUnion, Finset.mem_filter, Finset.mem_univ, true_and, relGr,
    Function.comp_apply]
  exact ⟨fun ⟨l, hl, hx⟩ => ⟨τ.symm l, by simpa using hl, hx⟩,
    fun ⟨l, hl, hx⟩ => ⟨τ l, hl, by simpa using hx⟩⟩

theorem blockRuns_relabelTitlesOut {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (π : Fin k ≃ Fin k) (out : EnclosedLevelOutcome k) :
    blockRuns blk (OracleDenseAuditG3.outGrants (relabelTitlesOut π out)) =
      blockRuns (blk ∘ π) (OracleDenseAuditG3.outGrants out) := by
  unfold relabelTitlesOut
  rw [outGrants_relOut, blockRuns_relGr]

end RelabelOut

/-! ### Running a call on the relabelled entrance -/

section RelabelRun

variable {n K k : ℕ}

/-- Run a level-`j` call on the entrance with titles renamed by `π`, and rename its return
back. -/
noncomputable def relabelRun (π : Fin k ≃ Fin k)
    (run : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k))
    (inp : EnclosedLevelInput n K k) : RWTree n (EnclosedLevelOutcome k) :=
  (run (relabelTitlesInp π inp)).map (relabelTitlesOut π)

/-- **Relabelling a call keeps its specification.** -/
theorem relabelRun_spec {C_w : ℝ} {V : Fin n → CakeValuation} (π : Fin k ≃ Fin k)
    {run : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k)}
    {inp : EnclosedLevelInput n K k}
    (hrun : SpecDep V (fun out q => out.Valid C_w V (relabelTitlesInp π inp) q)
      (run (relabelTitlesInp π inp))) :
    SpecDep V (fun out q => out.Valid C_w V inp q) (relabelRun π run inp) :=
  hrun.map fun _ _ h => valid_relabelTitlesOut_iff.mpr h

/-- The same with the account-reading bound. -/
theorem relabelRun_spec_held {C_w : ℝ} {V : Fin n → CakeValuation} (π : Fin k ≃ Fin k)
    {run : EnclosedLevelInput n K k → RWTree n (EnclosedLevelOutcome k)}
    {inp : EnclosedLevelInput n K k}
    (hrun : SpecDep V (fun out q => out.Valid C_w V (relabelTitlesInp π inp) q ∧
        OracleDenseLoop.HeldBound C_w (relabelTitlesInp π inp) out)
      (run (relabelTitlesInp π inp))) :
    SpecDep V (fun out q => out.Valid C_w V inp q ∧ OracleDenseLoop.HeldBound C_w inp out)
      (relabelRun π run inp) :=
  hrun.map fun _ _ h => ⟨valid_relabelTitlesOut_iff.mpr h.1, heldBound_relabelTitlesOut_iff.mpr h.2⟩

/-- A level-`j` runner, run on titles renamed by a permutation that may depend on the entrance,
is again a level-`j` runner. -/
noncomputable def relabelRunner {C_w : ℝ} {j : ℕ} (R : EnclosedLevelRunner C_w j)
    (perm : ∀ {n K k : ℕ}, EnclosedLevelInput n K k → Equiv.Perm (Fin k)) :
    EnclosedLevelRunner C_w j where
  run := fun inp => relabelRun (perm inp) R.run inp
  spec := fun V j₀ inp hj hinp =>
    relabelRun_spec (perm inp) (R.spec V j₀ _ (by simpa using hj) (valid_relabel hinp))

end RelabelRun

/-! ## Part 4: Runs of pieces cut in block order

A family of pieces cut consecutively from one slot, and handed to the titles in an order in which
every joint block is an interval, has one run per block. Some positions may be exceptions, whose
pieces go elsewhere: each exception splits at most one run. Further pieces add at most one run
each. This is what Appendix H.1 asks of the level's own pieces (`hPEruns` of
`denseGrantsFrag2_of_layout`), and `ownPieces_hPE` assembles it for a layout made of four such
families (bases, shell grants and two home backups per title) and further pieces at the depot. -/

section ConsecutiveRuns

variable {k : ℕ}

open IsConsecutiveShellPartition in
lemma consec_le {hk : 1 ≤ k} {X : CakeSlot} {F : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk X F) {p q : Fin k} (hpq : p < q) :
    (F p).rightEnd ≤ (F q).leftEnd := by
  have := hP.rightEnd_le_leftEnd_of_lt q.isLt (show p.val < q.val from hpq)
  simpa using this

lemma consec_disjoint {hk : 1 ≤ k} {X : CakeSlot} {F : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk X F) {p q : Fin k} (hpq : p ≠ q) :
    Disjoint (F p).toSet (F q).toSet := by
  rcases lt_or_gt_of_ne hpq with h | h
  · have := consec_le hP h
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [CakeSlot.toSet, Set.mem_Ioc] at hx hx'
    linarith [hx.2, hx'.1]
  · have := consec_le hP h
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [CakeSlot.toSet, Set.mem_Ioc] at hx hx'
    linarith [hx.1, hx'.2]

/-- The pieces at the positions `a, …, b` of a consecutive cut fill the interval from the left end
of the first to the right end of the last. -/
lemma consec_iUnion_Icc {hk : 1 ≤ k} {X : CakeSlot} {F : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk X F) (a : ℕ) :
    ∀ d (hb : a + d < k),
      (⋃ (i : Fin k) (_ : a ≤ i.val ∧ i.val ≤ a + d), (F i).toSet) =
        Set.Ioc (F ⟨a, by omega⟩).leftEnd (F ⟨a + d, hb⟩).rightEnd
  | 0, hb => by
      ext x
      simp only [Set.mem_iUnion, exists_prop, CakeSlot.toSet, Set.mem_Ioc, add_zero]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩, hx⟩
        have : i = ⟨a, by omega⟩ := Fin.ext (by show i.val = a; omega)
        subst this; exact hx
      · intro hx; exact ⟨⟨a, by omega⟩, ⟨le_rfl, le_rfl⟩, hx⟩
  | d + 1, hb => by
      have ih := consec_iUnion_Icc hP a d (by omega)
      have hadj := hP.hAdj (a + d) (by omega)
      have hmono : (F ⟨a, by omega⟩).leftEnd ≤ (F ⟨a + d, by omega⟩).rightEnd := by
        rcases Nat.eq_zero_or_pos d with h0 | hpos
        · subst h0; exact (F _).hLe
        · have := consec_le hP (p := ⟨a, by omega⟩) (q := ⟨a + d, by omega⟩)
            (show a < a + d by omega)
          linarith [(F ⟨a, by omega⟩).hLe, (F ⟨a + d, by omega⟩).hLe]
      have hsplit : (⋃ (i : Fin k) (_ : a ≤ i.val ∧ i.val ≤ a + (d + 1)), (F i).toSet) =
          (⋃ (i : Fin k) (_ : a ≤ i.val ∧ i.val ≤ a + d), (F i).toSet) ∪
            (F ⟨a + d + 1, by omega⟩).toSet := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
        constructor
        · rintro ⟨i, ⟨h1, h2⟩, hx⟩
          by_cases hi : i.val ≤ a + d
          · exact Or.inl ⟨i, ⟨h1, hi⟩, hx⟩
          · have : i = ⟨a + d + 1, by omega⟩ := Fin.ext (by simp; omega)
            subst this; exact Or.inr hx
        · rintro (⟨i, ⟨h1, h2⟩, hx⟩ | hx)
          · exact ⟨i, ⟨h1, by omega⟩, hx⟩
          · exact ⟨⟨a + d + 1, hb⟩, ⟨by show a ≤ a + d + 1; omega,
              by show a + d + 1 ≤ a + (d + 1); omega⟩, hx⟩
      have hF : (F ⟨a + d + 1, by omega⟩).toSet =
          Set.Ioc (F ⟨a + d, by omega⟩).rightEnd (F ⟨a + d + 1, by omega⟩).rightEnd := by
        unfold CakeSlot.toSet
        rw [← hadj]
      have h2 : (F ⟨a + d, by omega⟩).rightEnd ≤ (F ⟨a + d + 1, by omega⟩).rightEnd := by
        rw [hadj]; exact (F _).hLe
      have e : (⟨a + (d + 1), hb⟩ : Fin k) = ⟨a + d + 1, by omega⟩ := rfl
      rw [hsplit, ih, hF, Set.Ioc_union_Ioc_eq_Ioc hmono h2, e]

/-- The positions of a block of a contiguous block map form an interval. -/
lemma contig_block_interval {β : Type*} [DecidableEq β] {f : Fin k → β} (hc : ContigBlk f)
    {b : β} (hb : ∃ p, f p = b) :
    ∃ lo hi : Fin k, lo ≤ hi ∧ ∀ p, f p = b ↔ lo ≤ p ∧ p ≤ hi := by
  classical
  have hne : (Finset.univ.filter fun p => f p = b).Nonempty := by
    obtain ⟨p, hp⟩ := hb; exact ⟨p, by simp [hp]⟩
  set lo := (Finset.univ.filter fun p => f p = b).min' hne
  set hi := (Finset.univ.filter fun p => f p = b).max' hne
  have hlo : f lo = b := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hhi : f hi = b := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  refine ⟨lo, hi, Finset.min'_le_max' _ hne, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · have hmem : p ∈ Finset.univ.filter fun p => f p = b := by simp [hp]
    exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩
  · have := hc lo p hi hp.1 hp.2 (hlo.trans hhi.symm)
    rw [← this, hlo]

/-- **One block, with exceptions.** The pieces of a consecutive cut at the positions of one
interval block, other than the exceptions `E`, have at most `1 + |E ∩ block|` runs. -/
theorem runCount_block_le {hk : 1 ≤ k} {X : CakeSlot} {F : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk X F) {β : Type*} [DecidableEq β] {f : Fin k → β}
    (hc : ContigBlk f) (b : β) (hb : ∃ p, f p = b) (E : Finset (Fin k)) :
    runCount (⋃ (p : Fin k) (_ : f p = b ∧ p ∉ E), (F p).toSet) ≤
      1 + (E.filter fun p => f p = b).card := by
  classical
  obtain ⟨lo, hi, hlohi, hblk⟩ := contig_block_interval hc hb
  -- the whole block is one slot `J`
  have hJl : 0 ≤ (F lo).leftEnd := (F lo).hLeft
  have hJr : (F hi).rightEnd ≤ 1 := (F hi).hRight
  have hJle : (F lo).leftEnd ≤ (F hi).rightEnd := by
    rcases eq_or_lt_of_le hlohi with h | h
    · rw [h]; exact (F hi).hLe
    · have := consec_le hP h
      linarith [(F lo).hLe, (F hi).hLe]
  let J : CakeSlot := ⟨(F lo).leftEnd, (F hi).rightEnd, hJl, hJle, hJr⟩
  have hJset : J.toSet = ⋃ (p : Fin k) (_ : f p = b), (F p).toSet := by
    have h := consec_iUnion_Icc hP lo.val (hi.val - lo.val) (by omega)
    have e1 : (⟨lo.val, by omega⟩ : Fin k) = lo := Fin.ext rfl
    have e2 : (⟨lo.val + (hi.val - lo.val), by omega⟩ : Fin k) = hi := Fin.ext (by
      simp only; have : lo.val ≤ hi.val := hlohi; omega)
    rw [e1, e2] at h
    show Set.Ioc (F lo).leftEnd (F hi).rightEnd = _
    rw [← h]
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, hx⟩
      refine ⟨i, (hblk i).mpr ⟨?_, ?_⟩, hx⟩
      · exact Fin.le_def.mpr h1
      · exact Fin.le_def.mpr (by have : lo.val ≤ hi.val := hlohi; omega)
    · rintro ⟨i, hi', hx⟩
      obtain ⟨h1, h2⟩ := (hblk i).mp hi'
      exact ⟨i, ⟨Fin.le_def.mp h1, by have := Fin.le_def.mp h2; omega⟩, hx⟩
  -- the exceptions inside the block
  let Ys : List CakeSlot := ((E.filter fun p => f p = b).toList).map F
  have hYs : TK.slotListSet Ys = ⋃ (p : Fin k) (_ : f p = b ∧ p ∈ E), (F p).toSet := by
    ext x
    simp only [Ys, TK.slotListSet, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨S, ⟨p, ⟨hpE, hpb⟩, rfl⟩, hx⟩; exact ⟨p, ⟨hpb, hpE⟩, hx⟩
    · rintro ⟨p, ⟨hpb, hpE⟩, hx⟩; exact ⟨F p, ⟨p, ⟨hpE, hpb⟩, rfl⟩, hx⟩
  have hset : TK.slotListSet (OracleDenseC2Prelim.subtractAll [J] Ys) =
      ⋃ (p : Fin k) (_ : f p = b ∧ p ∉ E), (F p).toSet := by
    rw [OracleDenseC2Prelim.subtractAll_set, TK.slotListSet_singleton, hJset, hYs]
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · rintro ⟨⟨p, hpb, hx⟩, hno⟩
      refine ⟨p, ⟨hpb, fun hpE => hno p ⟨hpb, hpE⟩ hx⟩, hx⟩
    · rintro ⟨p, ⟨hpb, hpE⟩, hx⟩
      refine ⟨⟨p, hpb, hx⟩, fun q ⟨hqb, hqE⟩ hxq => ?_⟩
      have hpq : p ≠ q := fun h => hpE (h ▸ hqE)
      exact Set.disjoint_left.mp (consec_disjoint hP hpq) hx hxq
  have hpw : OracleDenseC2Prelim.PW (OracleDenseC2Prelim.subtractAll [J] Ys) :=
    OracleDenseC2Prelim.subtractAll_pw (List.pairwise_singleton _ _) Ys
  have hlen := OracleDenseC2Prelim.subtractAll_length (List.pairwise_singleton _ J) Ys
  have hYlen : Ys.length = (E.filter fun p => f p = b).card := by simp [Ys]
  have h1 := runCount_le hpw hset
  rw [List.length_singleton, hYlen] at hlen
  omega

/-- A family of pieces cut consecutively and handed out in position order `pos`, skipping the
exceptions `E`. -/
noncomputable def famGrants (F : Fin k → CakeSlot) (pos : Fin k ≃ Fin k) (E : Finset (Fin k)) :
    Fin k → List CakeSlot :=
  fun t => if pos t ∈ E then [] else [F (pos t)]

lemma famGrants_length_le (F : Fin k → CakeSlot) (pos : Fin k ≃ Fin k) (E : Finset (Fin k))
    (t : Fin k) : (famGrants F pos E t).length ≤ 1 := by
  unfold famGrants; split_ifs <;> simp

/-- **Runs of one family.** If the blocks are intervals in position order, the family has at
most one run per block plus one per exception. -/
theorem blockRuns_famGrants_le {hk : 1 ≤ k} {X : CakeSlot} {F : Fin k → CakeSlot}
    (hP : IsConsecutiveShellPartition hk X F) {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (pos : Fin k ≃ Fin k) (hc : ContigBlk (blk ∘ pos.symm)) (E : Finset (Fin k)) :
    blockRuns blk (famGrants F pos E) ≤ (Finset.univ.image blk).card + E.card := by
  classical
  unfold blockRuns
  have hU : ∀ b, grantUnion (famGrants F pos E) (Finset.univ.filter fun l => blk l = b) =
      ⋃ (p : Fin k) (_ : (blk ∘ pos.symm) p = b ∧ p ∉ E), (F p).toSet := by
    intro b
    ext x
    simp only [mem_grantUnion, Finset.mem_filter, Finset.mem_univ, true_and, famGrants,
      Set.mem_iUnion, exists_prop, Function.comp_apply]
    constructor
    · rintro ⟨l, hl, hx⟩
      split_ifs at hx with hE
      · simp at hx
      · rw [TK.slotListSet_singleton] at hx
        exact ⟨pos l, ⟨by simpa using hl, hE⟩, hx⟩
    · rintro ⟨p, ⟨hpb, hpE⟩, hx⟩
      refine ⟨pos.symm p, hpb, ?_⟩
      simp only [Equiv.apply_symm_apply, hpE, ↓reduceIte, TK.slotListSet_singleton]
      exact hx
  calc ∑ b ∈ Finset.univ.image blk,
        runCount (grantUnion (famGrants F pos E) (Finset.univ.filter fun l => blk l = b))
      ≤ ∑ b ∈ Finset.univ.image blk, (1 + (E.filter fun p => (blk ∘ pos.symm) p = b).card) := by
        refine Finset.sum_le_sum fun b hb => ?_
        rw [hU]
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hb
        exact runCount_block_le hP hc _ ⟨pos t, by simp⟩ E
    _ = (Finset.univ.image blk).card +
          ∑ b ∈ Finset.univ.image blk, (E.filter fun p => (blk ∘ pos.symm) p = b).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ (Finset.univ.image blk).card + E.card := by
        refine Nat.add_le_add_left ?_ _
        rw [← Finset.card_biUnion]
        · exact Finset.card_le_card fun p hp => by
            simp only [Finset.mem_biUnion, Finset.mem_filter] at hp
            obtain ⟨b, -, hpE, -⟩ := hp; exact hpE
        · intro b₁ _ b₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)

/-- Pieces counted one by one: the runs are at most the number of pieces. -/
theorem blockRuns_le_length {β : Type*} [DecidableEq β] (blk : Fin k → β)
    {g : Fin k → List CakeSlot} (hg : GrantsPW g) : blockRuns blk g ≤ ∑ t, (g t).length := by
  classical
  unfold blockRuns
  calc ∑ b ∈ Finset.univ.image blk, runCount (grantUnion g (Finset.univ.filter fun l => blk l = b))
      ≤ ∑ b ∈ Finset.univ.image blk, ∑ l ∈ Finset.univ.filter (fun l => blk l = b), (g l).length :=
        Finset.sum_le_sum fun b _ => (runCount_grantUnion hg _).1
    _ = ∑ t, (g t).length := by
        rw [Finset.sum_fiberwise_of_maps_to (g := blk) (fun t _ => Finset.mem_image_of_mem _
          (Finset.mem_univ t))]

/-- Runs are subadditive over a split of every title's pieces. -/
theorem blockRuns_append_le {β : Type*} [DecidableEq β] (blk : Fin k → β)
    {g₁ g₂ : Fin k → List CakeSlot} (h : GrantsPW fun l => g₁ l ++ g₂ l) :
    blockRuns blk (fun l => g₁ l ++ g₂ l) ≤ blockRuns blk g₁ + blockRuns blk g₂ := by
  obtain ⟨h1, h2, h3⟩ := h.split
  exact blockRuns_le_of_union blk (fun l => TK.slotListSet_append _ _) h1 h2 h3

/-- Runs depend only on what each title holds. -/
theorem blockRuns_perm {β : Type*} [DecidableEq β] (blk : Fin k → β)
    {g g' : Fin k → List CakeSlot} (hp : ∀ l, (g l).Perm (g' l)) :
    blockRuns blk g = blockRuns blk g' := by
  refine blockRuns_congr blk fun b => ?_
  ext x
  simp only [mem_grantUnion]
  constructor
  · rintro ⟨l, hl, hx⟩; exact ⟨l, hl, by rwa [← OracleDenseAuditG3.slotListSet_perm (hp l)]⟩
  · rintro ⟨l, hl, hx⟩; exact ⟨l, hl, by rwa [OracleDenseAuditG3.slotListSet_perm (hp l)]⟩

end ConsecutiveRuns

/-! ### The level's own pieces satisfy the hypotheses of `denseGrantsFrag2_of_layout` -/

section OwnPieces

variable {k : ℕ}

/-- **The shape of a block-ordered layout.** Four families of pieces cut consecutively (the
bases, the shell grants and the two home backups of every title), each handed out in an order in
which the joint blocks are intervals, with exceptions `E i`, and further pieces `X` (the depot's
whole slots, arms and leftover, and the pieces of the exceptions). -/
structure BlockShape {β : Type*} [DecidableEq β] (blk : Fin k → β) where
  hk : 1 ≤ k
  slab : Fin 4 → CakeSlot
  F : Fin 4 → Fin k → CakeSlot
  pos : Fin 4 → Fin k ≃ Fin k
  E : Fin 4 → Finset (Fin k)
  X : Fin k → List CakeSlot
  consec : ∀ i, IsConsecutiveShellPartition hk (slab i) (F i)
  contig : ∀ i, ContigBlk (blk ∘ (pos i).symm)

namespace BlockShape

variable {β : Type*} [DecidableEq β] {blk : Fin k → β}

/-- What title `t` holds in the shape. -/
noncomputable def pieces (S : BlockShape blk) (t : Fin k) : List CakeSlot :=
  famGrants (S.F 0) (S.pos 0) (S.E 0) t ++ (famGrants (S.F 1) (S.pos 1) (S.E 1) t ++
    (famGrants (S.F 2) (S.pos 2) (S.E 2) t ++ (famGrants (S.F 3) (S.pos 3) (S.E 3) t ++ S.X t)))

lemma pieces_length (S : BlockShape blk) (t : Fin k) : (S.pieces t).length ≤ 4 + (S.X t).length := by
  unfold pieces
  simp only [List.length_append]
  have := famGrants_length_le (S.F 0) (S.pos 0) (S.E 0) t
  have := famGrants_length_le (S.F 1) (S.pos 1) (S.E 1) t
  have := famGrants_length_le (S.F 2) (S.pos 2) (S.E 2) t
  have := famGrants_length_le (S.F 3) (S.pos 3) (S.E 3) t
  omega

/-- **Runs of a block-ordered layout:** four runs per block, plus one per exception and per
further piece. -/
theorem blockRuns_pieces_le (S : BlockShape blk) (hpw : GrantsPW S.pieces) :
    blockRuns blk S.pieces ≤ 4 * (Finset.univ.image blk).card +
      ((S.E 0).card + (S.E 1).card + (S.E 2).card + (S.E 3).card) + ∑ t, (S.X t).length := by
  have hpw1 := hpw
  unfold pieces at hpw1 ⊢
  have e0 := blockRuns_append_le blk hpw1
  obtain ⟨-, hpw2, -⟩ := hpw1.split
  have e1 := blockRuns_append_le blk hpw2
  obtain ⟨-, hpw3, -⟩ := hpw2.split
  have e2 := blockRuns_append_le blk hpw3
  obtain ⟨-, hpw4, -⟩ := hpw3.split
  have e3 := blockRuns_append_le blk hpw4
  obtain ⟨-, hpw5, -⟩ := hpw4.split
  have f0 := blockRuns_famGrants_le (S.consec 0) blk (S.pos 0) (S.contig 0) (S.E 0)
  have f1 := blockRuns_famGrants_le (S.consec 1) blk (S.pos 1) (S.contig 1) (S.E 1)
  have f2 := blockRuns_famGrants_le (S.consec 2) blk (S.pos 2) (S.contig 2) (S.E 2)
  have f3 := blockRuns_famGrants_le (S.consec 3) blk (S.pos 3) (S.contig 3) (S.E 3)
  have fx := blockRuns_le_length blk hpw5
  omega

end BlockShape

/-- **The level's own pieces meet `hPE` of `denseGrantsFrag2_of_layout`.** If the pieces `pl` and
`ex` that level `j` gives each title are, up to order, those of a block-ordered layout whose joint
partition has at most `B_*` blocks, and the exceptions and further pieces number at most
`ownX K j = 2000 m + 500`, then each title holds at most `16` ordinary pieces plus its further
pieces, and the runs over the joint blocks are at most `16 (B_* + 1) + ownX K j`. -/
theorem ownPieces_hPE {K j : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β}
    (hB : (Finset.univ.image blk).card ≤ Bmax K) (S : BlockShape blk) (hpw : GrantsPW S.pieces)
    (pl ex : Fin k → List CakeSlot) (hperm : ∀ t, (pl t ++ ex t).Perm (S.pieces t))
    (hbudget : (S.E 0).card + (S.E 1).card + (S.E 2).card + (S.E 3).card +
      ∑ t, (S.X t).length ≤ ownX K j) :
    ∃ eo : Fin k → ℕ, (∀ l, (pl l).length + (ex l).length ≤ P0 + eo l) ∧
      ∑ l, eo l ≤ ownX K j ∧ blockRuns blk (fun l => pl l ++ ex l) ≤ ownRuns K j := by
  refine ⟨fun t => (S.X t).length, fun l => ?_, ?_, ?_⟩
  · show (pl l).length + (ex l).length ≤ P0 + (S.X l).length
    have h1 := (hperm l).length_eq
    rw [List.length_append] at h1
    have h2 := S.pieces_length l
    unfold P0; omega
  · have : ∑ t, (S.X t).length ≤ (S.E 0).card + (S.E 1).card + (S.E 2).card + (S.E 3).card +
        ∑ t, (S.X t).length := Nat.le_add_left _ _
    exact this.trans hbudget
  · rw [blockRuns_perm blk hperm]
    have h := S.blockRuns_pieces_le hpw
    unfold ownRuns
    have hB4 : 4 * (Finset.univ.image blk).card ≤ 16 * (Bmax K + 1) := by
      have := Nat.mul_le_mul_left 4 hB
      generalize Bmax K = B at this ⊢
      omega
    generalize Bmax K = B at hB4 ⊢
    generalize ownX K j = x at hbudget ⊢
    omega

end OwnPieces

/-! ## Part 5: Where the stock puts the home backups

The block-run bound of Part 4 needs the home backups of a block to be a few intervals.
`PreparedStockValid` does not record where they lie, but the construction does: Section C.2 cuts
all its full slots by one sweep of consecutive cuts (`cutConsecutiveSlots`), the panel first,
then `W_c`, then the `2 k` local backup slots, and the home backups of an unpromoted title are its
two local slots. We read this off every leaf of the tree, for every sequence of replies
(`leaves_prepareStockMemo`). In particular the two home backups of a title are adjacent, and the
pairs of consecutive titles in the stock's own title order `stockPos` are adjacent too
(`homePair_consec`). -/

section StockGeometry

open OracleDenseNarrowPay

variable {n : ℕ}

/-- Slots cut consecutively from `rem`: the first starts at the left end of `rem`, and each ends
where the next starts. -/
def SlotsAdj {M : ℕ} (rem : CakeSlot) (slots : Fin M → CakeSlot) : Prop :=
  (∀ h : 0 < M, (slots ⟨0, h⟩).leftEnd = rem.leftEnd) ∧
    ∀ p (h : p + 1 < M), (slots ⟨p, by omega⟩).rightEnd = (slots ⟨p + 1, h⟩).leftEnd

theorem leaves_cutConsecutiveSlots {Buyer : Type} (B : EntranceBank n Buyer) (r : Buyer) (F : ℝ) :
    ∀ (M : ℕ) (rem : CakeSlot) (remVal : ℝ),
      Leaves (fun res : (Fin M → CakeSlot) × CakeSlot => SlotsAdj rem res.1)
        (B.cutConsecutiveSlots r F M rem remVal)
  | 0, rem, _ => .pure ⟨fun h => absurd h (lt_irrefl 0), fun p h => absurd h (by omega)⟩
  | M + 1, rem, remVal => by
      unfold EntranceBank.cutConsecutiveSlots
      refine (Leaves.triv _).bind fun x _ => ?_
      refine (leaves_cutConsecutiveSlots B r F M _ _).map fun res hrest => ?_
      obtain ⟨rest, fin⟩ := res
      refine ⟨fun _ => rfl, fun p h => ?_⟩
      rcases p with _ | p
      · show (rem.prefixAt x).rightEnd = (rest ⟨0, by omega⟩).leftEnd
        rw [hrest.1 (by omega)]
        rfl
      · exact hrest.2 p (by omega)

/-- Memoizing a tree keeps every leaf property. -/
theorem leaves_memoizeRW {α : Type} {P : α → Prop} :
    ∀ (t : RWTree n α) (ec cc : List ((Fin n × ℝ × ℝ) × ℝ)), Leaves P t →
      Leaves P (TK.memoizeRW ec cc t)
  | .pure x, ec, cc, h => by unfold TK.memoizeRW; exact h
  | .eval i a b k, ec, cc, h => by
      cases h with
      | eval hk =>
        unfold TK.memoizeRW
        split
        · exact leaves_memoizeRW _ ec cc (hk _)
        · exact .eval fun r => leaves_memoizeRW (k r) _ cc (hk r)
  | .cut i a t k, ec, cc, h => by
      cases h with
      | cut hk =>
        unfold TK.memoizeRW
        split
        · exact leaves_memoizeRW _ ec cc (hk _)
        · exact .cut fun r => leaves_memoizeRW (k r) ec _ (hk r)

variable {Buyer Title : Type} [Fintype Buyer] [DecidableEq Buyer] [Fintype Title]
  [DecidableEq Title]

/-- Every raw transcript of the stock keeps the slots of the first sweep of cuts. -/
theorem leaves_queryStockDataTree (B : EntranceBank n Buyer) (P : StockParams Buyer Title) :
    Leaves (fun out => ∀ raw : RawStockTranscript P, out = Sum.inr raw →
        SlotsAdj B.bank raw.allSlots) (queryStockDataTree B P) := by
  unfold queryStockDataTree
  refine (leaves_cutConsecutiveSlots B P.r_ref P.F P.totalCutCount B.bank 1).bind fun res hres => ?_
  obtain ⟨allSlots, baseRemainder⟩ := res
  have key : ∀ raw : RawStockTranscript P, raw.allSlots = allSlots → SlotsAdj B.bank raw.allSlots :=
    fun raw h => h ▸ hres
  dsimp only
  refine (Leaves.triv _).bind fun _ _ => ?_
  refine (Leaves.triv _).bind fun _ _ => ?_
  refine (Leaves.triv _).bind fun _ _ => ?_
  split_ifs
  · exact .pure fun raw h => absurd h (by simp)
  · exact .pure fun raw h => absurd h (by simp)
  · exact (Leaves.triv _).map fun _ _ raw h => absurd h (by simp)
  · refine (Leaves.triv _).bind fun _ _ => ?_
    refine (Leaves.triv _).bind fun _ _ => ?_
    refine (Leaves.triv _).bind fun _ _ => ?_
    split_ifs
    · exact .pure fun raw h => absurd h (by simp)
    · refine (Leaves.triv _).bind fun _ _ => ?_
      refine (Leaves.triv _).map fun _ _ raw h => ?_
      rw [Sum.inr.injEq] at h
      exact key raw (by rw [← h])

/-- **Every stock that the memoized preparation returns comes from a raw transcript whose full
slots were cut consecutively from the working slot.** -/
theorem leaves_prepareStockMemo (B : EntranceBank n Buyer) (P : StockParams Buyer Title) :
    Leaves (fun out => ∀ S : PreparedStock P, out = Sum.inr S →
        ∃ raw : RawStockTranscript P, S = assemblePreparedStock raw ∧ SlotsAdj B.bank raw.allSlots)
      (TK.prepareStockMemo B P) := by
  unfold TK.prepareStockMemo
  refine leaves_memoizeRW _ _ _ ?_
  unfold prepareStockTree
  refine (leaves_queryStockDataTree B P).map fun out hout S hS => ?_
  cases out with
  | inl W => simp at hS
  | inr raw =>
      simp only [Sum.map_inr, Sum.inr.injEq] at hS
      exact ⟨raw, hS.symm, hout raw rfl⟩

/-- The same as a specification: the stock preparation is valid, and its stock comes from
consecutive cuts. -/
theorem prepareStockMemo_spec_geom (B : EntranceBank n Buyer) {V : Fin n → CakeValuation}
    (hV : B.ValidFor V) (P : StockParams Buyer Title) :
    RWTree.Spec V
      (fun out => (match out with
        | Sum.inl W => DiscrepantSlotValid B V P W
        | Sum.inr S => PreparedStockValid B V P S) ∧
        ∀ S : PreparedStock P, out = Sum.inr S →
          ∃ raw : RawStockTranscript P, S = assemblePreparedStock raw ∧ SlotsAdj B.bank raw.allSlots)
      (4000 * P.k * P.m +
        6 * (∑ j : Title, ((P.G.readers j).image B.buyerIdx).card) +
        6 * P.k * ((P.G.readers P.d_dep).image B.buyerIdx).card)
      (TK.prepareStockMemo B P) :=
  spec_and_leaves (TK.prepareStockMemo_spec B hV P) (leaves_prepareStockMemo B P)

/-! ### The home backups of a title in the stock's order -/

/-- The position of a title in the stock's own order of titles. -/
noncomputable def stockPos (P : StockParams Buyer Title) : Title ≃ Fin P.k :=
  Fintype.equivFinOfCardEq P.hCardTitle

lemma localIdx_val (P : StockParams Buyer Title) (t : Title) (b : Fin 2) :
    (P.localIdxEquiv.symm (t, b)).val = b.val + 2 * (stockPos P t).val := by
  simp [StockParams.localIdxEquiv, finProdFinEquiv, stockPos]

/-- The raw local slot of a title's backup `b` in the assembled stock. -/
lemma rawLocalBackup_eq {P : StockParams Buyer Title} (raw : RawStockTranscript P)
    (jb : Title × Fin 2) :
    (assemblePreparedStock raw).rawLocalBackup jb = raw.localSlot (P.localIdxEquiv.symm jb) := rfl

/-- Consecutive local slots are adjacent. -/
lemma localSlot_adj {P : StockParams Buyer Title} {raw : RawStockTranscript P} {bank : CakeSlot}
    (h : SlotsAdj bank raw.allSlots) (l : ℕ) (hl : l + 1 < 2 * P.k) :
    (raw.localSlot ⟨l, by omega⟩).rightEnd = (raw.localSlot ⟨l + 1, hl⟩).leftEnd := by
  unfold RawStockTranscript.localSlot
  have := h.2 (P.panelSize + 1 + l) (by unfold StockParams.totalCutCount; omega)
  simpa [Nat.add_assoc] using this

/-- **The two home backups of an unpromoted title are adjacent**, the first ending where the
second starts. -/
theorem rawLocal_pair_adj {P : StockParams Buyer Title} {raw : RawStockTranscript P}
    {bank : CakeSlot} (h : SlotsAdj bank raw.allSlots) (t : Title) :
    ((assemblePreparedStock raw).rawLocalBackup (t, 0)).rightEnd =
      ((assemblePreparedStock raw).rawLocalBackup (t, 1)).leftEnd := by
  rw [rawLocalBackup_eq, rawLocalBackup_eq]
  have h0 := localIdx_val P t 0
  have h1 := localIdx_val P t 1
  have hlt := (P.localIdxEquiv.symm (t, 1)).isLt
  have e0 : P.localIdxEquiv.symm (t, 0) = ⟨2 * (stockPos P t).val, by omega⟩ :=
    Fin.ext (by rw [h0]; simp)
  have e1 : P.localIdxEquiv.symm (t, 1) = ⟨2 * (stockPos P t).val + 1, by omega⟩ :=
    Fin.ext (by rw [h1]; simp; ring)
  rw [e0, e1]
  exact localSlot_adj h _ (by omega)

/-- **Titles that follow each other in the stock's order have adjacent backup pairs.** -/
theorem rawLocal_next_adj {P : StockParams Buyer Title} {raw : RawStockTranscript P}
    {bank : CakeSlot} (h : SlotsAdj bank raw.allSlots) (t t' : Title)
    (htt : (stockPos P t').val = (stockPos P t).val + 1) :
    ((assemblePreparedStock raw).rawLocalBackup (t, 1)).rightEnd =
      ((assemblePreparedStock raw).rawLocalBackup (t', 0)).leftEnd := by
  rw [rawLocalBackup_eq, rawLocalBackup_eq]
  have h1 := localIdx_val P t 1
  have h0 := localIdx_val P t' 0
  have hlt := (P.localIdxEquiv.symm (t', 0)).isLt
  have e1 : P.localIdxEquiv.symm (t, 1) = ⟨2 * (stockPos P t).val + 1, by omega⟩ :=
    Fin.ext (by rw [h1]; simp; ring)
  have e0 : P.localIdxEquiv.symm (t', 0) = ⟨2 * (stockPos P t).val + 1 + 1, by omega⟩ :=
    Fin.ext (by rw [h0, htt]; simp; ring)
  rw [e1, e0]
  exact localSlot_adj h _ (by omega)

end StockGeometry

/-! ## Part 6: What the preliminary stage of Section C.2 also guarantees

`OracleDenseC2Prelim.runDenseC2Prelim_spec` proves the stage's interface. Three further facts that
the later stages need are true of every run, and we prove them here without repeating that proof.
* The shell grants of a ready hand-off are worth exactly `F / k` of the slot to the reference
  buyer (`F5Base.shell_ref`).
* Every early division is the pruning exit on an entry account, whose held chart has at most two
  slots, so `acct.E.length ≤ divSlotCap K j` always holds.
* The children of a ready hand-off are the children of `OracleDensePrelim.childInput` with new
  tables, so the class-size invariant and `ActivePublicNotRetained` pass to them.

The first fact is semantic. We obtain it by refining the stage's specification at the two shell
cuts (`specDep_bind_refine`); the other two are facts about every leaf of the tree. -/

section SpecTools

open OracleDenseNarrowPay

variable {n : ℕ} {V : Fin n → CakeValuation}

/-- A specification and a leaf property of the same tree combine. -/
theorem specDep_and_leaves {α : Type} {post : α → ℕ → Prop} {Q : α → Prop} {t : RWTree n α}
    (hs : SpecDep V post t) (hl : Leaves Q t) : SpecDep V (fun x m => post x m ∧ Q x) t := by
  induction hs with
  | pure hp =>
    cases hl with
    | pure hq => exact .pure ⟨hp, hq⟩
  | eval ha0 hab hb1 _ ih =>
    cases hl with
    | eval hk => exact .eval ha0 hab hb1 (ih (hk _))
  | cut ha0 ha1 ht0 ht1 _ ih =>
    cases hl with
    | cut hk => exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (hk b)

/-- **Refining a specification of a bind.** If `t.bind f` meets `p`, and `t` meets `q`, then a
proof that turns `p` into `P'` on each continuation `f x` with `q x` turns the whole
specification into `P'`. -/
theorem specDep_bind_refine {α β : Type} {t : RWTree n α} {f : α → RWTree n β}
    {q : α → ℕ → Prop} (ht : SpecDep V q t) :
    ∀ {p P' : β → ℕ → Prop}, SpecDep V p (t.bind f) →
      (∀ x m₁, q x m₁ → SpecDep V (fun y m₂ => p y (m₁ + m₂)) (f x) →
        SpecDep V (fun y m₂ => P' y (m₁ + m₂)) (f x)) →
      SpecDep V P' (t.bind f) := by
  induction ht with
  | @pure post x hq =>
      intro p P' hb hf
      have h := hf x 0 hq (hb.mono fun y m h => by simpa using h)
      exact h.mono fun y m h => by simpa using h
  | @eval post i a b k ha0 hab hb1 _ ih =>
      intro p P' hb hf
      simp only [RWTree.bind] at hb ⊢
      cases hb with
      | eval _ _ _ hk =>
        refine .eval ha0 hab hb1 (ih (p := fun y m => p y (m + 1)) (P' := fun y m => P' y (m + 1))
          hk fun x m₁ hq hspec => ?_)
        have h := hf x (m₁ + 1) hq (hspec.mono fun y m h => by
          rwa [show m₁ + 1 + m = m₁ + m + 1 by omega])
        exact h.mono fun y m h => by rwa [show m₁ + 1 + m = m₁ + m + 1 by omega] at h
  | @cut post i a t₀ k ha0 ha1 ht0 ht1 _ ih =>
      intro p P' hb hf
      simp only [RWTree.bind] at hb ⊢
      cases hb with
      | cut _ _ _ _ hk =>
        refine .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 =>
          ih b h1 h2 h3 (p := fun y m => p y (m + 1)) (P' := fun y m => P' y (m + 1))
            (hk b h1 h2 h3) fun x m₁ hq hspec => ?_
        have h := hf x (m₁ + 1) hq (hspec.mono fun y m h => by
          rwa [show m₁ + 1 + m = m₁ + m + 1 by omega])
        exact h.mono fun y m h => by rwa [show m₁ + 1 + m = m₁ + m + 1 by omega] at h

/-- The first part of a valid bind asks only valid queries. -/
theorem specDep_of_bind_left {α β : Type} {f : α → RWTree n β} :
    ∀ (t : RWTree n α) {p : β → ℕ → Prop}, SpecDep V p (t.bind f) →
      SpecDep V (fun _ _ => True) t
  | .pure _, _, _ => .pure trivial
  | .eval i a b k, p, hb => by
      simp only [RWTree.bind] at hb
      cases hb with
      | eval ha0 hab hb1 hk =>
        exact .eval ha0 hab hb1 ((specDep_of_bind_left (k _) hk).mono fun _ _ _ => trivial)
  | .cut i a t₀ k, p, hb => by
      simp only [RWTree.bind] at hb
      cases hb with
      | cut ha0 ha1 ht0 ht1 hk =>
        exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 =>
          ((specDep_of_bind_left (k b) (hk b h1 h2 h3)).mono fun _ _ _ => trivial)

/-- Refine a bind whose first part carries no information. -/
theorem specDep_bind_refine_triv {α β : Type} {t : RWTree n α} {f : α → RWTree n β}
    {p P' : β → ℕ → Prop} (hb : SpecDep V p (t.bind f))
    (hf : ∀ x m₁, SpecDep V (fun y m₂ => p y (m₁ + m₂)) (f x) →
      SpecDep V (fun y m₂ => P' y (m₁ + m₂)) (f x)) : SpecDep V P' (t.bind f) :=
  specDep_bind_refine (specDep_of_bind_left t hb) hb fun x m₁ _ h => hf x m₁ h

end SpecTools

section C2Facts

open OracleDenseNarrowPay OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
  OracleDenseC2Prelim

variable {n K k : ℕ}

/-- The structural facts of an outcome of the stage. -/
def C2Struct (inp : EnclosedLevelInput n K k) : C2Outcome n K k → Prop
  | .ready r => ∀ a, ∃ (sv : Fin k → ℝ) (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (p : Fin k → ℝ)
      (Wa : CakeSlot) (vWa : ℝ) (A' : Fin k → Fin k → ℝ) (c' : Fin k → ℝ),
      (r.st.layout a).child = withTable (childInput inp sv A M p Wa vWa) A' c'
  | .done out => ∀ acct kind, out = .earlyDivision acct kind → acct.E.length ≤ 2

/-- The shell grants of a ready hand-off are worth `F / k` of the slot to the reference buyer. -/
def C2ShellRef (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    C2Outcome n K k → Prop
  | .ready r => ∀ a l, (V (refBuyer inp)).val (r.sg a l).toSet = Fm k / k * inp.vW
  | .done _ => True

variable (inp : EnclosedLevelInput n K k)

lemma leaves_payTree (sv : Fin k → ℝ) :
    Leaves (fun out : EnclosedLevelOutcome k => ∀ acct kind, out ≠ .earlyDivision acct kind)
      (payTree inp sv) := by
  unfold payTree
  refine (Leaves.triv _).bind fun _ _ => ?_
  refine (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | some t => exact .pure fun acct kind h => by cases h
  | none => exact (Leaves.triv _).map fun _ _ acct kind h => by cases h

lemma leaves_afterTestsC2 (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (depT : List (CakeSlot × ℝ))
    (vWs : Fin 2 → ℝ) :
    Leaves (fun out => C2Struct inp out ∧ ∀ r, out = .ready r → r.sg = sg)
      (afterTestsC2 inp hk sv S fg zc sg base depT vWs) := by
  unfold afterTestsC2
  dsimp only
  split_ifs
  · refine .pure ⟨fun acct kind h => ?_, fun r h => by cases h⟩
    cases h
    simp only [FullPrelimState.entryAccount, List.length_map, List.length_cons, mkFullC2,
      mkStateC2]
    split_ifs <;> simp
  · refine (Leaves.triv _).bind fun R0 _ => ?_
    refine (Leaves.triv _).map fun R1 _ => ⟨fun a => ?_, fun r h => by cases h; rfl⟩
    exact ⟨sv, normTable inp sv, optMatch inp (normTable inp sv), subs inp sv, _, _, _, _, rfl⟩

lemma leaves_layoutRest (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) (sg0 sg1 : Fin k → CakeSlot) :
    Leaves (fun out => C2Struct inp out ∧ ∀ r, out = .ready r → r.sg = ordSg inp hk sg0 sg1)
      ((readTagged (refBuyer inp) inp.vW (depSlots S inp.W_slot)).bind fun depT =>
        (TK.cutConsecutiveSubslots (refBuyer inp) k hk (atom S .baseR)
          (fun t => βF inp hk (subs inp sv) depT t * inp.vW)).bind fun base =>
        (runTests inp (layTests inp (mkLay inp hk S (ordSg inp hk sg0 sg1) base (subs inp sv)
          depT))).bind fun res =>
        match res with
        | some τ => .pure (.done (.discrepancy τ.slot τ.row inp.r_ref))
        | none =>
            (readVW2 inp (atom S (.sp 0)) (atom S (.sp 1))).bind fun vWs =>
              afterTestsC2 inp hk sv S fg zc (ordSg inp hk sg0 sg1) base depT vWs) := by
  refine (Leaves.triv _).bind fun depT _ => ?_
  refine (Leaves.triv _).bind fun base _ => ?_
  refine (Leaves.triv _).bind fun res _ => ?_
  cases res with
  | some τ => exact .pure ⟨fun acct kind h => (by cases h), fun r h => (by cases h)⟩
  | none =>
      exact (Leaves.triv _).bind fun vWs _ => leaves_afterTestsC2 inp hk sv S fg zc _ _ _ vWs

lemma leaves_layoutStage (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k))) :
    Leaves (C2Struct inp) (layoutStage inp hk sv S fg zc) := by
  unfold layoutStage
  refine (Leaves.triv _).bind fun sg0 _ => ?_
  refine (Leaves.triv _).bind fun sg1 _ => ?_
  exact (leaves_layoutRest inp hk sv S fg zc sg0 sg1).mono fun _ h => h.1

/-- **Every outcome of the stage has the structural facts.** -/
theorem leaves_runDenseC2Prelim : Leaves (C2Struct inp) (runDenseC2Prelim inp) := by
  classical
  unfold runDenseC2Prelim
  split_ifs with hk
  · refine (Leaves.triv _).bind fun sv _ => ?_
    split_ifs
    · unfold stockStage
      refine (Leaves.triv _).bind fun out _ => ?_
      cases out with
      | inl Wd => dsimp only; exact .pure fun acct kind h => by cases h
      | inr S =>
          dsimp only
          unfold reserveStage
          split_ifs
          · exact .pure fun acct kind h => by cases h
          · refine (Leaves.triv _).bind fun _ _ => ?_
            refine (Leaves.triv _).bind fun _ _ => ?_
            exact leaves_layoutStage inp hk sv S _ _
    · exact (leaves_payTree inp sv).map fun out hout acct kind h => by
        cases h; exact absurd rfl (hout acct kind)
  · exact .pure fun acct kind h => by cases h

end C2Facts

section C2Shell

open OracleDenseNarrowPay OracleDensePrelim OracleDensePrelimFull OracleDenseStockPrelim
  OracleDenseC2Prelim

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- Leaves whose outcomes are all `.done` meet the shell predicate. -/
lemma leaves_shell_done {t : RWTree n (EnclosedLevelOutcome k)} :
    Leaves (C2ShellRef V inp) (t.map C2Outcome.done) :=
  (Leaves.triv _).map fun _ _ => trivial

/-- **The shell grants are worth `F / k` of the slot.** Any specification of the stage can be
strengthened by the shell values of its ready hand-offs. -/
theorem runDenseC2Prelim_shell (hinp : inp.Valid j₀ V) {p : C2Outcome n K k → ℕ → Prop}
    (h : SpecDep V p (runDenseC2Prelim inp)) :
    SpecDep V (fun out q => p out q ∧ C2ShellRef V inp out) (runDenseC2Prelim inp) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  unfold runDenseC2Prelim at h ⊢
  rw [dite_eq_left hk1] at h ⊢
  refine specDep_bind_refine (readW_spec V inp) h fun sv m₁ ⟨hsv, _⟩ hsp => ?_
  split_ifs at hsp ⊢ with hfit
  · unfold stockStage at hsp ⊢
    have hpos := sv_pos hinp hsv
    refine specDep_bind_refine (SpecDep.of_spec (TK.prepareStockMemo_spec (c2Bank inp sv)
      (c2Bank_valid hsv hpos) (stockP inp hk1))) hsp fun out m₂ ⟨hout, _⟩ hsp2 => ?_
    cases out with
    | inl Wd =>
        dsimp only at hsp2 ⊢
        exact specDep_and_leaves hsp2 (.pure trivial)
    | inr S =>
        dsimp only at hsp2 hout ⊢
        unfold reserveStage at hsp2 ⊢
        split_ifs at hsp2 ⊢ with hx
        · exact specDep_and_leaves hsp2 (.pure trivial)
        · refine specDep_bind_refine_triv hsp2 fun fgC m₃ hsp3 => ?_
          refine specDep_bind_refine_triv hsp3 fun zc m₄ hsp4 => ?_
          unfold layoutStage at hsp4 ⊢
          have hvW0 := hinp.vW_pos
          have hshell0 : ∀ _t : Fin k, 0 ≤ Fm k / k * inp.vW := fun _ =>
            mul_nonneg (div_nonneg (Fm_pos hk1).le (Nat.cast_nonneg k)) hvW0.le
          refine specDep_bind_refine (cut_spec V inp k hk1 (atom S (.sp 4))
            (fun _ => Fm k / k * inp.vW) hshell0 (by
              rw [sum_shell hk1]; exact (sp_ref hinp hsv hk1 hout 4).symm)) hsp4
            fun sg0 m₅ ⟨⟨_, _, h0V⟩, _⟩ hsp5 => ?_
          refine specDep_bind_refine (cut_spec V inp k hk1 (atom S (.sp 5))
            (fun _ => Fm k / k * inp.vW) hshell0 (by
              rw [sum_shell hk1]; exact (sp_ref hinp hsv hk1 hout 5).symm)) hsp5
            fun sg1 m₆ ⟨⟨_, _, h1V⟩, _⟩ hsp6 => ?_
          refine (specDep_and_leaves hsp6 (leaves_layoutRest inp hk1 sv S _ zc sg0 sg1)).mono
            fun out m h => ⟨h.1, ?_⟩
          cases out with
          | done _ => trivial
          | ready r =>
              intro a l
              rw [h.2.2 r rfl]
              unfold ordSg
              fin_cases a
              · exact h0V _
              · exact h1V _
  · exact specDep_and_leaves hsp leaves_shell_done

/-- **The stage of Section C.2 with its further guarantees.** Beyond
`OracleDenseC2Prelim.runDenseC2Prelim_spec`: the structural facts `C2Struct` (children built by
`childInput`, early divisions with at most two held slots) and the shell values `C2ShellRef`. -/
theorem runDenseC2Prelim_spec_ext {C_w : ℝ} (hCw : C_w_c2 ≤ C_w)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    SpecDep V
      (fun out q =>
        (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp ∧
        OracleDenseLoop.PrelimHeldBound C_w inp out.toPrelim ∧
        C2Struct inp out ∧ C2ShellRef V inp out)
      (runDenseC2Prelim inp) := by
  have h := runDenseC2Prelim_shell hinp (runDenseC2Prelim_spec hCw V inp hinp hdense)
  exact (specDep_and_leaves h (leaves_runDenseC2Prelim inp)).mono
    fun out q ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, h5, h4⟩

/-- **`shell_ref`, exported.** In a ready hand-off, every shell grant is worth `F / k` of the
working slot in the reference row. -/
theorem ready_shell_ref (hinp : inp.Valid j₀ V) {r : C2PrelimReady n K k}
    (hv : r.Valid j₀ V inp) (hsh : C2ShellRef V inp (.ready r)) (a : Fin 2) (l : Fin k) :
    inp.mval V inp.r_ref ((r.st.layout a).shellGrants l).toSet =
      r.P.F / k * inp.mval V inp.r_ref inp.W_slot.toSet := by
  rw [(hv.shells a).1, ref_mval hinp, hsh a l, ← hinp.vW_eq_mval]
  have hPk : r.P.k = k := r.P.hCardTitle.symm.trans (Fintype.card_fin k)
  unfold StockParams.F
  rw [hPk, stockF_eq]

/-- **Early divisions hold at most two slots**, so their held charts fit `divSlotCap`. -/
theorem done_E_length {out : EnclosedLevelOutcome k} (hst : C2Struct inp (.done out))
    {acct : EnclosedAccount k} {kind : EnclosedDivKind k} (h : out = .earlyDivision acct kind) :
    acct.E.length ≤ 2 ∧ acct.E.length ≤ divSlotCap K inp.j := by
  have h2 := hst acct kind h
  refine ⟨h2, h2.trans ?_⟩
  unfold divSlotCap
  have : 1 ≤ 100 ^ (H_levels K + 1 - inp.j) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- The children of a ready hand-off read through the same readers as the children of
`childInput`. -/
theorem ready_child_coarse (hinp : inp.Valid j₀ V) {r : C2PrelimReady n K k}
    (hst : C2Struct inp (.ready r)) (a : Fin 2) {x y : Fin k} (hxy : inp.reader x = inp.reader y) :
    (r.st.layout a).child.reader x = (r.st.layout a).child.reader y := by
  obtain ⟨sv, A, M, p, Wa, vWa, A', c', h⟩ := hst a
  rw [h]
  exact prelim_child_coarse hinp sv A M p Wa vWa hxy

/-- **The class-size invariant passes to the children of a ready hand-off.** -/
theorem ready_child_classSizeInv (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hcs : ClassSizeInv K inp)
    {r : C2PrelimReady n K k} (hst : C2Struct inp (.ready r)) (a : Fin 2) :
    ClassSizeInv K (r.st.layout a).child := by
  obtain ⟨sv, A, M, p, Wa, vWa, A', c', h⟩ := hst a
  rw [h]
  exact classSizeInv_of_reader_eq (fun _ => rfl) (classSizeInv_child hinp hdense hcs sv A M p Wa vWa)

/-- **The children of a ready hand-off have their active incidences outside the retained
components of level `j`.** -/
theorem ready_child_activePublicNotRetained (hinp : inp.Valid j₀ V)
    {r : C2PrelimReady n K k} (hst : C2Struct inp (.ready r)) (a : Fin 2) :
    OracleEncBotFull.ActivePublicNotRetained K (r.st.layout a).child := by
  obtain ⟨sv, A, M, p, Wa, vWa, A', c', h⟩ := hst a
  rw [h]
  exact OracleEncBotFull.activePublicNotRetained_childInput hinp sv A M p Wa vWa

end C2Shell

/-! ## Part 7: The preliminary stage on titles sorted by block

`runDenseBlockPrelim` runs the stage of Section C.2 on the entrance with its titles renamed by a
permutation `π`. Taking `π = sortPerm blk` makes the joint blocks intervals of `Fin k`
(`contigBlk_sortPerm`), and a whole level call relabelled the same way (`relabelRunner`) returns
to the original titles at the end. Every guarantee of `runDenseC2Prelim_spec_ext` holds for the
relabelled entrance, which is valid exactly when the original one is (`valid_relabel_iff`).
A verified outcome renamed back is a verified outcome of the original call. -/

section BlockPrelim

open OracleDenseC2Prelim

variable {n K k : ℕ}

/-- The preliminary stage on the entrance with titles renamed by `π`. -/
noncomputable def runDenseBlockPrelim (π : Fin k ≃ Fin k) (inp : EnclosedLevelInput n K k) :
    RWTree n (C2Outcome n K k) :=
  runDenseC2Prelim (relabelTitlesInp π inp)

/-- **The block-sorted preliminary stage.** -/
theorem runDenseBlockPrelim_spec {C_w : ℝ} (hCw : C_w_c2 ≤ C_w) (V : Fin n → CakeValuation)
    {j₀ : ℕ} (π : Fin k ≃ Fin k) (inp : EnclosedLevelInput n K k) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    SpecDep V
      (fun out q =>
        (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V (relabelTitlesInp π inp) ∧
        OracleDenseLoop.PrelimHeldBound C_w (relabelTitlesInp π inp) out.toPrelim ∧
        C2Struct (relabelTitlesInp π inp) out ∧ C2ShellRef V (relabelTitlesInp π inp) out ∧
        ∀ o, out = .done o → (relabelTitlesOut π o).Sem C_w V inp ∧
          OracleDenseLoop.HeldBound C_w inp (relabelTitlesOut π o))
      (runDenseBlockPrelim π inp) := by
  refine (runDenseC2Prelim_spec_ext hCw V (relabelTitlesInp π inp) (valid_relabel hinp)
    hdense).mono fun out q ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5, fun o ho => ?_⟩
  subst ho
  exact ⟨sem_relabelTitlesOut_iff.mpr h2.1, heldBound_relabelTitlesOut_iff.mpr h2.2⟩

/-- In the relabelled frame with `π = sortPerm blk`, the joint blocks are intervals, and runs over
them are runs over the original blocks of the grants renamed back. -/
theorem blockPrelim_frame {β : Type*} [DecidableEq β] (blk : Fin k → β)
    (out : EnclosedLevelOutcome k) :
    ContigBlk (blk ∘ sortPerm blk) ∧
      blockRuns blk (OracleDenseAuditG3.outGrants (relabelTitlesOut (sortPerm blk) out)) =
        blockRuns (blk ∘ sortPerm blk) (OracleDenseAuditG3.outGrants out) :=
  ⟨contigBlk_sortPerm blk, blockRuns_relabelTitlesOut blk (sortPerm blk) out⟩

end BlockPrelim

end LeanCubic.UpperBound.OracleDenseBlockPrelim
