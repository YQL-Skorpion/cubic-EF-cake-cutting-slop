import LeanCubic.UpperBound.OracleDenseFineRootCycleComplete
import LeanCubic.UpperBound.OracleDenseFineRootOPF5

/-!
# The passed cycle tail at the root, without callbacks

`OracleDenseFineRootCycleComplete` left the passed branch of the root nonneutral fine regime to a
callback (`RootPassTailCB`). This module builds that branch: the oriented trial of Sections E.1 and
E.3, the refinement of its matched entries, the nominations of Section F.4 and Section F.5 with its
calibrated exit. With the one-piece tail of `OracleDenseFineRootOPF5`, the whole root nonneutral
fine step then needs no callback (`runRootFineNonNeutralComplete_spec`, within `32/64` of the level
budget).

## The construction

1. *Scores of every orientation* (Parts 1–3). The trial reads fresh base grants and the leftover,
   so that it knows their reference values (`baseTree`), and every row reads both working slots and
   the pieces of its titles without the arms (`readTree`). With the recorded arm readings, the
   score of every row at every title in every orientation is a formula (`scE`). The arm comparison
   keeps the two arms of a pair within `2 δ_s σ_i(W)` in every row, so two orientations differ by
   at most `2 c₂ δ_s σ_i(W)` (`scE_sub_le`). Each row gets one target `U_i` above its largest score
   in every orientation (`Utgt`), and its deficit at a title is `U_i` minus the score.
2. *Pre-cuts before the orientation* (Parts 2 and 4). A deficit is written as whole copies of the
   working slot and a residual prefix (`bk5`, `resid`). With five copies or more we keep four and a
   residual of about half a copy that still moves with the pair's bit. Row `i` cuts the residual of
   both options of each of its titles other than the back title (`cutTree`), and the reference
   buyer reads these prefixes in layout `0` (`refTree`). A shift of the target over `5 k + 1` steps
   keeps the witness of every cycle at the same copies in both options of its pair
   (`exists_good_shift`, `shift_good`).
3. *The table that chooses the orientation* (Part 5). The reference buyer's reading `Tt` of the
   pre-cut debits depends on the orientation only through the bit at each head (`Tt_loc`), does not
   move at her own entries (`Tt_ref`), and at the witness's entry it moves by her reading of the
   interval between the witness's two cuts (`Tt_wit`).
4. *A witness interval below the threshold* (Part 14). Then the low-window check on this interval
   and `Z` gives a signed pair or a discrepancy, and the low-window tail of
   `OracleDenseFineRootWit` closes the branch (`witBranch_spec`).
5. *The oriented hand-off* (Parts 8, 9 and 13). Otherwise the trial chooses the orientation from
   `Tt` (`epsOf`), tests and records the oriented layouts with its fresh cuts, which stay valid for
   every orientation (`layTail_spec`), and keeps as data cycles that pass in its table (`pickCyc`).
6. *The debits of the chosen orientation* (Parts 7, 11 and 12). Each row's cap is its largest score
   in the chosen orientation, and `H_i` is the prefix of `W_a` up to the least cut point among its
   titles without a whole copy. The debit of a title is its pre-cut list with `H_i` removed from
   its first piece (`debZ`). Row `i` reads it at its cap minus its score or at four copies or more
   (`rowVal_debZ`), the title at the end of `H_i` has no debit (`free_debZ`), and the reference
   buyer reads it as `Tt` less the row constant `v_r(H_i)` (`refVal_debZ`). The children read the
   reference class with the reference buyer (`newChild`). A matched debit that a child reader values
   above `τ₀ / 10` of its slot is a discrepancy (`zDisc_sem`). Otherwise the refined state is valid
   with no compression error, keeps every physical field of the oriented hand-off, and its children
   are valid, linked and keep the loop invariant (`zOKZ_of`).
7. *The nominations and Section F.5* (Parts 15–17). The passing cycles keep their alternating sums
   in the refined debit table (`orient_debT`). The nomination stage of `OracleDenseFineRootPass` and
   the calibrated exit and runner of `OracleDenseFineRootWit` run with the oriented hand-off as the
   ready hand-off and the refined state beside it (`nomStageP_specZ`, `short_of_lastZ`,
   `runFineNomCalExit_specZ`, `passF5Z_spec`, `pipeZ_spec`).

The trial before Section F.5 asks `O(A_{j-1})` queries at a sparse root entrance, within `1/64` of
the level budget (`trialCost_le`), the stages after the refinement fit `22/64`, and a witness
interval below the threshold fits `21/64`. So the passed tail fits `31/64` (`passTail_spec`).

## Where this departs from the prompt

* *`RootPassTailCB` cannot be met.* Its specification does not provide `inp.Valid j₀ V`, which
  every stage of the tail needs, and `PassCtx` does not imply it. We record the same obligation with
  the validity of the entrance (`RootPassTailV`, met by `rootPassTailV`), and we assemble the step
  directly with the passed tail (`runRootFineNonNeutralComplete`). It does not go through
  `OracleDenseFineRootCycleComplete.runRootFineNonNeutralCB`, and it needs no site rule, since the
  trial lays the cycle sites out again.
* *The copies of a deficit.* We count whole copies up to five with the thresholds
  `σ_i(W), …, 5 σ_i(W)`, keep four copies and a residual of about half a copy above five, and shift
  the target by steps of `4 k δ_s σ_i(W)`. When the two options of a title score alike, both use one
  cut, so the reference buyer's entries at her heads do not move.
* *`H_i`* ends at the least cut point among the titles without a whole copy. That title attains the
  cap, so `H_i` is worth exactly `Δ_i` to row `i`, and every other cut point of these titles lies
  after it.
* *The matched debits* are checked slot by slot at `τ₀ / 10` of the working slot. The debit of a
  matched title has at most five slots, so a passed check gives the entrance tolerance `τ₀ / 2`.
* *The nominations* are restated under the facts that they read (`NomCtxZ`) rather than
  `OracleDenseFineRootPass.OrientedOK`, which no oriented hand-off can meet.
-/

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (orientSite)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS)
open scoped BigOperators

/-! ## Part 1: The scores of every orientation, from one set of readings

We want the trial to know, before it chooses the orientation, every row's score at every title in
every orientation. Flipping a pair moves only its two arms, and the stage has recorded every row's
reading of every arm (`fgRead`). So, once each row has read the pieces of its titles without the
arms, the score of every orientation is a formula in these readings (`scE`). The arm comparison
of the low window keeps every row's two arms of a pair within `2 δ_s` of each other, so the scores
of two orientations differ by at most `2 c₂ δ_s σ_i(W)` (`scE_sub_le`). -/

section Scores

variable {n K k : ℕ}

/-- Row `i`'s recorded reading of arm `b` of pair `s`. -/
noncomputable def armV (r : FinePrelimReady n K k) (i : Fin k) (s : Fin r.v2.lay.S.numForeground)
    (b : Fin 2) : ℝ :=
  if b = 0 then (r.v2.fgRead i s).1 else (r.v2.fgRead i s).2

/-- Row `i`'s reading of the arms that orientation `e` places at title `l`. -/
noncomputable def armsE (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (e : Fin r.v2.lay.S.numForeground → Bool)
    (i l : Fin k) : ℝ :=
  ∑ s, ∑ b : Fin 2, if orientSite (D.site (depot₀ inp)) e s b = l then armV r i s b else 0

/-- **The score of row `i` at title `l` in layout `a` under orientation `e`**, from the readings
`nav` of the pieces without the arms. -/
noncomputable def scE (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ) (a : Fin 2)
    (e : Fin r.v2.lay.S.numForeground → Bool) (i l : Fin k) : ℝ :=
  inp.A_mod i l + nav a i l + armsE inp r D e i l

/-- The largest score of row `i` in layout `a` under orientation `e`. -/
noncomputable def capE (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ) (a : Fin 2)
    (e : Fin r.v2.lay.S.numForeground → Bool) (i : Fin k) : ℝ :=
  inp.G.openRowMax (fun i l => scE inp r D nav a e i l) i

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **Every row reads the two arms of a pair within `2 δ_s σ_i(W)`** when the arm comparison
passed. -/
lemma armV_sub_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hok : FgOK inp r)
    (i : Fin k) (s : Fin r.v2.lay.S.numForeground) :
    |armV r i s 0 - armV r i s 1| ≤ 2 * δS k * r.v2.full.sv i := by
  have hsv := OracleDenseC2Prelim.sv_pos hinp hr.v2.sv_eq i
  have href := OracleDenseFineRootNonNeutral.pairD_ref hinp hr s
  unfold OracleDenseFineRootNonNeutral.pairD at href
  obtain ⟨h1, h2⟩ := hok s i
  unfold armN at h1 h2
  have e : (r.v2.fgRead inp.r_ref s).1 / r.v2.full.sv inp.r_ref =
      (r.v2.fgRead inp.r_ref s).2 / r.v2.full.sv inp.r_ref := by
    rw [sub_eq_zero.mp href]
  rw [e] at h1
  have h3 : |(r.v2.fgRead i s).1 / r.v2.full.sv i - (r.v2.fgRead i s).2 / r.v2.full.sv i| ≤
      2 * δS k := by
    have := abs_sub_le ((r.v2.fgRead i s).1 / r.v2.full.sv i)
      ((r.v2.fgRead inp.r_ref s).2 / r.v2.full.sv inp.r_ref)
      ((r.v2.fgRead i s).2 / r.v2.full.sv i)
    rw [abs_sub_comm ((r.v2.fgRead inp.r_ref s).2 / r.v2.full.sv inp.r_ref)] at this
    linarith
  rw [← sub_div, abs_div, abs_of_pos hsv, div_le_iff₀ hsv] at h3
  unfold armV
  simpa using h3

/-- The arms of a pair outside the cycles sit at the depot in every orientation. -/
lemma inner_eq_of_not_mem (D : CycleSites k r.v2.lay.S.numForeground)
    (e e' : Fin r.v2.lay.S.numForeground → Bool) (i l : Fin k)
    (s : Fin r.v2.lay.S.numForeground) (hs : ¬ ∃ x, D.pr x = s) :
    (∑ b : Fin 2, if orientSite (D.site (depot₀ inp)) e s b = l then armV r i s b else 0) =
      ∑ b : Fin 2, if orientSite (D.site (depot₀ inp)) e' s b = l then armV r i s b else 0 := by
  classical
  have hd : ∀ b, D.site (depot₀ inp) s b = depot₀ inp := by
    intro b
    unfold CycleSites.site
    rw [dite_eq_right_iff.mpr fun h => absurd h hs]
  unfold orientSite
  simp only [hd]

/-- One pair moves row `i`'s arm reading at a title by at most `|armV 0 - armV 1|`. -/
lemma inner_sub_le (D : CycleSites k r.v2.lay.S.numForeground)
    (e e' : Fin r.v2.lay.S.numForeground → Bool) (i l : Fin k)
    (s : Fin r.v2.lay.S.numForeground) :
    |(∑ b : Fin 2, if orientSite (D.site (depot₀ inp)) e s b = l then armV r i s b else 0) -
      ∑ b : Fin 2, if orientSite (D.site (depot₀ inp)) e' s b = l then armV r i s b else 0| ≤
      |armV r i s 0 - armV r i s 1| := by
  have h0 : (0 : Fin 2).rev = 1 := rfl
  have h1 : (1 : Fin 2).rev = 0 := rfl
  unfold orientSite
  simp only [Fin.sum_univ_two]
  cases e s <;> cases e' s <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, h0, h1, sub_self, abs_zero] <;>
    first
    | exact abs_nonneg _
    | (split_ifs <;> simp [abs_sub_comm])

/-- **Two orientations differ by at most `2 c₂ δ_s σ_i(W)` at every title.** -/
theorem armsE_sub_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hok : FgOK inp r)
    (D : CycleSites k r.v2.lay.S.numForeground) (e e' : Fin r.v2.lay.S.numForeground → Bool)
    (i l : Fin k) :
    |armsE inp r D e i l - armsE inp r D e' i l| ≤ 2 * D.c₂ * δS k * r.v2.full.sv i := by
  classical
  have hδ : 0 ≤ 2 * δS k * r.v2.full.sv i :=
    mul_nonneg (mul_nonneg (by norm_num) (OracleDenseC2Prelim.δS_pos (by
      have := hinp.two_le_k; omega)).le) (OracleDenseC2Prelim.sv_pos hinp hr.v2.sv_eq i).le
  unfold armsE
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ s, |(∑ b : Fin 2, if orientSite (D.site (depot₀ inp)) e s b = l then
      armV r i s b else 0) - ∑ b : Fin 2, if orientSite (D.site (depot₀ inp)) e' s b = l then
      armV r i s b else 0| ≤ if ∃ x, D.pr x = s then 2 * δS k * r.v2.full.sv i else 0 := by
    intro s
    split_ifs with hs
    · exact (inner_sub_le D e e' i l s).trans (armV_sub_le hinp hr hok i s)
    · rw [inner_eq_of_not_mem D e e' i l s hs, sub_self, abs_zero]
  refine (Finset.sum_le_sum fun s _ => hterm s).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun s => ∃ x, D.pr x = s).card = D.c₂ := by
    have e1 : (Finset.univ.filter fun s => ∃ x, D.pr x = s) = Finset.univ.image D.pr := by
      ext s; simp
    rw [e1, Finset.card_image_of_injective _ D.pr_inj, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  linarith

/-- The scores of two orientations differ by at most `2 c₂ δ_s σ_i(W)`. -/
theorem scE_sub_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hok : FgOK inp r)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ) (a : Fin 2)
    (e e' : Fin r.v2.lay.S.numForeground → Bool) (i l : Fin k) :
    |scE inp r D nav a e i l - scE inp r D nav a e' i l| ≤ 2 * D.c₂ * δS k * r.v2.full.sv i := by
  have h := armsE_sub_le hinp hr hok D e e' i l
  unfold scE
  rw [show inp.A_mod i l + nav a i l + armsE inp r D e i l -
      (inp.A_mod i l + nav a i l + armsE inp r D e' i l) =
      armsE inp r D e i l - armsE inp r D e' i l by ring]
  exact h

/-- The largest scores of two orientations differ by at most `2 c₂ δ_s σ_i(W)`. -/
theorem capE_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hok : FgOK inp r)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ) (a : Fin 2)
    (e e' : Fin r.v2.lay.S.numForeground → Bool) (i : Fin k) :
    capE inp r D nav a e i ≤ capE inp r D nav a e' i + 2 * D.c₂ * δS k * r.v2.full.sv i := by
  classical
  unfold capE
  by_cases hne : (inp.G.neighbors i).Nonempty
  · refine BipOpenGraph.openRowMax_le_of_forall hne fun l hl => ?_
    have h1 := (abs_le.mp (scE_sub_le hinp hr hok D nav a e e' i l)).2
    have h2 : scE inp r D nav a e' i l ≤
        inp.G.openRowMax (fun i l => scE inp r D nav a e' i l) i :=
      BipOpenGraph.le_openRowMax (fun i l => scE inp r D nav a e' i l) hl
    show scE inp r D nav a e i l ≤ _
    linarith
  · have h0 : 0 ≤ 2 * (D.c₂ : ℝ) * δS k * r.v2.full.sv i :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (OracleDenseC2Prelim.δS_pos (by have := hinp.two_le_k; omega)).le)
        (OracleDenseC2Prelim.sv_pos hinp hr.v2.sv_eq i).le
    unfold BipOpenGraph.openRowMax
    rw [dite_eq_right_iff.mpr fun h => absurd h hne, dite_eq_right_iff.mpr fun h => absurd h hne]
    linarith

end Scores

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (orientSite)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS)
open scoped BigOperators

/-! ## Part 2: Whole copies and the shift of the common target

Row `i`'s deficit `d` at a title is written as whole copies of the working slot and a prefix.
We count the copies by `bk5`, up to five. We want the witness of every cycle to see the same number
of copies in both orientations of its pair, so that the two pre-cut debits differ by one interval.
The two deficits differ by less than one step, so each of the five thresholds `q σ_i(W_0)` falls
between them for at most one shift of the common target. A row witnesses at most `k` cycles, so
some shift among `5 k + 1` keeps every witness away from every threshold (`exists_good_shift`). -/

section Copies

/-- The number of whole copies of a slot worth `W` that a deficit `d` covers, capped at `5`. -/
noncomputable def bk5 (W d : ℝ) : ℕ :=
  if d < W then 0 else if d < 2 * W then 1 else if d < 3 * W then 2 else if d < 4 * W then 3
  else if d < 5 * W then 4 else 5

lemma bk5_le (W d : ℝ) : bk5 W d ≤ 5 := by
  unfold bk5; split_ifs <;> omega

/-- Two deficits that no threshold separates have the same number of copies. -/
lemma bk5_congr {W d₁ d₂ : ℝ} (h1 : d₁ < W ↔ d₂ < W) (h2 : d₁ < 2 * W ↔ d₂ < 2 * W)
    (h3 : d₁ < 3 * W ↔ d₂ < 3 * W) (h4 : d₁ < 4 * W ↔ d₂ < 4 * W)
    (h5 : d₁ < 5 * W ↔ d₂ < 5 * W) : bk5 W d₁ = bk5 W d₂ := by
  unfold bk5
  simp only [h1, h2, h3, h4, h5]

/-- **The copies below a deficit.** With at most four copies, the rest is a prefix shorter than
one copy. With five, the deficit is at least five copies. -/
lemma bk5_bounds {W d : ℝ} (hd : 0 ≤ d) :
    (bk5 W d ≤ 4 → (bk5 W d : ℝ) * W ≤ d ∧ d < (bk5 W d : ℝ) * W + W) ∧
      (bk5 W d = 5 → 5 * W ≤ d) := by
  unfold bk5
  split_ifs with h1 h2 h3 h4 h5 <;> refine ⟨fun _ => ⟨?_, ?_⟩, fun h => ?_⟩ <;>
    first | omega | (push_cast; linarith) | (exfalso; omega)

/-- **The shift of one threshold.** For deficits `lo + t s ≤ hi + t s` with `hi - lo < s`, a
threshold lies between them for at most one `t`. -/
lemma shift_card_le {lo hi s θ : ℝ} (hs : hi - lo < s) (N : ℕ) :
    ((Finset.range N).filter fun t : ℕ => lo + t * s < θ ∧ θ ≤ hi + t * s).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t₁ h₁ t₂ h₂
  rw [Finset.mem_filter] at h₁ h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (t₁ : ℝ) + 1 ≤ t₂ := by exact_mod_cast hlt
    have hs0 : 0 < s := by
      have := h₁.2.1; have := h₁.2.2; have := h₂.2.1; have := h₂.2.2
      nlinarith
    nlinarith [h₁.2.2, h₂.2.1]
  · have : (t₂ : ℝ) + 1 ≤ t₁ := by exact_mod_cast hlt
    have hs0 : 0 < s := by
      have := h₁.2.1; have := h₁.2.2; have := h₂.2.1; have := h₂.2.2
      nlinarith
    nlinarith [h₂.2.2, h₁.2.1]

/-- **A good shift exists** (pigeonhole). For at most `k` pairs of deficits `lo x + t s ≤ hi x + t s`
with `hi x - lo x < s`, some `t < 5 k + 1` puts none of the five thresholds `q W` between the two
deficits of any pair. -/
theorem exists_good_shift {ι : Type*} [DecidableEq ι] (X : Finset ι) {k : ℕ} (hX : X.card ≤ k)
    (W s : ℝ) (lo hi : ι → ℝ) (hs : ∀ x ∈ X, hi x - lo x < s) :
    ∃ t : ℕ, t < 5 * k + 1 ∧ ∀ x ∈ X, ∀ q : ℕ, 1 ≤ q → q ≤ 5 →
      ¬ (lo x + t * s < (q : ℝ) * W ∧ (q : ℝ) * W ≤ hi x + t * s) := by
  classical
  set B : Finset ℕ := (X ×ˢ (Finset.Icc 1 5 : Finset ℕ)).biUnion fun p =>
    (Finset.range (5 * k + 1)).filter fun t : ℕ =>
      lo p.1 + t * s < ((p.2 : ℕ) : ℝ) * W ∧ ((p.2 : ℕ) : ℝ) * W ≤ hi p.1 + t * s with hB
  have hcard : B.card ≤ 5 * k := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ p ∈ X ×ˢ (Finset.Icc 1 5 : Finset ℕ), ((Finset.range (5 * k + 1)).filter fun t : ℕ =>
          lo p.1 + t * s < ((p.2 : ℕ) : ℝ) * W ∧ ((p.2 : ℕ) : ℝ) * W ≤ hi p.1 + t * s).card
        ≤ ∑ _p ∈ X ×ˢ (Finset.Icc 1 5 : Finset ℕ), 1 :=
          Finset.sum_le_sum fun p hp => shift_card_le (hs p.1 (Finset.mem_product.mp hp).1) _
      _ = X.card * 5 := by simp
      _ ≤ 5 * k := by omega
  have hlt : B.card < (Finset.range (5 * k + 1)).card := by
    rw [Finset.card_range]; omega
  obtain ⟨t, ht, htB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, Finset.mem_range.mp ht, fun x hx q hq1 hq5 hbad => htB ?_⟩
  refine Finset.mem_biUnion.mpr ⟨(x, q), Finset.mem_product.mpr ⟨hx, Finset.mem_Icc.mpr
    ⟨hq1, hq5⟩⟩, Finset.mem_filter.mpr ⟨ht, hbad⟩⟩

/-- Two deficits between `lo + t s` and `hi + t s` have the same copies when no threshold lies
between these two. -/
lemma bk5_eq_of_good {W lo hi u v : ℝ} (hu : lo ≤ u ∧ u ≤ hi) (hv : lo ≤ v ∧ v ≤ hi)
    (h : ∀ q : ℕ, 1 ≤ q → q ≤ 5 → ¬ (lo < (q : ℝ) * W ∧ (q : ℝ) * W ≤ hi)) :
    bk5 W u = bk5 W v := by
  have key : ∀ c : ℝ, ¬ (lo < c ∧ c ≤ hi) → (u < c ↔ v < c) := by
    intro c hc
    constructor
    · intro h1
      by_contra h2; push Not at h2
      exact hc ⟨by linarith [hu.1], by linarith [hv.2]⟩
    · intro h1
      by_contra h2; push Not at h2
      exact hc ⟨by linarith [hv.1], by linarith [hu.2]⟩
  have h1 := key (1 * W) (h 1 le_rfl (by norm_num))
  have h2 := key (2 * W) (by exact_mod_cast h 2 (by norm_num) (by norm_num))
  have h3 := key (3 * W) (by exact_mod_cast h 3 (by norm_num) (by norm_num))
  have h4 := key (4 * W) (by exact_mod_cast h 4 (by norm_num) (by norm_num))
  have h5 := key (5 * W) (by exact_mod_cast h 5 (by norm_num) (by norm_num))
  rw [one_mul] at h1
  exact bk5_congr h1 h2 h3 h4 h5

end Copies

/-! ### The options at a title

Before the orientation is chosen, every title `l` has at most two options: if `l` is the head of a
cycle, the pair of that cycle is kept or flipped; otherwise nothing moves at `l`. The option
`optE l b` is the orientation that flips only the head's pair, by `b`. -/

section Options

variable {k nf : ℕ}

/-- The orientation that flips only the pair whose head is `l`, by `b`. -/
noncomputable def optE (D : CycleSites k nf) (l : Fin k) (b : Bool) : Fin nf → Bool :=
  if h : ∃ x, D.hd x = l then Function.update (fun _ => false) (D.pr h.choose) b
  else fun _ => false

/-- The bit of orientation `e` at title `l`: that of the pair whose head is `l`. -/
noncomputable def bitAt (D : CycleSites k nf) (e : Fin nf → Bool) (l : Fin k) : Bool :=
  if h : ∃ x, D.hd x = l then e (D.pr h.choose) else false

lemma choose_hd (D : CycleSites k nf) (hinj : Function.Injective D.hd) (x : Fin D.c₂)
    (h : ∃ y, D.hd y = D.hd x) : h.choose = x :=
  hinj h.choose_spec

lemma optE_hd (D : CycleSites k nf) (hinj : Function.Injective D.hd) (x : Fin D.c₂) (b : Bool) :
    optE D (D.hd x) b = Function.update (fun _ => false) (D.pr x) b := by
  have h : ∃ y, D.hd y = D.hd x := ⟨x, rfl⟩
  unfold optE
  rw [dite_eq_left h, choose_hd D hinj x h]

lemma optE_not_hd (D : CycleSites k nf) {l : Fin k} (hl : ¬ ∃ x, D.hd x = l) (b : Bool) :
    optE D l b = fun _ => false := by
  unfold optE
  rw [dite_eq_right_iff.mpr fun h => absurd h hl]

lemma bitAt_hd (D : CycleSites k nf) (hinj : Function.Injective D.hd) (e : Fin nf → Bool)
    (x : Fin D.c₂) : bitAt D e (D.hd x) = e (D.pr x) := by
  have h : ∃ y, D.hd y = D.hd x := ⟨x, rfl⟩
  unfold bitAt
  rw [dite_eq_left h, choose_hd D hinj x h]

lemma bitAt_not_hd (D : CycleSites k nf) {l : Fin k} (hl : ¬ ∃ x, D.hd x = l)
    (e : Fin nf → Bool) : bitAt D e l = false := by
  unfold bitAt
  rw [dite_eq_right_iff.mpr fun h => absurd h hl]

/-- The orientation that flips nothing is the lift of the constant orientation. -/
lemma lift_false (D : CycleSites k nf) : D.lift (fun _ => false) = fun _ => false := by
  classical
  funext s
  unfold CycleSites.lift
  split_ifs <;> rfl

/-- Every option is the lift of an orientation of the cycles. -/
lemma optE_lift (D : CycleSites k nf) (l : Fin k) (b : Bool) :
    ∃ ε : Fin D.c₂ → Bool, optE D l b = D.lift ε := by
  by_cases h : ∃ x, D.hd x = l
  · refine ⟨Function.update (fun _ => false) h.choose b, ?_⟩
    unfold optE
    rw [dite_eq_left h, CycleSites.lift_update, lift_false]
  · exact ⟨fun _ => false, by rw [optE_not_hd D h, lift_false]⟩

end Options

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (orientSite)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS yp yp_pos yp_add c_yp_le Fm_eq_yp)
open scoped BigOperators

/-! ## Part 3: The common target, the deficits and the cuts before the orientation

Every row `i` of layout `a` gets one target `U_{a,i}` that does not depend on the orientation: the
largest score of the row over all orientations, raised by the shift of Part 2 in layout `0`
(`Utgt`). Its deficit at a title is `U_{a,i}` minus the score (`dE`). Since every orientation's
largest score lies within `2 c₂ δ_s σ_i(W)` of every other's, the deficit of the chosen
orientation's best title, `Δ = U - c_i`, stays far below one copy of the working slot
(`Delta_le`). The pre-cut of a deficit is its whole copies and a residual prefix (`resid`). With
five copies or more, we keep four copies and a residual of about half a copy, which still moves
with the orientation, so that the witness's two options keep one interval apart. -/

section Targets

variable {n K k : ℕ}

/-- The working slot of layout `a`. -/
noncomputable def Wa (r : FinePrelimReady n K k) (a : Fin 2) : CakeSlot :=
  OracleDenseC2Prelim.atom r.v2.lay.S (.sp (OracleDenseC2Prelim.wI a))

/-- The largest score of row `i` in layout `a` over all orientations of the cycles. -/
noncomputable def Umax (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ) (a : Fin 2)
    (i : Fin k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ε : Fin D.c₂ → Bool => capE inp r D nav a (D.lift ε) i

/-- The step of the shift: `4 k δ_s σ_i(W)`. -/
noncomputable def stepB (r : FinePrelimReady n K k) (i : Fin k) : ℝ :=
  4 * k * δS k * r.v2.full.sv i

/-- The witness's deficits at the head of cycle `x` in its two options, for the shift `t`. -/
noncomputable def dWit (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ) (i : Fin k)
    (t : ℕ) (x : Fin D.c₂) (b : Bool) : ℝ :=
  Umax inp r D nav 0 i + t * stepB r i - scE inp r D nav 0 (optE D (D.hd x) b) i (D.hd x)

open Classical in
/-- **The shift of row `i` in layout `0`**: the least `t < 5 k + 1` under which every cycle that
`i` witnesses sees the same number of copies in both options of its pair. -/
noncomputable def shiftT (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (i : Fin k) : ℕ :=
  if h : ∃ t, t < 5 * k + 1 ∧ ∀ x, D.wt x = i →
      bk5 (wv 0 i) (dWit inp r D nav i t x false) = bk5 (wv 0 i) (dWit inp r D nav i t x true) then
    Nat.find h
  else 0

/-- **The common target** of row `i` in layout `a`. -/
noncomputable def Utgt (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (a : Fin 2) (i : Fin k) : ℝ :=
  Umax inp r D nav a i + (if a = 0 then (shiftT inp r D nav wv i : ℝ) * stepB r i else 0)

/-- The deficit of row `i` at title `l` under orientation `e`. -/
noncomputable def dE (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (a : Fin 2) (e : Fin r.v2.lay.S.numForeground → Bool)
    (i l : Fin k) : ℝ :=
  Utgt inp r D nav wv a i - scE inp r D nav a e i l

/-- The copies of a deficit. -/
noncomputable def qE (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (a : Fin 2) (e : Fin r.v2.lay.S.numForeground → Bool)
    (i l : Fin k) : ℕ :=
  bk5 (wv a i) (dE inp r D nav wv a e i l)

/-- **The residual of a deficit**: the deficit less its copies, or with five copies or more, half
a copy moved by the orientation's change of the score. -/
noncomputable def resid (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (a : Fin 2) (e : Fin r.v2.lay.S.numForeground → Bool)
    (i l : Fin k) : ℝ :=
  if qE inp r D nav wv a e i l ≤ 4 then
    dE inp r D nav wv a e i l - (qE inp r D nav wv a e i l : ℝ) * wv a i
  else wv a i / 2 + (scE inp r D nav a (fun _ => false) i l - scE inp r D nav a e i l)

end Targets

/-! ### The arithmetic of the scales -/

section Scales

variable {k : ℕ}

/-- `30 k² δ_s ≤ F / 8`. -/
lemma k2_δS_le (hk : 1 ≤ k) : 30 * (k : ℝ) ^ 2 * δS k ≤ OracleDensePrelim.Fm k / 8 := by
  have e := OracleDenseFineCycleStage.kpow_yp_le hk 2 8298
  have h1 : yp k 8298 ≤ yp k 3 := OracleDenseC2Prelim.yp_anti hk (by norm_num)
  have h0 := yp_pos hk 8300
  have hδ : δS k = yp k 8300 := rfl
  rw [Fm_eq_yp, hδ]
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
  nlinarith

end Scales

section TargetBounds

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- Every orientation's largest score is at most the largest over all orientations. -/
lemma capE_le_Umax (D : CycleSites k r.v2.lay.S.numForeground)
    (nav : Fin 2 → Fin k → Fin k → ℝ) (a : Fin 2) (ε : Fin D.c₂ → Bool) (i : Fin k) :
    capE inp r D nav a (D.lift ε) i ≤ Umax inp r D nav a i :=
  Finset.le_sup' (fun ε : Fin D.c₂ → Bool => capE inp r D nav a (D.lift ε) i) (Finset.mem_univ ε)

/-- The largest over all orientations exceeds each one by at most `2 c₂ δ_s σ_i(W)`. -/
lemma Umax_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hok : FgOK inp r)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ) (a : Fin 2)
    (ε : Fin D.c₂ → Bool) (i : Fin k) :
    Umax inp r D nav a i ≤ capE inp r D nav a (D.lift ε) i + 2 * D.c₂ * δS k * r.v2.full.sv i := by
  unfold Umax
  rw [Finset.sup'_le_iff]
  intro ε' _
  exact capE_le hinp hr hok D nav a _ _ i

lemma shiftT_le (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (i : Fin k) : shiftT inp r D nav wv i ≤ 5 * k := by
  classical
  unfold shiftT
  split_ifs with h
  · have := (Nat.find_spec h).1; omega
  · omega

lemma stepB_nonneg (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (i : Fin k) :
    0 ≤ stepB r i := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have := OracleDenseC2Prelim.δS_pos hk1
  have := OracleDenseC2Prelim.sv_pos hinp hr.v2.sv_eq i
  unfold stepB; positivity

/-- The target is at least every orientation's score at every edge. -/
lemma dE_nonneg (D : CycleSites k r.v2.lay.S.numForeground) (hinp : inp.Valid j₀ V)
    (hr : r.Valid j₀ V inp) (nav : Fin 2 → Fin k → Fin k → ℝ) (wv : Fin 2 → Fin k → ℝ)
    (a : Fin 2) (ε : Fin D.c₂ → Bool) {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    0 ≤ dE inp r D nav wv a (D.lift ε) i l := by
  have h1 : scE inp r D nav a (D.lift ε) i l ≤ capE inp r D nav a (D.lift ε) i :=
    BipOpenGraph.le_openRowMax (fun i l => scE inp r D nav a (D.lift ε) i l) hil
  have h2 := capE_le_Umax (inp := inp) D nav a ε i
  have h3 : 0 ≤ (if a = 0 then (shiftT inp r D nav wv i : ℝ) * stepB r i else 0) := by
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (stepB_nonneg hinp hr i)
    · exact le_rfl
  unfold dE Utgt
  linarith

/-- **The deficit of the best title stays small**: at most `22 k² δ_s σ_i(W)`. -/
lemma Delta_le (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hok : FgOK inp r)
    (D : CycleSites k r.v2.lay.S.numForeground) (hc : D.c₂ ≤ k)
    (nav : Fin 2 → Fin k → Fin k → ℝ) (wv : Fin 2 → Fin k → ℝ) (a : Fin 2)
    (ε : Fin D.c₂ → Bool) (i : Fin k) :
    Utgt inp r D nav wv a i - capE inp r D nav a (D.lift ε) i ≤
      22 * (k : ℝ) ^ 2 * δS k * r.v2.full.sv i := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have h1 := Umax_le hinp hr hok D nav a ε i
  have hδ := (OracleDenseC2Prelim.δS_pos hk1).le
  have hsv := (OracleDenseC2Prelim.sv_pos hinp hr.v2.sv_eq i).le
  have hc' : (D.c₂ : ℝ) ≤ k := by exact_mod_cast hc
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hsh : (shiftT inp r D nav wv i : ℝ) ≤ 5 * k := by
    exact_mod_cast shiftT_le inp r D nav wv i
  have hst := stepB_nonneg hinp hr i
  have h3 : (if a = 0 then (shiftT inp r D nav wv i : ℝ) * stepB r i else 0) ≤
      5 * k * stepB r i := by
    split_ifs
    · exact mul_le_mul_of_nonneg_right hsh hst
    · positivity
  have h4 : 2 * (D.c₂ : ℝ) * δS k * r.v2.full.sv i ≤ 2 * (k : ℝ) ^ 2 * δS k * r.v2.full.sv i := by
    have : (D.c₂ : ℝ) ≤ (k : ℝ) ^ 2 := hc'.trans (by nlinarith)
    have := mul_nonneg hδ hsv
    nlinarith
  have e : 5 * (k : ℝ) * stepB r i = 20 * (k : ℝ) ^ 2 * δS k * r.v2.full.sv i := by
    unfold stepB; ring
  unfold Utgt
  linarith

end TargetBounds

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (orientSite)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS yp yp_pos atom stockP readTagged)
open LeanCubic.UpperBound.OracleDensePrelim (refBuyer)
open LeanCubic.UpperBound.OracleDensePrelimFull (subs)
open LeanCubic.UpperBound.OracleDensePrelimV2 (loV2 βV2 CutsOKV2 mkLayV2 placedNoArms stockOrder
  LayV2)
open LeanCubic.UpperBound.OracleDenseFineRootOP (stockOf stockOf_valid stockOf_adj)
open LeanCubic.UpperBound.OracleDenseAuditF5 (readSlotIn readSlotIn_spec)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open scoped BigOperators

/-! ## Part 4: The readings and cuts before the orientation

The trial reuses the stock, the shells and the calibration of the ready hand-off. It reads the
leftover again and cuts fresh base grants (`baseTree`), so that it knows their reference values,
which a later layout stage needs (`CutsOKV2.baseV`). The base targets do not depend on the
orientation, so these cuts serve every orientation. Then every row reads both working slots and
the pieces of its titles without the arms (`readTree`), cuts the residual prefix of each option of
each of its titles other than the back title (`cutTree`), and the reference buyer reads `W_0`, `Z`
and these prefixes in layout `0` (`refTree`). -/

section Stage1

variable {n K k : ℕ}

/-- **The base grants of the trial**: read the leftover, and cut the base remainder at the base
targets of the cycle sites. -/
noncomputable def baseTree (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (hk : 1 ≤ k) (D : CycleSites k r.v2.lay.S.numForeground) :
    RWTree n (List (CakeSlot × ℝ) × (Fin k → CakeSlot)) :=
  (readTagged (refBuyer inp) inp.vW (loV2 (stockOf inp r hk) inp.W_slot)).bind fun depT =>
  (TK.cutConsecutiveSubslots (refBuyer inp) k hk (atom (stockOf inp r hk) .baseR)
      (fun p => βV2 inp hk (D.site (depot₀ inp)) (subs inp r.v2.full.sv) depT
        ((stockOrder k).symm p) * inp.vW)).map fun baseC =>
    (depT, fun t => baseC (stockOrder k t))

/-- What the base cuts give: the tagged leftover and the cuts of the layout stage. -/
def BaseOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (hk : 1 ≤ k) (D : CycleSites k r.v2.lay.S.numForeground)
    (x : List (CakeSlot × ℝ) × (Fin k → CakeSlot)) : Prop :=
  x.1 = (loV2 (stockOf inp r hk) inp.W_slot).map
      (fun T => (T, (V (refBuyer inp)).val T.toSet / inp.vW)) ∧
    CutsOKV2 inp V hk (stockOf inp r hk) r.v2.lay.sg x.2 (D.site (depot₀ inp))
      (subs inp r.v2.full.sv) x.1

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The base grants are cut as the layout stage cuts them**, within `|leftover| + k` queries. -/
theorem baseTree_spec (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (D : CycleSites k r.v2.lay.S.numForeground) :
    SpecDep V (fun x q => q ≤ (loV2 (stockOf inp r hk) inp.W_slot).length + k ∧
      BaseOK V inp r hk D x) (baseTree inp r hk D) := by
  have hS := stockOf_valid hinp hr hk
  have hadj := stockOf_adj hinp hr hk
  have hsv := hr.v2.sv_eq
  have hvW0 := hinp.vW_pos
  unfold baseTree
  refine (SpecDep.of_spec (OracleDenseC2Prelim.readTagged_spec V (refBuyer inp) inp.vW
    (loV2 (stockOf inp r hk) inp.W_slot))).bind fun depT q₁ ⟨hdepT, hq₁⟩ => ?_
  obtain ⟨hφ0, hφ⟩ := OracleDensePrelimV2.φV_bounds hinp hsv hk hS hadj
  rw [← hdepT] at hφ0 hφ
  have hnf := OracleDenseC2Prelim.nf_le_k hk hS
  refine (OracleDensePrelim.cut_spec V inp k hk (atom (stockOf inp r hk) .baseR)
    (fun p => βV2 inp hk (D.site (depot₀ inp)) (subs inp r.v2.full.sv) depT
      ((stockOrder k).symm p) * inp.vW)
    (fun p => mul_nonneg (OracleDensePrelimV2.βV2_nonneg hinp hsv hk hnf _ hφ0 hφ _) hvW0.le)
    ?_).map fun baseC q₂ ⟨⟨hbP, _, hbV⟩, hq₂⟩ => ⟨?_, hdepT, ?_⟩
  · rw [← Finset.sum_mul, Equiv.sum_comp (stockOrder k).symm
      (fun t => βV2 inp hk (D.site (depot₀ inp)) (subs inp r.v2.full.sv) depT t),
      OracleDensePrelimV2.sum_βV2]
    have h := hS.hBaseRemRef
    rw [OracleDenseC2Prelim.stockP_F] at h
    exact (OracleDenseC2Prelim.ref_val_of_norm hinp hsv h).symm
  · omega
  · exact
      { sgRaw := fun a => (hr.v2.shells a).2 hk
        sgV := hr.v2.shell_val
        baseRaw := by
          have e : (fun p => (fun t => baseC (stockOrder k t)) ((stockOrder k).symm p)) = baseC := by
            funext p; simp
          show IsConsecutiveShellPartition hk (atom (stockOf inp r hk) .baseR)
            fun p => (fun t => baseC (stockOrder k t)) ((stockOrder k).symm p)
          rw [e]; exact hbP
        baseV := fun t => by
          have := hbV (stockOrder k t)
          simp only [Equiv.symm_apply_apply] at this
          exact this }

end Stage1

section Stage2

variable {n K k : ℕ}

/-- The layout data of the trial with the arms at the cycle sites of the ready hand-off. -/
noncomputable def lay0 (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (hk : 1 ≤ k)
    (D : CycleSites k r.v2.lay.S.numForeground) (bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)) :
    LayV2 k (stockP inp hk) :=
  mkLayV2 inp hk (stockOf inp r hk) r.v2.lay.sg bd.2 (D.site (depot₀ inp))
    (subs inp r.v2.full.sv) bd.1

/-- **The readings of the rows**: both working slots, and on every edge the pieces of the title
without the arms. -/
noncomputable def readTree (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (L : Fin 2 → Fin k → List CakeSlot) :
    RWTree n ((Fin 2 → Fin k → ℝ) × (Fin 2 → Fin k → Fin k → ℝ)) :=
  (runFin 2 fun a => runFin k fun i => readSlotIn (inp.reader i) (Wa r a)).bind fun wv =>
  (runFin 2 fun a => runFin k fun i => runFin k fun l =>
    if (i, l) ∈ inp.G.edges then OracleDenseFineRootPass.readSum (inp.reader i) (L a l)
    else .pure 0).map fun nav => (wv, nav)

/-- What the readings record. -/
def ReadOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (L : Fin 2 → Fin k → List CakeSlot)
    (x : (Fin 2 → Fin k → ℝ) × (Fin 2 → Fin k → Fin k → ℝ)) : Prop :=
  (∀ a i, x.1 a i = inp.mval V i (Wa r a).toSet) ∧
    ∀ a i l, (i, l) ∈ inp.G.edges → x.2 a i l = listVal (V (inp.reader i)) (L a l)

/-- The query count of the readings. -/
noncomputable def readCost (inp : EnclosedLevelInput n K k) (L : Fin 2 → Fin k → List CakeSlot) :
    ℕ :=
  ∑ a : Fin 2, ∑ i : Fin k, ∑ l : Fin k, if (i, l) ∈ inp.G.edges then (L a l).length else 0

theorem readTree_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (L : Fin 2 → Fin k → List CakeSlot) :
    RWTree.Spec V (ReadOK V inp r L) (2 * k + readCost inp L) (readTree inp r L) := by
  unfold readTree
  have h1 : RWTree.Spec V (fun wv : Fin 2 → Fin k → ℝ => ∀ a i, wv a i = inp.mval V i (Wa r a).toSet)
      (∑ _a : Fin 2, ∑ _i : Fin k, 1)
      (runFin 2 fun a => runFin k fun i => readSlotIn (inp.reader i) (Wa r a)) :=
    spec_runFin 2 _ _ _ fun a => spec_runFin k (fun i x => x = inp.mval V i (Wa r a).toSet) _ _
      fun i => readSlotIn_spec V _ _
  have h2 : RWTree.Spec V (fun nav : Fin 2 → Fin k → Fin k → ℝ => ∀ a i l, (i, l) ∈ inp.G.edges →
        nav a i l = listVal (V (inp.reader i)) (L a l)) (readCost inp L)
      (runFin 2 fun a => runFin k fun i => runFin k fun l =>
        if (i, l) ∈ inp.G.edges then OracleDenseFineRootPass.readSum (inp.reader i) (L a l)
        else .pure 0) := by
    refine spec_runFin 2 _ _ _ fun a => spec_runFin k _ _ _ fun i =>
      spec_runFin k (fun l x => (i, l) ∈ inp.G.edges → x = listVal (V (inp.reader i)) (L a l))
        _ _ fun l => ?_
    split_ifs with he
    · exact (OracleDenseFineRootPass.readSum_spec V _ _).mono_post fun x hx _ => hx
    · exact .pure fun h => absurd h he
  have e : ∑ _a : Fin 2, ∑ _i : Fin k, 1 = 2 * k := by simp
  rw [e] at h1
  exact h1.bind fun wv hwv => h2.map fun nav hnav => ⟨hwv, hnav⟩

end Stage2

section Stage3

variable {n K k : ℕ}

/-- Run a tree for both values of a bit. -/
noncomputable def pairTree (f : Bool → RWTree n ℝ) : RWTree n (Bool → ℝ) :=
  (f false).bind fun x => (f true).map fun y b => if b then y else x

lemma pairTree_spec {V : Fin n → CakeValuation} (P : Bool → ℝ → Prop) (q : Bool → ℕ)
    (f : Bool → RWTree n ℝ) (h : ∀ b, RWTree.Spec V (P b) (q b) (f b)) :
    RWTree.Spec V (fun g => ∀ b, P b (g b)) (q false + q true) (pairTree f) :=
  (h false).bind fun x hx => (h true).map fun y hy b => by cases b <;> simpa

/-- **The pre-cuts**: on every edge `(i, l)` with `l` other than the back title `tb`, row `i` cuts
the prefix of `W_a` at the residual `rs a i l b` of each option `b`. -/
noncomputable def cutTree (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (tb : Fin k) (rs : Fin 2 → Fin k → Fin k → Bool → ℝ) :
    RWTree n (Fin 2 → Fin k → Fin k → Bool → ℝ) :=
  runFin 2 fun a => runFin k fun i => runFin k fun l => pairTree fun b =>
    if (i, l) ∈ inp.G.edges ∧ l ≠ tb then
      RWTree.askCut (inp.reader i) (Wa r a).leftEnd (rs a i l b)
    else .pure 0

/-- What a cut records. -/
def CutOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (a : Fin 2) (i : Fin k) (t x : ℝ) : Prop :=
  (Wa r a).leftEnd ≤ x ∧ x ≤ 1 ∧ (V (inp.reader i)).val (Set.Icc (Wa r a).leftEnd x) = t

/-- The query count of the pre-cuts. -/
noncomputable def cutCost (inp : EnclosedLevelInput n K k) (tb : Fin k) : ℕ :=
  ∑ _a : Fin 2, ∑ i : Fin k, ∑ l : Fin k,
    ((if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0) + (if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0))

lemma Wa_val_le (V : Fin n → CakeValuation) (r : FinePrelimReady n K k) (a : Fin 2) (j : Fin n) :
    (V j).val (Wa r a).toSet ≤ (V j).val (Set.Icc (Wa r a).leftEnd 1) :=
  (V j).val_mono fun _ hx => ⟨hx.1.le, hx.2.trans (Wa r a).hRight⟩

theorem cutTree_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (tb : Fin k) (rs : Fin 2 → Fin k → Fin k → Bool → ℝ)
    (hrs : ∀ a i l b, (i, l) ∈ inp.G.edges → l ≠ tb →
      0 ≤ rs a i l b ∧ rs a i l b ≤ inp.mval V i (Wa r a).toSet) :
    RWTree.Spec V (fun cp => ∀ a i l b, (i, l) ∈ inp.G.edges → l ≠ tb →
        CutOK V inp r a i (rs a i l b) (cp a i l b)) (cutCost inp tb) (cutTree inp r tb rs) := by
  unfold cutTree cutCost
  refine spec_runFin 2 _ _ _ fun a => spec_runFin k _ _ _ fun i =>
    spec_runFin k (fun l (g : Bool → ℝ) => ∀ b, (i, l) ∈ inp.G.edges → l ≠ tb →
      CutOK V inp r a i (rs a i l b) (g b)) _ _ fun l => ?_
  refine pairTree_spec (fun b x => (i, l) ∈ inp.G.edges → l ≠ tb →
    CutOK V inp r a i (rs a i l b) x) (fun _ => if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0)
    _ fun b => ?_
  split_ifs with he
  · obtain ⟨h0, h1⟩ := hrs a i l b he.1 he.2
    exact (RWTree.Spec.askCut (inp.reader i) (Wa r a).hLeft ((Wa r a).hLe.trans (Wa r a).hRight)
      h0 (h1.trans (Wa_val_le V r a _))).mono_post fun _ hx _ _ => hx
  · exact .pure fun h1 h2 => absurd ⟨h1, h2⟩ he

/-- **The reference readings of layout `0`**: `W_0`, `Z`, and every pre-cut prefix. -/
noncomputable def refTree (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (Z : CakeSlot) (tb : Fin k) (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) :
    RWTree n (ℝ × ℝ × (Fin k → Fin k → Bool → ℝ)) :=
  (readSlotIn (inp.reader inp.r_ref) (Wa r 0)).bind fun vW =>
  (readSlotIn (inp.reader inp.r_ref) Z).bind fun zr =>
  (runFin k fun i => runFin k fun l => pairTree fun b =>
    if (i, l) ∈ inp.G.edges ∧ l ≠ tb then
      readSlotIn (inp.reader inp.r_ref) ((Wa r 0).prefixAt (cp 0 i l b))
    else .pure 0).map fun rr => (vW, zr, rr)

/-- What the reference readings record. -/
def RefOK (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (Z : CakeSlot) (tb : Fin k) (cp : Fin 2 → Fin k → Fin k → Bool → ℝ)
    (x : ℝ × ℝ × (Fin k → Fin k → Bool → ℝ)) : Prop :=
  x.1 = inp.mval V inp.r_ref (Wa r 0).toSet ∧ x.2.1 = inp.mval V inp.r_ref Z.toSet ∧
    ∀ i l b, (i, l) ∈ inp.G.edges → l ≠ tb →
      x.2.2 i l b = inp.mval V inp.r_ref ((Wa r 0).prefixAt (cp 0 i l b)).toSet

/-- The query count of the reference readings. -/
noncomputable def refCost (inp : EnclosedLevelInput n K k) (tb : Fin k) : ℕ :=
  2 + ∑ i : Fin k, ∑ l : Fin k,
    ((if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0) + (if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0))

theorem refTree_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (Z : CakeSlot) (tb : Fin k)
    (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) :
    RWTree.Spec V (RefOK V inp r Z tb cp) (refCost inp tb) (refTree inp r Z tb cp) := by
  unfold refTree refCost
  have h3 : RWTree.Spec V (fun rr : Fin k → Fin k → Bool → ℝ => ∀ i l b, (i, l) ∈ inp.G.edges →
        l ≠ tb → rr i l b = inp.mval V inp.r_ref ((Wa r 0).prefixAt (cp 0 i l b)).toSet)
      (∑ i : Fin k, ∑ l : Fin k,
        ((if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0) +
          (if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0)))
      (runFin k fun i => runFin k fun l => pairTree fun b =>
        if (i, l) ∈ inp.G.edges ∧ l ≠ tb then
          readSlotIn (inp.reader inp.r_ref) ((Wa r 0).prefixAt (cp 0 i l b))
        else .pure 0) := by
    refine spec_runFin k _ _ _ fun i =>
      spec_runFin k (fun l (g : Bool → ℝ) => ∀ b, (i, l) ∈ inp.G.edges → l ≠ tb →
        g b = inp.mval V inp.r_ref ((Wa r 0).prefixAt (cp 0 i l b)).toSet) _ _ fun l => ?_
    refine pairTree_spec (fun b x => (i, l) ∈ inp.G.edges → l ≠ tb →
      x = inp.mval V inp.r_ref ((Wa r 0).prefixAt (cp 0 i l b)).toSet)
      (fun _ => if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0) _ fun b => ?_
    split_ifs with he
    · exact (readSlotIn_spec V _ _).mono_post fun _ hx _ _ => hx
    · exact .pure fun h1 h2 => absurd ⟨h1, h2⟩ he
  rw [show 2 + ∑ i : Fin k, ∑ l : Fin k,
      ((if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0) +
        (if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0)) =
      1 + (1 + ∑ i : Fin k, ∑ l : Fin k,
      ((if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0) +
        (if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0))) by ring]
  exact (readSlotIn_spec V _ _).bind fun vW hvW => (readSlotIn_spec V _ _).bind fun zr hzr =>
    h3.map fun rr hrr => ⟨hvW, hzr, hrr⟩

end Stage3

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (orientSite)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS)
open LeanCubic.UpperBound.OracleLastFineLayout (ivl)
open scoped BigOperators

/-! ## Part 5: The table that chooses the orientation

At the head of cycle `x`, flipping its pair swaps the arm at the head, so the score of row `i`
moves by `v_i(arm 1) - v_i(arm 0)` and nothing else moves there (`armsE_flip`). For the reference
buyer the two arms are equal (`OracleDenseFineRootNonNeutral.pairD_ref`), so both options of her
entry at a head cut at the same value, and we use one cut for both (`selR`). For the witness they
differ by `|pairD|`, and with the shift of Part 2 both options have the same copies, so her two
pre-cut debits differ by the interval between the two cut points.

The reference buyer's table `Tt` is minus her reading of the pre-cut debits of layout `0`. It
depends on the orientation only through the bit at each head (`Tt_loc`), it does not move at her
own entries (`Tt_ref`), and at the witness's entry it moves by her reading of the interval
(`Tt_wit`). These are the three hypotheses of the averaging of Section E.3. -/

section Table

variable {n K k : ℕ}

/-- The back title: that of the first cycle. -/
noncomputable def tbOf (inp : EnclosedLevelInput n K k) {nf : ℕ} (D : CycleSites k nf) : Fin k :=
  if h : 0 < D.c₂ then D.bk ⟨0, h⟩ else depot₀ inp

/-- The residual of option `b` at title `l`. -/
noncomputable def rsO (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (a : Fin 2) (i l : Fin k) (b : Bool) : ℝ :=
  resid inp r D nav wv a (optE D l b) i l

/-- The copies of option `b` at title `l`, capped at four. -/
noncomputable def qO (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (a : Fin 2) (i l : Fin k) (b : Bool) : ℕ :=
  min (qE inp r D nav wv a (optE D l b) i l) 4

/-- Option `b` at title `l` scores as option `false`. -/
def SameO (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ) (a : Fin 2)
    (i l : Fin k) (b : Bool) : Prop :=
  scE inp r D nav a (optE D l b) i l = scE inp r D nav a (optE D l false) i l

open Classical in
/-- The reference reading of the pre-cut prefix of option `b`: that of option `false` when the
two options score alike, since then one cut serves both. -/
noncomputable def selR (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (rr : Fin k → Fin k → Bool → ℝ) (i l : Fin k) (b : Bool) : ℝ :=
  if SameO inp r D nav 0 i l b then rr i l false else rr i l b

/-- The cut point of option `b`, clamped to the working slot. -/
noncomputable def ptO (r : FinePrelimReady n K k) (cp : Fin 2 → Fin k → Fin k → Bool → ℝ)
    (a : Fin 2) (i l : Fin k) (b : Bool) : ℝ :=
  (Wa r a).clamp (cp a i l b)

open Classical in
/-- The cut point that serves option `b`. -/
noncomputable def selP (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) (a : Fin 2) (i l : Fin k) (b : Bool) : ℝ :=
  if SameO inp r D nav a i l b then ptO r cp a i l false else ptO r cp a i l b

open Classical in
/-- **The reference buyer's table of the pre-cut debits of layout `0`**, for every orientation. -/
noncomputable def Tt (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (vrW : ℝ) (rr : Fin k → Fin k → Bool → ℝ)
    (e : Fin r.v2.lay.S.numForeground → Bool) (i l : Fin k) : ℝ :=
  if (i, l) ∈ inp.G.edges ∧ l ≠ tbOf inp D then
    -((qO inp r D nav wv 0 i l (bitAt D e l) : ℝ) * vrW + selR inp r D nav rr i l (bitAt D e l))
  else 0

/-- The interval between the witness's two cut points at the head of cycle `x`. -/
noncomputable def Jx (r : FinePrelimReady n K k) (D : CycleSites k r.v2.lay.S.numForeground)
    (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) (x : Fin D.c₂) : CakeSlot :=
  ivl (Wa r 0) (ptO r cp 0 (D.wt x) (D.hd x) false) (ptO r cp 0 (D.wt x) (D.hd x) true)

/-- The reference reading of the interval `Jx`. -/
noncomputable def rJ {nf : ℕ} (D : CycleSites k nf) (rr : Fin k → Fin k → Bool → ℝ) (x : Fin D.c₂) : ℝ :=
  |rr (D.wt x) (D.hd x) true - rr (D.wt x) (D.hd x) false|

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **Flipping the pair of cycle `x` moves only its arm at the head.** -/
lemma armsE_flip (D : CycleSites k r.v2.lay.S.numForeground) (x : Fin D.c₂)
    (hhb : D.hd x ≠ D.bk x) (e : Fin r.v2.lay.S.numForeground → Bool) (i : Fin k) :
    armsE inp r D (Function.update e (D.pr x) true) i (D.hd x) -
      armsE inp r D (Function.update e (D.pr x) false) i (D.hd x) =
      armV r i (D.pr x) 1 - armV r i (D.pr x) 0 := by
  classical
  obtain ⟨hs0, hs1⟩ := CycleSites.site_pr D (depot₀ inp) x
  unfold armsE
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (D.pr x)]
  · unfold orientSite
    simp only [Function.update_self, Fin.sum_univ_two, ite_true, Bool.false_eq_true, ite_false]
    have h0 : (0 : Fin 2).rev = 1 := rfl
    have h1 : (1 : Fin 2).rev = 0 := rfl
    rw [h0, h1, hs0, hs1]
    simp only [ite_true, ite_eq_right (Ne.symm hhb)]
    ring
  · intro s _ hs
    unfold orientSite
    rw [Function.update_of_ne hs, Function.update_of_ne hs, sub_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The score of the two options at the head of cycle `x` differ by the arm difference. -/
lemma scE_opt_hd (D : CycleSites k r.v2.lay.S.numForeground) (hinj : Function.Injective D.hd)
    (x : Fin D.c₂) (hhb : D.hd x ≠ D.bk x) (nav : Fin 2 → Fin k → Fin k → ℝ) (a : Fin 2)
    (i : Fin k) :
    scE inp r D nav a (optE D (D.hd x) false) i (D.hd x) -
      scE inp r D nav a (optE D (D.hd x) true) i (D.hd x) = pairD r (D.pr x) i := by
  have h := armsE_flip (inp := inp) D x hhb (fun _ => false) i
  rw [optE_hd D hinj, optE_hd D hinj]
  unfold scE
  unfold armV at h
  unfold pairD
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false] at h
  linarith

/-- **The reference buyer's two options at a head score alike.** -/
lemma sameO_ref (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (D : CycleSites k r.v2.lay.S.numForeground) (hinj : Function.Injective D.hd)
    (x : Fin D.c₂) (hhb : D.hd x ≠ D.bk x) (nav : Fin 2 → Fin k → Fin k → ℝ) (a : Fin 2)
    (b : Bool) : SameO inp r D nav a inp.r_ref (D.hd x) b := by
  have h := scE_opt_hd (inp := inp) D hinj x hhb nav a inp.r_ref
  rw [OracleDenseFineRootNonNeutral.pairD_ref hinp hr] at h
  unfold SameO
  cases b
  · rfl
  · linarith

/-- At a title that heads no cycle, both options are the same orientation. -/
lemma sameO_not_hd (D : CycleSites k r.v2.lay.S.numForeground) {l : Fin k}
    (hl : ¬ ∃ x, D.hd x = l) (nav : Fin 2 → Fin k → Fin k → ℝ) (a : Fin 2) (i : Fin k)
    (b : Bool) : SameO inp r D nav a i l b := by
  unfold SameO
  rw [optE_not_hd D hl, optE_not_hd D hl]

lemma sameO_false (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (a : Fin 2) (i l : Fin k) : SameO inp r D nav a i l false := rfl

/-- Options that score alike have the same copies and residual. -/
lemma qO_rsO_of_same {D : CycleSites k r.v2.lay.S.numForeground}
    {nav : Fin 2 → Fin k → Fin k → ℝ} (wv : Fin 2 → Fin k → ℝ) {a : Fin 2} {i l : Fin k}
    {b : Bool} (h : SameO inp r D nav a i l b) :
    qO inp r D nav wv a i l b = qO inp r D nav wv a i l false ∧
      rsO inp r D nav wv a i l b = rsO inp r D nav wv a i l false := by
  unfold SameO at h
  unfold qO rsO resid qE dE
  rw [h]
  exact ⟨rfl, rfl⟩

/-- **The table depends on the orientation only through the bits at the heads.** -/
lemma Tt_loc (D : CycleSites k r.v2.lay.S.numForeground)
    (nav : Fin 2 → Fin k → Fin k → ℝ) (wv : Fin 2 → Fin k → ℝ) (vrW : ℝ)
    (rr : Fin k → Fin k → Bool → ℝ) (e : Fin r.v2.lay.S.numForeground → Bool) (x : Fin D.c₂)
    (b : Bool) (i l : Fin k) (hl : l ≠ D.hd x) :
    Tt inp r D nav wv vrW rr (Function.update e (D.pr x) b) i l = Tt inp r D nav wv vrW rr e i l := by
  have hbit : bitAt D (Function.update e (D.pr x) b) l = bitAt D e l := by
    unfold bitAt
    split_ifs with h
    · have hne : D.pr h.choose ≠ D.pr x := by
        intro hp
        have := D.pr_inj hp
        exact hl (this ▸ h.choose_spec).symm
      rw [Function.update_of_ne hne]
    · rfl
  unfold Tt
  rw [hbit]

/-- **The reference buyer's entry at a head does not move.** -/
lemma Tt_ref (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp)
    (D : CycleSites k r.v2.lay.S.numForeground) (hinj : Function.Injective D.hd)
    (x : Fin D.c₂) (hhb : D.hd x ≠ D.bk x) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (vrW : ℝ) (rr : Fin k → Fin k → Bool → ℝ)
    (e : Fin r.v2.lay.S.numForeground → Bool) (b : Bool) :
    Tt inp r D nav wv vrW rr (Function.update e (D.pr x) b) inp.r_ref (D.hd x) =
      Tt inp r D nav wv vrW rr e inp.r_ref (D.hd x) := by
  have key : ∀ b', ((qO inp r D nav wv 0 inp.r_ref (D.hd x) b' : ℝ) * vrW +
      selR inp r D nav rr inp.r_ref (D.hd x) b') =
      ((qO inp r D nav wv 0 inp.r_ref (D.hd x) false : ℝ) * vrW +
      selR inp r D nav rr inp.r_ref (D.hd x) false) := by
    intro b'
    have hs := sameO_ref hinp hr D hinj x hhb nav 0 b'
    rw [(qO_rsO_of_same wv hs).1]
    unfold selR
    rw [ite_eq_left hs, ite_eq_left (sameO_false D nav 0 _ _)]
  unfold Tt
  split_ifs
  · rw [key, key (bitAt D e (D.hd x))]
  · rfl

/-- **The witness's entry at the head moves by her reading of the interval**, when both options
have the same copies and score differently. -/
lemma Tt_wit (D : CycleSites k r.v2.lay.S.numForeground) (hinj : Function.Injective D.hd)
    (nav : Fin 2 → Fin k → Fin k → ℝ) (wv : Fin 2 → Fin k → ℝ) (vrW : ℝ)
    (rr : Fin k → Fin k → Bool → ℝ) (x : Fin D.c₂)
    (hedge : (D.wt x, D.hd x) ∈ inp.G.edges ∧ D.hd x ≠ tbOf inp D)
    (hq : qO inp r D nav wv 0 (D.wt x) (D.hd x) true = qO inp r D nav wv 0 (D.wt x) (D.hd x) false)
    (hne : ¬ SameO inp r D nav 0 (D.wt x) (D.hd x) true)
    (e : Fin r.v2.lay.S.numForeground → Bool) :
    |Tt inp r D nav wv vrW rr (Function.update e (D.pr x) (!e (D.pr x))) (D.wt x) (D.hd x) -
      Tt inp r D nav wv vrW rr e (D.wt x) (D.hd x)| = rJ D rr x := by
  have hb1 : bitAt D (Function.update e (D.pr x) (!e (D.pr x))) (D.hd x) = !e (D.pr x) := by
    rw [bitAt_hd D hinj]; simp
  have hb0 : bitAt D e (D.hd x) = e (D.pr x) := bitAt_hd D hinj e x
  have hsel1 : selR inp r D nav rr (D.wt x) (D.hd x) true = rr (D.wt x) (D.hd x) true := by
    unfold selR; rw [ite_eq_right hne]
  have hsel0 : selR inp r D nav rr (D.wt x) (D.hd x) false = rr (D.wt x) (D.hd x) false := by
    unfold selR; rw [ite_eq_left (sameO_false D nav 0 _ _)]
  unfold Tt rJ
  rw [ite_eq_left hedge, ite_eq_left hedge, hb1, hb0]
  have key : ∀ A B C : ℝ, |-(A + B) - -(A + C)| = |B - C| := fun A B C => by
    rw [show -(A + B) - -(A + C) = -(B - C) by ring, abs_neg]
  cases e (D.pr x)
  · simp only [Bool.not_false]
    rw [hq, hsel1, hsel0, key]
  · simp only [Bool.not_true]
    rw [hq, hsel1, hsel0, key, abs_sub_comm]

end Table

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (orientSite)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS)
open LeanCubic.UpperBound.OracleDensePrelim (Fm)
open scoped BigOperators

/-! ## Part 6: The residuals fit in one copy, and the witnesses keep their copies

Every row values each working slot at least `F σ_i(W) / 2` (`wv_lower`), far above the deficit
`Δ ≤ 22 k² δ_s σ_i(W)` of its best title. So every residual fits in one copy, and with five copies
or more the residual of about half a copy still exceeds `Δ` (`resid_bounds`). With the shift of
Part 2, the witness of every cycle sees the same copies in both options of its pair
(`shift_good`). -/

section Fit

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- Every row values each working slot at least `F σ_i(W) / 2`. -/
lemma wv_lower (hr : r.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    Fm k / 2 * r.v2.full.sv i ≤ inp.mval V i (Wa r a).toSet := by
  have h := hr.v2.ext_valid.slot_share a i
  rw [hr.v2.W_slot a, OracleDensePrelimV2.F_slot_eq, ← hr.v2.sv_eq i] at h
  exact h

/-- **The residuals fit in one copy**, and with five copies or more they exceed
`22 k² δ_s σ_i(W)`. -/
theorem resid_bounds (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hok : FgOK inp r)
    (D : CycleSites k r.v2.lay.S.numForeground) (hc : D.c₂ ≤ k)
    (nav : Fin 2 → Fin k → Fin k → ℝ) {wv : Fin 2 → Fin k → ℝ}
    (hwv : ∀ a i, wv a i = inp.mval V i (Wa r a).toSet) (a : Fin 2) (ε : Fin D.c₂ → Bool)
    {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    0 ≤ resid inp r D nav wv a (D.lift ε) i l ∧ resid inp r D nav wv a (D.lift ε) i l ≤ wv a i ∧
      (4 < qE inp r D nav wv a (D.lift ε) i l →
        22 * (k : ℝ) ^ 2 * δS k * r.v2.full.sv i ≤ resid inp r D nav wv a (D.lift ε) i l) := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hd := dE_nonneg D hinp hr nav wv a ε hil
  have hW := wv_lower hr a i
  rw [← hwv] at hW
  have hsv := OracleDenseC2Prelim.sv_pos hinp hr.v2.sv_eq i
  have hδ := OracleDenseC2Prelim.δS_pos hk1
  have hF := OracleDensePrelim.Fm_pos hk1
  have hW0 : 0 < wv a i := lt_of_lt_of_le (by positivity) hW
  have hkey := k2_δS_le hk1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hc' : (D.c₂ : ℝ) ≤ k := by exact_mod_cast hc
  have hsc := abs_le.mp (scE_sub_le hinp hr hok D nav a (fun _ => false) (D.lift ε) i l)
  have hδsv := mul_pos hδ hsv
  have h1 : 2 * (D.c₂ : ℝ) * δS k * r.v2.full.sv i ≤ 2 * (k : ℝ) ^ 2 * δS k * r.v2.full.sv i := by
    have : (D.c₂ : ℝ) ≤ (k : ℝ) ^ 2 := hc'.trans (by nlinarith)
    nlinarith
  have h2 : 60 * (k : ℝ) ^ 2 * δS k * r.v2.full.sv i ≤ wv a i / 2 := by
    have : 30 * (k : ℝ) ^ 2 * δS k * r.v2.full.sv i ≤ Fm k / 8 * r.v2.full.sv i :=
      by nlinarith
    nlinarith
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 * δS k * r.v2.full.sv i := by positivity
  obtain ⟨hb4, hb5⟩ := bk5_bounds (W := wv a i) hd
  unfold resid
  split_ifs with hq
  · obtain ⟨hlo, hhi⟩ := hb4 hq
    unfold qE at hq ⊢
    refine ⟨by linarith, by linarith, fun h => absurd hq (by omega)⟩
  · refine ⟨by nlinarith, by nlinarith, fun _ => by nlinarith⟩

/-- **The deficit of the best title is below one copy.** -/
lemma Delta_lt_W (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hok : FgOK inp r)
    (D : CycleSites k r.v2.lay.S.numForeground) (hc : D.c₂ ≤ k)
    (nav : Fin 2 → Fin k → Fin k → ℝ) {wv : Fin 2 → Fin k → ℝ}
    (hwv : ∀ a i, wv a i = inp.mval V i (Wa r a).toSet) (a : Fin 2) (ε : Fin D.c₂ → Bool)
    (i : Fin k) :
    Utgt inp r D nav wv a i - capE inp r D nav a (D.lift ε) i ≤
        22 * (k : ℝ) ^ 2 * δS k * r.v2.full.sv i ∧
      22 * (k : ℝ) ^ 2 * δS k * r.v2.full.sv i < wv a i := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  refine ⟨Delta_le hinp hr hok D hc nav wv a ε i, ?_⟩
  have hW := wv_lower hr a i
  rw [← hwv] at hW
  have hsv := OracleDenseC2Prelim.sv_pos hinp hr.v2.sv_eq i
  have hF := OracleDensePrelim.Fm_pos hk1
  have hkey := k2_δS_le hk1
  have : 30 * (k : ℝ) ^ 2 * δS k * r.v2.full.sv i ≤ Fm k / 8 * r.v2.full.sv i := by nlinarith
  nlinarith

end Fit

section Shift

variable {n K k : ℕ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The witnesses keep their copies.** Under the shift of row `i`, every cycle that `i`
witnesses has the same copies in both options of its pair. -/
theorem shift_good (hinp : inp.Valid j₀ V) (hr : r.Valid j₀ V inp) (hok : FgOK inp r)
    (D : CycleSites k r.v2.lay.S.numForeground) (hc : D.c₂ ≤ k)
    (nav : Fin 2 → Fin k → Fin k → ℝ) (wv : Fin 2 → Fin k → ℝ) (x : Fin D.c₂) :
    qE inp r D nav wv 0 (optE D (D.hd x) false) (D.wt x) (D.hd x) =
      qE inp r D nav wv 0 (optE D (D.hd x) true) (D.wt x) (D.hd x) := by
  classical
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  set i := D.wt x with hi
  set sc : Fin D.c₂ → Bool → ℝ := fun y b => scE inp r D nav 0 (optE D (D.hd y) b) i (D.hd y)
  set X : Finset (Fin D.c₂) := Finset.univ.filter fun y => D.wt y = i
  have hX : X.card ≤ k := (Finset.card_le_univ X).trans (by simpa using hc)
  set lo : Fin D.c₂ → ℝ := fun y => Umax inp r D nav 0 i - max (sc y false) (sc y true)
  set hi' : Fin D.c₂ → ℝ := fun y => Umax inp r D nav 0 i - min (sc y false) (sc y true)
  have hsv := OracleDenseC2Prelim.sv_pos hinp hr.v2.sv_eq i
  have hδ := OracleDenseC2Prelim.δS_pos hk1
  have hs : ∀ y ∈ X, hi' y - lo y < stepB r i := by
    intro y _
    have h := scE_sub_le hinp hr hok D nav 0 (optE D (D.hd y) false) (optE D (D.hd y) true) i
      (D.hd y)
    have hc' : (D.c₂ : ℝ) ≤ k := by exact_mod_cast hc
    have e : hi' y - lo y = |sc y false - sc y true| := by
      simp only [hi', lo]
      rw [show Umax inp r D nav 0 i - min (sc y false) (sc y true) -
          (Umax inp r D nav 0 i - max (sc y false) (sc y true)) =
          max (sc y false) (sc y true) - min (sc y false) (sc y true) by ring,
        max_sub_min_eq_abs']
    rw [e]
    have : 2 * (D.c₂ : ℝ) * δS k * r.v2.full.sv i < 4 * k * δS k * r.v2.full.sv i := by
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have := mul_pos hδ hsv
      nlinarith
    unfold stepB
    linarith
  obtain ⟨t, ht, hgood⟩ := exists_good_shift X hX (wv 0 i) (stepB r i) lo hi' hs
  have hex : ∃ t, t < 5 * k + 1 ∧ ∀ y, D.wt y = i →
      bk5 (wv 0 i) (dWit inp r D nav i t y false) = bk5 (wv 0 i) (dWit inp r D nav i t y true) := by
    refine ⟨t, ht, fun y hy => ?_⟩
    have hyX : y ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    have hmem : ∀ b, lo y + t * stepB r i ≤ dWit inp r D nav i t y b ∧
        dWit inp r D nav i t y b ≤ hi' y + t * stepB r i := by
      intro b
      have h1 : min (sc y false) (sc y true) ≤ sc y b := by
        cases b
        · exact min_le_left _ _
        · exact min_le_right _ _
      have h2 : sc y b ≤ max (sc y false) (sc y true) := by
        cases b
        · exact le_max_left _ _
        · exact le_max_right _ _
      unfold dWit
      simp only [lo, hi', sc] at h1 h2 ⊢
      constructor <;> linarith
    exact bk5_eq_of_good (hmem false) (hmem true) fun q hq1 hq5 =>
      hgood y hyX q hq1 hq5
  have hshift : ∀ y, D.wt y = i → bk5 (wv 0 i) (dWit inp r D nav i (shiftT inp r D nav wv i) y false) =
      bk5 (wv 0 i) (dWit inp r D nav i (shiftT inp r D nav wv i) y true) := by
    have e : shiftT inp r D nav wv i = Nat.find hex := by
      unfold shiftT; rw [dite_eq_left hex]
    rw [e]
    exact (Nat.find_spec hex).2
  have hd : ∀ b, dE inp r D nav wv 0 (optE D (D.hd x) b) i (D.hd x) =
      dWit inp r D nav i (shiftT inp r D nav wv i) x b := by
    intro b
    unfold dE Utgt dWit
    simp
  unfold qE
  rw [hd, hd]
  exact hshift x rfl

/-- The witness's two options score differently. -/
lemma wit_not_same (D : CycleSites k r.v2.lay.S.numForeground) (hinj : Function.Injective D.hd)
    (x : Fin D.c₂) (hhb : D.hd x ≠ D.bk x) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (hgap : 0 < |pairD r (D.pr x) (D.wt x)|) :
    ¬ SameO inp r D nav 0 (D.wt x) (D.hd x) true := by
  intro h
  have h2 := scE_opt_hd (inp := inp) D hinj x hhb nav 0 (D.wt x)
  unfold SameO at h
  rw [h, sub_self] at h2
  rw [← h2, abs_zero] at hgap
  exact lt_irrefl 0 hgap

end Shift

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (orientSite)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS)
open LeanCubic.UpperBound.OracleLastFineLayout (ivl ivl_sub val_ivl)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open scoped BigOperators

/-! ## Part 7: The debits of the chosen orientation

After the orientation is chosen, each row's cap is its largest score `c_i` in that orientation, and
its target exceeds the cap by `Δ_i = U_i - c_i`. Row `i` cuts its back title, and we take as `H_i`
the prefix of `W_a` up to the least cut point among the titles with no whole copy (`hpt`). The
title of this point attains the cap, so `H_i` is worth exactly `Δ_i` to row `i` (`hpt_val`). The
debit of every title is its pre-cut list with `H_i` removed from its first piece (`debZ`). So row
`i` reads its debit at exactly `c_i` minus its score, or at four copies or more
(`listVal_debZ`), the title of the least point carries no debit, and the reference buyer reads every
debit of layout `0` as her reading of the pre-cut list less her reading of `H_i`
(`refVal_debZ`). -/

section Congr

variable {n K k : ℕ} {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}

/-- An orientation moves the arms of a pair at `l` only through the pair's own bit. -/
lemma inner_congr (D : CycleSites k r.v2.lay.S.numForeground)
    (e e' : Fin r.v2.lay.S.numForeground → Bool) (i l : Fin k) (s : Fin r.v2.lay.S.numForeground)
    (h : e s = e' s ∨ (D.site (depot₀ inp) s 0 ≠ l ∧ D.site (depot₀ inp) s 1 ≠ l)) :
    (∑ b : Fin 2, if orientSite (D.site (depot₀ inp)) e s b = l then armV r i s b else 0) =
      ∑ b : Fin 2, if orientSite (D.site (depot₀ inp)) e' s b = l then armV r i s b else 0 := by
  rcases h with h | ⟨h0, h1⟩
  · unfold orientSite; rw [h]
  · have hz : ∀ (f : Fin r.v2.lay.S.numForeground → Bool) (b : Fin 2),
        orientSite (D.site (depot₀ inp)) f s b ≠ l := by
      intro f b
      unfold orientSite
      split_ifs <;> fin_cases b <;> simpa using (by first | exact h0 | exact h1)
    simp only [hz, ite_false]

/-- **The score at a title other than the back title depends only on the bit there.** -/
lemma scE_bit (D : CycleSites k r.v2.lay.S.numForeground) (hinj : Function.Injective D.hd)
    {l : Fin k} (hbk : ∀ x, D.bk x ≠ l) (nav : Fin 2 → Fin k → Fin k → ℝ) (a : Fin 2)
    (e : Fin r.v2.lay.S.numForeground → Bool) (i : Fin k) :
    scE inp r D nav a e i l = scE inp r D nav a (optE D l (bitAt D e l)) i l := by
  classical
  unfold scE armsE
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : ∃ x, D.pr x = s
  · obtain ⟨x, rfl⟩ := hs
    obtain ⟨hs0, hs1⟩ := CycleSites.site_pr D (depot₀ inp) x
    refine inner_congr D _ _ i l _ ?_
    by_cases hx : D.hd x = l
    · subst hx
      left
      rw [optE_hd D hinj, bitAt_hd D hinj, Function.update_self]
    · right
      rw [hs0, hs1]
      exact ⟨hx, hbk x⟩
  · exact inner_eq_of_not_mem D _ _ i l s hs

end Congr

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (orientSite)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS)
open LeanCubic.UpperBound.OracleLastFineLayout (ivl ivl_sub val_ivl)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open scoped BigOperators

section Debits

variable {n K k : ℕ}

/-- The cut point of row `i` at title `l` in orientation `e`: the back title's own cut, or the
pre-cut of the bit at `l`. -/
noncomputable def ptE (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) (cb : Fin 2 → Fin k → ℝ)
    (e : Fin r.v2.lay.S.numForeground → Bool) (a : Fin 2) (i l : Fin k) : ℝ :=
  if l = tbOf inp D then (Wa r a).clamp (cb a i) else selP inp r D nav cp a i l (bitAt D e l)

open Classical in
/-- The titles of row `i` whose deficit covers no whole copy. -/
noncomputable def B0 (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (e : Fin r.v2.lay.S.numForeground → Bool) (a : Fin 2) (i : Fin k) :
    Finset (Fin k) :=
  Finset.univ.filter fun l => (i, l) ∈ inp.G.edges ∧ qE inp r D nav wv a e i l = 0

open Classical in
/-- **The end point of `H_i`**: the least cut point among the titles without a whole copy. -/
noncomputable def hpt (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) (cb : Fin 2 → Fin k → ℝ)
    (e : Fin r.v2.lay.S.numForeground → Bool) (a : Fin 2) (i : Fin k) : ℝ :=
  if h : (B0 inp r D nav wv e a i).Nonempty then
    (B0 inp r D nav wv e a i).inf' h (ptE inp r D nav cp cb e a i)
  else (Wa r a).leftEnd

open Classical in
/-- **The debit of row `i` at title `l`**: the pre-cut list with `H_i` removed from its first
piece. Without a whole copy, the interval between `H_i` and the cut point, empty at the point of
`H_i` itself. Otherwise the rest of the first copy, the other copies up to four, and the residual
prefix. -/
noncomputable def debZ (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) (cb : Fin 2 → Fin k → ℝ)
    (e : Fin r.v2.lay.S.numForeground → Bool) (a : Fin 2) (i l : Fin k) : List CakeSlot :=
  if (i, l) ∈ inp.G.edges then
    if qE inp r D nav wv a e i l = 0 then
      (if ptE inp r D nav cp cb e a i l = hpt inp r D nav wv cp cb e a i then []
       else [ivl (Wa r a) (hpt inp r D nav wv cp cb e a i) (ptE inp r D nav cp cb e a i l)])
    else ivl (Wa r a) (hpt inp r D nav wv cp cb e a i) (Wa r a).rightEnd ::
      (List.replicate (min (qE inp r D nav wv a e i l) 4 - 1) (Wa r a) ++
        [(Wa r a).prefixAt (ptE inp r D nav cp cb e a i l)])
  else []

variable {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}
  {D : CycleSites k r.v2.lay.S.numForeground} {nav : Fin 2 → Fin k → Fin k → ℝ}
  {wv : Fin 2 → Fin k → ℝ} {cp : Fin 2 → Fin k → Fin k → Bool → ℝ} {cb : Fin 2 → Fin k → ℝ}
  {e : Fin r.v2.lay.S.numForeground → Bool}

lemma debZ_len (a : Fin 2) (i l : Fin k) :
    (debZ inp r D nav wv cp cb e a i l).length ≤ 5 := by
  classical
  unfold debZ
  split_ifs
  · simp
  · simp
  · simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  · simp

lemma debZ_sub (a : Fin 2) (i l : Fin k) :
    ∀ S ∈ debZ inp r D nav wv cp cb e a i l, S.toSet ⊆ (Wa r a).toSet := by
  classical
  intro S hS
  unfold debZ at hS
  split_ifs at hS
  · cases hS
  · rw [List.mem_singleton.mp hS]; exact ivl_sub _ _ _
  · rcases List.mem_cons.mp hS with h | h
    · rw [h]; exact ivl_sub _ _ _
    · rcases List.mem_append.mp h with h | h
      · rw [List.eq_of_mem_replicate h]
      · rw [List.mem_singleton.mp h]; exact CakeSlot.prefixAt_subset _ _
  · cases hS

lemma ptE_mem (a : Fin 2) (i l : Fin k) :
    (Wa r a).leftEnd ≤ ptE inp r D nav cp cb e a i l ∧
      ptE inp r D nav cp cb e a i l ≤ (Wa r a).rightEnd := by
  classical
  unfold ptE selP ptO
  split_ifs <;> exact ⟨CakeSlot.leftEnd_le_clamp _ _, CakeSlot.clamp_le_rightEnd _ _⟩

lemma hpt_mem (a : Fin 2) (i : Fin k) :
    (Wa r a).leftEnd ≤ hpt inp r D nav wv cp cb e a i ∧
      hpt inp r D nav wv cp cb e a i ≤ (Wa r a).rightEnd := by
  classical
  unfold hpt
  split_ifs with h
  · obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_inf' h (ptE inp r D nav cp cb e a i)
    rw [hl]; exact ptE_mem a i l
  · exact ⟨le_rfl, (Wa r a).hLe⟩

lemma hpt_le {a : Fin 2} {i l : Fin k} (hl : l ∈ B0 inp r D nav wv e a i) :
    hpt inp r D nav wv cp cb e a i ≤ ptE inp r D nav cp cb e a i l := by
  classical
  have h : (B0 inp r D nav wv e a i).Nonempty := ⟨l, hl⟩
  unfold hpt
  rw [dite_eq_left h]
  exact Finset.inf'_le _ hl

/-- The prefix at a clamped point is the prefix at the point. -/
lemma prefixAt_clamp (S : CakeSlot) (x : ℝ) :
    (S.prefixAt (S.clamp x)).toSet = (S.prefixAt x).toSet := by
  simp only [CakeSlot.prefixAt, CakeSlot.toSet]
  rw [S.clamp_eq_of_mem (S.leftEnd_le_clamp x) (S.clamp_le_rightEnd x)]

lemma prefixAt_rightEnd (S : CakeSlot) : (S.prefixAt S.rightEnd).toSet = S.toSet := by
  simp only [CakeSlot.prefixAt, CakeSlot.toSet]
  rw [S.clamp_eq_of_mem S.hLe le_rfl]

/-- The value of an interval between two ordered points of a slot. -/
lemma val_ivl_le (v : CakeValuation) (S : CakeSlot) {p q : ℝ}
    (hp : S.leftEnd ≤ p ∧ p ≤ S.rightEnd) (hq : S.leftEnd ≤ q ∧ q ≤ S.rightEnd) (hpq : p ≤ q) :
    v.val (ivl S p q).toSet = v.val (S.prefixAt q).toSet - v.val (S.prefixAt p).toSet := by
  rw [val_ivl v S hp hq, abs_sub_comm]
  exact abs_of_nonneg (sub_nonneg.mpr (v.val_mono (S.prefixAt_mono hpq)))

lemma listVal_replicate' (v : CakeValuation) (m : ℕ) (S : CakeSlot) :
    listVal v (List.replicate m S) = m * v.val S.toSet := by
  unfold listVal
  rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]

/-- **The value of a debit in any measure**: `min q 4` copies plus the cut prefix, less `H_i`. -/
theorem listVal_debZ (v : CakeValuation) {a : Fin 2} {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    listVal v (debZ inp r D nav wv cp cb e a i l) =
      (min (qE inp r D nav wv a e i l) 4 : ℕ) * v.val (Wa r a).toSet +
        v.val ((Wa r a).prefixAt (ptE inp r D nav cp cb e a i l)).toSet -
        v.val ((Wa r a).prefixAt (hpt inp r D nav wv cp cb e a i)).toSet := by
  classical
  have hp := ptE_mem (inp := inp) (D := D) (nav := nav) (cp := cp) (cb := cb) (e := e) a i l
  have hh := hpt_mem (inp := inp) (D := D) (nav := nav) (wv := wv) (cp := cp) (cb := cb) (e := e) a i
  unfold debZ
  rw [ite_eq_left_iff.mpr fun h => absurd hil h]
  by_cases hq : qE inp r D nav wv a e i l = 0
  · have hB : l ∈ B0 inp r D nav wv e a i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil, hq⟩
    rw [ite_eq_left_iff.mpr fun h => absurd hq h, hq]
    simp only [Nat.zero_min, Nat.cast_zero, zero_mul, zero_add]
    split_ifs with he
    · rw [he]; simp [listVal]
    · unfold listVal
      rw [List.map_singleton, List.sum_singleton, val_ivl_le v _ hh hp (hpt_le hB)]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hq]
    have hm : 1 ≤ min (qE inp r D nav wv a e i l) 4 := by omega
    have e1 : listVal v (ivl (Wa r a) (hpt inp r D nav wv cp cb e a i) (Wa r a).rightEnd ::
        (List.replicate (min (qE inp r D nav wv a e i l) 4 - 1) (Wa r a) ++
          [(Wa r a).prefixAt (ptE inp r D nav cp cb e a i l)])) =
        v.val (ivl (Wa r a) (hpt inp r D nav wv cp cb e a i) (Wa r a).rightEnd).toSet +
          listVal v (List.replicate (min (qE inp r D nav wv a e i l) 4 - 1) (Wa r a)) +
          v.val ((Wa r a).prefixAt (ptE inp r D nav cp cb e a i l)).toSet := by
      unfold listVal
      simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil,
        List.sum_nil]
      ring
    rw [e1, listVal_replicate', val_ivl_le v _ hh ⟨(Wa r a).hLe, le_rfl⟩ hh.2,
      prefixAt_rightEnd]
    have : ((min (qE inp r D nav wv a e i l) 4 - 1 : ℕ) : ℝ) =
        ((min (qE inp r D nav wv a e i l) 4 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub hm]; simp
    rw [this]
    ring

end Debits

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (orientSite)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS)
open LeanCubic.UpperBound.OracleLastFineLayout (ivl ivl_sub val_ivl)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open scoped BigOperators

section DebitValues

variable {n K k : ℕ}

/-- What the trial knows before the orientation: valid entrance and hand-off, the arm comparison,
common-back cycle sites with distinct heads, exact readings of the working slots, and the
pre-cuts at their residuals. -/
structure PreOK (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (D : CycleSites k r.v2.lay.S.numForeground)
    (nav : Fin 2 → Fin k → Fin k → ℝ) (wv : Fin 2 → Fin k → ℝ)
    (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) : Prop where
  hinp : inp.Valid j₀ V
  hr : r.Valid j₀ V inp
  hok : FgOK inp r
  hc : D.c₂ ≤ k
  hinj : Function.Injective D.hd
  hbk : ∀ x, D.bk x = tbOf inp D
  hhd : ∀ x, D.hd x ≠ tbOf inp D
  hwv : ∀ a i, wv a i = inp.mval V i (Wa r a).toSet
  hcp : ∀ a i l b, (i, l) ∈ inp.G.edges → l ≠ tbOf inp D →
    CutOK V inp r a i (rsO inp r D nav wv a i l b) (cp a i l b)

variable {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
  {r : FinePrelimReady n K k} {D : CycleSites k r.v2.lay.S.numForeground}
  {nav : Fin 2 → Fin k → Fin k → ℝ} {wv : Fin 2 → Fin k → ℝ}
  {cp : Fin 2 → Fin k → Fin k → Bool → ℝ} {cb : Fin 2 → Fin k → ℝ}

/-- The residual and the copies depend on the orientation only through the score. -/
lemma resid_congr {a : Fin 2} {e e' : Fin r.v2.lay.S.numForeground → Bool} {i l : Fin k}
    (h : scE inp r D nav a e i l = scE inp r D nav a e' i l) :
    resid inp r D nav wv a e i l = resid inp r D nav wv a e' i l ∧
      qE inp r D nav wv a e i l = qE inp r D nav wv a e' i l := by
  unfold resid qE dE
  rw [h]
  exact ⟨rfl, rfl⟩

lemma not_tb_bk (h : PreOK V j₀ inp r D nav wv cp) {l : Fin k} (hl : l ≠ tbOf inp D) :
    ∀ x, D.bk x ≠ l := fun x hx => hl (hx ▸ h.hbk x)

/-- At a title other than the back title, the chosen cut serves the bit of the orientation. -/
lemma selP_val (h : PreOK V j₀ inp r D nav wv cp) (ε : Fin D.c₂ → Bool) {a : Fin 2} {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) (hl : l ≠ tbOf inp D) :
    inp.mval V i ((Wa r a).prefixAt (selP inp r D nav cp a i l (bitAt D (D.lift ε) l))).toSet =
      resid inp r D nav wv a (D.lift ε) i l := by
  classical
  set b := bitAt D (D.lift ε) l
  have hcong := scE_bit (inp := inp) D h.hinj (not_tb_bk h hl) nav a (D.lift ε) i
  have hval : ∀ b', inp.mval V i ((Wa r a).prefixAt (ptO r cp a i l b')).toSet =
      rsO inp r D nav wv a i l b' := by
    intro b'
    obtain ⟨hx, -, hv⟩ := h.hcp a i l b' hil hl
    obtain ⟨ε', hε'⟩ := optE_lift D l b'
    have hb := resid_bounds h.hinp h.hr h.hok D h.hc nav h.hwv a ε' hil
    rw [← hε'] at hb
    have hW := h.hwv a i
    unfold ptO
    unfold EnclosedLevelInput.mval at hW ⊢
    rw [prefixAt_clamp]
    exact OracleDenseAuditF5.prefix_val _ _ hx hv (by rw [← hW]; exact hb.2.1)
  have hres : resid inp r D nav wv a (D.lift ε) i l = rsO inp r D nav wv a i l b :=
    (resid_congr hcong).1
  unfold selP
  split_ifs with hs
  · rw [hval, hres, (qO_rsO_of_same wv hs).2]
  · rw [hval, hres]

/-- **Row `i` reads the prefix at its cut point at the residual.** -/
lemma ptE_val (h : PreOK V j₀ inp r D nav wv cp) (ε : Fin D.c₂ → Bool)
    (hcb : ∀ a i, (i, tbOf inp D) ∈ inp.G.edges →
      CutOK V inp r a i (resid inp r D nav wv a (D.lift ε) i (tbOf inp D)) (cb a i))
    {a : Fin 2} {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    inp.mval V i ((Wa r a).prefixAt (ptE inp r D nav cp cb (D.lift ε) a i l)).toSet =
      resid inp r D nav wv a (D.lift ε) i l := by
  classical
  unfold ptE
  split_ifs with hl
  · subst hl
    obtain ⟨hx, -, hv⟩ := hcb a i hil
    have hb := resid_bounds h.hinp h.hr h.hok D h.hc nav h.hwv a ε hil
    have hW := h.hwv a i
    unfold EnclosedLevelInput.mval at hW ⊢
    rw [prefixAt_clamp]
    exact OracleDenseAuditF5.prefix_val _ _ hx hv (by rw [← hW]; exact hb.2.1)
  · exact selP_val h ε hil hl

/-- Every row has a title of largest score in every orientation. -/
lemma exists_argmax (h : PreOK V j₀ inp r D nav wv cp) (a : Fin 2) (e : Fin r.v2.lay.S.numForeground → Bool)
    (i : Fin k) : ∃ l, (i, l) ∈ inp.G.edges ∧
      scE inp r D nav a e i l = capE inp r D nav a e i := by
  have hM := h.hinp.matching i
  have hne : (inp.G.neighbors i).Nonempty := ⟨inp.M₀ i, inp.G.mem_neighbors.mpr hM⟩
  obtain ⟨l, hl, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun l => scE inp r D nav a e i l)
  refine ⟨l, inp.G.mem_neighbors.mp hl, ?_⟩
  unfold capE
  simp only [BipOpenGraph.openRowMax, hne, ↓reduceDIte]
  exact hmax.symm

/-- **`H_i` is worth the deficit `Δ_i` of the best title**, and some title without a whole copy
has its cut point at the end of `H_i`. -/
theorem hpt_val (h : PreOK V j₀ inp r D nav wv cp) (ε : Fin D.c₂ → Bool)
    (hcb : ∀ a i, (i, tbOf inp D) ∈ inp.G.edges →
      CutOK V inp r a i (resid inp r D nav wv a (D.lift ε) i (tbOf inp D)) (cb a i))
    (a : Fin 2) (i : Fin k) :
    inp.mval V i ((Wa r a).prefixAt (hpt inp r D nav wv cp cb (D.lift ε) a i)).toSet =
        Utgt inp r D nav wv a i - capE inp r D nav a (D.lift ε) i ∧
      ∃ l ∈ B0 inp r D nav wv (D.lift ε) a i,
        ptE inp r D nav cp cb (D.lift ε) a i l = hpt inp r D nav wv cp cb (D.lift ε) a i := by
  classical
  set e := D.lift ε
  obtain ⟨l₀, hl₀, hmax⟩ := exists_argmax h a e i
  obtain ⟨hΔ, hΔW⟩ := Delta_lt_W h.hinp h.hr h.hok D h.hc nav h.hwv a ε i
  have hΔ0 : 0 ≤ Utgt inp r D nav wv a i - capE inp r D nav a e i := by
    have := dE_nonneg D h.hinp h.hr nav wv a ε hl₀
    unfold dE at this; rw [hmax] at this; exact this
  have hd₀ : dE inp r D nav wv a e i l₀ = Utgt inp r D nav wv a i - capE inp r D nav a e i := by
    unfold dE; rw [hmax]
  have hq₀ : qE inp r D nav wv a e i l₀ = 0 := by
    unfold qE bk5; rw [hd₀]; simp only [ite_eq_left_iff]; intro hn; exact absurd (by linarith) hn
  have hB₀ : l₀ ∈ B0 inp r D nav wv e a i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀, hq₀⟩
  have hne : (B0 inp r D nav wv e a i).Nonempty := ⟨l₀, hB₀⟩
  obtain ⟨l₁, hB₁, hl₁⟩ := Finset.exists_mem_eq_inf' hne (ptE inp r D nav cp cb e a i)
  have hh : hpt inp r D nav wv cp cb e a i = ptE inp r D nav cp cb e a i l₁ := by
    unfold hpt; rw [dite_eq_left hne]; exact hl₁
  have hl₁e : (i, l₁) ∈ inp.G.edges := (Finset.mem_filter.mp hB₁).2.1
  have hq₁ : qE inp r D nav wv a e i l₁ = 0 := (Finset.mem_filter.mp hB₁).2.2
  -- in a title without a whole copy, the residual is the deficit
  have hres : ∀ l, qE inp r D nav wv a e i l = 0 →
      resid inp r D nav wv a e i l = dE inp r D nav wv a e i l := by
    intro l hq
    unfold resid
    rw [ite_eq_left_iff.mpr fun h' => absurd (by omega) h', hq]
    simp
  have hv₀ := ptE_val h ε hcb hl₀ (a := a)
  have hv₁ := ptE_val h ε hcb hl₁e (a := a)
  rw [hres l₀ hq₀, hd₀] at hv₀
  rw [hres l₁ hq₁] at hv₁
  have hle : ptE inp r D nav cp cb e a i l₁ ≤ ptE inp r D nav cp cb e a i l₀ := by
    rw [← hh]; exact hpt_le hB₀
  have hmono := (V (inp.reader i)).val_mono ((Wa r a).prefixAt_mono hle)
  have hsc : scE inp r D nav a e i l₁ ≤ capE inp r D nav a e i :=
    BipOpenGraph.le_openRowMax (fun i l => scE inp r D nav a e i l) hl₁e
  have hd₁ : dE inp r D nav wv a e i l₁ = Utgt inp r D nav wv a i - capE inp r D nav a e i := by
    unfold EnclosedLevelInput.mval at hv₀ hv₁
    unfold dE at hv₁ ⊢
    unfold dE at hd₀
    linarith
  refine ⟨?_, l₁, hB₁, hh.symm⟩
  rw [hh, hv₁, hd₁]

/-- **Row `i` reads every debit at its cap minus its score**, or at four copies or more. -/
theorem rowVal_debZ (h : PreOK V j₀ inp r D nav wv cp) (ε : Fin D.c₂ → Bool)
    (hcb : ∀ a i, (i, tbOf inp D) ∈ inp.G.edges →
      CutOK V inp r a i (resid inp r D nav wv a (D.lift ε) i (tbOf inp D)) (cb a i))
    (a : Fin 2) {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    listVal (V (inp.reader i)) (debZ inp r D nav wv cp cb (D.lift ε) a i l) ≤
        capE inp r D nav a (D.lift ε) i - scE inp r D nav a (D.lift ε) i l ∧
      (listVal (V (inp.reader i)) (debZ inp r D nav wv cp cb (D.lift ε) a i l) <
          4 * inp.mval V i (Wa r a).toSet →
        capE inp r D nav a (D.lift ε) i - scE inp r D nav a (D.lift ε) i l ≤
          listVal (V (inp.reader i)) (debZ inp r D nav wv cp cb (D.lift ε) a i l)) := by
  have hk1 : 1 ≤ k := by have := h.hinp.two_le_k; omega
  set e := D.lift ε
  have hL := listVal_debZ (V (inp.reader i)) (inp := inp) (D := D) (nav := nav) (wv := wv)
    (cp := cp) (cb := cb) (e := e) (a := a) hil
  have hP := ptE_val h ε hcb hil (a := a)
  have hH := (hpt_val h ε hcb a i).1
  unfold EnclosedLevelInput.mval at hP hH
  rw [hP, hH] at hL
  obtain ⟨hr0, hrW, hrtop⟩ := resid_bounds h.hinp h.hr h.hok D h.hc nav h.hwv a ε hil
  obtain ⟨hΔ, -⟩ := Delta_lt_W h.hinp h.hr h.hok D h.hc nav h.hwv a ε i
  have hd := dE_nonneg D h.hinp h.hr nav wv a ε hil
  have hW : wv a i = (V (inp.reader i)).val (Wa r a).toSet := h.hwv a i
  obtain ⟨hb4, hb5⟩ := bk5_bounds (W := wv a i) hd
  have hdd : dE inp r D nav wv a e i l - (Utgt inp r D nav wv a i - capE inp r D nav a e i) =
      capE inp r D nav a e i - scE inp r D nav a e i l := by unfold dE; ring
  unfold EnclosedLevelInput.mval
  rw [hL, ← hW, ← hdd]
  by_cases hq : qE inp r D nav wv a e i l ≤ 4
  · have hres : resid inp r D nav wv a e i l =
        dE inp r D nav wv a e i l - (qE inp r D nav wv a e i l : ℝ) * wv a i := by
      unfold resid; rw [ite_eq_left_iff.mpr fun h' => absurd hq h']
    rw [hres, min_eq_left hq]
    constructor
    · linarith
    · intro _; linarith
  · have hle5 : qE inp r D nav wv a e i l ≤ 5 := bk5_le _ _
    have h5 : qE inp r D nav wv a e i l = 5 := by omega
    have hd5 := hb5 h5
    rw [h5]
    have htop := hrtop (by show 4 < qE inp r D nav wv a e i l; omega)
    simp only [show min 5 4 = 4 from rfl, Nat.cast_ofNat]
    constructor
    · linarith
    · intro hlt; exfalso; linarith

/-- **The title at the end of `H_i` carries no debit.** -/
lemma free_debZ (h : PreOK V j₀ inp r D nav wv cp) (ε : Fin D.c₂ → Bool)
    (hcb : ∀ a i, (i, tbOf inp D) ∈ inp.G.edges →
      CutOK V inp r a i (resid inp r D nav wv a (D.lift ε) i (tbOf inp D)) (cb a i))
    (a : Fin 2) (i : Fin k) :
    ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ debZ inp r D nav wv cp cb (D.lift ε) a i x₀ = [] := by
  classical
  obtain ⟨-, l, hB, hl⟩ := hpt_val h ε hcb a i
  obtain ⟨-, hle, hq⟩ := Finset.mem_filter.mp hB
  refine ⟨l, hle, ?_⟩
  unfold debZ
  rw [ite_eq_left_iff.mpr fun h' => absurd hle h', ite_eq_left_iff.mpr fun h' => absurd hq h',
    ite_eq_left_iff.mpr fun h' => absurd hl h']

/-- **The reference buyer reads each debit of layout `0` as her reading of the pre-cut list less
her reading of `H_i`**, at every title other than the back title. -/
theorem refVal_debZ (h : PreOK V j₀ inp r D nav wv cp) (ε : Fin D.c₂ → Bool)
    {Z : CakeSlot} {rf : ℝ × ℝ × (Fin k → Fin k → Bool → ℝ)}
    (hrf : RefOK V inp r Z (tbOf inp D) cp rf) {i l : Fin k} (hil : (i, l) ∈ inp.G.edges)
    (hl : l ≠ tbOf inp D) :
    -listVal (V (inp.reader inp.r_ref)) (debZ inp r D nav wv cp cb (D.lift ε) 0 i l) =
      Tt inp r D nav wv rf.1 rf.2.2 (D.lift ε) i l +
        inp.mval V inp.r_ref ((Wa r 0).prefixAt (hpt inp r D nav wv cp cb (D.lift ε) 0 i)).toSet := by
  classical
  set e := D.lift ε
  set b := bitAt D e l
  obtain ⟨hvW, -, hrr⟩ := hrf
  have hL := listVal_debZ (V (inp.reader inp.r_ref)) (inp := inp) (D := D) (nav := nav) (wv := wv)
    (cp := cp) (cb := cb) (e := e) (a := 0) hil
  have hcong := scE_bit (inp := inp) D h.hinj (not_tb_bk h hl) nav 0 e i
  have hq : qO inp r D nav wv 0 i l b = min (qE inp r D nav wv 0 e i l) 4 := by
    unfold qO; rw [(resid_congr hcong).2]
  have hsel : selR inp r D nav rf.2.2 i l b =
      inp.mval V inp.r_ref ((Wa r 0).prefixAt (ptE inp r D nav cp cb e 0 i l)).toSet := by
    have hpt : ptE inp r D nav cp cb e 0 i l = selP inp r D nav cp 0 i l b := by
      unfold ptE; rw [ite_eq_right_iff.mpr fun h' => absurd h' hl]
    rw [hpt]
    unfold selR selP ptO
    split_ifs
    · rw [hrr i l false hil hl]
      unfold EnclosedLevelInput.mval; rw [prefixAt_clamp]
    · rw [hrr i l b hil hl]
      unfold EnclosedLevelInput.mval; rw [prefixAt_clamp]
  unfold Tt
  rw [ite_eq_left_iff.mpr fun h' => absurd ⟨hil, hl⟩ h', hq, hsel, hL, hvW]
  unfold EnclosedLevelInput.mval
  ring

end DebitValues

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady FinePrelimOutcome finePost
  auditPost_disc)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN refBuyers)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (orientSite)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS atom stockP readVW2 wI)
open LeanCubic.UpperBound.OracleDensePrelim (refBuyer runTests childInput root rootCls childRef
  heavyBuyer)
open LeanCubic.UpperBound.OracleDensePrelimFull (subs)
open LeanCubic.UpperBound.OracleDensePrelimV2 (loV2 βV2 CutsOKV2 mkLayV2 placedNoArms stockOrder
  LayV2 afterTestsV2 layTestsV2 PrelimV2Ready V2Outcome)
open LeanCubic.UpperBound.OracleDenseFineRootOP (stockOf stockOf_valid stockOf_adj)
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (ChildLink)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)
open scoped BigOperators

/-! ## Part 8: The oriented hand-off

Once the orientation `ε` is chosen, the trial places the arms at the oriented sites, keeps the
shells and its fresh base grants, tests every piece, reads the working slots and records both
layouts, as the layout stage does (`layTail`). The cuts stay valid for the oriented sites
(`OracleDenseFineRootPassComplete.cutsOKV2_orient`), so the hand-off is valid
(`OracleDensePrelimV2.afterTestsV2_spec`), and it shares the stock, the calibration and the reserve
of the ready hand-off (`RFacts`). Its children read the reference component through one class that
holds the reference buyer (`RFacts.refcls`, `RFacts.refcomp`). -/

section LayTail

variable {n K k : ℕ}

/-- The oriented sites. -/
noncomputable def siteE (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (ε : Fin D.c₂ → Bool) :
    Fin r.v2.lay.S.numForeground → Fin 2 → Fin k :=
  orientSite (D.site (depot₀ inp)) (D.lift ε)

/-- The layout data of the oriented trial. -/
noncomputable def layE (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (hk : 1 ≤ k)
    (D : CycleSites k r.v2.lay.S.numForeground) (bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot))
    (ε : Fin D.c₂ → Bool) : LayV2 k (stockP inp hk) :=
  mkLayV2 inp hk (stockOf inp r hk) r.v2.lay.sg bd.2 (siteE inp r D ε) (subs inp r.v2.full.sv) bd.1

/-- The outcome of the preliminary stage as a sum. -/
def toSum : FinePrelimOutcome n K k → EnclosedLevelOutcome k ⊕ FinePrelimReady n K k
  | .done out => .inl out
  | .ready r => .inr r

/-- **The oriented layouts**: tests, readings of the working slots, and the hand-off. -/
noncomputable def layTail (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (hk : 1 ≤ k)
    (D : CycleSites k r.v2.lay.S.numForeground) (bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot))
    (ε : Fin D.c₂ → Bool) : RWTree n (EnclosedLevelOutcome k ⊕ FinePrelimReady n K k) :=
  (runTests inp (layTestsV2 inp (layE inp r hk D bd ε))).bind fun res =>
  match res with
  | some τ => .pure (.inl (.discrepancy τ.slot τ.row inp.r_ref))
  | none =>
      (readVW2 inp (atom (stockOf inp r hk) (.sp 0)) (atom (stockOf inp r hk) (.sp 1))).bind
        fun vWs =>
      (afterTestsV2 inp hk r.v2.full.sv (stockOf inp r hk) r.v2.fgRead (r.v2.zHost, r.v2.cal)
          (siteE inp r D ε) r.v2.lay.sg bd.2 bd.1 vWs).map fun o => toSum (finePost inp o)

/-- What the shape of a hand-off of `afterTestsV2` gives. -/
def ShapeV2 (inp : EnclosedLevelInput n K k) (hk : 1 ≤ k) (sv : Fin k → ℝ)
    (S : PreparedStock (stockP inp hk)) (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k) (sg : Fin 2 → Fin k → CakeSlot)
    (base : Fin k → CakeSlot) (depT : List (CakeSlot × ℝ)) (r' : PrelimV2Ready n K k) : Prop :=
  (∀ a l, (r'.st.layout a).placed l =
      OracleDensePrelimV2.placedL (mkLayV2 inp hk S sg base site (subs inp sv) depT) a l) ∧
    (∀ a, (r'.st.layout a).child.W_slot = atom S (.sp (wI a))) ∧
    r'.lay.S.kind = S.kind ∧ (∀ i, r'.lay.S.bVal i = S.bVal i) ∧
    (∀ j : Fin 8, atom r'.lay.S (.sp j) = atom S (.sp j)) ∧
    r'.lay.S.specialSlots.calHostZ = S.specialSlots.calHostZ ∧ r'.lay.S.C0 = S.C0 ∧
    r'.cal = zc.2 ∧ r'.full.sv = sv ∧
    (∀ a, LoopI K (r'.st.layout a).child) ∧
    (∀ a, (r'.st.layout a).child.M₀ = r'.full.M) ∧
    (∀ a, (r'.st.layout a).child.cls inp.r_ref =
      (r'.st.layout a).child.cls (r'.st.layout a).child.r_ref) ∧
    (∀ a, ∀ b ∈ refBuyers inp, (r'.st.layout a).child.cls b =
      (r'.st.layout a).child.cls inp.r_ref)

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- Rows of the retained reference component share the child's class root. -/
lemma root_eq_of_refBuyers (hinp : inp.Valid j₀ V) (hret : OracleDensePrelim.InRetained inp inp.r_ref)
    {b : Fin k} (hb : b ∈ refBuyers inp) : root inp b = root inp inp.r_ref := by
  have hc := BipOpenGraph.mem_compBuyers.mp hb
  have hreach : (GlobalComplexity.heavyGraph inp.G (OracleDensePrelim.dLev inp)).Reachable
      (Sum.inl b) (Sum.inl inp.r_ref) := SimpleGraph.ConnectedComponent.exact hc
  have hretB : OracleDensePrelim.InRetained inp b :=
    (GlobalComplexity.isRetainedComp_iff_of_reachable hreach).mpr hret
  exact OracleDensePrelim.root_eq_of_reach hinp.rep_cls
    (OracleDensePrelim.reachable_of_link inp (Or.inr ⟨hretB, hreach⟩))

lemma rootCls_congr {a b : Fin k} (h : root inp a = root inp b) :
    rootCls (root inp) a = rootCls (root inp) b := by
  unfold rootCls
  congr 1
  exact Subtype.ext h

/-- **The shape of the hand-offs of `afterTestsV2`.** -/
theorem leaves_afterTestsV2_shape (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    (href : inp.r_ref = heavyBuyer inp) (hret : OracleDensePrelim.InRetained inp inp.r_ref)
    (hk : 1 ≤ k) (sv : Fin k → ℝ) (S : PreparedStock (stockP inp hk))
    (fg : Fin k → Fin S.numForeground → ℝ × ℝ)
    (zc : (Fin k → ℝ) × Option (CalibrationPrefixResult (Fin k)))
    (site : Fin S.numForeground → Fin 2 → Fin k) (sg : Fin 2 → Fin k → CakeSlot)
    (base : Fin k → CakeSlot) (depT : List (CakeSlot × ℝ)) (vWs : Fin 2 → ℝ) :
    Leaves (fun o : V2Outcome n K k => ∀ r', o = .ready r' →
        ShapeV2 inp hk sv S zc site sg base depT r')
      (afterTestsV2 inp hk sv S fg zc site sg base depT vWs) := by
  classical
  have hcs : ClassSizeInv K inp := OracleDenseH1Recut.classSizeInv_root hinp hroot.symm
  unfold afterTestsV2
  split_ifs
  · exact .pure fun r' h => by cases h
  · refine (Leaves.triv _).bind fun R0 _ => (Leaves.triv _).map fun R1 _ => ?_
    intro r' h
    injection h with h
    subst h
    refine ⟨fun a l => rfl, fun a => rfl, rfl, fun i => rfl, fun j => rfl, rfl, rfl, rfl, rfl,
      fun a => ⟨?_, ?_⟩, fun a => rfl, fun a => ?_, fun a b hb => ?_⟩
    · exact OracleDenseH1Recut.classSizeInv_of_reader_eq
        (inp := childInput inp sv (OracleDensePrelim.normTable inp sv)
          (OracleDensePrelim.optMatch inp (OracleDensePrelim.normTable inp sv))
          (subs inp sv) (atom S (.sp (wI a))) (vWs a)) (fun _ => rfl)
        (OracleDenseH1Recut.classSizeInv_child hinp hdense hcs sv _ _ _ _ _)
    · exact OracleEncBotFull.activePublicNotRetained_childInput hinp sv
        (OracleDensePrelim.normTable inp sv)
        (OracleDensePrelim.optMatch inp (OracleDensePrelim.normTable inp sv))
        (subs inp sv) (atom S (.sp (wI a))) (vWs a)
    · show rootCls (root inp) inp.r_ref = rootCls (root inp) (childRef inp)
      unfold childRef
      rw [← href]
      exact rootCls_congr (OracleDensePrelim.root_root hinp.rep_cls inp.r_ref).symm
    · show rootCls (root inp) b = rootCls (root inp) inp.r_ref
      exact rootCls_congr (root_eq_of_refBuyers hinp hret hb)

end LayTail

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady FinePrelimOutcome finePost
  auditPost_disc)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN refBuyers)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (orientSite)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS atom stockP readVW2 wI mS)
open LeanCubic.UpperBound.OracleDensePrelim (refBuyer runTests childInput root rootCls childRef
  heavyBuyer dLev)
open LeanCubic.UpperBound.OracleDensePrelimFull (subs)
open LeanCubic.UpperBound.OracleDensePrelimV2 (loV2 βV2 CutsOKV2 mkLayV2 placedNoArms stockOrder
  LayV2 afterTestsV2 layTestsV2 PrelimV2Ready V2Outcome)
open LeanCubic.UpperBound.OracleDenseFineRootOP (stockOf stockOf_valid stockOf_adj)
open LeanCubic.UpperBound.OracleDenseNarrowPay (Leaves)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (ChildLink)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv Bmax)
open LeanCubic.UpperBound.OracleDenseBlockPrelim (ContigBlk)
open scoped BigOperators

section LayTailSpec

variable {n K k : ℕ}

/-- **What the oriented hand-off guarantees**: validity, the oriented pieces, the working slots,
stock, calibration and reserve of the ready hand-off, linked children with the loop invariant, and
one child class for the whole reference component, which holds the reference buyer. -/
structure RFacts (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (hk : 1 ≤ k) (D : CycleSites k r.v2.lay.S.numForeground)
    (bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)) (ε : Fin D.c₂ → Bool)
    (rε : FinePrelimReady n K k) : Prop where
  valid : rε.Valid j₀ V inp
  placed : ∀ a l, (rε.v2.st.layout a).placed l =
    OracleDensePrelimV2.placedL (layE inp r hk D bd ε) a l
  wslot : ∀ a, (rε.v2.st.layout a).child.W_slot = Wa r a
  kind : rε.v2.lay.S.kind = r.v2.lay.S.kind
  bVal : ∀ i, rε.v2.lay.S.bVal i = r.v2.lay.S.bVal i
  sp : ∀ j : Fin 8, atom rε.v2.lay.S (.sp j) = atom r.v2.lay.S (.sp j)
  calHost : rε.v2.lay.S.specialSlots.calHostZ = r.v2.lay.S.specialSlots.calHostZ
  C0 : rε.v2.lay.S.C0 = r.v2.lay.S.C0
  cal : rε.v2.cal = r.v2.cal
  sv : rε.v2.full.sv = r.v2.full.sv
  link : ChildLink inp rε.v2.st
  loop : ∀ a, LoopI K (rε.v2.st.layout a).child
  childM : ∀ a, (rε.v2.st.layout a).child.M₀ = rε.v2.full.M
  refcls : ∀ a, (rε.v2.st.layout a).child.cls inp.r_ref =
    (rε.v2.st.layout a).child.cls (rε.v2.st.layout a).child.r_ref
  refcomp : ∀ a, ∀ b ∈ refBuyers inp, (rε.v2.st.layout a).child.cls b =
    (rε.v2.st.layout a).child.cls inp.r_ref

/-- The query count of the oriented layouts. -/
noncomputable def layTailCost (inp : EnclosedLevelInput n K k) : ℕ :=
  2 * (14 * k + 10 * inp.activeEdges.card + 4 * (k * mS inp)) + 2 +
    2 * (15 * k + 10 * inp.activeEdges.card + 2 * (k * dLev inp) + 2 * (k * mS inp))

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

lemma finePost_ready_eq {r' : PrelimV2Ready n K k} {rε : FinePrelimReady n K k}
    (h : finePost inp (.ready r') = .ready rε) : rε.v2 = r' := by
  classical
  unfold finePost at h
  dsimp only at h
  split_ifs at h
  cases h
  rfl

/-- **Specification of the oriented layouts.** Within `layTailCost` queries the trial returns an
outcome with the guarantee of the audit, or an oriented hand-off with `RFacts`. -/
theorem layTail_spec {C_w : ℝ} (hCw : OracleDenseC2Prelim.C_w_c2 ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    (href : inp.r_ref = heavyBuyer inp) (hret : OracleDensePrelim.InRetained inp inp.r_ref)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (hB : (Finset.univ.image blk).card ≤ Bmax K)
    (hcontig : ContigBlk (blk ∘ (stockOrder k).symm)) (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    (D : CycleSites k r.v2.lay.S.numForeground) {bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)}
    (hbd : BaseOK V inp r hk D bd) (ε : Fin D.c₂ → Bool) :
    SpecDep V (fun o q => q ≤ layTailCost inp ∧
        (∀ out, o = .inl out → AuditPost C_w V inp blk out) ∧
        (∀ rε, o = .inr rε → RFacts V j₀ inp r hk D bd ε rε))
      (layTail inp r hk D bd ε) := by
  classical
  have hS := stockOf_valid hinp hr hk
  have hadj := stockOf_adj hinp hr hk
  have hsv := hr.v2.sv_eq
  obtain ⟨hdepT, hc0⟩ := hbd
  have hc := OracleDenseFineRootPassComplete.cutsOKV2_orient hc0 (D.lift ε)
  have hlen : bd.1.length = (loV2 (stockOf inp r hk) inp.W_slot).length := by
    rw [hdepT, List.length_map]
  have hdepT' : bd.1.map Prod.fst = loV2 (stockOf inp r hk) inp.W_slot := by
    rw [hdepT, List.map_map]; simp [Function.comp_def]
  have hT := OracleDensePrelimV2.layTestsV2_length_le hinp hk hS hadj (sg := r.v2.lay.sg)
    (base := bd.2) (site := siteE inp r D ε) (p := subs inp r.v2.full.sv) hlen
  unfold layTail
  refine (OracleDensePrelim.runTests_spec V inp _).bind fun res q₁ ⟨hq₁, hres⟩ => ?_
  have hq₁' : q₁ ≤ 2 * (14 * k + 10 * inp.activeEdges.card + 4 * (k * mS inp)) := by
    have : (layTestsV2 inp (layE inp r hk D bd ε)).length ≤
        14 * k + 10 * inp.activeEdges.card + 4 * (k * mS inp) := hT
    omega
  cases res with
  | some τ =>
      obtain ⟨hmem, hfail⟩ := hres
      obtain ⟨hsub, hval⟩ := OracleDensePrelimV2.layTestsV2_ref hinp hsv hk hS hadj hc hdepT hmem
      refine .pure ⟨by unfold layTailCost; omega, fun out h => ?_, fun rε h => by cases h⟩
      cases h
      exact auditPost_disc blk (OracleDensePrelim.discrepancy_sem hinp hsub hval hfail)
  | none =>
      refine (OracleDenseC2Prelim.readVW2_spec V inp _ _).bind fun vWs q₂ ⟨hvWs, hq₂⟩ => ?_
      have hvWs' : ∀ a, vWs a = (V (inp.buyers (childRef inp))).val
          (atom (stockOf inp r hk) (.sp (wI a))).toSet := by
        intro a; fin_cases a
        · exact hvWs 0
        · exact hvWs 1
      have hfg : ∀ i s, r.v2.fgRead i s = (inp.mval V i ((stockOf inp r hk).fgLeft s).toSet,
          inp.mval V i ((stockOf inp r hk).fgRight s).toSet) := hr.v2.fgRead_eq
      have hspec := OracleDensePrelimV2.afterTestsV2_spec hCw hinp hdense hsv hk hr.v2.fit hS hadj
        hr.v2.reserve_small hfg hr.v2.cal_fine hr.v2.cal_none hc hdepT' hres hvWs'
      have hl1 := OracleDenseFinePrelim.leaves_afterTestsV2 (C_w := C_w) hinp hdense hB hcontig hk
        hS hadj r.v2.fgRead (r.v2.zHost, r.v2.cal) (siteE inp r D ε) (fun a => (hr.v2.shells a).2 hk)
        hc0.baseRaw hdepT' vWs
      have hl2 := OracleDenseEqualCompComplete.leaves_afterTestsV2_link inp hinp hk r.v2.full.sv
        (stockOf inp r hk) r.v2.fgRead (r.v2.zHost, r.v2.cal) (siteE inp r D ε) r.v2.lay.sg bd.2 bd.1
        vWs
      have hl3 := leaves_afterTestsV2_shape hinp hdense hroot href hret hk r.v2.full.sv
        (stockOf inp r hk) r.v2.fgRead (r.v2.zHost, r.v2.cal) (siteE inp r D ε) r.v2.lay.sg bd.2 bd.1
        vWs
      refine (OracleDenseFinePrelim.specDep_and_leaves (OracleDenseFinePrelim.specDep_and_leaves
        (OracleDenseFinePrelim.specDep_and_leaves hspec hl1) hl2) hl3).map
        fun o q₃ ⟨⟨⟨⟨hq₃, hv⟩, hf⟩, hl⟩, hsh⟩ => ⟨by unfold layTailCost; omega, ?_⟩
      cases o with
      | done out =>
          obtain ⟨hsem, -⟩ := hv
          obtain ⟨hfrag, hE⟩ := hf hsem
          refine ⟨fun out' h => ?_, fun rε h => by cases h⟩
          cases h
          exact ⟨hsem, hfrag, fun acct kind h =>
            (hE acct kind h).trans (le_trans (by norm_num)
              (OracleDenseF1Complete.hundred_le_divSlotCap K inp.j))⟩
      | ready r' =>
          have hfp := OracleDenseFinePrelim.finePost_valid (C_w := C_w) hinp blk hv hf
          have hlk := OracleDenseEqualCompComplete.finePost_link inp hl
          obtain ⟨hpl, hws, hkind, hbv, hsp, hch, hC0, hcal, hsvr, hloop, hcM, hrc, hrcomp⟩ :=
            hsh r' rfl
          generalize hfo : finePost inp (.ready r') = fo at hfp hlk
          cases fo with
          | done out =>
              exact ⟨fun out' h => (by cases h; exact hfp), fun rε h => (by cases h)⟩
          | ready rε =>
              have he := finePost_ready_eq hfo
              refine ⟨fun out h => (by cases h), fun rε' h => ?_⟩
              cases h
              rw [← he] at hpl hws hkind hbv hsp hch hC0 hcal hsvr hloop hcM hrc hrcomp
              exact ⟨hfp, hpl, hws, hkind, hbv, hsp, hch, hC0, hcal, hsvr, hlk, hloop, hcM, hrc,
                hrcomp⟩

end LayTailSpec

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN refBuyers)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (orientSite)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS atom stockP)
open LeanCubic.UpperBound.OracleDensePrelimV2 (placedNoArms LayV2 armsAt)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseFineRootOP (stockOf)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv RdSizeInv IsNS)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI)
open scoped BigOperators

/-! ## Part 9: The scores of the oriented hand-off are the formula's

The oriented hand-off places, at each title, the pieces without the arms that the rows read before
the orientation, and the arms of the chosen orientation. Its pieces at a title are disjoint, so
row `i`'s score there is its reading of the pieces without the arms plus its recorded readings of
the arms (`score_eq`), and its cap is the largest of these (`cap_eq'`). -/

section ScoreEq

variable {n K k : ℕ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
  {r : FinePrelimReady n K k}

/-- **The arms of the oriented layout at title `l` are worth the formula's arm term.** -/
lemma listVal_armsE (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) (D : CycleSites k r.v2.lay.S.numForeground)
    (bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)) (ε : Fin D.c₂ → Bool) (i l : Fin k) :
    (((armsAt (layE inp r hk D bd ε) l).map (atom (layE inp r hk D bd ε).S)).map
        fun S => (V (inp.reader i)).val S.toSet).sum = armsE inp r D (D.lift ε) i l := by
  classical
  set L := layE inp r hk D bd ε
  have hp0 := OracleDenseFinePrelim.arms_perm L (fun _ => false) l
  have hfl : armsAt (OracleDenseFinePrelim.flipLay L fun _ => false) l = armsAt L l := by
    unfold armsAt OracleDensePrelimV2.armSite OracleDensePrelimV2.armSiteOf
      OracleDenseFinePrelim.flipLay
    congr 1
  rw [hfl] at hp0
  have hp := hp0.map (fun x => (V (inp.reader i)).val (atom L.S x).toSet)
  have e0 : ((fun S : CakeSlot => (V (inp.reader i)).val S.toSet) ∘ atom L.S) =
      fun x => (V (inp.reader i)).val (atom L.S x).toSet := rfl
  rw [List.map_map, e0, ← hp.sum_eq, List.map_map, Finset.sum_map_toList, Finset.sum_filter]
  unfold armsE
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [OracleDenseFinePrelim.swapOwn, Bool.false_eq_true, ite_false, Function.comp_apply]
  have hv : (V (inp.reader i)).val (atom L.S (.arm s b)).toSet = armV r i s b := by
    have h1 := hr.v2.fgRead_eq i s
    unfold armV
    show (V (inp.reader i)).val
      (if b = 0 then r.v2.lay.S.fgLeft s else r.v2.lay.S.fgRight s).toSet = _
    split_ifs
    · rw [h1]; rfl
    · rw [h1]; rfl
  split_ifs with h1 h2 h2
  · exact hv
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

/-- The pieces of layout `a` at title `l` without the arms, for the trial's base grants and
leftover: they do not depend on the sites. -/
noncomputable def npa (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (hk : 1 ≤ k)
    (bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)) (a : Fin 2) (l : Fin k) : List CakeSlot :=
  [bd.2 l, r.v2.lay.sg a l, atom (stockOf inp r hk) (.home l 0), atom (stockOf inp r hk) (.home l 1)] ++
    (if l = depot₀ inp then
      (OracleDensePrelimV2.extraV2 k (stockOf inp r hk).numForeground a).map (atom (stockOf inp r hk)) ++
        bd.1.map Prod.fst
     else [])

lemma placedNoArms_layE (hk : 1 ≤ k) (D : CycleSites k r.v2.lay.S.numForeground)
    (bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)) (ε : Fin D.c₂ → Bool) (a : Fin 2) (l : Fin k) :
    placedNoArms (layE inp r hk D bd ε) a l = npa inp r hk bd a l := by
  unfold placedNoArms layE OracleDensePrelimV2.mkLayV2 npa
  rfl

/-- **The score of the oriented hand-off is the formula's.** -/
theorem score_eq (hr : r.Valid j₀ V inp) (hk : 1 ≤ k) (D : CycleSites k r.v2.lay.S.numForeground)
    {bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)} {nav : Fin 2 → Fin k → Fin k → ℝ}
    (hnav : ∀ a i l, (i, l) ∈ inp.G.edges →
      nav a i l = listVal (V (inp.reader i)) (npa inp r hk bd a l))
    {ε : Fin D.c₂ → Bool} {rε : FinePrelimReady n K k} (hR : RFacts V j₀ inp r hk D bd ε rε)
    (a : Fin 2) {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    inp.score V (rε.v2.st.layout a).placed i l = scE inp r D nav a (D.lift ε) i l := by
  classical
  set L := layE inp r hk D bd ε
  have hpw : (OracleDensePrelimV2.placedL L a l).Pairwise fun S T => Disjoint S.toSet T.toSet := by
    have := hR.valid.v2.st_valid.cover a
    rw [← hR.placed a l]
    exact this.grants_pw l
  have hperm := OracleDenseFinePrelim.placedL_perm L a l
  unfold EnclosedLevelInput.score EnclosedLevelInput.mval
  rw [hR.placed a l, OracleDenseAuditG3.val_slotListSet_of_pw _ hpw,
    (hperm.map fun S => (V (inp.reader i)).val S.toSet).sum_eq, List.map_append, List.sum_append,
    listVal_armsE hr hk D bd ε i l]
  unfold scE
  rw [hnav a i l hil]
  rw [placedNoArms_layE hk D bd ε a l]
  unfold listVal
  ring

end ScoreEq

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv RdSizeInv IsNS)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI)
open scoped BigOperators

/-! ## Part 10: The refined children read the reference class with the reference buyer

The nominations need the child of layout `0` to read the whole reference component in the
reference buyer's measure (`OracleDenseFineRootPass.short_of_last`). The child's class of the
reference buyer holds that component, so we only change the representative of this class to the
reference buyer (`repZ`), with the child's reference buyer, its reading of the working slot, and
the table read in the new readers (`newChild`). The partition does not change, so the child stays
valid (`newChild_valid`), keeps the loop invariant (`newChild_loopI`), and stays linked. -/

section NewChild

variable {n K k : ℕ}

/-- The class representative with the reference buyer's class represented by `r₀`. -/
def repZ (c : EnclosedLevelInput n K k) (r₀ : Fin k) (cl : Fin c.numCls) : Fin k :=
  if cl = c.cls r₀ then r₀ else c.clsRep cl

/-- The reader of row `i` with the new representative. -/
def rdZ (c : EnclosedLevelInput n K k) (r₀ i : Fin k) : Fin n := c.buyers (repZ c r₀ (c.cls i))

/-- **The refined child**: the new representative of the reference class and reference buyer, the
reference buyer's reading of the working slot, and the table and bounds read by the new
readers. -/
def newChild (c : EnclosedLevelInput n K k) (r₀ : Fin k) (vW' : ℝ) (cW : Fin k → ℝ)
    (cv : Fin k → Fin k → List ℝ) : EnclosedLevelInput n K k :=
  { c with clsRep := repZ c r₀, r_ref := r₀, vW := vW', c0_bound := fun i => 5 * cW i,
           A_mod := fun i l => -(cv i l).sum }

lemma newChild_reader (c : EnclosedLevelInput n K k) (r₀ : Fin k) (vW' : ℝ) (cW : Fin k → ℝ)
    (cv : Fin k → Fin k → List ℝ) (i : Fin k) :
    (newChild c r₀ vW' cW cv).reader i = rdZ c r₀ i := rfl

variable {V : Fin n → CakeValuation} {j₀ : ℕ}

lemma repZ_cls {c : EnclosedLevelInput n K k} (hc : c.Valid j₀ V) (r₀ : Fin k) (cl : Fin c.numCls) :
    c.cls (repZ c r₀ cl) = cl := by
  unfold repZ
  split_ifs with h
  · exact h.symm
  · exact hc.rep_cls cl

/-- The new readers share exactly when the old ones do. -/
lemma rdZ_eq_iff {c : EnclosedLevelInput n K k} (hc : c.Valid j₀ V) (r₀ : Fin k) (x y : Fin k) :
    rdZ c r₀ x = rdZ c r₀ y ↔ c.reader x = c.reader y := by
  unfold rdZ EnclosedLevelInput.reader
  constructor
  · intro h
    have h1 := congrArg c.cls (c.buyers.injective h)
    rw [repZ_cls hc, repZ_cls hc] at h1
    rw [h1]
  · intro h
    have h1 := congrArg c.cls (c.buyers.injective h)
    rw [hc.rep_cls, hc.rep_cls] at h1
    rw [h1]

/-- The size invariant depends only on which rows share a reader. -/
lemma rdSizeInv_of_iff {D : ℕ} {rd rd' : Fin k → Fin n} (h : ∀ x y, rd' x = rd' y ↔ rd x = rd y)
    (hs : RdSizeInv D rd) : RdSizeInv D rd' := by
  classical
  rintro r' ⟨a, b, hab, ha, hb⟩
  have hns : IsNS rd (rd a) := ⟨a, b, hab, rfl, ((h b a).mp (hb.trans ha.symm))⟩
  have e : (Finset.univ.filter fun x => rd' x = r') = Finset.univ.filter fun x => rd x = rd a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ha]
    exact h x a
  rw [e]
  exact hs _ hns

/-- **The refined child keeps the loop invariant.** -/
lemma newChild_loopI {c : EnclosedLevelInput n K k} (hc : c.Valid j₀ V) (hl : LoopI K c)
    (r₀ : Fin k) (vW' : ℝ) (cW : Fin k → ℝ) (cv : Fin k → Fin k → List ℝ) :
    LoopI K (newChild c r₀ vW' cW cv) :=
  ⟨rdSizeInv_of_iff (fun x y => rdZ_eq_iff hc r₀ x y) hl.1, hl.2⟩

/-- **The refined child is valid**, given the facts of its readings. -/
theorem newChild_valid {c : EnclosedLevelInput n K k} (hc : c.Valid j₀ V) {r₀ : Fin k}
    (hr₀ : c.cls r₀ = c.cls c.r_ref) (hj : c.j ≠ j₀) {vW' : ℝ}
    (hvW : vW' = (V (c.buyers r₀)).val c.W_slot.toSet) (hvW0 : 0 < vW')
    (hpos : ∀ a, 0 < (V (rdZ c r₀ a)).val c.W_slot.toSet) {cW : Fin k → ℝ}
    (hcW : ∀ i, cW i = (V (rdZ c r₀ i)).val c.W_slot.toSet) {cv : Fin k → Fin k → List ℝ}
    (hcv0 : ∀ i l, (i, l) ∈ c.G.edges → 0 ≤ (cv i l).sum)
    (hcvle : ∀ i l, (i, l) ∈ c.G.edges → (cv i l).sum ≤ 5 * cW i)
    (hM : ∀ i, (cv i (c.M₀ i)).sum ≤ tau_0_tol TK.T_trial k * cW i) :
    (newChild c r₀ vW' cW cv).Valid j₀ V := by
  refine
    { hc with
      rep_cls := repZ_cls hc r₀
      ref_rep := by show repZ c r₀ (c.cls r₀) = r₀; unfold repZ; simp
      vW_pos := hvW0
      vW_eq := hvW
      mval_pos := hpos
      c0_nonneg := fun i => by
        show 0 ≤ 5 * cW i
        rw [hcW]; exact mul_nonneg (by norm_num) ((V _).val_nonneg _)
      c0_deficit := fun i b hb => by
        show -(cv i (c.M₀ i)).sum - -(cv i b).sum ≤ 5 * cW i
        have := hcv0 i (c.M₀ i) (hc.matching i)
        have := hcvle i b hb
        linarith
      entrance_shortfall := fun i => ?_
      root_identity := fun h => absurd h hj
      depot_private := fun h => by
        obtain ⟨h1, h2⟩ := hc.depot_private h
        exact ⟨fun a ha => (h1 a ha).trans hr₀.symm, h2⟩ }
  have hMe : (i, c.M₀ i) ∈ c.G.edges := hc.matching i
  show c.G.rowShortfall (fun i l => -(cv i l).sum) c.M₀ i ≤
    tau_0_tol TK.T_trial k * (V (rdZ c r₀ i)).val c.W_slot.toSet
  rw [BipOpenGraph.rowShortfall_eq_openRowMax_sub _ _ hMe]
  have hne : (c.G.neighbors i).Nonempty := ⟨c.M₀ i, c.G.mem_neighbors.mpr hMe⟩
  have hmax : c.G.openRowMax (fun i l => -(cv i l).sum) i ≤ 0 :=
    BipOpenGraph.openRowMax_le_of_forall hne fun l hl => by
      have := hcv0 i l hl; show -(cv i l).sum ≤ 0; linarith
  have := hM i
  rw [hcW] at this
  show c.G.openRowMax (fun i l => -(cv i l).sum) i - -(cv i (c.M₀ i)).sum ≤ _
  linarith

end NewChild

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN refBuyers)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS atom stockP)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (readSlotIn readSlotIn_spec ypow ypow_pos ypow_anti
  ypow_add' ypow_succ_le)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open scoped BigOperators

/-! ## Part 11: The refinement of the oriented hand-off

The refinement cuts the back title of every row, reads the reference buyer's value of both
working slots, every new child reader's value of its working slot and of every debit, and checks
the matched debits. A slot of a matched debit that a child reader values above `τ₀ / 10` of the
working slot separates the row, which values its matched debit at its matched-entry error, from
its reader: a discrepancy (`zDisc_sem`). Otherwise the refined state has the oriented hand-off's
pieces, the children of Part 10, no compression error, and the debits of Part 7. -/

section RefineDefs

variable {n K k : ℕ}

/-- The threshold of a slot of a matched debit in a child reader: `τ₀ / 10` of the working slot. -/
noncomputable def thrZ (k : ℕ) : ℝ := tau_0_tol TK.T_trial k / 10

/-- **The refined state**: the oriented hand-off's layouts with the children of Part 10, and no
compression error. -/
noncomputable def stZ (inp : EnclosedLevelInput n K k) (rε : FinePrelimReady n K k)
    (vWr : Fin 2 → ℝ) (cW : Fin 2 → Fin k → ℝ) (cv : Fin 2 → Fin k → Fin k → List ℝ) :
    DensePrelimState n K k where
  layout := fun a => { rε.v2.st.layout a with
    child := newChild (rε.v2.st.layout a).child inp.r_ref (vWr a) (cW a) (cv a) }
  anchorHost := rε.v2.st.anchorHost
  bErr := fun _ => 0
  c0 := rε.v2.st.c0

/-- **The refined audit extension**: the debits of Part 7. -/
noncomputable def extZ (rε : FinePrelimReady n K k) (deb : Fin 2 → Fin k → Fin k → List CakeSlot) :
    DenseAuditExtData n K k :=
  { rε.v2.ext with debits := deb }

/-- The child of layout `a` of the oriented hand-off. -/
abbrev chE (rε : FinePrelimReady n K k) (a : Fin 2) : EnclosedLevelInput n K k :=
  (rε.v2.st.layout a).child

open Classical in
/-- **The refinement.** -/
noncomputable def refineTree (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) (ε : Fin D.c₂ → Bool)
    (rε : FinePrelimReady n K k) :
    RWTree n (EnclosedLevelOutcome k ⊕ (DensePrelimState n K k × DenseAuditExtData n K k)) :=
  (runFin 2 fun a => runFin k fun i =>
    if (i, tbOf inp D) ∈ inp.G.edges then
      RWTree.askCut (inp.reader i) (Wa r a).leftEnd
        (resid inp r D nav wv a (D.lift ε) i (tbOf inp D))
    else .pure 0).bind fun cb =>
  (runFin 2 fun a => readSlotIn (inp.buyers inp.r_ref) (Wa r a)).bind fun vWr =>
  (runFin 2 fun a => runFin k fun i =>
    readSlotIn (rdZ (chE rε a) inp.r_ref i) (Wa r a)).bind fun cW =>
  (runFin 2 fun a => runFin k fun i => runFin k fun l =>
    if (i, l) ∈ inp.G.edges then
      OracleEncBotStep1.readList (rdZ (chE rε a) inp.r_ref i)
        (debZ inp r D nav wv cp cb (D.lift ε) a i l)
    else .pure []).map fun cv =>
  if h : ∃ a i, ∃ j : Fin 5, thrZ k * cW a i < (cv a i (rε.v2.full.M i)).getD j 0 then
    .inl (.discrepancy
      ((debZ inp r D nav wv cp cb (D.lift ε) h.choose h.choose_spec.choose
        (rε.v2.full.M h.choose_spec.choose)).getD h.choose_spec.choose_spec.choose
          (Wa r h.choose))
      h.choose_spec.choose
      (repZ (chE rε h.choose) inp.r_ref ((chE rε h.choose).cls h.choose_spec.choose)))
  else .inr (stZ inp rε vWr cW cv, extZ rε (debZ inp r D nav wv cp cb (D.lift ε)))

/-- What the readings of the refinement record. -/
structure ZReads (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (r : FinePrelimReady n K k) (D : CycleSites k r.v2.lay.S.numForeground)
    (nav : Fin 2 → Fin k → Fin k → ℝ) (wv : Fin 2 → Fin k → ℝ)
    (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) (ε : Fin D.c₂ → Bool) (rε : FinePrelimReady n K k)
    (cb : Fin 2 → Fin k → ℝ) (vWr : Fin 2 → ℝ) (cW : Fin 2 → Fin k → ℝ)
    (cv : Fin 2 → Fin k → Fin k → List ℝ) : Prop where
  cut : ∀ a i, (i, tbOf inp D) ∈ inp.G.edges →
    CutOK V inp r a i (resid inp r D nav wv a (D.lift ε) i (tbOf inp D)) (cb a i)
  vW : ∀ a, vWr a = (V (inp.buyers inp.r_ref)).val (Wa r a).toSet
  cW : ∀ a i, cW a i = (V (rdZ (chE rε a) inp.r_ref i)).val (Wa r a).toSet
  cv : ∀ a i l, (i, l) ∈ inp.G.edges → cv a i l =
    (debZ inp r D nav wv cp cb (D.lift ε) a i l).map
      fun S => (V (rdZ (chE rε a) inp.r_ref i)).val S.toSet

/-- The query count of the refinement. -/
noncomputable def refineCost (inp : EnclosedLevelInput n K k) : ℕ :=
  2 * k + 2 + 2 * k + 10 * inp.G.numEdges

end RefineDefs

section DiscGap

variable {k : ℕ}

/-- `N^{-18000} ≤ τ₀ (F / 2) / 10 - F / (200 k K_tax)`. -/
lemma disc_gap10 (hk : 1 ≤ k) :
    ypow k 18000 ≤ ypow k 35 * (OracleDenseAuditF5.Fm k / 2) / 10 -
      OracleDenseAuditF5.Fm k / (200 * k * KtaxF k) := by
  have hK : KtaxF k = (ypow k 1245)⁻¹ := rfl
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : OracleDenseAuditF5.Fm k / (200 * k * KtaxF k) = ypow k 3 * ypow k 1245 / (200 * k) := by
    rw [hK]; unfold OracleDenseAuditF5.Fm; field_simp
  have e2 : ypow k 35 * (OracleDenseAuditF5.Fm k / 2) / 10 = ypow k 38 / 20 := by
    unfold OracleDenseAuditF5.Fm; rw [ypow_add' k (show 35 + 3 = 38 by norm_num)]; ring
  rw [e1, e2]
  have e3 : ypow k 3 * ypow k 1245 = ypow k 1248 := (ypow_add' k (by norm_num)).symm
  rw [e3]
  have h1 : ypow k 1248 / (200 * k) ≤ ypow k 1248 := by
    rw [div_le_iff₀ (by positivity)]
    have := (ypow_pos hk 1248).le
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have h2 : ypow k 1248 ≤ ypow k 38 / 1000 :=
    (ypow_anti hk (by norm_num : 39 ≤ 1248)).trans (ypow_succ_le hk 38)
  have h3 : ypow k 18000 ≤ ypow k 38 / 1000 :=
    (ypow_anti hk (by norm_num : 39 ≤ 18000)).trans (ypow_succ_le hk 38)
  have h4 := (ypow_pos hk 38).le
  linarith

end DiscGap

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady auditPost_disc)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN refBuyers)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS atom stockP)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (readSlotIn readSlotIn_spec ypow ypow_pos)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open scoped BigOperators

section RefineSpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
  {r : FinePrelimReady n K k} {D : CycleSites k r.v2.lay.S.numForeground}
  {nav : Fin 2 → Fin k → Fin k → ℝ} {wv : Fin 2 → Fin k → ℝ}
  {cp : Fin 2 → Fin k → Fin k → Bool → ℝ}

/-- A constant on every edge sums to the constant times the number of edges. -/
lemma sum_edges_ite (inp : EnclosedLevelInput n K k) (c : ℕ) :
    ∑ i : Fin k, ∑ l : Fin k, (if (i, l) ∈ inp.G.edges then c else 0) = c * inp.G.numEdges := by
  classical
  rw [← Finset.sum_product' (f := fun i l => if (i, l) ∈ inp.G.edges then c else 0)]
  rw [Finset.sum_ite_mem, Finset.univ_product_univ, Finset.univ_inter, Finset.sum_const,
    smul_eq_mul, mul_comm]
  rfl

/-- **The cap of the oriented hand-off is the formula's largest score.** -/
lemma cap_eq' (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    {bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)}
    (hnav : ∀ a i l, (i, l) ∈ inp.G.edges →
      nav a i l = listVal (V (inp.reader i)) (npa inp r hk bd a l))
    {ε : Fin D.c₂ → Bool} {rε : FinePrelimReady n K k} (hR : RFacts V j₀ inp r hk D bd ε rε)
    (a : Fin 2) (i : Fin k) :
    rε.v2.ext.commonCap a i = capE inp r D nav a (D.lift ε) i := by
  rw [hR.valid.v2.cap_eq a i]
  unfold capE
  exact OracleDenseStockPrelim.openRowMax_congr fun l hl => score_eq hr hk D hnav hR a hl

/-- The recorded score of the oriented hand-off is the formula's. -/
lemma zsc_eq' (hr : r.Valid j₀ V inp) (hk : 1 ≤ k)
    {bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)}
    (hnav : ∀ a i l, (i, l) ∈ inp.G.edges →
      nav a i l = listVal (V (inp.reader i)) (npa inp r hk bd a l))
    {ε : Fin D.c₂ → Bool} {rε : FinePrelimReady n K k} (hR : RFacts V j₀ inp r hk D bd ε rε)
    (a : Fin 2) {i l : Fin k} (hil : (i, l) ∈ inp.G.edges) :
    inp.A_mod i l + rε.v2.ext.placedVal a i l = scE inp r D nav a (D.lift ε) i l := by
  rw [hR.valid.v2.ext_valid.placedVal_eq a i l hil, ← score_eq hr hk D hnav hR a hil]
  rfl

/-- The new child reader of row `i` is the call's reader of its representative. -/
lemma rdZ_reader (hinp : inp.Valid j₀ V) (hroot : j₀ = inp.j) {rε : FinePrelimReady n K k}
    (hst : rε.v2.st.Valid j₀ V inp) (a : Fin 2) (i : Fin k) :
    rdZ (chE rε a) inp.r_ref i =
      inp.reader (repZ (chE rε a) inp.r_ref ((chE rε a).cls i)) := by
  unfold rdZ
  rw [hinp.root_reader hroot.symm, (hst.child_frame a).1]

/-- **A large slot of a matched debit is a verified discrepancy.** -/
theorem zDisc_sem {C_w : ℝ} (h : PreOK V j₀ inp r D nav wv cp) (hroot : j₀ = inp.j) (hk : 1 ≤ k)
    {bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)}
    (hnav : ∀ a i l, (i, l) ∈ inp.G.edges →
      nav a i l = listVal (V (inp.reader i)) (npa inp r hk bd a l))
    {ε : Fin D.c₂ → Bool} {rε : FinePrelimReady n K k} (hR : RFacts V j₀ inp r hk D bd ε rε)
    {cb : Fin 2 → Fin k → ℝ} {vWr : Fin 2 → ℝ} {cW : Fin 2 → Fin k → ℝ}
    {cv : Fin 2 → Fin k → Fin k → List ℝ} (hz : ZReads V inp r D nav wv cp ε rε cb vWr cW cv)
    {a : Fin 2} {i : Fin k} {j : Fin 5}
    (hlt : thrZ k * cW a i < (cv a i (rε.v2.full.M i)).getD j 0) :
    (EnclosedLevelOutcome.discrepancy
      ((debZ inp r D nav wv cp cb (D.lift ε) a i (rε.v2.full.M i)).getD j (Wa r a)) i
      (repZ (chE rε a) inp.r_ref ((chE rε a).cls i))).Sem C_w V inp := by
  have hinp := h.hinp
  have hrε := hR.valid
  set M := rε.v2.full.M with hMdef
  set L := debZ inp r D nav wv cp cb (D.lift ε) a i (M i) with hLdef
  set i₂ := repZ (chE rε a) inp.r_ref ((chE rε a).cls i) with hi₂
  have hM : (i, M i) ∈ inp.G.edges := OracleDenseSmallEPay.full_M_edge hrε.v2 i
  have hcv := hz.cv a i (M i) hM
  have hcW0 : 0 ≤ cW a i := by rw [hz.cW]; exact (V _).val_nonneg _
  have hthr0 : 0 ≤ thrZ k := by
    unfold thrZ; rw [OracleDenseSmallEPay.tau_eq]; exact div_nonneg (ypow_pos hk 35).le (by norm_num)
  -- the index lies in the list
  have hj : (j : ℕ) < L.length := by
    by_contra hge
    push Not at hge
    have : (cv a i (M i)).getD j 0 = 0 := by
      rw [List.getD_eq_default]
      rw [hcv, List.length_map]; exact hge
    rw [this] at hlt
    have := mul_nonneg hthr0 hcW0
    linarith
  have hD : L.getD j (Wa r a) = L[(j : ℕ)] := List.getD_eq_getElem _ _ hj
  have hval : (cv a i (M i)).getD j 0 =
      (V (rdZ (chE rε a) inp.r_ref i)).val (L[(j : ℕ)]).toSet := by
    have hj' : (j : ℕ) < (cv a i (M i)).length := by rw [hcv, List.length_map]; exact hj
    rw [List.getD_eq_getElem _ _ hj']
    simp only [hcv, List.getElem_map]
    rfl
  rw [hD]
  set S := L[(j : ℕ)] with hS
  have hSmem : S ∈ L := List.getElem_mem hj
  have hSW : S.toSet ⊆ (Wa r a).toSet := debZ_sub a i (M i) S hSmem
  have hWa : (Wa r a).toSet ⊆ inp.W_slot.toSet :=
    OracleDenseC2Prelim.atom_sub h.hr.v2.stock_valid _
  refine ⟨hSW.trans hWa, ?_⟩
  rw [OracleDenseAuditF5.disc_eq]
  -- row `i` values the slot at most at its matched-entry error
  have hrow := (rowVal_debZ h ε hz.cut a hM).1
  rw [← cap_eq' h.hr hk hnav hR a i, ← zsc_eq' h.hr hk hnav hR a hM] at hrow
  obtain ⟨-, -, hmT⟩ := OracleDenseSmallEPay.mTarget_bounds hinp hrε.v2 a i
  have hmT' : rε.v2.ext.commonCap a i - (inp.A_mod i (M i) + rε.v2.ext.placedVal a i (M i)) =
      OracleDenseSmallEPay.mTarget inp rε.v2 a i := rfl
  rw [hmT'] at hrow
  have hSi : inp.mval V i S.toSet ≤ listVal (V (inp.reader i)) L := by
    unfold listVal EnclosedLevelInput.mval
    exact List.single_le_sum (fun x hx => by
      obtain ⟨T, -, rfl⟩ := List.mem_map.mp hx; exact (V _).val_nonneg _)
      _ (List.mem_map_of_mem hSmem)
  -- the reader values it above `τ₀ / 10` of the working slot
  have hrd := rdZ_reader hinp hroot hrε.v2.st_valid a i
  rw [hval, hrd, ← hi₂] at hlt
  rw [hz.cW, hrd, ← hi₂] at hlt
  have hW2 := wv_lower h.hr a i₂
  rw [h.hr.v2.sv_eq] at hW2
  have hFs : OracleDensePrelim.Fm k = OracleDenseAuditF5.Fm k :=
    (OracleDensePrelimV2.AF5_Fm_eq k).symm
  rw [hFs] at hW2
  have hwi := hinp.mval_pos i
  have hwi₂ := hinp.mval_pos i₂
  have hKpos : 0 < KtaxF k := lt_of_lt_of_le one_pos (OracleDensePrelimV2.KtaxF_ge_one hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hF0 : 0 < OracleDenseAuditF5.Fm k := by rw [← hFs]; exact OracleDensePrelim.Fm_pos hk
  have hτ : thrZ k = ypow k 35 / 10 := by unfold thrZ; rw [OracleDenseSmallEPay.tau_eq]
  rw [hτ] at hlt
  have hτ0 := (ypow_pos hk 35).le
  -- row `i`'s share of the slot is tiny
  have hsi : inp.mval V i S.toSet / inp.mval V i inp.W_slot.toSet ≤
      OracleDenseAuditF5.Fm k / (200 * k * KtaxF k) := by
    rw [div_le_div_iff₀ hwi (by positivity)]
    have hle : inp.mval V i S.toSet ≤ OracleDenseSmallEPay.mTarget inp rε.v2 a i :=
      le_trans hSi hrow
    have h2 := mul_le_mul_of_nonneg_right hmT (by positivity : (0 : ℝ) ≤ 200 * k)
    have e : OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet / (200 * k) * (200 * k) =
        OracleDenseAuditF5.Fm k * inp.mval V i inp.W_slot.toSet := by field_simp
    rw [e] at h2
    have h3 : inp.mval V i S.toSet * (200 * k * KtaxF k) ≤
        OracleDenseSmallEPay.mTarget inp rε.v2 a i * (200 * k * KtaxF k) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    nlinarith
  -- the representative's share is at least `τ₀ F / 20`
  have hsi₂ : ypow k 35 * (OracleDenseAuditF5.Fm k / 2) / 10 ≤
      inp.mval V i₂ S.toSet / inp.mval V i₂ inp.W_slot.toSet := by
    rw [le_div_iff₀ hwi₂]
    have h3 : ypow k 35 / 10 * (OracleDenseAuditF5.Fm k / 2 * inp.mval V i₂ inp.W_slot.toSet) ≤
        ypow k 35 / 10 * inp.mval V i₂ (Wa r a).toSet :=
      mul_le_mul_of_nonneg_left hW2 (by positivity)
    unfold EnclosedLevelInput.mval at h3 ⊢
    nlinarith
  have hgap := disc_gap10 hk
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  linarith

end RefineSpec

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady auditPost_disc)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN refBuyers)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS atom stockP)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseAuditF5 (readSlotIn readSlotIn_spec ypow ypow_pos)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open scoped BigOperators

section RefineTreeSpec

variable {n K k : ℕ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
  {r : FinePrelimReady n K k} {D : CycleSites k r.v2.lay.S.numForeground}
  {nav : Fin 2 → Fin k → Fin k → ℝ} {wv : Fin 2 → Fin k → ℝ}
  {cp : Fin 2 → Fin k → Fin k → Bool → ℝ}

/-- What the refinement hands on: its readings, the passed check of the matched debits, and the
refined state and extension. -/
def ZPost (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) (ε : Fin D.c₂ → Bool)
    (rε : FinePrelimReady n K k) (p : DensePrelimState n K k × DenseAuditExtData n K k) : Prop :=
  ∃ cb vWr cW cv, ZReads V inp r D nav wv cp ε rε cb vWr cW cv ∧
    (∀ a i (j : Fin 5), (cv a i (rε.v2.full.M i)).getD j 0 ≤ thrZ k * cW a i) ∧
    p = (stZ inp rε vWr cW cv, extZ rε (debZ inp r D nav wv cp cb (D.lift ε)))

/-- **Specification of the refinement.** -/
theorem refineTree_spec {C_w : ℝ} (h : PreOK V j₀ inp r D nav wv cp) (hroot : j₀ = inp.j)
    (hk : 1 ≤ k) {bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)}
    (hnav : ∀ a i l, (i, l) ∈ inp.G.edges →
      nav a i l = listVal (V (inp.reader i)) (npa inp r hk bd a l))
    {ε : Fin D.c₂ → Bool} {rε : FinePrelimReady n K k} (hR : RFacts V j₀ inp r hk D bd ε rε)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) :
    SpecDep V (fun o q => q ≤ refineCost inp ∧
        (∀ out, o = .inl out → AuditPost C_w V inp blk out) ∧
        (∀ p, o = .inr p → ZPost V inp r D nav wv cp ε rε p))
      (refineTree inp r D nav wv cp ε rε) := by
  classical
  have h1 : RWTree.Spec V (fun cb : Fin 2 → Fin k → ℝ => ∀ a i, (i, tbOf inp D) ∈ inp.G.edges →
        CutOK V inp r a i (resid inp r D nav wv a (D.lift ε) i (tbOf inp D)) (cb a i))
      (∑ _a : Fin 2, ∑ _i : Fin k, 1)
      (runFin 2 fun a => runFin k fun i =>
        if (i, tbOf inp D) ∈ inp.G.edges then
          RWTree.askCut (inp.reader i) (Wa r a).leftEnd
            (resid inp r D nav wv a (D.lift ε) i (tbOf inp D))
        else .pure 0) := by
    refine spec_runFin 2 _ _ _ fun a => spec_runFin k (fun i x => (i, tbOf inp D) ∈ inp.G.edges →
      CutOK V inp r a i (resid inp r D nav wv a (D.lift ε) i (tbOf inp D)) x) _ _ fun i => ?_
    split_ifs with he
    · obtain ⟨h0, h1, -⟩ := resid_bounds h.hinp h.hr h.hok D h.hc nav h.hwv a ε he
      have hW := h.hwv a i
      unfold EnclosedLevelInput.mval at hW
      exact (RWTree.Spec.askCut (inp.reader i) (Wa r a).hLeft ((Wa r a).hLe.trans (Wa r a).hRight)
        h0 ((h1.trans hW.le).trans (Wa_val_le V r a _))).mono_post fun _ hx _ => hx
    · exact .pure fun h' => absurd h' he
  have h2 : RWTree.Spec V (fun vWr : Fin 2 → ℝ => ∀ a, vWr a =
        (V (inp.buyers inp.r_ref)).val (Wa r a).toSet) (∑ _a : Fin 2, 1)
      (runFin 2 fun a => readSlotIn (inp.buyers inp.r_ref) (Wa r a)) :=
    spec_runFin 2 _ _ _ fun a => readSlotIn_spec V _ _
  have h3 : RWTree.Spec V (fun cW : Fin 2 → Fin k → ℝ => ∀ a i, cW a i =
        (V (rdZ (chE rε a) inp.r_ref i)).val (Wa r a).toSet) (∑ _a : Fin 2, ∑ _i : Fin k, 1)
      (runFin 2 fun a => runFin k fun i =>
        readSlotIn (rdZ (chE rε a) inp.r_ref i) (Wa r a)) :=
    spec_runFin 2 _ _ _ fun a => spec_runFin k (fun i x => x =
      (V (rdZ (chE rε a) inp.r_ref i)).val (Wa r a).toSet) _ _ fun i => readSlotIn_spec V _ _
  have h4 : ∀ cb : Fin 2 → Fin k → ℝ, RWTree.Spec V
      (fun cv : Fin 2 → Fin k → Fin k → List ℝ => ∀ a i l, (i, l) ∈ inp.G.edges → cv a i l =
        (debZ inp r D nav wv cp cb (D.lift ε) a i l).map
          fun S => (V (rdZ (chE rε a) inp.r_ref i)).val S.toSet)
      (∑ _a : Fin 2, ∑ i : Fin k, ∑ l : Fin k, if (i, l) ∈ inp.G.edges then 5 else 0)
      (runFin 2 fun a => runFin k fun i => runFin k fun l =>
        if (i, l) ∈ inp.G.edges then
          OracleEncBotStep1.readList (rdZ (chE rε a) inp.r_ref i)
            (debZ inp r D nav wv cp cb (D.lift ε) a i l)
        else .pure []) := by
    intro cb
    refine spec_runFin 2 _ _ _ fun a => spec_runFin k _ _ _ fun i =>
      spec_runFin k (fun l x => (i, l) ∈ inp.G.edges → x =
        (debZ inp r D nav wv cp cb (D.lift ε) a i l).map
          fun S => (V (rdZ (chE rε a) inp.r_ref i)).val S.toSet) _ _ fun l => ?_
    split_ifs with he
    · exact ((OracleEncBotStep1.readList_spec V _ _).mono_post fun _ hx _ => hx).mono_budget
        (debZ_len a i l)
    · exact .pure fun h' => absurd h' he
  have hsum : (∑ _a : Fin 2, ∑ i : Fin k, ∑ l : Fin k, if (i, l) ∈ inp.G.edges then 5 else 0) =
      10 * inp.G.numEdges := by
    simp only [sum_edges_ite inp 5, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  have e1 : (∑ _a : Fin 2, ∑ _i : Fin k, 1) = 2 * k := by simp
  have e2 : (∑ _a : Fin 2, 1) = 2 := by simp
  rw [e1] at h1 h3
  rw [e2] at h2
  rw [hsum] at h4
  unfold refineTree
  refine (SpecDep.of_spec (h1.bind fun cb hcb => h2.bind fun vWr hvWr => h3.bind fun cW hcW =>
    (h4 cb).map fun cv hcv => ?_)).mono fun o q ⟨hp, hq⟩ => ⟨by unfold refineCost; omega, hp⟩
  have hz : ZReads V inp r D nav wv cp ε rε cb vWr cW cv := ⟨hcb, hvWr, hcW, hcv⟩
  split_ifs with hbad
  · refine ⟨fun out hout => ?_, fun p hp => by cases hp⟩
    cases hout
    exact auditPost_disc blk (zDisc_sem h hroot hk hnav hR hz
      hbad.choose_spec.choose_spec.choose_spec)
  · push Not at hbad
    refine ⟨fun out hout => (by cases hout), fun p hp => ?_⟩
    cases hp
    exact ⟨cb, vWr, cW, cv, hz, hbad, rfl⟩

end RefineTreeSpec

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN refBuyers)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS atom stockP)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData DenseAuditExtValid)
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (SamePhys)
open LeanCubic.UpperBound.OracleDenseFineRootTail (Coarse)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (ChildLink)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI)
open scoped BigOperators

/-! ## Part 12: The refined state meets the hypotheses of the runner

The refined state keeps every physical field of the oriented hand-off, so the probe's comparison
with the hand-off holds (`SamePhys`). Its children are those of Part 10, valid with the loop
invariant and linked. Its debits are those of Part 7, read by the children, so the audit
extension is valid with no compression error, and every row has a title without debit
(`zOKZ_of`). -/

section ZValid

variable {n K k : ℕ}

/-- **What the refined state gives the runner.** -/
structure ZOKZ (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (rε : FinePrelimReady n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) :
    Prop where
  st_valid : st.Valid j₀ V inp
  ext_valid : DenseAuditExtValid j₀ V inp st ext
  free : ∀ a i, ∃ x₀, (i, x₀) ∈ inp.G.edges ∧ ext.debits a i x₀ = []
  bErr0 : ∀ i, st.bErr i = 0
  same : SamePhys rε.v2 st
  co : Coarse inp st
  loopI : ∀ a, LoopI K (st.layout a).child
  link : ChildLink inp st
  cread : ∀ b ∈ refBuyers inp, (st.layout 0).child.reader b = inp.reader inp.r_ref

variable {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
  {r : FinePrelimReady n K k} {D : CycleSites k r.v2.lay.S.numForeground}
  {nav : Fin 2 → Fin k → Fin k → ℝ} {wv : Fin 2 → Fin k → ℝ}
  {cp : Fin 2 → Fin k → Fin k → Bool → ℝ}

/-- **The refined state meets `ZOKZ`.** -/
theorem zOKZ_of (h : PreOK V j₀ inp r D nav wv cp) (hroot : j₀ = inp.j) (hk : 1 ≤ k)
    {bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)}
    (hnav : ∀ a i l, (i, l) ∈ inp.G.edges →
      nav a i l = listVal (V (inp.reader i)) (npa inp r hk bd a l))
    {ε : Fin D.c₂ → Bool} {rε : FinePrelimReady n K k} (hR : RFacts V j₀ inp r hk D bd ε rε)
    {cb : Fin 2 → Fin k → ℝ} {vWr : Fin 2 → ℝ} {cW : Fin 2 → Fin k → ℝ}
    {cv : Fin 2 → Fin k → Fin k → List ℝ} (hz : ZReads V inp r D nav wv cp ε rε cb vWr cW cv)
    (hok : ∀ a i (j : Fin 5), (cv a i (rε.v2.full.M i)).getD j 0 ≤ thrZ k * cW a i) :
    ZOKZ j₀ V inp rε (stZ inp rε vWr cW cv) (extZ rε (debZ inp r D nav wv cp cb (D.lift ε))) := by
  classical
  have hinp := h.hinp
  have hrε := hR.valid
  have hst := hrε.v2.st_valid
  have hext := hrε.v2.ext_valid
  set deb := debZ inp r D nav wv cp cb (D.lift ε) with hdeb
  have hj : ∀ a, (chE rε a).j ≠ j₀ := fun a => by
    rw [hst.child_j a, hroot]; omega
  have hbuy : ∀ a, (chE rε a).buyers = inp.buyers := fun a => (hst.child_frame a).1
  have hrd := fun a i => rdZ_reader hinp hroot hst a i
  have hWpos : ∀ a i, 0 < inp.mval V i (Wa r a).toSet := fun a i => by
    have h1 := wv_lower h.hr a i
    have h2 := OracleDenseC2Prelim.sv_pos hinp h.hr.v2.sv_eq i
    have h3 := OracleDensePrelim.Fm_pos hk
    exact lt_of_lt_of_le (by positivity) h1
  have hcWv : ∀ a i, cW a i = (V (rdZ (chE rε a) inp.r_ref i)).val (chE rε a).W_slot.toSet :=
    fun a i => by rw [hR.wslot a]; exact hz.cW a i
  -- the matched sums
  have hthr0 : ∀ a i, 0 ≤ thrZ k * cW a i := fun a i => by
    have : 0 ≤ thrZ k := by
      unfold thrZ; rw [OracleDenseSmallEPay.tau_eq]
      exact div_nonneg (ypow_pos hk 35).le (by norm_num)
    rw [hz.cW]; exact mul_nonneg this ((V _).val_nonneg _)
  have hMsum : ∀ a i, (cv a i ((chE rε a).M₀ i)).sum ≤ tau_0_tol TK.T_trial k * cW a i := by
    intro a i
    rw [hR.childM a]
    have hM := OracleDenseSmallEPay.full_M_edge hrε.v2 i
    have hcv := hz.cv a i _ hM
    have hlen : (cv a i (rε.v2.full.M i)).length ≤ 5 := by
      rw [hcv, List.length_map]; exact debZ_len a i _
    have hall : ∀ x ∈ cv a i (rε.v2.full.M i), x ≤ thrZ k * cW a i := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have := hok a i ⟨j, by omega⟩
      rwa [List.getD_eq_getElem _ _ hj] at this
    have h1 := List.sum_le_length_nsmul _ _ hall
    rw [nsmul_eq_mul] at h1
    have h2 : ((cv a i (rε.v2.full.M i)).length : ℝ) ≤ 5 := by exact_mod_cast hlen
    have h3 := hthr0 a i
    have hτ : 5 * (thrZ k * cW a i) ≤ tau_0_tol TK.T_trial k * cW a i := by
      unfold thrZ
      have : 0 ≤ cW a i := by rw [hz.cW]; exact (V _).val_nonneg _
      have : 0 ≤ tau_0_tol TK.T_trial k := by
        rw [OracleDenseSmallEPay.tau_eq]; exact (ypow_pos hk 35).le
      nlinarith
    nlinarith
  -- the children
  have hchild : ∀ a, (newChild (chE rε a) inp.r_ref (vWr a) (cW a) (cv a)).Valid j₀ V := by
    intro a
    refine newChild_valid (hst.child_valid a) (hR.refcls a) (hj a) ?_ ?_ ?_ (hcWv a) ?_ ?_
      (hMsum a)
    · rw [hz.vW, hbuy, hR.wslot]
    · rw [hz.vW]
      have := hWpos a inp.r_ref
      unfold EnclosedLevelInput.mval at this
      rwa [hinp.root_reader hroot.symm] at this
    · intro a'
      rw [hrd, hR.wslot]
      exact hWpos a _
    · intro i l hl
      rw [(hst.child_frame a).2.2.2] at hl
      rw [hz.cv a i l hl]
      exact List.sum_nonneg fun x hx => by
        obtain ⟨S, -, rfl⟩ := List.mem_map.mp hx; exact (V _).val_nonneg _
    · intro i l hl
      rw [(hst.child_frame a).2.2.2] at hl
      rw [hz.cv a i l hl]
      have hlen := debZ_len (inp := inp) (D := D) (nav := nav) (wv := wv) (cp := cp) (cb := cb)
        (e := D.lift ε) a i l
      have hall : ∀ x ∈ (deb a i l).map (fun S => (V (rdZ (chE rε a) inp.r_ref i)).val S.toSet),
          x ≤ cW a i := by
        intro x hx
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hx
        rw [hz.cW]
        exact (V _).val_mono (debZ_sub a i l S hS)
      have h1 := List.sum_le_length_nsmul _ _ hall
      rw [nsmul_eq_mul, List.length_map] at h1
      have h2 : ((deb a i l).length : ℝ) ≤ 5 := by exact_mod_cast hlen
      have h3 : 0 ≤ cW a i := by rw [hz.cW]; exact (V _).val_nonneg _
      nlinarith
  have hstZ : (stZ inp rε vWr cW cv).Valid j₀ V inp :=
    { hst with
      child_valid := hchild
      child_reps := fun a c => hinp.root_identity hroot.symm _
      bErr_nonneg := fun _ => le_rfl }
  refine ⟨hstZ, ?_, fun a i => free_debZ h ε hz.cut a i, fun _ => rfl, ?_, ?_, fun a => ?_, ?_, ?_⟩
  · -- the audit extension
    have hFs : F_slot k = OracleDensePrelim.Fm k := OracleDensePrelimV2.F_slot_eq k
    exact
      { hext with
        debits_len := fun a i l => debZ_len a i l
        debits_sub := fun a i l S hS => by
          show S.toSet ⊆ (chE rε a).W_slot.toSet
          rw [hR.wslot a]; exact debZ_sub a i l S hS
        child_table := fun a i l hl => by
          show -(cv a i l).sum = -listVal (V (rdZ (chE rε a) inp.r_ref i)) (deb a i l)
          rw [hz.cv a i l hl]; rfl
        parent_table_le := fun a i l hl => by
          have h1 := (rowVal_debZ h ε hz.cut a hl).1
          have e1 := cap_eq' h.hr hk hnav hR a i
          have e2 := zsc_eq' h.hr hk hnav hR a hl
          show inp.A_mod i l + rε.v2.ext.placedVal a i l ≤
            rε.v2.ext.commonCap a i - listVal (V (inp.reader i)) (deb a i l)
          linarith
        parent_table_ge := fun a i l hl hlt => by
          have hW : (chE rε a).W_slot = Wa r a := hR.wslot a
          have hlt' : listVal (V (inp.reader i)) (deb a i l) < 4 * inp.mval V i (Wa r a).toSet := by
            have : listVal (V (inp.reader i)) (deb a i l) <
                4 * inp.mval V i (chE rε a).W_slot.toSet := hlt
            rwa [hW] at this
          have h1 := (rowVal_debZ h ε hz.cut a hl).2 hlt'
          have e1 := cap_eq' h.hr hk hnav hR a i
          have e2 := zsc_eq' h.hr hk hnav hR a hl
          show rε.v2.ext.commonCap a i - listVal (V (inp.reader i)) (deb a i l) - 0 ≤
            inp.A_mod i l + rε.v2.ext.placedVal a i l
          linarith
        bErr_le := fun i => by
          show rε.v2.ext.K_tax * 0 ≤ _
          rw [mul_zero]
          have := hinp.mval_pos i
          have := OracleDensePrelim.Fm_pos hk
          have : (0 : ℝ) < k := by exact_mod_cast hk
          rw [hFs]; positivity }
  · refine ⟨fun a => rfl, fun a => rfl, fun a => rfl, fun a => rfl, fun a => ⟨rfl, rfl⟩,
      ⟨rfl, rfl⟩, fun i => ?_⟩
    show KtaxF k * 0 ≤ _
    rw [mul_zero, hrε.v2.sv_eq]
    have := hinp.mval_pos i
    have := OracleDenseAuditF5.Fm_pos hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  · intro a x y hxy
    rw [hinp.root_reader hroot.symm, hinp.root_reader hroot.symm] at hxy
    rw [inp.buyers.injective hxy]
  · exact newChild_loopI (hst.child_valid a) (hR.loop a) _ _ _ _
  · intro a i
    show (OracleDensePrelim.linkGraph inp).Reachable i
      (repZ (chE rε a) inp.r_ref ((chE rε a).cls i))
    have hold := hR.link a i
    unfold repZ
    split_ifs with hc
    · have hr0 := hR.link a inp.r_ref
      have e : OracleDenseF1Transfer.rch rε.v2.st a i = OracleDenseF1Transfer.rch rε.v2.st a inp.r_ref := by
        unfold OracleDenseF1Transfer.rch; rw [hc]
      rw [e] at hold
      exact hold.trans hr0.symm
    · exact hold
  · intro b hb
    show rdZ (chE rε 0) inp.r_ref b = inp.reader inp.r_ref
    unfold rdZ repZ
    rw [ite_eq_left_iff.mpr fun h' => absurd (hR.refcomp 0 b hb) h', hbuy,
      hinp.root_reader hroot.symm]

end ZValid

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN refBuyers)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineRootPassComplete (chooseOrient)
open LeanCubic.UpperBound.OracleDenseFineRootPass (RefCyc debT)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (uFee eIn)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal DenseAuditExtData)
open scoped BigOperators

/-! ## Part 13: The orientation and the passing cycles

Before the orientation, the trial chooses it from the reference buyer's table `Tt` of the pre-cut
debits (`epsOf`), as `OracleDenseFineRootPassComplete.chooseOrient` does. In the case where every
witness interval passes the low-window threshold, `Tt` meets the three hypotheses of the
averaging, so the chosen orientation passes half of the cycles in any table that agrees with `Tt`
up to row constants (`OracleDenseFineRootCycleComplete.chooseOrient_rowConst`). The trial then keeps
such cycles as data, chosen from its own table (`pickCyc`). The refined debits of layout `0` read
as `Tt` less the row constant `v_r(H_i)` on every edge off the back title (`refVal_debZ`), so these
cycles keep their alternating sums in the refined debit table (`orient_debT`). -/

section Orient

variable {n K k : ℕ}

/-- The short cycles of good cycle sites with the facts of the averaging. -/
lemma good_cyc_exists {inp : EnclosedLevelInput n K k} {nf : ℕ} {Δ : Fin nf → Fin k → ℝ}
    {c : Fin k → ℝ} {D : CycleSites k nf} (hD : D.Good inp Δ c) :
    ∃ cyc : Fin D.c₂ → RefCyc inp,
      2 * TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (D.c₂ : ℝ) ∧
      (∀ x, (cyc x).len < k) ∧
      (∀ x : Fin D.c₂, ∃ h2 : 2 ≤ (cyc x).len,
        (cyc x).buyer ⟨0, by omega⟩ = inp.r_ref ∧ (cyc x).title ⟨0, by omega⟩ = D.hd x ∧
        (cyc x).buyer ((cyc x).next ⟨0, by omega⟩) = D.wt x) ∧
      Pairwise (fun x₁ x₂ : Fin D.c₂ => Disjoint (cyc x₁).edgeSet (cyc x₂).edgeSet) ∧
      (∀ x u, (cyc x).title u ≠ D.bk x) := by
  obtain ⟨cand, q, pairOf, head, wit, cyc, which, hA, hcount, hlen, hstart, hdisj, hpr, hhd, hback,
    hwt⟩ := hD
  refine ⟨cyc, hcount, hlen, fun x => ?_, hdisj, hback⟩
  obtain ⟨h2, h0, ht, hw⟩ := hstart x
  exact ⟨h2, h0, by rw [ht, hhd], by rw [hw, hwt]⟩

/-- The short cycles of good cycle sites. -/
noncomputable def goodCyc {inp : EnclosedLevelInput n K k} {nf : ℕ} {Δ : Fin nf → Fin k → ℝ}
    {c : Fin k → ℝ} {D : CycleSites k nf} (hD : D.Good inp Δ c) : Fin D.c₂ → RefCyc inp :=
  (good_cyc_exists hD).choose

open Classical in
/-- **The orientation chosen from the reference buyer's table.** -/
noncomputable def epsOf (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (D : CycleSites k r.v2.lay.S.numForeground) (nav : Fin 2 → Fin k → Fin k → ℝ)
    (wv : Fin 2 → Fin k → ℝ) (rf : ℝ × ℝ × (Fin k → Fin k → Bool → ℝ)) : Fin D.c₂ → Bool :=
  if h : D.Good inp (pairD r) (resC r) then
    chooseOrient D (goodCyc h) (Tt inp r D nav wv rf.1 rf.2.2) (uFee k * rf.2.1)
  else fun _ => false

/-- Cycles that pass in a table: enough of them, edge-disjoint, short, off the back title, and of
alternating sum at least `g / 2`. -/
def PassCyc (inp : EnclosedLevelInput n K k) (T : Fin k → Fin k → ℝ) (g : ℝ) (tb : Fin k)
    (c₃ : ℕ) (cyc : Fin c₃ → RefCyc inp) : Prop :=
  TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (c₃ : ℝ) ∧
    Pairwise (fun y₁ y₂ : Fin c₃ => Disjoint (cyc y₁).edgeSet (cyc y₂).edgeSet) ∧
    (∀ y, (cyc y).len < k) ∧ (∀ y u, (cyc y).title u ≠ tb) ∧
    ∀ y, g / 2 ≤ (cyc y).altSum T

open Classical in
/-- **The passing cycles**, chosen from the trial's table. -/
noncomputable def pickCyc (inp : EnclosedLevelInput n K k) (T : Fin k → Fin k → ℝ) (g : ℝ)
    (tb : Fin k) : Σ c₃ : ℕ, Fin c₃ → RefCyc inp :=
  if h : ∃ (c₃ : ℕ) (cyc : Fin c₃ → RefCyc inp), PassCyc inp T g tb c₃ cyc then
    ⟨h.choose, h.choose_spec.choose⟩
  else ⟨0, Fin.elim0⟩

lemma pickCyc_spec {inp : EnclosedLevelInput n K k} {T : Fin k → Fin k → ℝ} {g : ℝ} {tb : Fin k}
    (h : ∃ (c₃ : ℕ) (cyc : Fin c₃ → RefCyc inp), PassCyc inp T g tb c₃ cyc) :
    PassCyc inp T g tb (pickCyc inp T g tb).1 (pickCyc inp T g tb).2 := by
  classical
  unfold pickCyc
  rw [dite_eq_left h]
  exact h.choose_spec.choose_spec

variable {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
  {r : FinePrelimReady n K k} {D : CycleSites k r.v2.lay.S.numForeground}
  {nav : Fin 2 → Fin k → Fin k → ℝ} {wv : Fin 2 → Fin k → ℝ}
  {cp : Fin 2 → Fin k → Fin k → Bool → ℝ}

/-- A title of a cycle with the same edges is a title of the cycle. -/
lemma title_mem_of_edgeSet {C C' : RefCyc inp} (hE : C'.edgeSet = C.edgeSet) (u : Fin C'.len) :
    ∃ v, C'.title u = C.title v := by
  have h := C'.mem_edgeSet_fwd u
  rw [hE] at h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h
    exact ⟨v, (Prod.ext_iff.mp hv).2.symm⟩
  · obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h
    exact ⟨v, (Prod.ext_iff.mp hv).2.symm⟩

/-- **The chosen orientation passes enough cycles in the trial's table** when every witness
interval reaches the threshold `g = u_fee v_r(Z)`. -/
theorem exists_passCyc (h : PreOK V j₀ inp r D nav wv cp)
    (hD : D.Good inp (pairD r) (resC r)) (hpos : ∀ i, 0 ≤ resC r i)
    {rf : ℝ × ℝ × (Fin k → Fin k → Bool → ℝ)}
    (hB : ∀ x, uFee k * rf.2.1 ≤ rJ D rf.2.2 x) :
    ∃ (c₃ : ℕ) (cyc : Fin c₃ → RefCyc inp), PassCyc inp
      (Tt inp r D nav wv rf.1 rf.2.2 (D.lift (epsOf inp r D nav wv rf))) (uFee k * rf.2.1)
      (tbOf inp D) c₃ cyc := by
  classical
  have hk1 : 1 ≤ k := by have := h.hinp.two_le_k; omega
  obtain ⟨hcount, hlen, hstart, hdisj, hback⟩ := (good_cyc_exists hD).choose_spec
  generalize hcdef : (good_cyc_exists hD).choose = cyc at hcount hlen hstart hdisj hback
  set T := Tt inp r D nav wv rf.1 rf.2.2
  set g := uFee k * rf.2.1
  have hhb : ∀ x, D.hd x ≠ D.bk x := fun x h' => h.hhd x (h'.trans (h.hbk x))
  have hfacts := OracleDenseFineRootComplete.CycleSites.Good.facts hD
  have hwit : ∀ (e : Fin r.v2.lay.S.numForeground → Bool) x,
      g ≤ |T (Function.update e (D.pr x) (!e (D.pr x))) (D.wt x) (D.hd x) - T e (D.wt x) (D.hd x)| := by
    intro e x
    obtain ⟨h2, -, ht, hw⟩ := hstart x
    have hedge : (D.wt x, D.hd x) ∈ inp.G.edges := by
      exact OracleDenseFineRootPass.cyc_edge_mem (cyc x)
        (by have h' := (cyc x).mem_edgeSet_bwd ⟨0, by omega⟩; rw [ht, hw] at h'; exact h')
    have hq : qO inp r D nav wv 0 (D.wt x) (D.hd x) true =
        qO inp r D nav wv 0 (D.wt x) (D.hd x) false := by
      unfold qO; rw [shift_good h.hinp h.hr h.hok D h.hc nav wv x]
    have hgap : 0 < |pairD r (D.pr x) (D.wt x)| := by
      have := hfacts.2.2 x
      have := mul_nonneg (OracleDenseFineCycleStage.eIn_pos hk1).le (hpos (D.wt x))
      linarith
    rw [Tt_wit D h.hinj nav wv rf.1 rf.2.2 x ⟨hedge, h.hhd x⟩ hq
      (wit_not_same D h.hinj x (hhb x) nav hgap) e]
    exact hB x
  have hrc := OracleDenseFineRootCycleComplete.chooseOrient_rowConst D cyc hstart hback T
    (fun e x b i l hl _ => Tt_loc D nav wv rf.1 rf.2.2 e x b i l hl)
    (fun e x b => Tt_ref h.hinp h.hr D h.hinj x (hhb x) nav wv rf.1 rf.2.2 e b) hwit
    (T (D.lift (chooseOrient D cyc T g))) (fun _ => 0) (fun x e he => by rw [add_zero])
  obtain ⟨P, hP, hpass⟩ := hrc
  choose C' hC' using hpass
  have heps : epsOf inp r D nav wv rf = chooseOrient D cyc T g := by
    unfold epsOf goodCyc; rw [dite_eq_left hD, hcdef]
  let f : Fin P.card → Fin D.c₂ := fun y => (P.equivFin.symm y).1
  have hf : Function.Injective f := fun y y' hy => P.equivFin.symm.injective (Subtype.ext hy)
  refine ⟨P.card, fun y => C' (f y) (P.equivFin.symm y).2, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have h1 : (D.c₂ : ℝ) ≤ 2 * P.card := by exact_mod_cast hP
    linarith
  · intro y y' hyy'
    rw [(hC' (f y) _).1, (hC' (f y') _).1]
    exact hdisj (hf.ne hyy')
  · intro y
    rw [(hC' (f y) _).2.1]
    exact hlen _
  · intro y u
    obtain ⟨v, hv⟩ := title_mem_of_edgeSet (hC' (f y) _).1 u
    rw [hv, ← h.hbk (f y)]
    exact hback _ v
  · intro y
    rw [heps]
    exact (hC' (f y) _).2.2

/-- **The passing cycles keep their alternating sums in the refined debit table.** -/
theorem orient_debT (h : PreOK V j₀ inp r D nav wv cp) (ε : Fin D.c₂ → Bool)
    {Z : CakeSlot} {rf : ℝ × ℝ × (Fin k → Fin k → Bool → ℝ)}
    (hrf : RefOK V inp r Z (tbOf inp D) cp rf) {cb : Fin 2 → Fin k → ℝ}
    {ext : DenseAuditExtData n K k} (hext : ext.debits = debZ inp r D nav wv cp cb (D.lift ε))
    {g : ℝ} {C : RefCyc inp} (hC : ∀ u, C.title u ≠ tbOf inp D)
    (hT : g / 2 ≤ C.altSum (Tt inp r D nav wv rf.1 rf.2.2 (D.lift ε))) :
    g / 2 ≤ C.altSum (debT V inp ext 0) := by
  have e : C.altSum (debT V inp ext 0) = C.altSum (fun i l =>
      Tt inp r D nav wv rf.1 rf.2.2 (D.lift ε) i l +
        inp.mval V inp.r_ref ((Wa r 0).prefixAt (hpt inp r D nav wv cp cb (D.lift ε) 0 i)).toSet +
        (fun _ => (0 : ℝ)) l) := by
    refine OracleDenseFineRootCycleComplete.altSum_congr_edges C fun e he => ?_
    have hmem := OracleDenseFineRootPass.cyc_edge_mem C he
    have htl : e.2 ≠ tbOf inp D := by
      rcases Finset.mem_union.mp he with h' | h'
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h'; exact hC v
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h'; exact hC v
    unfold debT
    rw [hext, add_zero]
    exact refVal_debZ h ε hrf hmem htl
  rw [e, AltCycle.altSum_add_row_col]
  exact hT

end Orient

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady auditPost_disc)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN refBuyers zHost
  root_cal_ref root_Z_sub root_Z_ref_pos rootLow_disc_post)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC lowWinD lowWinD_spec)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (uFee eIn classify classify_spec)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS atom stockP)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open LeanCubic.UpperBound.OracleLastFineLayout (ivl ivl_sub val_ivl)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open scoped BigOperators

/-! ## Part 14: A witness interval below the threshold

If the reference buyer reads some witness interval `J_x` below `u_fee v_r(Z)`, the interval
separates the witness from the reference buyer by the pair's difference, as the interval between
the low window's marks does. So the low-window check on `J_x` and `Z` gives a signed pair or a
discrepancy (`witBranch_spec`), and the low-window tail of `OracleDenseFineRootWit` closes the
branch on the ready hand-off itself. -/

section CaseA

variable {n K k : ℕ} {V : Fin n → CakeValuation} {j₀ : ℕ} {inp : EnclosedLevelInput n K k}
  {r : FinePrelimReady n K k} {D : CycleSites k r.v2.lay.S.numForeground}
  {nav : Fin 2 → Fin k → Fin k → ℝ} {wv : Fin 2 → Fin k → ℝ}
  {cp : Fin 2 → Fin k → Fin k → Bool → ℝ}

/-- The witness's two residuals at the head differ by her difference of the pair's arms. -/
lemma rsO_wit (h : PreOK V j₀ inp r D nav wv cp) (x : Fin D.c₂) (hhb : D.hd x ≠ D.bk x) :
    |rsO inp r D nav wv 0 (D.wt x) (D.hd x) false - rsO inp r D nav wv 0 (D.wt x) (D.hd x) true| =
      |pairD r (D.pr x) (D.wt x)| := by
  have hq := shift_good h.hinp h.hr h.hok D h.hc nav wv x
  have hsc := scE_opt_hd (inp := inp) D h.hinj x hhb nav 0 (D.wt x)
  unfold rsO resid
  rw [← hq]
  split_ifs with h4
  · unfold dE
    rw [show Utgt inp r D nav wv 0 (D.wt x) - scE inp r D nav 0 (optE D (D.hd x) false) (D.wt x) (D.hd x) -
        (qE inp r D nav wv 0 (optE D (D.hd x) false) (D.wt x) (D.hd x) : ℝ) * wv 0 (D.wt x) -
        (Utgt inp r D nav wv 0 (D.wt x) - scE inp r D nav 0 (optE D (D.hd x) true) (D.wt x) (D.hd x) -
        (qE inp r D nav wv 0 (optE D (D.hd x) false) (D.wt x) (D.hd x) : ℝ) * wv 0 (D.wt x)) =
        -(scE inp r D nav 0 (optE D (D.hd x) false) (D.wt x) (D.hd x) -
          scE inp r D nav 0 (optE D (D.hd x) true) (D.wt x) (D.hd x)) by ring, abs_neg, hsc]
  · rw [show wv 0 (D.wt x) / 2 + (scE inp r D nav 0 (fun _ => false) (D.wt x) (D.hd x) -
        scE inp r D nav 0 (optE D (D.hd x) false) (D.wt x) (D.hd x)) -
        (wv 0 (D.wt x) / 2 + (scE inp r D nav 0 (fun _ => false) (D.wt x) (D.hd x) -
        scE inp r D nav 0 (optE D (D.hd x) true) (D.wt x) (D.hd x))) =
        -(scE inp r D nav 0 (optE D (D.hd x) false) (D.wt x) (D.hd x) -
          scE inp r D nav 0 (optE D (D.hd x) true) (D.wt x) (D.hd x)) by ring, abs_neg, hsc]

/-- Row `i` reads its pre-cut prefix at the residual. -/
lemma ptO_val (h : PreOK V j₀ inp r D nav wv cp) {a : Fin 2} {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) (hl : l ≠ tbOf inp D) (b : Bool) :
    inp.mval V i ((Wa r a).prefixAt (ptO r cp a i l b)).toSet = rsO inp r D nav wv a i l b := by
  obtain ⟨hx, -, hv⟩ := h.hcp a i l b hil hl
  obtain ⟨ε', hε'⟩ := optE_lift D l b
  have hb := resid_bounds h.hinp h.hr h.hok D h.hc nav h.hwv a ε' hil
  rw [← hε'] at hb
  have hW := h.hwv a i
  unfold ptO
  unfold EnclosedLevelInput.mval at hW ⊢
  rw [prefixAt_clamp]
  exact OracleDenseAuditF5.prefix_val _ _ hx hv (by rw [← hW]; exact hb.2.1)

lemma ptO_mem (r : FinePrelimReady n K k) (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) (a : Fin 2)
    (i l : Fin k) (b : Bool) :
    (Wa r a).leftEnd ≤ ptO r cp a i l b ∧ ptO r cp a i l b ≤ (Wa r a).rightEnd :=
  ⟨CakeSlot.leftEnd_le_clamp _ _, CakeSlot.clamp_le_rightEnd _ _⟩

/-- **The witness interval** is worth the pair's difference to the witness and the reference
reading `rJ` to the reference buyer. -/
lemma Jx_vals (h : PreOK V j₀ inp r D nav wv cp) {Z : CakeSlot}
    {rf : ℝ × ℝ × (Fin k → Fin k → Bool → ℝ)} (hrf : RefOK V inp r Z (tbOf inp D) cp rf)
    (x : Fin D.c₂) (hedge : (D.wt x, D.hd x) ∈ inp.G.edges) :
    inp.mval V (D.wt x) (Jx r D cp x).toSet = |pairD r (D.pr x) (D.wt x)| ∧
      inp.mval V inp.r_ref (Jx r D cp x).toSet = rJ D rf.2.2 x := by
  have hhb : D.hd x ≠ D.bk x := fun h' => h.hhd x (h'.trans (h.hbk x))
  have hl := h.hhd x
  constructor
  · unfold Jx EnclosedLevelInput.mval
    rw [val_ivl _ _ (ptO_mem r cp 0 _ _ false) (ptO_mem r cp 0 _ _ true)]
    have h0 := ptO_val h (a := 0) hedge hl false
    have h1 := ptO_val h (a := 0) hedge hl true
    unfold EnclosedLevelInput.mval at h0 h1
    rw [h0, h1]
    exact rsO_wit h x hhb
  · obtain ⟨-, -, hrr⟩ := hrf
    unfold Jx EnclosedLevelInput.mval rJ
    rw [val_ivl _ _ (ptO_mem r cp 0 _ _ false) (ptO_mem r cp 0 _ _ true)]
    have h0 := hrr _ _ false hedge hl
    have h1 := hrr _ _ true hedge hl
    unfold EnclosedLevelInput.mval at h0 h1
    unfold ptO
    rw [prefixAt_clamp, prefixAt_clamp, ← h0, ← h1, abs_sub_comm]

/-- **The branch of a witness interval below the threshold**: the low-window check on `J_x` and
`Z`, its verdict, and the low-window tail on the ready hand-off. -/
noncomputable def witBranch {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) (D : CycleSites k r.v2.lay.S.numForeground)
    (cp : Fin 2 → Fin k → Fin k → Bool → ℝ) (x : Fin D.c₂) : RWTree n (EnclosedLevelOutcome k) :=
  (lowWinD inp (D.wt x) res.Z (Jx r D cp x) (uFee k)).bind fun XY =>
    (classify inp r.v2.full.sv XY.1 XY.2).bind fun o =>
      match o with
      | some d => .pure d
      | none => OracleDenseFineRootWit.runRootWitComplete rec blk inp r (D.wt x) XY.1 XY.2

end CaseA

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady auditPost_disc C_w_fine_prelim)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites W0 FgOK armN refBuyers zHost
  root_cal_ref root_Z_sub root_Z_ref_pos rootLow_disc_post)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC lowWinD lowWinD_spec)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (uFee eIn classify classify_spec)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ δS atom stockP)
open LeanCubic.UpperBound.OracleDenseAuditG3 (listVal)
open LeanCubic.UpperBound.OracleLastFineLayout (ivl ivl_sub val_ivl)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (ChildLink)
open scoped BigOperators

section CaseASpec

variable {n K k : ℕ} {C_w : ℝ} {V : Fin n → CakeValuation} {j₀ : ℕ}
  {inp : EnclosedLevelInput n K k} {r : FinePrelimReady n K k}
  {D : CycleSites k r.v2.lay.S.numForeground} {nav : Fin 2 → Fin k → Fin k → ℝ}
  {wv : Fin 2 → Fin k → ℝ} {cp : Fin 2 → Fin k → Fin k → Bool → ℝ}

/-- The witness of every cycle of good sites reads its head. -/
lemma wit_edge_of_good (hD : D.Good inp (pairD r) (resC r)) (x : Fin D.c₂) :
    (D.wt x, D.hd x) ∈ inp.G.edges := by
  obtain ⟨-, -, hstart, -, -⟩ := (good_cyc_exists hD).choose_spec
  generalize (good_cyc_exists hD).choose = cyc at hstart
  obtain ⟨h2, -, ht, hw⟩ := hstart x
  have h' := (cyc x).mem_edgeSet_bwd ⟨0, by omega⟩
  rw [ht, hw] at h'
  exact OracleDenseFineRootPass.cyc_edge_mem (cyc x) h'

/-- **Specification of the branch of a witness interval below the threshold.** -/
theorem witBranch_spec (hCw : C_w_f5_probe ≤ C_w) (h : PreOK V j₀ inp r D nav wv cp)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    (hfine : r.v2.lay.S.kind = .fine) {res : CalibrationPrefixResult (Fin k)}
    (hres : r.v2.cal = some res) (hpass : res.passed = true)
    (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hcomp : ∀ i ∈ refBuyers inp, i ∈ (OracleDenseStockPrelim.mkMeta inp).compBuyers)
    (hret : OracleDensePrelim.InRetained inp inp.r_ref)
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : ChildLink inp r.v2.st) (hD : D.Good inp (pairD r) (resC r))
    {rf : ℝ × ℝ × (Fin k → Fin k → Bool → ℝ)} (hrf : RefOK V inp r res.Z (tbOf inp D) cp rf)
    {x : Fin D.c₂} (hx : rJ D rf.2.2 x < uFee k * rf.2.1) :
    SpecDep V (fun out q => (q : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j +
        (20 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧ AuditPost C_w V inp blk out)
      (witBranch rec blk inp r res D cp x) := by
  have hinp := h.hinp
  have hr := h.hr
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCf : C_w_fine_prelim ≤ C_w :=
    le_trans (by unfold C_w_fine_prelim C_w_f5_probe; norm_num) hCw
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  obtain ⟨hc₂, hw, hgap⟩ := hD.facts
  have hedge := wit_edge_of_good hD x
  obtain ⟨hJw, hJr⟩ := Jx_vals h hrf x hedge
  obtain ⟨-, hzr, -⟩ := hrf
  have hsv := hr.v2.sv_eq
  have hS := hr.v2.stock_valid
  have hWs : (W0 r).toSet ⊆ inp.W_slot.toSet := OracleDenseC2Prelim.atom_sub hS _
  have hWZ : Disjoint (W0 r).toSet r.v2.lay.S.specialSlots.calHostZ.toSet := by
    have hd := OracleDenseC2Prelim.disj_atoms hS (xs := [.sp 0]) (ys := [.sp 7]) (by simp)
    rw [List.map_singleton, List.map_singleton, TK.slotListSet_singleton,
      TK.slotListSet_singleton] at hd
    exact hd
  have hZ := root_Z_sub hr hfine hres
  have hcal := root_cal_ref hinp hr hfine hres hpass hpos hcomp (hw x)
  have hJW : (Jx r D cp x).toSet ⊆ (W0 r).toSet := ivl_sub _ _ _
  have hlw := lowWinD_spec (inp := inp) (V := V) (D.wt x) (Z := res.Z)
    (Zhost := r.v2.lay.S.specialSlots.calHostZ) (I := Jx r D cp x) (H := W0 r) (u := uFee k)
    (ε := eIn k) (c := resC r (D.wt x)) hJW hWZ hZ hcal.1
    (root_Z_ref_pos hinp hr hfine hres hpass hpos hcomp) (by
      obtain ⟨h0, -, h2⟩ := hcal; unfold EnclosedLevelInput.mval at h2; linarith)
    (OracleDenseFineCycleStage.uFee_pos hk1) (OracleDenseFineCycleStage.uFee_le_one hk1)
    (OracleDenseFineCycleStage.uFee_le_eIn hk1)
    (by unfold EnclosedLevelInput.mval at hJw; rw [hJw]; exact (hgap x).le)
    (by unfold EnclosedLevelInput.mval at hJr hzr; rw [hJr, ← hzr]; exact hx.le)
  have hcost := OracleDenseFineRootComplete.rootLow_cost_le hCf hinp hc₂
  unfold witBranch
  refine (SpecDep.of_spec hlw).bind fun XY q₁ ⟨⟨hX1, hY, hdisj, heq, hsep⟩, hq₁⟩ => ?_
  have hXs : XY.1.toSet ⊆ inp.W_slot.toSet := by rw [hX1]; exact hJW.trans hWs
  have hYs : XY.2.toSet ⊆ inp.W_slot.toSet :=
    (hY.trans hZ).trans (OracleDenseC2Prelim.atom_sub hS (.sp 7))
  refine (SpecDep.of_spec (classify_spec C_w hinp hsv hXs hYs heq)).bind
    fun o q₂ ⟨⟨hsome, hnone⟩, hq₂⟩ => ?_
  have hq12 : ((q₁ + q₂ : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
    refine le_trans ?_ hcost
    have : q₁ + q₂ ≤ k + OracleDenseFineCycleStage.lowStageCost k D.c₂ (uFee k) := by
      unfold OracleDenseFineCycleStage.lowStageCost; omega
    exact_mod_cast this
  cases o with
  | some d =>
      refine .pure ⟨?_, rootLow_disc_post blk (hsome d rfl)⟩
      push_cast at hq12 ⊢
      linarith
  | none =>
      have hX : XY.1.toSet ⊆ (W0 r).toSet := by rw [hX1]; exact hJW
      refine (OracleDenseFineRootWit.runRootWitComplete_spec hCw hinp hdense hroot hedges rec blk
        hBb hb hcontig hrec hr hfine hres hpos hret hz hcls hlink (hw x) hX hY heq hsep
        (hnone rfl (D.wt x))).mono fun out q₃ ⟨hq₃, hp⟩ => ⟨?_, hp⟩
      push_cast at hq12 ⊢
      linarith

end CaseASpec

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open LeanCubic.UpperBound.OracleDenseFineRootPass (OrientedReady RefCyc debT nomL nomR stopM PassPost
  NomFacts checkStage nominate nomStageP CycIdx posEdge bestOf nomOf trueStage stopT mGap
  exists_mGap bestPos le_bestPos altSum_stopT stopT_gap cyc_edge_mem nomEdge_buyer_mem
  highScale_le listFactor_A trueStage_spec refStage_spec debStage_spec readSum_spec rvOf rvOf_eq
  gapOf gapOf_eq card_cycIdx_le c₃_le_card_cycIdx refCost_le afterHigh readSum)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (resC)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 zHost spare0 refBuyers cycle_buyer_mem)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (nomEdge nomEdge_mem lamHi hD uFee listGap
  highStage highStage_spec HighPost HighOut highCostD hD_le_lamHi lamHi_pos lamHi_le_one uFee_pos
  HostsOK)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData listVal titleReaders
  val_slotListSet_of_pw subset_slotListSet chainScore)
open LeanCubic.UpperBound.OracleDenseF1Transfer (intactGrants)
open LeanCubic.UpperBound.OracleDenseC2Prelim (yp yp_pos yp_add yp_def)
open LeanCubic.UpperBound.OracleDenseStockPrelim (mkMeta)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp)
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 15: The nomination stage on the refined state

The nomination stage of `OracleDenseFineRootPass` reads only the oriented hand-off's debits,
intact grants, working slot, hosts and reserve values, and its specification uses the oriented
hand-off only for a few facts about them. We record these facts directly (`NomCtxZ`), so that the
stage runs on an oriented hand-off whose state and audit extension are the refined ones, and we
restate its specification under `NomCtxZ` (`nomStageP_specZ`). The proofs are those of
`OracleDenseFineRootPass`. -/

section NomZ

variable {n K k : ℕ}

/-- **What the nomination stage needs**, as facts about the hand-off that it reads. -/
structure NomCtxZ (j₀ : ℕ) (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    {β : Type*} [DecidableEq β] (blk : Fin k → β) (res : CalibrationPrefixResult (Fin k))
    (o : OrientedReady inp) (steps : Fin 2 → List (ChildStep n K k))
    (recut : Fin 2 → Fin k → List CakeSlot) : Prop where
  inp_valid : inp.Valid j₀ V
  sv_eq : ∀ a, o.r.v2.full.sv a = inp.mval V a inp.W_slot.toSet
  cal_ref : ∀ i ∈ refBuyers inp, 0 < resC o.r i ∧ resC o.r i ≤ inp.mval V i res.Z.toSet ∧
    inp.mval V i res.Z.toSet ≤ 2 * resC o.r i
  hosts : HostsOK V inp (W0 o.r) (zHost o.r) (spare0 o.r) res.Z
  deb_sub : ∀ i l, ∀ S ∈ o.r.v2.ext.debits 0 i l, S.toSet ⊆ (W0 o.r).toSet
  deb_len : ∀ a i l, (o.r.v2.ext.debits a i l).length ≤ 5
  count : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (o.c₃ : ℝ)
  disj : Pairwise fun y₁ y₂ : Fin o.c₃ => Disjoint (o.cyc y₁).edgeSet (o.cyc y₂).edgeSet
  len : ∀ y, (o.cyc y).len < k
  orient : ∀ y, uFee k * inp.mval V inp.r_ref res.Z.toSet / 2 ≤
    (o.cyc y).altSum (debT V inp o.r.v2.ext 0)
  passed : res.passed = true
  hcomp : ∀ i ∈ refBuyers inp, i ∈ (mkMeta inp).compBuyers
  frag : DenseGrantsFrag2 K inp.j inp.G inp.reader blk (intactGrants o.r.v2.st 0 (recut 0))
  matching : inp.G.IsPerfectMatching (stopM inp steps)
  recut_sub : ∀ l, ∀ S ∈ recut 0 l, S.toSet ⊆ (W0 o.r).toSet

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β} {res : CalibrationPrefixResult (Fin k)}
  {o : OrientedReady inp} {steps : Fin 2 → List (ChildStep n K k)}
  {recut : Fin 2 → Fin k → List CakeSlot}

lemma NomCtxZ.hk (h : NomCtxZ j₀ V inp blk res o steps recut) : 1 ≤ k :=
  le_trans (by norm_num) h.inp_valid.two_le_k

/-- The debits and the recut grants lie in `W_0`, so the comparison lists do. -/
lemma nomL_subZ (h : NomCtxZ j₀ V inp blk res o steps recut) (M : Fin k ≃ Fin k) (e : Fin k × Fin k) :
    ∀ S ∈ nomL o.r.v2.ext recut M e, S.toSet ⊆ (W0 o.r).toSet := by
  intro S hS
  rcases List.mem_append.mp hS with hS | hS
  · exact h.deb_sub e.1 e.2 S hS
  · exact h.recut_sub _ S hS

lemma nomR_subZ (h : NomCtxZ j₀ V inp blk res o steps recut) (M : Fin k ≃ Fin k) (e : Fin k × Fin k) :
    ∀ S ∈ nomR o.r.v2.ext recut M e, S.toSet ⊆ (W0 o.r).toSet := by
  intro S hS
  rcases List.mem_append.mp hS with hS | hS
  · exact h.deb_sub e.1 (M e.1) S hS
  · exact h.recut_sub _ S hS

/-- The comparison lists have at most `10 + 20006 A_{j-1}` pieces. -/
lemma nom_len_leZ (h : NomCtxZ j₀ V inp blk res o steps recut) (M : Fin k ≃ Fin k)
    (e : Fin k × Fin k) :
    (((nomL o.r.v2.ext recut M e).length + (nomR o.r.v2.ext recut M e).length : ℕ) : ℝ) ≤
      10 + 20006 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hinp := h.inp_valid
  have hd := h.deb_len
  have hL : ∀ l, ((recut 0 l).length : ℝ) ≤ 10003 * GlobalComplexity.budgetA K (inp.j - 1) := by
    intro l
    have h1 := length_le_budgetA_of_frag2 (k25_of_cutoff hinp.K_cutoff)
      (hinp.j₀_pos.trans hinp.j₀_le) hinp.j_le h.frag l
    have h2 : (recut 0 l).length ≤ (intactGrants o.r.v2.st 0 (recut 0) l).length := by
      simp [intactGrants]
    have h2' : ((recut 0 l).length : ℝ) ≤ (intactGrants o.r.v2.st 0 (recut 0) l).length := by
      exact_mod_cast h2
    linarith
  unfold nomL nomR
  simp only [List.length_append]
  have h1 := hd 0 e.1 e.2
  have h2 := hd 0 e.1 (M e.1)
  have h3 := hL (M e.1)
  have h4 := hL e.2
  have h1' : ((o.r.v2.ext.debits 0 e.1 e.2).length : ℝ) ≤ 5 := by exact_mod_cast h1
  have h2' : ((o.r.v2.ext.debits 0 e.1 (M e.1)).length : ℝ) ≤ 5 := by exact_mod_cast h2
  push_cast
  linarith

/-- The cost of the high window on the comparison lists. -/
lemma highCost_leZ (h : NomCtxZ j₀ V inp blk res o steps recut) (M : Fin k ≃ Fin k)
    (e : Fin k × Fin k) :
    ((highCostD (lamHi k) ((nomL o.r.v2.ext recut M e).length +
      (nomR o.r.v2.ext recut M e).length) + (k + k) : ℕ) : ℝ) ≤
      200000 * GlobalComplexity.budgetA K (inp.j - 1) := by
  have hk := h.hk
  have hs := highScale_le hk
  have hl := nom_len_leZ h M e
  have hkA := OracleDenseF1Complete.k_le_A h.inp_valid
  have hA1 := OracleDenseF1Complete.one_le_A h.inp_valid
  unfold highCostD
  have hs' : (highWindowScale (lamHi k) : ℝ) ≤ 838 * ((k : ℝ) + 10) := by exact_mod_cast hs
  push_cast
  push_cast at hl
  linarith


lemma listVal_single' (v : CakeValuation) (X : CakeSlot) : listVal v [X] = v.val X.toSet := by
  simp [listVal]

/-- **The check of the true gaps.** Every nomination lies on its cycle in the reference
component, the reference buyer separates its comparison lists by at least `λ v_r(Z)`, and `g` are
the true gaps. Then the check returns a verified discrepancy, a failed nomination with its pair, or
the passed nominations, within `200002 A_{j-1}` queries. -/
theorem checkStage_specZ (h : NomCtxZ j₀ V inp blk res o steps recut) (s : ℝ)
    (nom : Fin o.c₃ → Fin k × Fin k) (g : Fin o.c₃ → ℝ)
    (hnom : ∀ y, nom y ∈ (o.cyc y).edgeSet ∧ (nom y).1 ∈ refBuyers inp)
    (hlead : ∀ y, lamHi k * inp.mval V inp.r_ref res.Z.toSet ≤
      listGap V inp inp.r_ref (nomL o.r.v2.ext recut (stopM inp steps) (nom y))
        (nomR o.r.v2.ext recut (stopM inp steps) (nom y)))
    (hg : ∀ y, g y = listGap V inp (nom y).1 (nomL o.r.v2.ext recut (stopM inp steps) (nom y))
        (nomR o.r.v2.ext recut (stopM inp steps) (nom y))) :
    SpecDep V (fun x q => PassPost C_w V inp res o steps recut s x ∧
        (q : ℝ) ≤ 200002 * GlobalComplexity.budgetA K (inp.j - 1))
      (checkStage inp res o recut (stopM inp steps) nom g) := by
  classical
  have hinp := h.inp_valid
  have hk := h.hk
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  unfold checkStage
  split_ifs with hf
  · set y := hf.choose with hydef
    have hy : g y < hD k * resC o.r (nom y).1 := hf.choose_spec
    set i := (nom y).1 with hidef
    have hi : i ∈ refBuyers inp := (hnom y).2
    have hcal := h.cal_ref i hi
    have hH := h.hosts
    set M := stopM inp steps with hMdef
    set Lr := nomL o.r.v2.ext recut M (nom y)
    set Rr := nomR o.r.v2.ext recut M (nom y)
    have hθ := hD_le_lamHi hk hcal.1.le
    have hsmall : (Lr.map fun S => inp.mval V i S.toSet).sum -
        (Rr.map fun S => inp.mval V i S.toSet).sum ≤ lamHi k * resC o.r i / 8 := by
      have := hg y
      unfold listGap at this
      rw [← this]
      linarith
    have hs := highStage_spec C_w hinp h.sv_eq i (W0 o.r) (zHost o.r) (spare0 o.r) res.Z
      hH.W_sub hH.Zh_sub hH.sp_sub hH.WZ hH.Wsp hH.Zsp hH.Z_sub hH.fitW hH.fitZ Lr Rr
      (nomL_subZ h M (nom y)) (nomR_subZ h M (nom y)) hcal.1 hH.Zr hcal.2.1 (lamHi_pos hk)
      (lamHi_le_one hk) (hlead y) hsmall
    have hcost := highCost_leZ h M (nom y)
    refine (SpecDep.of_spec hs).bind fun ho q₁ ⟨hpost, hq₁⟩ => ?_
    have hq₁' : (q₁ : ℝ) ≤ 200000 * GlobalComplexity.budgetA K (inp.j - 1) :=
      le_trans (by exact_mod_cast hq₁) hcost
    cases ho with
    | disc d =>
        refine .pure ⟨hpost, ?_⟩
        push_cast; linarith
    | wit X Y =>
        unfold afterHigh
        refine (SpecDep.of_spec (readSum_spec V (inp.reader i) [X])).bind
          fun vX q₂ ⟨hvX, hq₂⟩ => ?_
        refine (SpecDep.of_spec (readSum_spec V (inp.reader i) [Y])).map
          fun vY q₃ ⟨hvY, hq₃⟩ => ⟨⟨hi, ?_, ?_, _, listFactor_A hinp (nom_len_leZ h M (nom y)),
            hpost⟩, ?_⟩
        · rw [hvX, listVal_single']; rfl
        · rw [hvY, listVal_single']; rfl
        · simp only [List.length_singleton] at hq₂ hq₃
          have : (q₂ : ℝ) ≤ 1 := by exact_mod_cast hq₂
          have : (q₃ : ℝ) ≤ 1 := by exact_mod_cast hq₃
          push_cast; linarith
  · push Not at hf
    refine .pure ⟨fun y => ⟨(hnom y).1, hlead y, hg y, hf y⟩, ?_⟩
    simp only [Nat.cast_zero]
    linarith

/-- **The cycle argument when a cycle falls short.** If the stopped matching trails every forward
title of the cycles by at most `s`, and the best modeled gap of a cycle is below `λ v_r(Z)`, then
`3 λ v_r(Z) < s`. -/
theorem big_of_shortZ (h : NomCtxZ j₀ V inp blk res o steps recut) {s : ℝ}
    (hshort : ∀ y u, stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) ((o.cyc y).title u) -
      stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) (stopM inp steps ((o.cyc y).buyer u)) ≤ s)
    {gm : CycIdx o → ℝ}
    (hgm : ∀ p, gm p = mGap (stopT V inp o.r.v2.ext recut) (o.cyc p.1) (stopM inp steps) p.2)
    (y : Fin o.c₃)
    (hy : gm ⟨y, bestOf o gm y⟩ < lamHi k * inp.mval V inp.r_ref res.Z.toSet) :
    3 * lamHi k * inp.mval V inp.r_ref res.Z.toSet < s := by
  have hk := h.hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set zr := inp.mval V inp.r_ref res.Z.toSet with hzr
  have hz0 : 0 ≤ zr := (V _).val_nonneg _
  set C := o.cyc y
  set T := stopT V inp o.r.v2.ext recut
  set M := stopM inp steps
  have hS : uFee k * zr / 2 ≤ C.altSum T := by rw [altSum_stopT]; exact h.orient y
  obtain ⟨u, hu⟩ := exists_mGap T C M hS (hshort y)
  have hu' : mGap T C M u < lamHi k * zr := by
    have e : gm ⟨y, u⟩ = mGap T C M u := hgm ⟨y, u⟩
    have hle : gm ⟨y, u⟩ ≤ gm ⟨y, bestOf o gm y⟩ := le_bestPos (o.cyc y) (fun u => gm ⟨y, u⟩) u
    linarith
  have hL : (0 : ℝ) < C.len := by have := C.hlen; exact_mod_cast this
  have hLk : (C.len : ℝ) ≤ k := by have := h.len y; exact_mod_cast this.le
  set S := uFee k * zr / 2 with hSdef
  have h1 : S - C.len * s < lamHi k * zr * C.len := by
    have := lt_of_le_of_lt hu hu'
    rwa [div_lt_iff₀ hL] at this
  have hS0 : 0 ≤ S := by have := uFee_pos hk; positivity
  have h3 : 0 < lamHi k * zr + s := by
    by_contra hneg
    push Not at hneg
    have : (C.len : ℝ) * (lamHi k * zr + s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL.le hneg
    nlinarith
  have h4 : (C.len : ℝ) * (lamHi k * zr + s) ≤ k * (lamHi k * zr + s) :=
    mul_le_mul_of_nonneg_right hLk h3.le
  have hkl : (k : ℝ) * lamHi k = uFee k / 8 := by unfold lamHi; field_simp
  have h5 : S < k * (lamHi k * zr + s) := by nlinarith
  have h6 : 3 * (uFee k * zr) / 8 < k * s := by
    have : (k : ℝ) * (lamHi k * zr + s) = uFee k * zr / 8 + k * s := by
      rw [mul_add, ← mul_assoc, hkl]; ring
    rw [this] at h5
    rw [hSdef] at h5
    linarith
  have e3 : 3 * lamHi k * zr = 3 * (uFee k * zr) / 8 / k := by unfold lamHi; field_simp
  rw [e3, div_lt_iff₀ hk0]
  linarith

/-- **The nominations.** -/
theorem nominate_specZ (h : NomCtxZ j₀ V inp blk res o steps recut) {s : ℝ}
    (hshort : ∀ y u, stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) ((o.cyc y).title u) -
      stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) (stopM inp steps ((o.cyc y).buyer u)) ≤ s)
    {zr : ℝ} (hzr : zr = inp.mval V inp.r_ref res.Z.toSet) {gm : CycIdx o → ℝ}
    (hgm : ∀ p, gm p = mGap (stopT V inp o.r.v2.ext recut) (o.cyc p.1) (stopM inp steps) p.2) :
    SpecDep V (fun x q => PassPost C_w V inp res o steps recut s x ∧
        (q : ℝ) ≤ 230000 * GlobalComplexity.budgetA K (inp.j - 1) + 10 * (o.c₃ : ℝ))
      (nominate inp res o recut (stopM inp steps) zr gm) := by
  classical
  have hinp := h.inp_valid
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hc₃ : (0 : ℝ) ≤ o.c₃ := Nat.cast_nonneg _
  unfold nominate
  split_ifs with hall
  · set M := stopM inp steps with hMdef
    set nom := nomOf o (bestOf o gm) with hnomdef
    have hnomE : ∀ y, nom y ∈ (o.cyc y).edgeSet := fun y => nomEdge_mem _ _
    have hnomR : ∀ y, (nom y).1 ∈ refBuyers inp := fun y => nomEdge_buyer_mem _ _
    have hlead : ∀ y, lamHi k * inp.mval V inp.r_ref res.Z.toSet ≤
        listGap V inp inp.r_ref (nomL o.r.v2.ext recut M (nom y))
          (nomR o.r.v2.ext recut M (nom y)) := by
      intro y
      rw [← stopT_gap, ← hzr]
      have := hall y
      rw [hgm] at this
      exact this
    refine (trueStage_spec hinp o recut h.frag M nom).bind fun g q₁ ⟨hg, hq₁⟩ => ?_
    have hg' : ∀ y, g y = listGap V inp (nom y).1 (nomL o.r.v2.ext recut M (nom y))
        (nomR o.r.v2.ext recut M (nom y)) := fun y =>
      hg y (cyc_edge_mem _ (hnomE y)) (h.matching _)
    have hdeb : ((∑ y, ((o.r.v2.ext.debits 0 (nom y).1 (nom y).2).length +
        (o.r.v2.ext.debits 0 (nom y).1 (M (nom y).1)).length) : ℕ) : ℝ) ≤ 10 * (o.c₃ : ℝ) := by
      have hd := h.deb_len
      have : (∑ y, ((o.r.v2.ext.debits 0 (nom y).1 (nom y).2).length +
          (o.r.v2.ext.debits 0 (nom y).1 (M (nom y).1)).length)) ≤ ∑ _y : Fin o.c₃, 10 :=
        Finset.sum_le_sum fun y _ => by
          have h1 := hd 0 (nom y).1 (nom y).2
          have h2 := hd 0 (nom y).1 (M (nom y).1)
          omega
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
      calc ((∑ y, ((o.r.v2.ext.debits 0 (nom y).1 (nom y).2).length +
            (o.r.v2.ext.debits 0 (nom y).1 (M (nom y).1)).length) : ℕ) : ℝ)
          ≤ ((o.c₃ * 10 : ℕ) : ℝ) := by exact_mod_cast this
        _ = 10 * (o.c₃ : ℝ) := by push_cast; ring
    refine (checkStage_specZ h s nom g (fun y => ⟨hnomE y, hnomR y⟩) hlead hg').mono
      fun x q₂ ⟨hx, hq₂⟩ => ⟨hx, ?_⟩
    have hD : (Dcoef + 10002) = 21002 := by unfold Dcoef; norm_num
    rw [hD] at hq₁
    push_cast
    linarith
  · push Not at hall
    obtain ⟨y, hy⟩ := hall
    refine .pure ⟨big_of_shortZ h hshort hgm y (by rw [← hzr]; exact hy), ?_⟩
    simp only [Nat.cast_zero]
    positivity


/-- **The nomination stage.** Given a bound `s` on the shortfall of the stopped matching on the
cycles, the stage reports as in `PassPost` within `270000 A_{j-1}` queries, when the call has at
most `500 A_{j-1}` edges. -/
theorem nomStageP_specZ (h : NomCtxZ j₀ V inp blk res o steps recut)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) {s : ℝ}
    (hshort : ∀ y u, stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) ((o.cyc y).title u) -
      stopT V inp o.r.v2.ext recut ((o.cyc y).buyer u) (stopM inp steps ((o.cyc y).buyer u)) ≤ s) :
    SpecDep V (fun x q => PassPost C_w V inp res o steps recut s x ∧
        (q : ℝ) ≤ 270000 * GlobalComplexity.budgetA K (inp.j - 1))
      (nomStageP inp res o steps recut) := by
  classical
  have hinp := h.inp_valid
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  set M := stopM inp steps with hMdef
  set ρ := inp.reader inp.r_ref
  have hcard := card_cycIdx_le h.disj
  have hcard' : (Fintype.card (CycIdx o) : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1) :=
    le_trans (by exact_mod_cast hcard) hedges
  have hc₃ : (o.c₃ : ℝ) ≤ Fintype.card (CycIdx o) := by exact_mod_cast c₃_le_card_cycIdx o
  unfold nomStageP
  refine (SpecDep.of_spec (readSum_spec V ρ [res.Z])).bind fun zr q₀ ⟨hzr, hq₀⟩ => ?_
  have hzr' : zr = inp.mval V inp.r_ref res.Z.toSet := by rw [hzr, listVal_single']; rfl
  refine (SpecDep.of_spec (refStage_spec V inp (intactGrants o.r.v2.st 0 (recut 0)))).bind
    fun tbl q₁ ⟨htbl, hq₁⟩ => ?_
  refine (SpecDep.of_spec (debStage_spec V inp o M)).bind fun dv q₂ ⟨hdv, hq₂⟩ => ?_
  have hrv : ∀ l, (inp.G.readers l).Nonempty →
      rvOf tbl ρ recut l = listVal (V ρ) (recut 0 l) := fun l hl =>
    rvOf_eq fun S hS => htbl l hl S (List.mem_append_right _ hS)
  have hgm : ∀ p, gapOf (rvOf tbl ρ recut) (dv p) M (posEdge o p) =
      mGap (stopT V inp o.r.v2.ext recut) (o.cyc p.1) M p.2 := by
    intro p
    have he : posEdge o p ∈ inp.G.edges :=
      cyc_edge_mem _ (OracleDenseFineCycleStage.nomEdge_mem (o.cyc p.1) p.2)
    have e1 : rvOf tbl ρ recut (posEdge o p).2 = listVal (V ρ) (recut 0 (posEdge o p).2) :=
      hrv _ ⟨_, BipOpenGraph.mem_readers.mpr he⟩
    have e2 : rvOf tbl ρ recut (M (posEdge o p).1) =
        listVal (V ρ) (recut 0 (M (posEdge o p).1)) :=
      hrv _ ⟨_, BipOpenGraph.mem_readers.mpr (h.matching (posEdge o p).1)⟩
    unfold mGap gapOf stopT debT
    rw [hdv p, e1, e2]
    rfl
  refine (nominate_specZ (C_w := C_w) h hshort hzr' hgm).mono fun x q₃ ⟨hx, hq₃⟩ => ⟨hx, ?_⟩
  have hq₀' : (q₀ : ℝ) ≤ 1 := by simp only [List.length_singleton] at hq₀; exact_mod_cast hq₀
  have hq₁' : (q₁ : ℝ) ≤ (Dcoef + 10002) * GlobalComplexity.budgetA K (inp.j - 1) :=
    le_trans (by exact_mod_cast hq₁) (refCost_le hinp h.frag)
  have hq₂' : (q₂ : ℝ) ≤ 10 * (Fintype.card (CycIdx o) : ℝ) := by
    have hd := h.deb_len
    have : (∑ p : CycIdx o, ((o.r.v2.ext.debits 0 (posEdge o p).1 (posEdge o p).2).length +
        (o.r.v2.ext.debits 0 (posEdge o p).1 (M (posEdge o p).1)).length)) ≤
        ∑ _p : CycIdx o, 10 := Finset.sum_le_sum fun p _ => by
      have h1 := hd 0 (posEdge o p).1 (posEdge o p).2
      have h2 := hd 0 (posEdge o p).1 (M (posEdge o p).1)
      omega
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc (q₂ : ℝ) ≤ ((Fintype.card (CycIdx o) * 10 : ℕ) : ℝ) := by exact_mod_cast hq₂.trans this
      _ = 10 * (Fintype.card (CycIdx o) : ℝ) := by push_cast; ring
  have hD : (Dcoef + 10002) = 21002 := by unfold Dcoef; norm_num
  rw [hD] at hq₁'
  push_cast
  linarith


end NomZ

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseH1Recut
open LeanCubic.UpperBound.OracleDenseBlockPrelim
open LeanCubic.UpperBound.OracleDensePrelimV2
open LeanCubic.UpperBound.OracleDenseFinePrelim
open Classical
open LeanCubic.UpperBound.OracleDenseAuditF5 (ypow ypow_pos ypow_le_one ypow_add' ypow_anti
  ypow_def floor_eq a_tol_nonneg mval_append mval_nonneg mval_mono pwDisj_append_iff PwDisj slotListSet_ite)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData plainSlot listVal
  val_slotListSet_of_pw chainScore)
open LeanCubic.UpperBound.OracleDenseG3Restore (held_effVal_nonneg)
open LeanCubic.UpperBound.OracleDenseG3F5Bridge (layReserve)
open LeanCubic.UpperBound.OracleDenseF1Transfer (KtaxF intactGrants)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (RecutProbeRes C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp DtOf le_demOf_D)
open LeanCubic.UpperBound.OracleDenseF5Recut (spareHost recHeld recMatch recHeld_of recMatch_of
  SmallEData)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ yp yp_pos)
open LeanCubic.UpperBound.OracleDenseEqualCompStep (calIn calXe plainSlot_effVal lastTol_xi_le)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (CalValidC calIn_factsX)
open LeanCubic.UpperBound.OracleDenseFinePayExits (FineCb nilF HostIdx)
open LeanCubic.UpperBound.OracleDenseProp334 (gTable ModelOK PlOutcome)
open LeanCubic.UpperBound.OracleDenseFineRootPass (OrientedReady RefCyc NomFacts stopM nomL nomR
  stopT debT PassOut PassPost failExtra failWit hostPair hostPair_mem failWit_ok failDem_ok
  zeroDem_ok cyc_edge_mem)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 zHost spare0 refBuyers ref_mem_refBuyers
  root_cal_ref cycle_buyer_mem rootLow_disc_post comp_of_heavyBuyer inRetained_ref_of_heavyBuyer)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (resC modelOK_of_nominations)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (nom_not_kept lamHi lamHi_pos listGap HighPost
  highGap_gt)
open LeanCubic.UpperBound.OracleDenseFineRootTail (unfunded_le_tF PassCtx nilOut)
open LeanCubic.UpperBound.OracleDenseCompCalExit (rowShortfall_le_of refundVal_zero)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (noWit)
open LeanCubic.UpperBound.OracleDenseFineRootWit (CalCtxL AuxCtxL fineF5RunnerL runFineNomCalExit
  ExtraWitOKL exitOK_mono45 auxL_absurd_zero failL_cal_absurd calL_U_le fctx_cV c0_eq_C0
  runFixedCalExit_spec fixP fixP_pays short_aff nom_arith held_lt_lamHi tF_le_y912 normShort_le
  runFineNomCalExit_spec mval_calIn_grants)
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 16: The calibrated exit and Section F.5 on the refined state

The stages after the nominations run Section F.5 with the oriented hand-off as the ready hand-off
and the refined state and extension beside it, as `OracleDenseFineRootWit` does with the hand-off's
own state. The proofs of `OracleDenseFineRootWit` and `OracleDenseFineRootPass` use the hand-off's
state only through `RunHyp`, so they carry over with the refined state in its place
(`short_of_lastZ`, `gap_transferZ`, `nomExit_shortZ`, `runFineNomCalExit_specZ`,
`passF5Z_spec`). The nominations run on the oriented hand-off whose state and extension are the
refined ones (`oZ`). -/

section CalZ

variable {n K k : ℕ}

/-- **The oriented hand-off read by the nominations**: the oriented hand-off with the refined state
and extension, the hand-off's reserve values, and the passing cycles. -/
def oZ (inp : EnclosedLevelInput n K k) (rε : FinePrelimReady n K k) (st : DensePrelimState n K k)
    (ext : DenseAuditExtData n K k) (c₃ : ℕ) (cyc : Fin c₃ → RefCyc inp) : OrientedReady inp :=
  ⟨⟨{ rε.v2 with st := { st with c0 := rε.v2.st.c0 }, ext := ext }⟩, c₃, cyc⟩

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}
  {j₀ : ℕ} {β : Type*} [DecidableEq β] {blk : Fin k → β}
  {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}

theorem short_of_lastZ {r0 : PrelimV2Ready n K k} {st : DensePrelimState n K k}
    {ext : DenseAuditExtData n K k} (hh : RunHyp C_w j₀ V inp blk r0 st ext steps recut)
    (hcread : ∀ b ∈ refBuyers inp, (st.layout 0).child.reader b = inp.reader inp.r_ref)
    {t : ChildStep n K k} (ht : (steps 0).getLast? = some t) (C : RefCyc inp)
    (u : Fin C.len) :
    stopT V inp ext recut (C.buyer u) (C.title u) -
      stopT V inp ext recut (C.buyer u) (stopM inp steps (C.buyer u)) ≤
      2 * inp.mval V inp.r_ref (TK.wslotSet (OracleDenseHandOff.lastHeld t)) := by
  have hinp := hh.inp_valid
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  set ρ := inp.reader inp.r_ref
  set b := C.buyer u with hbdef
  set l := C.title u with hldef
  have hb : b ∈ refBuyers inp := cycle_buyer_mem _ u
  have hrd : (st.layout 0).child.reader b = ρ := hcread b hb
  obtain ⟨hcovR, hheld, hMt⟩ := hh.ctx.lastFacts 0 ht
  have hM : stopM inp steps = OracleDenseHandOff.lastMatch t := OracleDenseF5Recut.recMatch_of ht
  have hbl : (b, l) ∈ inp.G.edges := cyc_edge_mem _
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩))
  have hbM : (b, OracleDenseHandOff.lastMatch t b) ∈ inp.G.edges := hMt b
  have hLB := OracleDenseHandOff.last_full_graph hinp hh.dense hh.st_valid hh.ext_valid 0
    (hh.children.record 0) (hh.no_lift 0) (hh.free 0) t ht b l hbl
  -- the child's scores of the reference component are the stopped table
  have hGc : (st.layout 0).child.G = inp.G := (hh.st_valid.child_frame 0).2.2.2
  obtain ⟨hcov, hval, -⟩ := hh.recut_ok 0
  have hpw : ∀ x, (recut 0 x).Pairwise fun S T => Disjoint S.toSet T.toSet :=
    (hcov t ht).grants_pw
  have hcs : ∀ x, (b, x) ∈ inp.G.edges →
      chainScore V (st.layout 0).child.reader (st.layout 0).child.A_mod (steps 0) b x =
        stopT V inp ext recut b x := by
    intro x hx
    unfold chainScore stopT debT
    rw [hh.ext_valid.child_table 0 b x hx, hrd]
    have := hval b x (by rw [hGc]; exact hx)
    rw [hrd, val_slotListSet_of_pw _ (hpw x)] at this
    rw [← this]
    rfl
  rw [hcs l hbl, hcs _ hbM, hrd] at hLB
  rw [hM]
  -- the refunds and the tolerance
  have hpwE : ((OracleDenseHandOff.lastHeld t).map TK.WeightedSlot.slot).Pairwise
      fun (S T : CakeSlot) => Disjoint S.toSet T.toSet :=
    (List.pairwise_append.mp hcovR.rest_pw).1
  have hrf0 := OracleDenseG3Restore.held_refundVal_nonneg hheld (V ρ) l
  have hrf1 := OracleDenseG3Restore.held_refundVal_le hheld hk (V ρ) hpwE
    (OracleDenseHandOff.lastMatch t b)
  have hev0 := OracleDenseG3Restore.held_effVal_nonneg hheld hk (V ρ)
  have hev1 := OracleDenseG3Restore.held_effVal_le hheld hk (V ρ) hpwE
  have htol := OracleDenseF5Recut.lastTol_le hinp hh.dense t
  have hat := OracleDensePayPlan.a_tol_le hk inp.j
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htol1 : OracleDenseHandOff.lastTol K k inp.j t ≤ 1 := by
    have h1 : a_tol TK.A_trial k inp.j ≤ 1 / 1000 := by nlinarith [OracleDenseAuditF5.a_tol_nonneg hk TK.A_trial inp.j]
    have h2 : a_tol TK.A_trial k inp.j / k / 8 ≤ 1 := by
      have : a_tol TK.A_trial k inp.j / k ≤ a_tol TK.A_trial k inp.j :=
        div_le_self (OracleDenseAuditF5.a_tol_nonneg hk _ _) hk1
      have : 0 ≤ a_tol TK.A_trial k inp.j / k := div_nonneg (OracleDenseAuditF5.a_tol_nonneg hk _ _) hk0.le
      linarith
    linarith
  have hmul : OracleDenseHandOff.lastTol K k inp.j t *
      TK.wslotEffVal (V ρ) (OracleDenseHandOff.lastHeld t) ≤
      TK.wslotEffVal (V ρ) (OracleDenseHandOff.lastHeld t) := by
    have := mul_le_mul_of_nonneg_right htol1 hev0
    linarith
  show _ ≤ 2 * (V ρ).val (TK.wslotSet (OracleDenseHandOff.lastHeld t))
  linarith

theorem gap_transferZ {r : FinePrelimReady n K k}
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk r.v2 st ext steps recut)
    (hfine : r.v2.lay.S.kind = .fine) (hb0 : ∀ i, st.bErr i = 0)
    {res : OracleDenseF5Probe.RecutProbeRes k}
    (hres : res.Valid V inp st ext (spareHost r.v2) steps recut)
    {t : ChildStep n K k} (ht : (steps 0).getLast? = some t) {i l : Fin k}
    (hil : (i, l) ∈ inp.G.edges) :
    listGap V inp i (nomL ext recut (stopM inp steps) (i, l))
        (nomR ext recut (stopM inp steps) (i, l)) -
        inp.mval V i (TK.wslotSet (OracleDenseHandOff.lastHeld t)) ≤
      gTable V inp (calIn inp r 0 steps recut).acct.grants i (stopM inp steps i) -
        gTable V inp (calIn inp r 0 steps recut).acct.grants i l := by
  have hc := hh.ctx
  have hr := hh.ready
  have hext := hh.ext_valid
  obtain ⟨-, -, hMR⟩ := hc.lastFacts 0 ht
  have hm : stopM inp steps i = OracleDenseHandOff.lastMatch t i := by
    unfold stopM; rw [recMatch_of ht]
  have him : (i, stopM inp steps i) ∈ inp.G.edges := by rw [hm]; exact hMR i
  have hlay : layReserve r.v2.st 0 = some r.v2.lay.S.C0 :=
    OracleDenseFinePayExits.layReserve_fineV2 hr hfine 0
  obtain ⟨hcov, -, -, -⟩ := OracleDenseEqualCompComplete.calIn_factsX hc 0 hlay ht
  set m := stopM inp steps i with hmdef
  set g := (calIn inp r 0 steps recut).acct.grants with hg
  have hgx : ∀ x, (i, x) ∈ inp.G.edges → gTable V inp g i x =
      inp.A_mod i x + ext.placedVal 0 i x + ((recut 0 x).map fun S => inp.mval V i S.toSet).sum +
        inp.mval V i (TK.slotListSet (calXe inp (steps 0) x)) := by
    intro x hx
    unfold gTable EnclosedLevelInput.score
    rw [ite_eq_left hx, mval_calIn_grants (hcov.grants_pw x) i, hext.placedVal_eq 0 i x hx,
      hh.same.placed 0, hr.placed_eq 0 x]
    ring
  -- the debits bound the table from above at `l`, and from below at the stopped match
  have hle := hext.parent_table_le 0 i l hil
  have hge := hext.parent_table_ge 0 i m him (by rw [hm]; exact hres.unclipped 0 t ht i)
  rw [hb0 i, sub_zero] at hge
  -- the held chart at the depot
  have hXm : 0 ≤ inp.mval V i (TK.slotListSet (calXe inp (steps 0) m)) := mval_nonneg i _
  have hXl : inp.mval V i (TK.slotListSet (calXe inp (steps 0) l)) ≤
      inp.mval V i (TK.wslotSet (OracleDenseHandOff.lastHeld t)) := by
    unfold calXe
    rw [slotListSet_ite, recHeld_of ht]
    split_ifs
    · exact le_rfl
    · exact mval_mono i (Set.empty_subset _)
  -- the list gap
  have hgap : listGap V inp i (nomL ext recut (stopM inp steps) (i, l))
      (nomR ext recut (stopM inp steps) (i, l)) =
      listVal (V (inp.reader i)) (ext.debits 0 i l) +
        ((recut 0 m).map fun S => inp.mval V i S.toSet).sum -
      (listVal (V (inp.reader i)) (ext.debits 0 i m) +
        ((recut 0 l).map fun S => inp.mval V i S.toSet).sum) := by
    unfold listGap nomL nomR
    simp only [List.map_append, List.sum_append]
    rfl
  rw [hgap, hgx m him, hgx l hil]
  linarith

theorem nomExit_shortZ {r : FinePrelimReady n K k}
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k} {steps : Fin 2 → List (ChildStep n K k)}
    {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk r.v2 st ext steps recut)
    (hfine : r.v2.lay.S.kind = .fine) (hb0 : ∀ i, st.bErr i = 0)
    {cb : FineCb n K k} (hdst : cb.defaultDst = 0) {res : RecutProbeRes k} {dem : Fin k → ℝ}
    {u : Fin k} {D : SmallEData k}
    (hctx : CalCtxL C_w j₀ V inp r.v2 st ext steps recut cb res dem u D)
    {t : ChildStep n K k} (ht : (steps 0).getLast? = some t) :
    (∀ a, inp.mval V a (TK.wslotSet (OracleDenseHandOff.lastHeld t)) ≤
      3 * ypow k 912 * r.v2.st.c0 a) ∧
    ∀ a, inp.G.rowShortfall ((calIn inp r 0 steps recut).acct.effScore V inp)
      (calIn inp r 0 steps recut).acct.M_acct a ≤ 10 * ypow k 912 * r.v2.st.c0 a := by
  have hc := hh.ctx
  have hinp := hh.inp_valid
  have hdense := hh.dense
  have hr := hh.ready
  have hk : 1 ≤ k := hc.hk
  have hF := hctx.fctx
  rw [hdst] at hF
  have hlay := OracleDenseFinePayExits.layReserve_fineV2 hr hfine 0
  obtain ⟨-, -, hshortR, hphys⟩ := calIn_factsX hc 0 hlay ht
  have hheldR := (hc.lastFacts 0 ht).2.1
  have hcV : ∀ a, D.cV a = r.v2.st.c0 a := fctx_cV hfine hF
  have hE : D.d.E = OracleDenseHandOff.lastHeld t := by
    obtain ⟨_, _, _, _, hd⟩ := hF.data
    rw [hd]; exact recHeld_of ht
  have hev : ∀ a, TK.wslotEffVal (V (inp.reader a)) (OracleDenseHandOff.lastHeld t) ≤
      ypow k 996 * D.acct.effVal V inp a := fun a => by rw [← hE]; exact hF.smallE a
  have hU3 : ∀ a, D.acct.effVal V inp a ≤ 3 * r.v2.st.c0 a := fun a => by
    rw [← hcV a]; exact (calL_U_le hfine hctx a).2
  have hc0nn : ∀ a, 0 ≤ r.v2.st.c0 a := fun a => by
    rw [← hcV a]; exact (hF.poolFacts hfine).cV0 a
  have hy : ypow k 996 = ypow k 84 * ypow k 912 := ypow_add' k (by norm_num)
  have hev3 : ∀ a, TK.wslotEffVal (V (inp.reader a)) (OracleDenseHandOff.lastHeld t) ≤
      ypow k 996 * (3 * r.v2.st.c0 a) := fun a =>
    (hev a).trans (mul_le_mul_of_nonneg_left (hU3 a) (ypow_pos hk _).le)
  have hheld : ∀ a, inp.mval V a (TK.wslotSet (OracleDenseHandOff.lastHeld t)) ≤
      3 * ypow k 912 * r.v2.st.c0 a := by
    intro a
    have h1 := (hphys a).trans (hev3 a)
    have e : ypow k 996 * (3 * r.v2.st.c0 a) = ypow k 84 * (3 * ypow k 912 * r.v2.st.c0 a) := by
      rw [hy]; ring
    rw [e] at h1
    exact le_of_mul_le_mul_left h1 (ypow_pos hk 84)
  refine ⟨hheld, fun a => ?_⟩
  have h1 := hshortR a
  have h2 := hctx.probe.short_bound 0 t ht a
  rw [hb0 a] at h2
  have eI : intactGrants st 0 (recut 0) = intactGrants r.v2.st 0 (recut 0) := by
    funext x; unfold intactGrants; rw [hh.same.placed 0]
  rw [eI] at h2
  have hτ : OracleDenseHandOff.lastTol K k inp.j t + OracleDenseF5Probe.xiTol k ≤ 1 := by
    have h1 := lastTol_xi_le hinp hdense t
    have h2 := OracleDensePayPlan.a_tol_le hk inp.j
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have ha0 : 0 ≤ a_tol TK.A_trial k inp.j := a_tol_nonneg hk _ _
    have h3 : a_tol TK.A_trial k inp.j / k ≤ a_tol TK.A_trial k inp.j :=
      div_le_self ha0 hk1
    have h4 : a_tol TK.A_trial k inp.j ≤ 1 := by nlinarith
    linarith
  set τ := OracleDenseHandOff.lastTol K k inp.j t + OracleDenseF5Probe.xiTol k
  set ev := TK.wslotEffVal (V (inp.reader a)) (OracleDenseHandOff.lastHeld t)
  have hev0 : 0 ≤ ev := held_effVal_nonneg hheldR hk _
  have hτev : τ * ev ≤ ev := by
    rcases le_or_gt 0 τ with hτ0 | hτ0
    · nlinarith
    · nlinarith
  have hD : res.D_tr a ≤ dem a :=
    ((le_max_left _ _).trans (le_demOf_D (st := st) (Dt := DtOf res cb.extraD)
      (aux := cb.aux_p) a)).trans (hctx.dem_ge a)
  have hdem : dem a < OracleDenseFineNeutral.tF k * r.v2.st.c0 a :=
    unfunded_le_tF hk (le_of_eq (hcV a)) (hctx.unfunded a)
  have htF := tF_le_y912 hk
  have h996 : ypow k 996 ≤ ypow k 912 := ypow_anti hk (by norm_num)
  have hc := hc0nn a
  have e1 : OracleDenseFineNeutral.tF k * r.v2.st.c0 a ≤ ypow k 912 * r.v2.st.c0 a :=
    mul_le_mul_of_nonneg_right htF hc
  have e2 : ypow k 996 * (3 * r.v2.st.c0 a) ≤ ypow k 912 * (3 * r.v2.st.c0 a) :=
    mul_le_mul_of_nonneg_right h996 (by linarith)
  have e3 := hev3 a
  have e4 := hheld a
  linarith

/-- The shortfall of the table in pool units. -/

theorem runFineNomCalExit_specZ (hCw : C_w_fine_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {res : CalibrationPrefixResult (Fin k)} (hpass : res.passed = true)
    {r : FinePrelimReady n K k} (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    (hcal : r.v2.cal = some res) (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k} (hb0 : ∀ i, st.bErr i = 0)
    {o : OrientedReady inp} (hoe : o.r.v2.ext = ext) (hoc : ∀ i, resC o.r i = resC r i)
    (hodisj : Pairwise fun y₁ y₂ : Fin o.c₃ => Disjoint (o.cyc y₁).edgeSet (o.cyc y₂).edgeSet)
    (hocount : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (o.c₃ : ℝ))
    (hcomp : ∀ i ∈ refBuyers inp, i ∈ (OracleDenseStockPrelim.mkMeta inp).compBuyers)
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk r.v2 st ext steps recut)
    {nr : Option ((Fin o.c₃ → Fin k × Fin k) × (Fin o.c₃ → ℝ))}
    (hnr : NomFacts V inp res o steps recut nr)
    {cb : FineCb n K k} (hdst : cb.defaultDst = 0) {res' : RecutProbeRes k} {dem : Fin k → ℝ}
    {u : Fin k} {D : SmallEData k}
    (hctx : CalCtxL C_w j₀ V inp r.v2 st ext steps recut cb res' dem u D) :
    SpecDep V (fun out q => (q : ℝ) ≤ (4 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runFineNomCalExit inp r steps recut) := by
  have hk : 1 ≤ k := le_trans (by norm_num) hinp.two_le_k
  have hk0 : 0 < k := hk
  have hc := hh.ctx
  obtain ⟨t, ht⟩ := hc.last 0
  have hlay := OracleDenseFinePayExits.layReserve_fineV2 hr.v2 hfine 0
  obtain ⟨hcov, hM, -, -⟩ := calIn_factsX hc 0 hlay ht
  obtain ⟨hheld, hshort⟩ := nomExit_shortZ hh hfine hb0 hdst hctx ht
  have hc0 : ∀ a, r.v2.st.c0 a = inp.mval V a r.v2.lay.S.C0.toSet := c0_eq_C0 hinp hr.v2
  have hc0pos : ∀ a, 0 < r.v2.st.c0 a := fun a => by
    rw [hr.v2.c0_eq]; exact mul_pos (hpos a) (hinp.mval_pos a)
  have hCpos : ∀ a, 0 < inp.mval V a r.v2.lay.S.C0.toSet := fun a => by
    rw [← hc0 a]; exact hc0pos a
  have hshort' : ∀ a, inp.G.rowShortfall ((calIn inp r 0 steps recut).acct.effScore V inp)
      (calIn inp r 0 steps recut).acct.M_acct a ≤
        10 * ypow k 912 * inp.mval V a r.v2.lay.S.C0.toSet := fun a => by
    rw [← hc0 a]; exact hshort a
  -- the input of the exit is valid
  have heff : ∀ a, (calIn inp r 0 steps recut).acct.effVal V inp a =
      inp.mval V a r.v2.lay.S.C0.toSet := fun a => plainSlot_effVal _ _
  have hX : CalValidC C_w j₀ V inp blk r (st.layout 0).child
      (calIn inp r 0 steps recut) := by
    refine ⟨OracleDenseFineRootTail.recutCtxS hh.st_valid hh.co hh.children 0 (hh.recut_ok 0), ?_,
      ⟨hcov, ?_, ?_, ?_, ?_, subset_rfl, hM, ?_, fun a => ?_⟩, fun a => by rw [heff]; exact hCpos a,
      ?_, by simp [calIn], rfl⟩
    · -- the held chart at the depot
      have hH := hc.recHeld_len hh.children.Elen 0
      have hcap := OracleDenseHandOff.divSlotCap_succ_le_stockM hinp.K_cutoff hdense
      have e : ∑ l, (calXe inp (steps 0) l).length = (recHeld (steps 0)).length := by
        unfold calXe
        rw [Finset.sum_eq_single (depot₀ inp)]
        · simp
        · intro l _ hl; simp [hl]
        · simp
      show ∑ l, (calXe inp (steps 0) l).length ≤ _
      rw [e]
      omega
    · intro e he l
      simp only [calIn, List.mem_singleton] at he
      rw [he]; simp [plainSlot]
    · intro e he
      simp only [calIn, List.mem_singleton] at he
      rw [he, floor_eq]
      have : TK.wslotResidual (plainSlot r.v2.lay.S.C0 : TK.WeightedSlot (Fin k)) = 1 := by
        simp [TK.wslotResidual, plainSlot]
      rw [this]
      exact ypow_le_one hk 84
    · intro e he
      simp only [calIn, List.mem_singleton] at he
      rw [he]; simp [plainSlot]
    · have : (calIn inp r 0 steps recut).acct.refundTitles = ∅ := by
        unfold EnclosedAccount.refundTitles
        simp [calIn, plainSlot]
      rw [this]; simp
    · intro a b h1 h2
      exact absurd h1 h2
    · -- the shortfall fits the allowance
      have h1 := hshort' a
      have ha := OracleDensePrelimFull.a_tol_div_ge_of_valid hinp
      rw [ypow_def] at ha
      have h2 : ypow k 912 ≤ ypow k 22 := ypow_anti hk (by norm_num)
      have h3 : 10 * ypow k 912 ≤ ypow k 22 / 4 := by
        have h4 : ypow k 912 ≤ ypow k 22 * (1 / 1000) := by
          rw [show ypow k 912 = ypow k 22 * ypow k 890 from ypow_add' k (by norm_num)]
          exact mul_le_mul_of_nonneg_left (OracleDenseFinePayExits.ypow_small hk (by norm_num))
            (ypow_pos hk 22).le
        have := (ypow_pos hk 22).le
        linarith
      have hc0' := (hCpos a).le
      rw [heff]
      show inp.G.rowShortfall _ _ a ≤ _
      have h5 : 10 * ypow k 912 * inp.mval V a r.v2.lay.S.C0.toSet ≤
          ypow k 22 / 4 * inp.mval V a r.v2.lay.S.C0.toSet := mul_le_mul_of_nonneg_right h3 hc0'
      have h22 := (ypow_pos hk 22).le
      have h6 : ypow k 22 / 4 * inp.mval V a r.v2.lay.S.C0.toSet ≤
          a_tol TK.A_trial k inp.j / ↑k * inp.mval V a r.v2.lay.S.C0.toSet :=
        mul_le_mul_of_nonneg_right (by linarith) hc0'
      linarith
    · simp [calIn, TK.wslotSet, plainSlot, TK.slotListSet_singleton]
  have hE0 : ∀ e ∈ (calIn inp r 0 steps recut).acct.E, ∀ l, e.refund l = 0 := by
    intro e he l
    simp only [calIn, List.mem_singleton] at he
    rw [he]; rfl
  -- the fixed placement pays
  have hM' := OracleDensePrelim.perfectMatchings_nonempty hinp
  have hpays : (fixP r (calIn inp r 0 steps recut) hk0).Pays V inp hM' := by
    refine fixP_pays hinp hX hk0 hM' hCpos rfl hE0
      (by have := (ypow_pos hk 912).le; positivity) (short_aff hk) hshort' ?_
    rcases nr with _ | ⟨nom, g⟩
    · -- a missing nomination needs a large held chart
      exfalso
      obtain ⟨t', ht', hbig⟩ := hnr
      obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
      obtain ⟨hcpos, hcZ, -⟩ := root_cal_ref hinp hr hfine hcal hpass hpos hcomp
        ref_mem_refBuyers
      have hcr : resC r inp.r_ref = r.v2.st.c0 inp.r_ref := rfl
      have h1 := hheld inp.r_ref
      have hl := held_lt_lamHi hk
      have hlam := lamHi_pos hk
      rw [hcr] at hcpos hcZ
      have e1 : 3 * lamHi k * r.v2.st.c0 inp.r_ref ≤
          3 * lamHi k * inp.mval V inp.r_ref res.Z.toSet :=
        mul_le_mul_of_nonneg_left hcZ (by linarith)
      have e2 : 6 * ypow k 912 * r.v2.st.c0 inp.r_ref <
          3 * lamHi k * r.v2.st.c0 inp.r_ref := mul_lt_mul_of_pos_right hl hcpos
      linarith
    · -- passing nominations leave the kept graph
      refine modelOK_of_nominations hinp hdense hedges hM' o.cyc hodisj nom
        (fun y => (hnr y).1) hocount fun y => ?_
      obtain ⟨hmem, -, hgy, hDg⟩ := hnr y
      rw [hoe] at hgy
      rw [hoc] at hDg
      have hil : ((nom y).1, (nom y).2) ∈ inp.G.edges := by
        rw [Prod.mk.eta]; exact cyc_edge_mem (o.cyc y) hmem
      have hgt := gap_transferZ hh hfine hb0 hctx.probe ht hil
      rw [Prod.mk.eta, ← hgy] at hgt
      refine nom_not_kept inp hM' _ _ hM ?_
      set i := (nom y).1 with hi
      have hsum : ∑ a, inp.G.rowShortfall (fun a t =>
          gTable V inp (calIn inp r 0 steps recut).acct.grants a t /
            inp.mval V a r.v2.lay.S.C0.toSet) (calIn inp r 0 steps recut).acct.M_acct a ≤
          k * (10 * ypow k 912) := by
        have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
          normShort_le hX hE0 hCpos hshort' a
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
        exact h
      have hthr : (calIn inp r 0 steps recut).thr = OracleDenseCompCalExit.thrC k := rfl
      have hstop : (calIn inp r 0 steps recut).acct.M_acct = stopM inp steps := rfl
      rw [hthr, hstop]
      rw [hstop] at hsum
      show _ ≤ gTable V inp (calIn inp r 0 steps recut).acct.grants i (stopM inp steps i) /
          inp.mval V i r.v2.lay.S.C0.toSet -
        gTable V inp (calIn inp r 0 steps recut).acct.grants i (nom y).2 /
          inp.mval V i r.v2.lay.S.C0.toSet
      rw [← sub_div, le_div_iff₀ (hCpos i)]
      have harith := nom_arith hk
      have hci := hCpos i
      have hDg' : OracleDenseFineCycleStage.hD k * inp.mval V i r.v2.lay.S.C0.toSet ≤ g y := by
        rw [← hc0 i]; exact hDg
      have hheld' : inp.mval V i (TK.wslotSet (OracleDenseHandOff.lastHeld t)) ≤
          3 * ypow k 912 * inp.mval V i r.v2.lay.S.C0.toSet := by
        rw [← hc0 i]; exact hheld i
      have e1 : (OracleDenseCompCalExit.thrC k + k * (10 * ypow k 912) + 3 * ypow k 912) *
          inp.mval V i r.v2.lay.S.C0.toSet ≤
          OracleDenseFineCycleStage.hD k * inp.mval V i r.v2.lay.S.C0.toSet :=
        mul_le_mul_of_nonneg_right harith hci.le
      have e2 : (OracleDenseCompCalExit.thrC k + ∑ a, inp.G.rowShortfall (fun a t =>
          gTable V inp (calIn inp r 0 steps recut).acct.grants a t /
            inp.mval V a r.v2.lay.S.C0.toSet) (stopM inp steps) a) *
          inp.mval V i r.v2.lay.S.C0.toSet ≤
          (OracleDenseCompCalExit.thrC k + k * (10 * ypow k 912)) *
            inp.mval V i r.v2.lay.S.C0.toSet :=
        mul_le_mul_of_nonneg_right (by linarith) hci.le
      nlinarith
  unfold runFineNomCalExit
  refine (runFixedCalExit_spec hCw hinp hdense hh.blocks hh.contig hr hX).map
    fun x q ⟨hq, hpost, hp⟩ => ?_
  obtain ⟨out, hout⟩ := hp hk0 hM' hpays
  subst hout
  exact ⟨hq, hpost out rfl⟩



end CalZ

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady C_w_fine_prelim)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp)
open LeanCubic.UpperBound.OracleDenseFinePayExits (HostIdx)
open LeanCubic.UpperBound.OracleDenseFineRootPass (OrientedReady RefCyc NomFacts PassOut PassPost
  failExtra failWit hostPair_mem failWit_ok failDem_ok zeroDem_ok)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (refBuyers root_cal_ref rootLow_disc_post)
open LeanCubic.UpperBound.OracleDenseFineRootTail (nilOut)
open LeanCubic.UpperBound.OracleDenseFineRootFinish (noWit)
open LeanCubic.UpperBound.OracleDenseFineRootWit (fineF5RunnerL runFineNomCalExit ExtraWitOKL
  exitOK_mono45 auxL_absurd_zero failL_cal_absurd CalCtxL cbOf)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (ChildLink)
open scoped BigOperators

section PassF5Z

variable {n K k : ℕ}

/-- **Section F.5 after the nominations, on the refined state**: as
`OracleDenseFineRootWit.passF5L`, with the oriented hand-off as the ready hand-off and the refined
state and extension beside it. -/
noncomputable def passF5Z (inp : EnclosedLevelInput n K k) (rε : FinePrelimReady n K k)
    (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k) (o : OrientedReady inp)
    (steps : Fin 2 → List (ChildStep n K k)) (recut : Fin 2 → Fin k → List CakeSlot) :
    PassOut k o.c₃ → RWTree n (EnclosedLevelOutcome k)
  | .disc out => .pure out
  | .big => fineF5RunnerL.run inp rε.v2 st ext steps recut (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (noWit inp) 0 (fun _ _ => .pure (nilOut inp))
      fun _ => runFineNomCalExit inp rε steps recut
  | .pass _ _ => fineF5RunnerL.run inp rε.v2 st ext steps recut (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (noWit inp) 0 (fun _ _ => .pure (nilOut inp))
      fun _ => runFineNomCalExit inp rε steps recut
  | .fail i X Y vX vY => fineF5RunnerL.run inp rε.v2 st ext steps recut (fun _ => 0)
      (failExtra i vX vY) (fun _ => 0) (failWit inp rε X Y) 0 (fun _ _ => .pure (nilOut inp))
      fun _ => .pure (nilOut inp)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Section F.5 after the nominations meets its budget** on the refined state, within `16/64` of
the level budget. -/
theorem passF5Z_spec (hCw : C_w_fine_prelim ≤ C_w) (hCf : C_w_f5_probe ≤ C_w) {β : Type}
    [DecidableEq β] (blk : Fin k → β) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {res : CalibrationPrefixResult (Fin k)} (hpass : res.passed = true)
    (hcomp : ∀ i ∈ refBuyers inp, i ∈ (OracleDenseStockPrelim.mkMeta inp).compBuyers)
    (hret : OracleDensePrelim.InRetained inp inp.r_ref)
    {rε : FinePrelimReady n K k} (hr : rε.Valid j₀ V inp) (hfine : rε.v2.lay.S.kind = .fine)
    (hcal : rε.v2.cal = some res) (hpos : ∀ i, 0 < rε.v2.lay.S.bVal i)
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k} (hb0 : ∀ i, st.bErr i = 0)
    (hlink : ChildLink inp st) {c₃ : ℕ} {cyc : Fin c₃ → RefCyc inp}
    (hodisj : Pairwise fun y₁ y₂ : Fin c₃ => Disjoint (cyc y₁).edgeSet (cyc y₂).edgeSet)
    (hocount : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (c₃ : ℝ))
    {steps : Fin 2 → List (ChildStep n K k)} {recut : Fin 2 → Fin k → List CakeSlot}
    (hh : RunHyp C_w j₀ V inp blk rε.v2 st ext steps recut)
    {t : ChildStep n K k} (ht : (steps 0).getLast? = some t) (x : PassOut k c₃)
    (hx : PassPost C_w V inp res (oZ inp rε st ext c₃ cyc) steps recut
      (2 * inp.mval V inp.r_ref (TK.wslotSet (OracleDenseHandOff.lastHeld t))) x) :
    SpecDep V (fun out q => (q : ℝ) ≤ (16 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (passF5Z inp rε st ext (oZ inp rε st ext c₃ cyc) steps recut x) := by
  have hL0 := levelWorkBudget_nonneg hh.hCw K inp.j
  have hnoW : ∀ (ex : Fin k → ℝ), (∀ i, ex i = 0) → ∀ (w : Fin k →
      OracleDenseFineRootFinish.ExtraWit k), ExtraWitOKL V inp rε.v2 ex (fun _ => 0) w :=
    fun ex h0 w i hi => absurd (h0 i ▸ hi) (lt_irrefl 0)
  have hcalExit : ∀ (nr : Option ((Fin c₃ → Fin k × Fin k) × (Fin c₃ → ℝ))),
      NomFacts V inp res (oZ inp rε st ext c₃ cyc) steps recut nr →
      ∀ res' dem u Dd, CalCtxL C_w j₀ V inp rε.v2 st ext steps recut
        (cbOf (fun _ => 0) (fun _ => 0) (fun _ => 0) (noWit inp) 0
          (fun _ _ => .pure (nilOut inp)) fun _ => runFineNomCalExit inp rε steps recut)
        res' dem u Dd →
      OracleDenseFinePayExits.ExitOK C_w V inp blk (5 / 64)
        (runFineNomCalExit inp rε steps recut) := by
    intro nr hnr res' dem u Dd hC
    exact exitOK_mono45 hL0 (runFineNomCalExit_specZ hCw hinp hdense hedges hpass hr hfine hcal hpos
      hb0 (o := oZ inp rε st ext c₃ cyc) rfl (fun _ => rfl) hodisj hocount hcomp hh hnr rfl hC)
  cases x with
  | disc out =>
      exact .pure ⟨by simp only [Nat.cast_zero]; linarith, rootLow_disc_post blk hx⟩
  | big =>
      exact fineF5RunnerL.spec C_w hCf V j₀ inp blk rε.v2 st ext steps recut
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (noWit inp) 0 _ _ hfine hh hlink hedges
        hb0 (zeroDem_ok hinp) (hnoW _ (fun _ => rfl) _)
        (fun res' u Dd hA => (auxL_absurd_zero hA fun _ => rfl).elim)
        (hcalExit none ⟨t, ht, hx⟩)
  | pass nom g =>
      exact fineF5RunnerL.spec C_w hCf V j₀ inp blk rε.v2 st ext steps recut
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (noWit inp) 0 _ _ hfine hh hlink hedges
        hb0 (zeroDem_ok hinp) (hnoW _ (fun _ => rfl) _)
        (fun res' u Dd hA => (auxL_absurd_zero hA fun _ => rfl).elim)
        (hcalExit (some (nom, g)) hx)
  | fail i X Y vX vY =>
      obtain ⟨hi, hvX, hvY, tl, hPt, ⟨hhost, heq, hsep, hfit⟩⟩ := hx
      have hc := (root_cal_ref hinp hr hfine hcal hpass hpos hcomp hi).1
      have hW : ExtraWitOKL V inp rε.v2 (failExtra i vX vY) (fun _ => 0) (failWit inp rε X Y) := by
        intro a ha
        obtain ⟨hne, hX, hY, -, -, heq', hreach, hle⟩ :=
          failWit_ok hinp hr hret hi hvX hvY hhost heq a ha
        obtain ⟨hm1, hm2⟩ := hostPair_mem rε X Y
        have hidx : ∀ s : Fin 8, (s = 0 ∨ s = 2 ∨ s = 7) → HostIdx (Fin.rev 0) s := by
          intro s hs
          rcases hs with rfl | rfl | rfl <;> (unfold HostIdx; decide)
        exact ⟨hne, hidx _ hm1, hidx _ hm2, hX, hY, heq', hreach, hle⟩
      exact fineF5RunnerL.spec C_w hCf V j₀ inp blk rε.v2 st ext steps recut
        (fun _ => 0) (failExtra i vX vY) (fun _ => 0) (failWit inp rε X Y) 0 _ _ hfine hh hlink
        hedges hb0 (failDem_ok hinp hr hvX hvY hfit) hW
        (fun res' u Dd hA => (auxL_absurd_zero hA fun _ => rfl).elim)
        fun res' dem u Dd hC => (failL_cal_absurd hinp hfine hc hvX hvY hPt hsep
          (ite_eq_left rfl) hC).elim

end PassF5Z

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady C_w_fine_prelim)
open LeanCubic.UpperBound.OracleDenseAuditG3 (DenseAuditExtData subset_slotListSet)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost runDenseF1Core ChildrenOK CorePost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseF5ProbeBridge (RunHyp)
open LeanCubic.UpperBound.OracleDenseFineRootPass (OrientedReady RefCyc PassOut PassPost nomStageP
  stopM debT nom_budget_le)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (W0 refBuyers root_cal_ref rootHosts)
open LeanCubic.UpperBound.OracleDenseFineRootTail (nilOut stHandOff runDenseF1CoreS_spec
  frag2_intactS small_stages_le)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (uFee)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost pairSteps)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv Bmax pow_le_Bmax)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseBlockPrelim (ContigBlk)
open scoped BigOperators

/-! ## Part 17: The passed tail after the refinement

On the refined state, the children of both layouts run, the audit core recuts, and the
nominations and Section F.5 run as in `OracleDenseFineRootPass.runRootPassOriented`, with the
refined state in place of the oriented hand-off's own (`pipeZ`). The refinement gives the probe's
hypotheses `RunHyp` with the oriented hand-off as the ready hand-off, and the passing cycles give
the nominations their context `NomCtxZ` (`pipeZ_spec`). -/

section Pipe

variable {n K k : ℕ}

/-- **The passed tail after the refinement.** -/
noncomputable def pipeZ {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (res : CalibrationPrefixResult (Fin k))
    (rε : FinePrelimReady n K k) (st : DensePrelimState n K k) (ext : DenseAuditExtData n K k)
    (c₃ : ℕ) (cyc : Fin c₃ → RefCyc inp) : RWTree n (EnclosedLevelOutcome k) :=
  (OracleDenseMasterV2.runChildLoops rec blk inp st).bind fun L =>
    (runDenseF1Core inp (stHandOff st ext 0 fun _ => .pure (nilOut inp)) blk
        (pairSteps L.1 L.2)).bind fun c =>
      match c with
      | .inl out => .pure out
      | .inr recut =>
          (nomStageP inp res (oZ inp rε st ext c₃ cyc) (pairSteps L.1 L.2) recut).bind
            (passF5Z inp rε st ext (oZ inp rε st ext c₃ cyc) (pairSteps L.1 L.2) recut)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **Specification of the passed tail after the refinement**, within `22/64` of the level
budget. -/
theorem pipeZ_spec (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    {res : CalibrationPrefixResult (Fin k)} (hpass : res.passed = true)
    (hcomp : ∀ i ∈ refBuyers inp, i ∈ (OracleDenseStockPrelim.mkMeta inp).compBuyers)
    (hret : OracleDensePrelim.InRetained inp inp.r_ref)
    {rε : FinePrelimReady n K k} (hr : rε.Valid j₀ V inp) (hfine : rε.v2.lay.S.kind = .fine)
    (hcal : rε.v2.cal = some res) (hpos : ∀ i, 0 < rε.v2.lay.S.bVal i)
    {st : DensePrelimState n K k} {ext : DenseAuditExtData n K k} (hz : ZOKZ j₀ V inp rε st ext)
    {c₃ : ℕ} {cyc : Fin c₃ → RefCyc inp}
    (hcount : TK.c_ord_trial * (GlobalComplexity.cutoffD K inp.j : ℝ) ≤ (c₃ : ℝ))
    (hdisj : Pairwise fun y₁ y₂ : Fin c₃ => Disjoint (cyc y₁).edgeSet (cyc y₂).edgeSet)
    (hlen : ∀ y, (cyc y).len < k)
    (horient : ∀ y, uFee k * inp.mval V inp.r_ref res.Z.toSet / 2 ≤
      (cyc y).altSum (debT V inp ext 0)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (22 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (pipeZ rec blk inp res rε st ext c₃ cyc) := by
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCw4 : (128 : ℝ) ^ 4 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCf : C_w_fine_prelim ≤ C_w :=
    le_trans (by unfold C_w_fine_prelim C_w_f5_probe; norm_num) hCw
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hsmall := small_stages_le hCw hinp
  have hnom := nom_budget_le hCw hinp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  unfold pipeZ
  refine (OracleDenseMasterV2.runChildLoops_pair_spec hCw4 rec hinp hdense blk hBb hrec
    hz.st_valid (fun a => (hz.loopI a).1) (fun a => (hz.loopI a).2)).bind
    fun L m₁ ⟨hm₁, hch⟩ => ?_
  refine (runDenseF1CoreS_spec hCw0 hinp hdense hBmax hcontig hr hz.st_valid hz.ext_valid hz.same
    hz.co 0 (fun _ => .pure (nilOut inp)) hch).bind fun c m₂ ⟨hm₂, hc⟩ => ?_
  rcases c with out | recut
  · refine .pure ⟨?_, hc⟩
    push_cast; linarith
  have hh : RunHyp C_w j₀ V inp blk rε.v2 st ext (pairSteps L.1 L.2) recut :=
    ⟨hCw0, hinp, hdense, hr.v2, hz.same, hz.st_valid, hz.ext_valid, hz.free, hch,
      fun a => (hc a).1, fun a => (hc a).2.1,
      fun a => frag2_intactS hinp hdense hBmax hcontig hr hz.st_valid hz.same hz.co hch a (hc a).1,
      fun a => (hc a).2.2, hz.co, hBmax, hcontig⟩
  obtain ⟨t, ht⟩ := hh.ctx.last 0
  have hW0 : (st.layout 0).child.W_slot = W0 rε := by
    rw [hz.same.W_slot 0, hr.v2.W_slot 0]; rfl
  have hN : NomCtxZ j₀ V inp blk res (oZ inp rε st ext c₃ cyc) (pairSteps L.1 L.2) recut := by
    obtain ⟨-, -, hMt⟩ := hh.ctx.lastFacts 0 ht
    refine
      { inp_valid := hinp
        sv_eq := hr.v2.sv_eq
        cal_ref := fun i hi => root_cal_ref hinp hr hfine hcal hpass hpos hcomp hi
        hosts := rootHosts hinp hr hfine hcal hpass hpos hcomp
        deb_sub := fun i l S hS => by
          have := hz.ext_valid.debits_sub 0 i l S hS
          rw [hW0] at this; exact this
        deb_len := hz.ext_valid.debits_len
        count := hcount
        disj := hdisj
        len := hlen
        orient := horient
        passed := hpass
        hcomp := hcomp
        frag := hh.frag 0
        matching := by rw [stopM, OracleDenseF5Recut.recMatch_of ht]; exact hMt
        recut_sub := fun l S hS => ?_ }
    have hcov := ((hh.recut_ok 0).1 t ht).cover
    have h1 : S.toSet ⊆ (st.layout 0).child.W_slot.toSet := by
      rw [← hcov]
      exact (subset_slotListSet hS).trans
        (Set.subset_union_of_subset_left
          (Set.subset_iUnion (fun b => TK.slotListSet (recut 0 b)) l) _)
    rw [hW0] at h1
    exact h1
  refine (nomStageP_specZ (C_w := C_w) hN hedges (fun y u => short_of_lastZ hh hz.cread ht (cyc y) u)).bind
    fun x m₃ ⟨hx, hm₃⟩ => ?_
  refine (passF5Z_spec hCf hCw blk hinp hdense hedges hpass hcomp hret hr hfine hcal hpos hz.bErr0
    hz.link hdisj hcount hh ht x hx).mono fun out m₄ ⟨hm₄, hpost⟩ => ⟨?_, hpost⟩
  push_cast; linarith

end Pipe

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀ mS stockP)
open LeanCubic.UpperBound.OracleDensePrelim (dLev)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open scoped BigOperators

/-! ## Part 18: The query count of the trial

The trial reads the leftover, cuts the bases, reads the pieces without the arms, cuts and reads
the prefixes of every edge, tests and records the oriented layouts, and refines. Each of these
asks `O(A_{j-1})` queries at a sparse root entrance with at most `500 A_{j-1}` edges, so together
they fit `1/64` of the level budget (`trialCost_le`). -/

section Cost

variable {n K k : ℕ}

/-- The query count of the trial before Section F.5. -/
noncomputable def trialCost (inp : EnclosedLevelInput n K k) : ℕ :=
  5000 * (k * mS inp) + 500 * k + 40 * inp.activeEdges.card + 4 * (k * dLev inp) +
    30 * inp.G.numEdges + 100

lemma length_npa (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (hk : 1 ≤ k)
    (bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)) (a : Fin 2) (l : Fin k) :
    (npa inp r hk bd a l).length = 4 + (if l = depot₀ inp then 6 + bd.1.length else 0) := by
  unfold npa
  split_ifs
  · simp [OracleDensePrelimV2.extraV2]; omega
  · simp

/-- The readings of the pieces without the arms. -/
lemma readCost_npa (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k) (hk : 1 ≤ k)
    (bd : List (CakeSlot × ℝ) × (Fin k → CakeSlot)) :
    readCost inp (npa inp r hk bd) ≤ 2 * (4 * inp.G.numEdges + k * (6 + bd.1.length)) := by
  classical
  unfold readCost
  have hrow : ∀ a : Fin 2, ∑ i : Fin k, ∑ l : Fin k,
      (if (i, l) ∈ inp.G.edges then (npa inp r hk bd a l).length else 0) ≤
      4 * inp.G.numEdges + k * (6 + bd.1.length) := by
    intro a
    have h1 : ∀ i l, (if (i, l) ∈ inp.G.edges then (npa inp r hk bd a l).length else 0) ≤
        (if (i, l) ∈ inp.G.edges then 4 else 0) +
          (if l = depot₀ inp then 6 + bd.1.length else 0) := by
      intro i l
      rw [length_npa]
      split_ifs <;> omega
    calc ∑ i : Fin k, ∑ l : Fin k,
          (if (i, l) ∈ inp.G.edges then (npa inp r hk bd a l).length else 0)
        ≤ ∑ i : Fin k, ∑ l : Fin k, ((if (i, l) ∈ inp.G.edges then 4 else 0) +
            (if l = depot₀ inp then 6 + bd.1.length else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => h1 i l
      _ = 4 * inp.G.numEdges + k * (6 + bd.1.length) := by
          rw [← sum_edges_ite inp 4]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  calc ∑ a : Fin 2, ∑ i : Fin k, ∑ l : Fin k,
        (if (i, l) ∈ inp.G.edges then (npa inp r hk bd a l).length else 0)
      ≤ ∑ _a : Fin 2, (4 * inp.G.numEdges + k * (6 + bd.1.length)) :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = 2 * (4 * inp.G.numEdges + k * (6 + bd.1.length)) := by simp

/-- The pre-cuts. -/
lemma cutCost_le (inp : EnclosedLevelInput n K k) (tb : Fin k) :
    cutCost inp tb ≤ 4 * inp.G.numEdges := by
  classical
  unfold cutCost
  have h : ∀ i l : Fin k, ((if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0) +
      (if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0)) ≤
      (if (i, l) ∈ inp.G.edges then 2 else 0) := by
    intro i l; split_ifs <;> simp_all
  calc ∑ _a : Fin 2, ∑ i : Fin k, ∑ l : Fin k,
        ((if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0) +
          (if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0))
      ≤ ∑ _a : Fin 2, ∑ i : Fin k, ∑ l : Fin k, (if (i, l) ∈ inp.G.edges then 2 else 0) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => h i l
    _ = 4 * inp.G.numEdges := by
        rw [sum_edges_ite inp 2]; simp; ring

/-- The reference readings. -/
lemma refCost_le' (inp : EnclosedLevelInput n K k) (tb : Fin k) :
    refCost inp tb ≤ 2 + 2 * inp.G.numEdges := by
  classical
  unfold refCost
  have h : ∀ i l : Fin k, ((if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0) +
      (if (i, l) ∈ inp.G.edges ∧ l ≠ tb then 1 else 0)) ≤
      (if (i, l) ∈ inp.G.edges then 2 else 0) := by
    intro i l; split_ifs <;> simp_all
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h i l
  rw [sum_edges_ite inp 2] at this
  omega

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- **The trial fits `1/64` of the level budget.** -/
theorem trialCost_le {C_w : ℝ} (hCw : C_w_f5_probe ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1)) :
    (trialCost inp : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have haud := hinp.audience
  unfold C_aud at haud
  have hj1 : 1 ≤ inp.j := hinp.j₀_pos.trans hinp.j₀_le
  have hkd : ((k * dLev inp : ℕ) : ℝ) ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    have h1 := OracleDensePrelim.kd_le (inp := inp) hinp.k_le
    have h2 := OracleDensePrelim.budgetA_succ_le K (inp.j - 1)
    rw [Nat.sub_add_cancel hj1] at h2
    linarith
  have hkm := OracleDenseC2Prelim.k_mul_mS_le hinp hdense
  have hkA := OracleDenseF1Complete.k_le_A hinp
  have hA1 := OracleDenseF1Complete.one_le_A hinp
  have hq : (trialCost inp : ℝ) = 5000 * ((k * mS inp : ℕ) : ℝ) + 500 * (k : ℝ) +
      40 * (inp.activeEdges.card : ℝ) + 4 * ((k * dLev inp : ℕ) : ℝ) +
      30 * (inp.G.numEdges : ℝ) + 100 := by
    unfold trialCost; push_cast; ring
  have hA0 : 0 ≤ GlobalComplexity.budgetA K (inp.j - 1) := by linarith
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (60000000000 : ℝ) ≤ C_w := by unfold C_w_f5_probe at hCw; exact hCw
  rw [levelWorkBudget_eq_budgetA, hq]
  have h1 : 60000000000 * GlobalComplexity.budgetA K (inp.j - 1) ≤
      C_w * (128 : ℝ) ^ (inp.j - 1) * GlobalComplexity.budgetA K (inp.j - 1) := by
    have : (60000000000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

end Cost

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady C_w_fine_prelim)
open LeanCubic.UpperBound.OracleDenseFineRootComplete (CycleSites FgOK fgBad fgBad_sem refBuyers
  comp_of_heavyBuyer inRetained_ref_of_heavyBuyer rootLow_disc_post)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral (pairD resC)
open LeanCubic.UpperBound.OracleDenseFineCycleStage (uFee)
open LeanCubic.UpperBound.OracleDenseFineRootPass (debT)
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv Bmax pow_le_Bmax)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseFineRootTail (PassCtx nilOut)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (ChildLink)
open scoped BigOperators

/-! ## Part 19: The passed tail

The passed tail runs the arm comparison, the readings and pre-cuts of the trial, and then either
the low-window tail of a witness interval below the threshold, or the oriented hand-off, its
refinement and the stages of Part 17 (`passTail`). It returns an outcome with the guarantee of the
audit within `31/64` of the level budget (`passTail_spec`). -/

section Tail

variable {n K k : ℕ}

open Classical in
/-- **The passed cycle tail at the root.** -/
noncomputable def passTail {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) (D : CycleSites k r.v2.lay.S.numForeground) :
    RWTree n (EnclosedLevelOutcome k) :=
  if hk : 1 ≤ k then
    if FgOK inp r then
      (baseTree inp r hk D).bind fun bd =>
      (readTree inp r (npa inp r hk bd)).bind fun rd =>
      (cutTree inp r (tbOf inp D) (rsO inp r D rd.2 rd.1)).bind fun cp =>
      (refTree inp r res.Z (tbOf inp D) cp).bind fun rf =>
        if h : ∃ x, rJ D rf.2.2 x < uFee k * rf.2.1 then
          witBranch rec blk inp r res D cp h.choose
        else
          (layTail inp r hk D bd (epsOf inp r D rd.2 rd.1 rf)).bind fun o =>
          match o with
          | .inl out => .pure out
          | .inr rε =>
              (refineTree inp r D rd.2 rd.1 cp (epsOf inp r D rd.2 rd.1 rf) rε).bind fun z =>
              match z with
              | .inl out => .pure out
              | .inr p => pipeZ rec blk inp res rε p.1 p.2
                  (pickCyc inp (Tt inp r D rd.2 rd.1 rf.1 rf.2.2
                    (D.lift (epsOf inp r D rd.2 rd.1 rf))) (uFee k * rf.2.1) (tbOf inp D)).1
                  (pickCyc inp (Tt inp r D rd.2 rd.1 rf.1 rf.2.2
                    (D.lift (epsOf inp r D rd.2 rd.1 rf))) (uFee k * rf.2.1) (tbOf inp D)).2
    else .pure (fgBad inp r)
  else .pure (nilOut inp)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

/-- The back title of common-back cycle sites is that of every cycle. -/
lemma tbOf_eq {nf : ℕ} {D : CycleSites k nf} {tb : Fin k} (hbk : ∀ x, D.bk x = tb) :
    ∀ x, D.bk x = tbOf inp D := by
  intro x
  have h : 0 < D.c₂ := lt_of_le_of_lt (Nat.zero_le _) x.isLt
  unfold tbOf
  rw [dite_eq_left h, hbk, hbk]

/-- **Specification of the passed tail.** -/
theorem passTail_spec (hCw : C_w_f5_probe ≤ C_w) {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    (hinp : inp.Valid j₀ V) {r : FinePrelimReady n K k} {res : CalibrationPrefixResult (Fin k)}
    {D : CycleSites k r.v2.lay.S.numForeground} {mk : Fin D.c₂ → ℝ × ℝ × ℝ} {hZ : ℝ}
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : ChildLink inp r.v2.st) (hP : PassCtx C_w j₀ V inp r res D mk hZ)
    (hCB : D.GoodCB inp (pairD r) (resC r)) :
    SpecDep V (fun out q => (q : ℝ) ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (passTail rec blk inp r res D) := by
  classical
  obtain ⟨hroot, hdense, hedges, href, hr, hfine, hres, hpass, hpos, hD, -⟩ := hP
  obtain ⟨-, tb, hbk, hhd, hinj⟩ := hCB
  have hk : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw
  have hCw2 : OracleDenseC2Prelim.C_w_c2 ≤ C_w :=
    le_trans (OracleDensePrelimV2.C_w_c2_le_v2.trans
      (by unfold OracleDensePrelimV2.C_w_prelim_v2 C_w_f5_probe; norm_num)) hCw
  have hBmax : (Finset.univ.image blk).card ≤ Bmax K := hBb.trans (pow_le_Bmax hb)
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hcomp := fun i (hi : i ∈ refBuyers inp) => comp_of_heavyBuyer href hi
  have hret := inRetained_ref_of_heavyBuyer hinp hdense href
  obtain ⟨hc₂, -, -⟩ := hD.facts
  have htb := tbOf_eq (inp := inp) hbk
  have hhd' : ∀ x, D.hd x ≠ tbOf inp D := fun x h => hhd x (h.trans (htb x).symm |>.trans (hbk x))
  have htrial := trialCost_le hCw hinp hdense hedges
  unfold passTail
  rw [dite_eq_left hk]
  split_ifs with hok
  swap
  · obtain ⟨hs, hd⟩ := fgBad_sem (C_w := C_w) hinp hr hok
    exact .pure ⟨by simp only [Nat.cast_zero]; linarith, rootLow_disc_post blk ⟨hs, hd⟩⟩
  refine (baseTree_spec hinp hr hk D).bind fun bd q₁ ⟨hq₁, hbd⟩ => ?_
  refine (SpecDep.of_spec (readTree_spec V inp r (npa inp r hk bd))).bind
    fun rd q₂ ⟨hrd, hq₂⟩ => ?_
  have hrs : ∀ a i l b, (i, l) ∈ inp.G.edges → l ≠ tbOf inp D →
      0 ≤ rsO inp r D rd.2 rd.1 a i l b ∧ rsO inp r D rd.2 rd.1 a i l b ≤
        inp.mval V i (Wa r a).toSet := by
    intro a i l b hil _
    obtain ⟨ε', hε'⟩ := optE_lift D l b
    have hb := resid_bounds hinp hr hok D hc₂ rd.2 hrd.1 a ε' hil
    unfold rsO
    rw [hε']
    exact ⟨hb.1, (hrd.1 a i) ▸ hb.2.1⟩
  refine (SpecDep.of_spec (cutTree_spec V inp r (tbOf inp D) _ hrs)).bind
    fun cp q₃ ⟨hcp, hq₃⟩ => ?_
  have hPre : PreOK V j₀ inp r D rd.2 rd.1 cp :=
    ⟨hinp, hr, hok, hc₂, hinj, htb, hhd', hrd.1, hcp⟩
  refine (SpecDep.of_spec (refTree_spec V inp r res.Z (tbOf inp D) cp)).bind
    fun rf q₄ ⟨hrf, hq₄⟩ => ?_
  -- the readings and cuts so far fit the trial's count
  have hloV := OracleDensePrelimV2.loV2_length (OracleDenseFineRootOP.stockOf_valid hinp hr hk) (OracleDenseFineRootOP.stockOf_adj hinp hr hk)
    inp.W_slot
  have hlenbd : bd.1.length = (OracleDensePrelimV2.loV2 (OracleDenseFineRootOP.stockOf inp r hk)
      inp.W_slot).length := by rw [hbd.1, List.length_map]
  have hm : (OracleDenseC2Prelim.stockP inp hk).m = OracleDenseC2Prelim.mS inp := rfl
  rw [hm] at hloV
  have hrc := readCost_npa inp r hk bd
  have hcc := cutCost_le inp (tbOf inp D)
  have hfc := refCost_le' inp (tbOf inp D)
  have hkm : OracleDenseC2Prelim.mS inp ≤ k * OracleDenseC2Prelim.mS inp :=
    Nat.le_mul_of_pos_left _ hk
  have hx6 : k * (6 + bd.1.length) ≤ 6 * k + 604 * (k * OracleDenseC2Prelim.mS inp) + 24 * k := by
    rw [hlenbd]; nlinarith
  split_ifs with hA
  · -- a witness interval below the threshold
    refine (witBranch_spec hCw hPre hdense hroot hedges rec blk hBb hb hcontig hrec hfine hres hpass
      hpos hcomp hret hz hcls hlink hD hrf hA.choose_spec).mono fun out q₅ ⟨hq₅, hp⟩ => ⟨?_, hp⟩
    have : ((q₁ + q₂ + q₃ + q₄ : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j :=
      le_trans (by exact_mod_cast (show q₁ + q₂ + q₃ + q₄ ≤ trialCost inp by
        unfold trialCost; omega)) htrial
    push_cast at this ⊢
    linarith
  · push Not at hA
    set ε := epsOf inp r D rd.2 rd.1 rf with hεdef
    refine (layTail_spec hCw2 hinp hdense hroot href hret blk hBmax hcontig hr hk D hbd ε).bind
      fun o q₅ ⟨hq₅, ho1, ho2⟩ => ?_
    have hq₅' : q₅ ≤ layTailCost inp := hq₅
    have hlay : layTailCost inp ≤ 58 * k + 40 * inp.activeEdges.card +
        12 * (k * OracleDenseC2Prelim.mS inp) + 4 * (k * OracleDensePrelim.dLev inp) + 2 := by
      unfold layTailCost; omega
    rcases o with out | rε
    · refine .pure ⟨?_, ho1 out rfl⟩
      have : ((q₁ + q₂ + q₃ + q₄ + q₅ : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j :=
        le_trans (by exact_mod_cast (show q₁ + q₂ + q₃ + q₄ + q₅ ≤ trialCost inp by
          unfold trialCost; omega)) htrial
      push_cast at this ⊢
      linarith
    have hR := ho2 rε rfl
    refine (refineTree_spec (C_w := C_w) hPre hroot hk hrd.2 hR blk).bind
      fun z q₆ ⟨hq₆, hz1, hz2⟩ => ?_
    have hq₆' : q₆ ≤ 4 * k + 2 + 10 * inp.G.numEdges := by unfold refineCost at hq₆; omega
    have hall : ((q₁ + q₂ + q₃ + q₄ + q₅ + q₆ : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j :=
      le_trans (by exact_mod_cast (show q₁ + q₂ + q₃ + q₄ + q₅ + q₆ ≤ trialCost inp by
        unfold trialCost; omega)) htrial
    rcases z with out | p
    · refine .pure ⟨?_, hz1 out rfl⟩
      push_cast at hall ⊢
      linarith
    obtain ⟨cb, vWr, cW, cv, hzr, hokm, rfl⟩ := hz2 p rfl
    have hZ := zOKZ_of hPre hroot hk hrd.2 hR hzr hokm
    have hex := exists_passCyc hPre hD (fun i => by
      have h1 := hpos i
      show 0 ≤ r.v2.st.c0 i
      rw [hr.v2.c0_eq]; exact mul_nonneg h1.le (hinp.mval_pos i).le) (fun x => hA x)
    obtain ⟨hcount, hdisj, hlen, htbc, hT⟩ := pickCyc_spec hex
    have horient : ∀ y, uFee k * inp.mval V inp.r_ref res.Z.toSet / 2 ≤
        ((pickCyc inp (Tt inp r D rd.2 rd.1 rf.1 rf.2.2 (D.lift ε)) (uFee k * rf.2.1)
          (tbOf inp D)).2 y).altSum
          (debT V inp (extZ rε (debZ inp r D rd.2 rd.1 cp cb (D.lift ε))) 0) := by
      intro y
      have h1 := orient_debT hPre ε hrf (ext := extZ rε (debZ inp r D rd.2 rd.1 cp cb (D.lift ε)))
        rfl (htbc y) (hT y)
      rw [← hrf.2.1]
      exact h1
    refine (pipeZ_spec hCw hinp hdense hedges rec blk hBb hb hcontig hrec hpass hcomp hret hR.valid
      (by rw [hR.kind]; exact hfine) (by rw [hR.cal]; exact hres)
      (fun i => by rw [hR.bVal]; exact hpos i) hZ hcount hdisj hlen horient).mono
      fun out q₇ ⟨hq₇, hp⟩ => ⟨?_, hp⟩
    push_cast at hall ⊢
    linarith

end Tail

end LeanCubic.UpperBound.OracleDenseFineRootPassTail

namespace LeanCubic.UpperBound.OracleDenseFineRootPassTail

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open LeanCubic.UpperBound.OracleDenseFinePrelim (FinePrelimReady C_w_fine_prelim auditPost_disc)
open LeanCubic.UpperBound.OracleDenseH1Recut (ClassSizeInv)
open LeanCubic.UpperBound.OracleDensePrelimV2 (stockOrder)
open LeanCubic.UpperBound.OracleDenseFineRootNonNeutral
open LeanCubic.UpperBound.OracleDenseFineCycleStage
open LeanCubic.UpperBound.OracleDenseFineRootComplete
open LeanCubic.UpperBound.OracleDenseF1Complete (AuditPost)
open LeanCubic.UpperBound.OracleDenseSmallEPay (ZeroMErrHyp)
open LeanCubic.UpperBound.OracleDenseMaster (LoopI MasterPost)
open LeanCubic.UpperBound.OracleDenseF5Probe (C_w_f5_probe)
open LeanCubic.UpperBound.OracleDenseFineRootTail (PassCtx)
open LeanCubic.UpperBound.OracleDenseC2Prelim (depot₀)
open LeanCubic.UpperBound.OracleDenseEqualCompComplete (ChildLink)
open LeanCubic.UpperBound.OracleDenseFineRootCycleComplete (exists_goodCB_sites
  C_w_root_cycle_complete)
open scoped BigOperators

/-! ## Part 20: The passed tail as a callback, and the root nonneutral fine step

The obligation `OracleDenseFineRootCycleComplete.RootPassTailCB` does not hand its tail the
validity of the entrance, which every stage of the passed tail needs, so no tail can meet it as
stated. We record the same obligation with the validity of the entrance (`RootPassTailV`) and meet
it with the passed tail (`rootPassTailV`). The root nonneutral fine step of
`OracleDenseFineRootCycleComplete` then needs no callback: we assemble it with the passed tail and
the one-piece tail of `OracleDenseFineRootOPF5` (`runRootFineNonNeutralComplete`), and it returns
an outcome with the guarantee of the audit within `32/64` of the level budget
(`runRootFineNonNeutralComplete_spec`). -/

section Final

/-- **The passed cycle tail on common-back sites, with a valid entrance**: the obligation of
`OracleDenseFineRootCycleComplete.RootPassTailCB` together with `inp.Valid j₀ V`. -/
structure RootPassTailV where
  C_w_pass : ℝ
  run : ∀ {n K k : ℕ} {β : Type} [DecidableEq β],
    ((Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k)) →
    (Fin k → β) → EnclosedLevelInput n K k → (r : FinePrelimReady n K k) →
    CalibrationPrefixResult (Fin k) → (D : CycleSites k r.v2.lay.S.numForeground) →
    (Fin D.c₂ → ℝ × ℝ × ℝ) → ℝ → RWTree n (EnclosedLevelOutcome k)
  spec : ∀ (C_w : ℝ), C_w_pass ≤ C_w →
    ∀ {n K k : ℕ} (V : Fin n → CakeValuation) (j₀ : ℕ) (inp : EnclosedLevelInput n K k)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ},
    (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b →
    b ≤ GlobalComplexity.levelsH K + 1 →
    OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm) →
    (∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c)) →
    inp.Valid j₀ V →
    ∀ (r : FinePrelimReady n K k) (res : CalibrationPrefixResult (Fin k))
      (D : CycleSites k r.v2.lay.S.numForeground) (mk : Fin D.c₂ → ℝ × ℝ × ℝ) (hZ : ℝ),
    ZeroMErrHyp V inp r.v2 → (∀ a, LoopI K (r.v2.st.layout a).child) →
    ChildLink inp r.v2.st →
    PassCtx C_w j₀ V inp r res D mk hZ → D.GoodCB inp (pairD r) (resC r) →
    SpecDep V (fun out q => (q : ℝ) ≤ (31 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (run rec blk inp r res D mk hZ)

/-- **The passed cycle tail meets the obligation with a valid entrance.** -/
noncomputable def rootPassTailV : RootPassTailV where
  C_w_pass := C_w_f5_probe
  run := fun rec blk inp r res D _ _ => passTail rec blk inp r res D
  spec := by
    intro C_w hCp n K k V j₀ inp β _ rec blk b hBb hb hcontig hrec hinp r res D mk hZ hz hcls hlink
      hP hCB
    exact passTail_spec hCp rec blk hBb hb hcontig hrec hinp hz hcls hlink hP hCB

/-- The constant of the step: that of the probe and of the one-piece tail. -/
noncomputable def C_w_root_nonneutral_complete : ℝ :=
  max C_w_root_cycle_complete OracleDenseFineRootOPF5.C_w_root_op_complete

lemma C_w_root_nonneutral_complete_pos : 0 < C_w_root_nonneutral_complete :=
  lt_of_lt_of_le OracleDenseFineRootCycleComplete.C_w_root_cycle_complete_pos (le_max_left _ _)

variable {n K k : ℕ}

/-- **The cycle tail at the root, on common-back sites**, with the passed tail of Part 19. -/
noncomputable def rootCycZ {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) (D : CycleSites k r.v2.lay.S.numForeground) :
    LowOut D.c₂ k → RWTree n (EnclosedLevelOutcome k)
  | .disc o => .pure o
  | .wit x XS YS => OracleDenseFineRootWit.runRootWitComplete rec blk inp r (D.wt x) XS YS
  | .pass _ _ => passTail rec blk inp r res D

open Classical in
/-- **The root nonneutral fine step without callbacks** (Sections E.3, E.4, F.4 and F.5): the
choice between the cycle regime on common-back sites and the one-piece regime, the low window and
its two tails, and the demand check of the one-piece regime with the tail of
`OracleDenseFineRootOPF5`. -/
noncomputable def runRootFineNonNeutralComplete {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) (inp : EnclosedLevelInput n K k) (r : FinePrelimReady n K k)
    (res : CalibrationPrefixResult (Fin k)) : RWTree n (EnclosedLevelOutcome k) :=
  if h : ∃ D : CycleSites k r.v2.lay.S.numForeground, D.GoodCB inp (pairD r) (resC r) then
    (rootLow inp r res.Z h.choose.wt h.choose.pr).bind
      (rootCycZ rec blk inp r res h.choose)
  else if h2 : ∃ s₀ J, OPReg inp r s₀ J then
    if hb : AuxAllBig r h2.choose then .pure (opPick inp r h2.choose hb.choose)
    else OracleDenseFineRootOPF5.runRootOPComplete rec blk inp r h2.choose h2.choose_spec.choose
  else .pure (.discrepancy inp.W_slot inp.r_ref inp.r_ref)

variable {C_w : ℝ} {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {r : FinePrelimReady n K k}

/-- **The root nonneutral fine step meets its budget without callbacks** (Sections E.3, E.4, F.4
and F.5). At the genuine root of a dense level with a sparse entrance, fine stock,
`heavyBuyer inp` as the reference buyer, a passed calibration, positive reserves and fewer than
`m / 4` pairs with a neutral back, suppose that the children meet `MasterPost` at level `j + 1`,
and that the refinement of the matched entries, the loop invariant and the links of the children
hold. Then the step returns an outcome with the guarantee of the audit within `32/64` of the level
budget. -/
theorem runRootFineNonNeutralComplete_spec (hCw : C_w_root_nonneutral_complete ≤ C_w)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) (hroot : j₀ = inp.j)
    (hedges : (inp.G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (inp.j - 1))
    (href : inp.r_ref = OracleDensePrelim.heavyBuyer inp)
    {β : Type} [DecidableEq β]
    (rec : (Fin k → β × Option (Fin n)) → EnclosedLevelInput n K k →
      RWTree n (EnclosedLevelOutcome k))
    (blk : Fin k → β) {b : ℕ}
    (hBb : (Finset.univ.image blk).card ≤
      (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ b)
    (hb : b ≤ GlobalComplexity.levelsH K + 1)
    (hcontig : OracleDenseBlockPrelim.ContigBlk (blk ∘ (stockOrder k).symm))
    (hrec : ∀ (blk' : Fin k → β × Option (Fin n)) (c : EnclosedLevelInput n K k),
      c.j = inp.j + 1 → c.Valid j₀ V → ClassSizeInv K c →
      OracleEncBotFull.ActivePublicNotRetained K c →
      (Finset.univ.image blk').card ≤
        (2 * GlobalComplexity.scaleT (GlobalComplexity.levelsH K) + 1) ^ (b + 1) →
      SpecDep V (MasterPost C_w V c blk') (rec blk' c))
    (hr : r.Valid j₀ V inp) (hfine : r.v2.lay.S.kind = .fine)
    {res : CalibrationPrefixResult (Fin k)} (hres : r.v2.cal = some res)
    (hpass : res.passed = true) (hpos : ∀ i, 0 < r.v2.lay.S.bVal i)
    (hfew : 4 * (inp.G.neutralBackPairs (pairD r) (resC r) (eOut k) (rootCand inp)
      Finset.univ).card < r.v2.lay.S.numForeground)
    (hz : ZeroMErrHyp V inp r.v2) (hcls : ∀ a, LoopI K (r.v2.st.layout a).child)
    (hlink : ChildLink inp r.v2.st) :
    SpecDep V (fun out q => (q : ℝ) ≤ (32 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
      AuditPost C_w V inp blk out) (runRootFineNonNeutralComplete rec blk inp r res) := by
  classical
  have hCw' : C_w_f5_probe ≤ C_w :=
    le_trans (le_max_left _ _) hCw
  have hCo : OracleDenseFineRootOPF5.C_w_root_op_complete ≤ C_w := le_trans (le_max_right _ _) hCw
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  have hCw0 : 0 ≤ C_w := le_trans (by unfold C_w_f5_probe; norm_num) hCw'
  have hCf' : C_w_fine_prelim ≤ C_w :=
    le_trans (by unfold C_w_fine_prelim C_w_f5_probe; norm_num) hCw'
  have hL0 := levelWorkBudget_nonneg hCw0 K inp.j
  have hdeg : 12 * GlobalComplexity.cutoffD K inp.j + 2 * K / GlobalComplexity.cutoffD K inp.j ≤
      inp.G.heavyBuyerDeg (GlobalComplexity.cutoffD K inp.j) inp.r_ref := by
    rw [href]; exact rootHeavyDeg_of_heavyBuyer hinp hdense
  have hcomp := fun i (hi : i ∈ refBuyers inp) => comp_of_heavyBuyer href hi
  have hret := inRetained_ref_of_heavyBuyer hinp hdense href
  unfold runRootFineNonNeutralComplete
  split_ifs with h h2 hbig
  · set D := h.choose with hDdef
    have hDCB : D.GoodCB inp (pairD r) (resC r) := h.choose_spec
    have hD : D.Good inp (pairD r) (resC r) := hDCB.1
    obtain ⟨hc₂, hw, hgap⟩ := hD.facts
    have hlow := rootLow_spec C_w hinp hr hfine hres hpass hpos hcomp hw hgap
    have hcost := rootLow_cost_le hCf' hinp hc₂
    refine (SpecDep.of_spec hlow).bind fun lo m₁ ⟨hpost, hm₁⟩ => ?_
    have hm₁' : (m₁ : ℝ) ≤ (1 / 64 : ℝ) * levelWorkBudget C_w K inp.j :=
      le_trans (by exact_mod_cast hm₁) hcost
    cases lo with
    | disc o =>
        refine .pure ⟨?_, rootLow_disc_post blk hpost⟩
        push_cast; linarith
    | wit x X Y =>
        obtain ⟨hX, hY, -, heq, hgap', hfit⟩ := hpost
        refine (OracleDenseFineRootWit.runRootWitComplete_spec hCw' hinp hdense hroot hedges rec
          blk hBb hb hcontig hrec hr hfine hres hpos hret hz hcls hlink (hw x) hX hY heq hgap'
          (hfit (D.wt x))).mono fun out m₂ ⟨hq, hp⟩ => ⟨?_, hp⟩
        push_cast; linarith
    | pass mk hZ =>
        refine (passTail_spec hCw' rec blk hBb hb hcontig hrec hinp hz hcls hlink
          ⟨hroot, hdense, hedges, href, hr, hfine, hres, hpass, hpos, hD, hpost⟩ hDCB).mono
          fun out m₂ ⟨hq, hp⟩ => ⟨?_, hp⟩
        push_cast; linarith
  · refine .pure ⟨by simp only [Nat.cast_zero]; linarith, ?_⟩
    have hs := auxAllPick_sem (C_w := C_w) hinp hr hbig.choose_spec
    obtain ⟨D, i₁, i₂, he⟩ := opPick_disc inp r h2.choose hbig.choose
    rw [he] at hs ⊢
    exact auditPost_disc blk hs
  · exact (OracleDenseFineRootOPF5.runRootOPComplete_spec hCo hinp hdense hroot hedges href rec blk
      hBb hb hcontig hrec hr hfine h2.choose_spec.choose_spec hbig).mono fun out q ⟨hq, hp⟩ =>
      ⟨by linarith, hp⟩
  · exfalso
    obtain ⟨hcard, hheads, hnonp⟩ := rootCand_spec hinp hdeg
    rcases root_nonneutral_dichotomy hinp hr hfine hcard hheads hnonp (eIn_pos hk1).le hfew with
      ⟨q, pairOf, head, wit, hA⟩ | ⟨s₀, J, hreg⟩
    · exact h (exists_goodCB_sites hinp hdense hA)
    · exact h2 ⟨s₀, J, hreg⟩


end Final

end LeanCubic.UpperBound.OracleDenseFineRootPassTail
