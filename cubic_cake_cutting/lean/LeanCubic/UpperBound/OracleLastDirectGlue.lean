import LeanCubic.UpperBound.OracleDenseLoop
import LeanCubic.UpperBound.OracleLastStep1
import LeanCubic.UpperBound.OracleLastStep2
import LeanCubic.UpperBound.OracleLastStep2b
import LeanCubic.UpperBound.OracleLastStep2c

/-!
# The direct sparse trial (Lemma C.5 at `j₀ = H + 1`)

In a large phase (`K_0 ≤ K`, `K < 2 k`, `k ≤ K`) whose graph is already sparse,
`|G| ≤ 500 A_H`, a genuine trial enters the last scale directly, with stock size `m_H = ⌈K / T_H⌉`.
This module assembles that trial, `OracleDenseLoop.DirectSparseRunner`, from the last-scale steps:

1. `OracleLastStep1.runLastPrep` runs the cheap exits, tightens the entrance shortfall and prepares
   the calibrated Section F.4 state on the remaining chart, with reference buyer `0`, a
   minimum-degree depot, and the pruning threshold `c_sp m_H`.
2. A fine state goes to the fine-branch runner, and any other state to the non-fine branches of
   `OracleLastStep2b`.
3. `OracleLastStep2c.liftUnitOutcome` records the physical tail or unspent bank and prepends the
   pre-grants of the tightened state, so no further `prependOutcome` is needed.

## Charging

* A continuation is one charged leaf at level `H + 1` (`lastCharge_to_phaseProgressChain`): a large
  sparse batch when `m_H ≤ Δ`, a small sparse batch when the largest buyer degree `Δ` is below `m_H`
  (as `|G| ≤ k Δ`), and a degree halving for a funded exchange. A pruning continuation of the
  preparation deletes at least `c_sp m_H` incidences, a large sparse batch.
* A run costs `O(|G| + k m_H + k)` queries before the lift, and `|G| + k m_H + k ≤ 503 K² / 128^{3H}`
  at a sparse entrance (`sparse_size_le`), which fits in `w_{H+1}` (`directSparse_queries_le_trialW`).
  The lift reads one slot of a continuation, and at most `O(k)` slots of a division, which fit in
  `w_1 = C_w K²`.

## Interfaces

Two steps of Lemma C.5 are not yet verified query trees, so they enter as parameters:

* `FillerProvider`: the completion step `OracleLastStep2b.CalibratedFiller` for every `k ≥ 2`,
  `1 ≤ m ≤ k`, graph, reference buyer and minimum-degree depot, with one query constant, and with
  exits that record at most `C_rem (k + 1)` slots under `FillPre`;
* `FineRunner`: the `.fine` branch, whose outcomes are charged by `LastCharge` and record at most
  `C_rem_fine (k + 1)` slots.

`UnitLastOutcome.Valid` bounds the slots of a division only by `(1000 (k + 2))^{10}`, which is why
both interfaces carry the slot bound. `mkDirectSparseRunner Fp R` is the runner built from them,
with `C_w_ds = directCw Fp R`.
-/

namespace LeanCubic.UpperBound.OracleLastDirectGlue

open LeanCubic LeanCubic.UpperBound
open TrialToolkit OracleLastStep1 OracleLastStep2 OracleLastStep2b OracleLastStep2c
open Set MeasureTheory

/-! ## Part 1: Leaves reached along legal replies -/

section Leaves

variable {n : ℕ} {V : Fin n → CakeValuation} {α β : Type}

/-- Every leaf that a legal sequence of replies reaches satisfies `p`. Unlike `RWTree.Spec`, this
says nothing about the validity of the queries or about their number. -/
inductive LegalLeaves (V : Fin n → CakeValuation) (p : α → Prop) : RWTree n α → Prop
  | pure {x : α} : p x → LegalLeaves V p (.pure x)
  | eval {i : Fin n} {a b : ℝ} {k : ℝ → RWTree n α} :
      LegalLeaves V p (k ((V i).val (Set.Icc a b))) → LegalLeaves V p (.eval i a b k)
  | cut {i : Fin n} {a t : ℝ} {k : ℝ → RWTree n α} :
      (∀ b : ℝ, a ≤ b → b ≤ 1 → (V i).val (Set.Icc a b) = t → LegalLeaves V p (k b)) →
      LegalLeaves V p (.cut i a t k)

lemma LegalLeaves.of_true {p : α → Prop} (hp : ∀ x, p x) (t : RWTree n α) :
    LegalLeaves V p t := by
  induction t with
  | pure x => exact .pure (hp x)
  | eval i a b k ih => exact .eval (ih _)
  | cut i a t k ih => exact .cut fun b _ _ _ => ih b

lemma LegalLeaves.mono {p p' : α → Prop} {t : RWTree n α} (h : LegalLeaves V p t)
    (himp : ∀ x, p x → p' x) : LegalLeaves V p' t := by
  induction h with
  | pure hp => exact .pure (himp _ hp)
  | eval _ ih => exact .eval ih
  | cut _ ih => exact .cut fun b h1 h2 h3 => ih b h1 h2 h3

lemma LegalLeaves.bind {p : α → Prop} {p' : β → Prop} {t : RWTree n α} {f : α → RWTree n β}
    (ht : LegalLeaves V p t) (hf : ∀ x, p x → LegalLeaves V p' (f x)) :
    LegalLeaves V p' (t.bind f) := by
  induction ht with
  | pure hp => exact hf _ hp
  | eval _ ih => exact .eval ih
  | cut _ ih => exact .cut fun b h1 h2 h3 => ih b h1 h2 h3

lemma LegalLeaves.bind_all {p' : β → Prop} (t : RWTree n α) {f : α → RWTree n β}
    (hf : ∀ x, LegalLeaves V p' (f x)) : LegalLeaves V p' (t.bind f) :=
  (LegalLeaves.of_true (p := fun _ => True) (fun _ => trivial) t).bind fun x _ => hf x

lemma LegalLeaves.map {p : α → Prop} {p' : β → Prop} {t : RWTree n α} {f : α → β}
    (ht : LegalLeaves V p t) (hf : ∀ x, p x → p' (f x)) : LegalLeaves V p' (t.map f) :=
  ht.bind fun x hx => .pure (hf x hx)

lemma LegalLeaves.map_all {p' : β → Prop} (t : RWTree n α) {f : α → β} (hf : ∀ x, p' (f x)) :
    LegalLeaves V p' (t.map f) :=
  LegalLeaves.bind_all t fun x => .pure (hf x)

/-- A specification and a leaf property of the same tree combine. -/
theorem spec_leaves {p₁ p₂ : α → Prop} {q : ℕ} {t : RWTree n α}
    (h₁ : RWTree.Spec V p₁ q t) (h₂ : LegalLeaves V p₂ t) :
    RWTree.Spec V (fun x => p₁ x ∧ p₂ x) q t := by
  induction h₁ with
  | pure hp =>
      cases h₂ with
      | pure hp₂ => exact .pure ⟨hp, hp₂⟩
  | eval ha0 hab hb1 _ ih =>
      cases h₂ with
      | eval h₂' => exact .eval ha0 hab hb1 (ih h₂')
  | cut ha0 ha1 ht0 ht1 _ ih =>
      cases h₂ with
      | cut h₂' => exact .cut ha0 ha1 ht0 ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (h₂' b h1 h2 h3)

end Leaves

/-! ## Part 2: Stock size and query budgets at a sparse entrance -/

section Budget

/-- At a large phase the population is at least `2`. -/
lemma two_le_k {K k : ℕ} (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k) : 2 ≤ k := by
  have hnum : 25600 ^ 50 ≤ K := OracleDenseLoop.le_K_of_cutoff hK
  have : 4 ≤ K := le_trans (by norm_num) hnum
  omega

/-- At a large phase the stock size `m_H = ⌈K / T_H⌉` lies in `[1, k]`. -/
theorem stockM_bounds {K k : ℕ} (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k)
    (_hkK : k ≤ K) :
    1 ≤ GlobalComplexity.stockM K (GlobalComplexity.levelsH K) ∧
      GlobalComplexity.stockM K (GlobalComplexity.levelsH K) ≤ k := by
  set H := GlobalComplexity.levelsH K
  have hnum : 25600 ^ 50 ≤ K := OracleDenseLoop.le_K_of_cutoff hK
  have h1H : 1 ≤ H := le_max_left 1 _
  have hTH_le : GlobalComplexity.scaleT H ≤ K := scaleT_levelsH_le_of_cutoff hnum
  have hTH_ge4 : 4 ≤ GlobalComplexity.scaleT H := by
    unfold GlobalComplexity.scaleT
    calc 4 ≤ 128 ^ 5 := by norm_num
      _ ≤ 128 ^ (5 * H) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTH_pos : 0 < GlobalComplexity.scaleT H := GlobalComplexity.scaleT_pos H
  have hd1 : 1 ≤ GlobalComplexity.cutoffD K H :=
    (Nat.one_le_div_iff hTH_pos).mpr hTH_le
  have hdm : GlobalComplexity.cutoffD K H ≤ GlobalComplexity.stockM K H := by
    unfold GlobalComplexity.cutoffD GlobalComplexity.stockM
    exact Nat.div_le_div_right (by omega)
  refine ⟨hd1.trans hdm, ?_⟩
  unfold GlobalComplexity.stockM
  have hnum_le : K + GlobalComplexity.scaleT H - 1 ≤ 2 * K - 1 := by omega
  have hdiv1 : (K + GlobalComplexity.scaleT H - 1) / GlobalComplexity.scaleT H ≤
      (2 * K - 1) / 4 :=
    le_trans (Nat.div_le_div_right hnum_le) (Nat.div_le_div_left hTH_ge4 (by norm_num))
  omega

/-- The size `|G| + k m_H + k` of a sparse entrance is at most `503 K² / 128^{3H}`, which is
`503 / C_w` of the trial weight at level `H + 1`. -/
theorem sparse_size_le {K k : ℕ} {G : BipOpenGraph (Fin k) (Fin k)}
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hkK : k ≤ K)
    (hsp : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) :
    (((G.numEdges + k * GlobalComplexity.stockM K (GlobalComplexity.levelsH K) + k : ℕ)) : ℝ) ≤
      503 * (K : ℝ) ^ 2 / (128 : ℝ) ^ (3 * GlobalComplexity.levelsH K) := by
  set H := GlobalComplexity.levelsH K
  set T := GlobalComplexity.scaleT H with hT
  have hnum : 25600 ^ 50 ≤ K := OracleDenseLoop.le_K_of_cutoff hK
  have hTK : T ≤ K := scaleT_levelsH_le_of_cutoff hnum
  have hTpos : 0 < T := GlobalComplexity.scaleT_pos H
  have hTr : (T : ℝ) = (128 : ℝ) ^ (5 * H) := by
    rw [hT]; unfold GlobalComplexity.scaleT; push_cast; ring
  set b : ℝ := (128 : ℝ) ^ (3 * H) with hb
  have hb1 : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hbT : b ≤ (T : ℝ) := by
    rw [hTr, hb]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hTKr : (T : ℝ) ≤ K := by exact_mod_cast hTK
  have hTposr : (0 : ℝ) < T := by exact_mod_cast hTpos
  have hKr : (0 : ℝ) < K := lt_of_lt_of_le hTposr hTKr
  have hbpos : (0 : ℝ) < b := lt_of_lt_of_le one_pos hb1
  -- the stock size: `m T ≤ K + T`
  set m := GlobalComplexity.stockM K H with hm
  have hmT : m * T ≤ K + T - 1 := by
    rw [hm]; unfold GlobalComplexity.stockM
    exact Nat.div_mul_le_self _ _
  have hmTr : (m : ℝ) * T ≤ K + T := by
    have : m * T ≤ K + T := hmT.trans (Nat.sub_le _ _)
    exact_mod_cast this
  -- the three summands
  have hG : (G.numEdges : ℝ) ≤ 500 * ((K : ℝ) ^ 2 / T) := by
    have := hsp; unfold GlobalComplexity.budgetA at this; exact this
  have hk : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hkm : ((k * m : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 / T + K := by
    have h1 : ((k * m : ℕ) : ℝ) ≤ (K : ℝ) * m := by
      push_cast; exact mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
    have h2 : (m : ℝ) ≤ K / T + 1 := by
      rw [div_add_one hTposr.ne', le_div_iff₀ hTposr]; exact hmTr
    calc ((k * m : ℕ) : ℝ) ≤ (K : ℝ) * m := h1
      _ ≤ K * (K / T + 1) := mul_le_mul_of_nonneg_left h2 hKr.le
      _ = (K : ℝ) ^ 2 / T + K := by ring
  -- passing from `T` to `b ≤ T`, and from `K` to `K² / b` (as `b ≤ T ≤ K`)
  have hTb : (K : ℝ) ^ 2 / T ≤ (K : ℝ) ^ 2 / b :=
    div_le_div_of_nonneg_left (by positivity) hbpos hbT
  have hKb : (K : ℝ) ≤ (K : ℝ) ^ 2 / b := by
    rw [le_div_iff₀ hbpos, sq]
    exact mul_le_mul_of_nonneg_left (hbT.trans hTKr) hKr.le
  have hcast : (((G.numEdges + k * m + k : ℕ)) : ℝ) =
      (G.numEdges : ℝ) + ((k * m : ℕ) : ℝ) + k := by push_cast; ring
  rw [hcast]
  have e2 : 503 * (K : ℝ) ^ 2 / b = 503 * ((K : ℝ) ^ 2 / b) := by ring
  rw [e2]
  linarith

/-- The trial weight at level `H + 1` is `C_w K² / 128^{3H}`. -/
lemma trialW_succ_levelsH (C_w : ℝ) (K : ℕ) :
    GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1) =
      C_w * (K : ℝ) ^ 2 / (128 : ℝ) ^ (3 * GlobalComplexity.levelsH K) := by
  unfold GlobalComplexity.trialW
  rw [Nat.add_sub_cancel]

/-- **The query budget of a direct sparse trial.** If `C_w ≥ 503 C + 4 C_rem`, then
`C (|G| + k m_H + k)` fits in the trial weight `w_{H+1}` (charged to a continuation), and adding
the recorded values of at most `C_rem (k + 1)` unspent slots still fits in `w_1 = C_w K²`
(charged to a completion or a division). -/
theorem directSparse_queries_le_trialW {C_w : ℝ} {C_const C_rem K k : ℕ}
    {G : BipOpenGraph (Fin k) (Fin k)}
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hkK : k ≤ K)
    (hsp : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hCw : ((503 * C_const + 4 * C_rem : ℕ) : ℝ) ≤ C_w) :
    ((C_const * (G.numEdges + k * GlobalComplexity.stockM K (GlobalComplexity.levelsH K) + k) :
        ℕ) : ℝ) ≤ GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1) ∧
    ((C_const * (G.numEdges + k * GlobalComplexity.stockM K (GlobalComplexity.levelsH K) + k) +
        2 * k * (C_rem * (k + 1)) : ℕ) : ℝ) ≤ GlobalComplexity.trialW C_w K 1 := by
  set H := GlobalComplexity.levelsH K
  set s := G.numEdges + k * GlobalComplexity.stockM K H + k
  have hs := sparse_size_le hK hkK hsp
  set b : ℝ := (128 : ℝ) ^ (3 * H) with hb
  have hb1 : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hbpos : (0 : ℝ) < b := lt_of_lt_of_le one_pos hb1
  have hCw' : (503 : ℝ) * C_const + 4 * C_rem ≤ C_w := by exact_mod_cast hCw
  have hC0 : (0 : ℝ) ≤ C_const := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ C_rem := Nat.cast_nonneg _
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := sq_nonneg _
  have hsK : (s : ℝ) ≤ 503 * (K : ℝ) ^ 2 := by
    refine hs.trans ?_
    rw [div_le_iff₀ hbpos]
    nlinarith
  constructor
  · rw [trialW_succ_levelsH, Nat.cast_mul]
    calc (C_const : ℝ) * s ≤ C_const * (503 * (K : ℝ) ^ 2 / b) :=
          mul_le_mul_of_nonneg_left hs hC0
      _ = ((503 : ℝ) * C_const) * (K : ℝ) ^ 2 / b := by ring
      _ ≤ C_w * (K : ℝ) ^ 2 / b := by
          apply div_le_div_of_nonneg_right _ hbpos.le
          exact mul_le_mul_of_nonneg_right (by linarith) hK2
  · rw [GlobalComplexity.trialW_one]
    have hk : (k : ℝ) ≤ K := by exact_mod_cast hkK
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hK1 : (1 : ℝ) ≤ K := by
      have : 1 ≤ K := le_trans (by norm_num) (OracleDenseLoop.le_K_of_cutoff hK)
      exact_mod_cast this
    have hrem : (2 * (k : ℝ)) * (C_rem * (k + 1)) ≤ 4 * C_rem * (K : ℝ) ^ 2 := by
      have h1 : (k : ℝ) + 1 ≤ 2 * K := by linarith
      have h2 : (k : ℝ) * (k + 1) ≤ K * (2 * K) :=
        mul_le_mul hk h1 (by linarith) (by linarith)
      nlinarith
    have hCs : (C_const : ℝ) * s ≤ C_const * (503 * (K : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsK hC0
    push_cast
    nlinarith

end Budget

/-! ## Part 3: Charging a continuation to a single leaf at level `H + 1` -/

section Charging

/-- `|G| ≤ k Δ`, where `Δ` is the largest buyer degree. -/
lemma numEdges_le_mul_sup {k : ℕ} (G : BipOpenGraph (Fin k) (Fin k)) :
    G.numEdges ≤ k * Finset.univ.sup G.buyerDeg := by
  rw [← G.sum_buyerDeg]
  calc ∑ a : Fin k, G.buyerDeg a ≤ ∑ _a : Fin k, Finset.univ.sup G.buyerDeg :=
        Finset.sum_le_sum fun a _ => Finset.le_sup (f := G.buyerDeg) (Finset.mem_univ a)
    _ = k * Finset.univ.sup G.buyerDeg := by simp

/-- One charged leaf at level `H + 1` is a chain of weight `w_{H+1}`. -/
lemma chain_of_leaf {C_w : ℝ} {K k : ℕ} {inPB inPT : Fin k ↪ Fin K}
    {G G' : BipOpenGraph (Fin k) (Fin k)} (hsub : G'.edges ⊆ G.edges)
    (hev : PhaseLeafEvent TK.c_ord_trial TK.c_sp_trial inPB inPT G G'
      (GlobalComplexity.levelsH K + 1)) :
    PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inPB inPT G G'
      (GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1)) := by
  have h := PhaseProgressChain.step (C_w := C_w) hsub hev (.refl G')
  simpa using h

/-- **Charging a last-scale continuation.** At a sparse entrance of a large phase, a continuation
that deletes at least `min(m_H, Δ) / 32` incidences, or halves the degree of a title, is one leaf
at level `H + 1`: a large sparse batch when `m_H ≤ Δ`, a small sparse batch (a `c_sp / K` fraction
of the incidences, as `|G| ≤ k Δ`) when `Δ < m_H`, and a degree halving otherwise. -/
theorem lastCharge_to_phaseProgressChain {C_w : ℝ} {K k : ℕ} (inPB inPT : Fin k ↪ Fin K)
    {G G' : BipOpenGraph (Fin k) (Fin k)}
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (_hK2 : K < 2 * k) (hkK : k ≤ K)
    (hsp : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hsub : G'.edges ⊆ G.edges) (hlt : G'.numEdges < G.numEdges)
    {g : Fin k → List CakeSlot} {tail : CakeSlot} {tv : Fin k → ℝ}
    {ns : Fin k → Fin k → ℝ} {M' : Fin k ≃ Fin k}
    (hch : LastCharge (GlobalComplexity.stockM K (GlobalComplexity.levelsH K)) G
      (.continuation g tail tv G' ns M')) :
    PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inPB inPT G G'
      (GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1)) := by
  refine chain_of_leaf hsub ?_
  set m := GlobalComplexity.stockM K (GlobalComplexity.levelsH K)
  set D := Finset.univ.sup G.buyerDeg
  have hc : TK.c_sp_trial = 1 / 64 := rfl
  rcases hch with hdel | ⟨l, hl1, hl2⟩
  · by_cases hmD : (m : ℝ) ≤ (D : ℝ)
    · -- a large sparse batch
      rw [min_eq_left hmD] at hdel
      refine .sparseLargeBatch (by rwa [embedToPhase_numEdges]) ?_
      rw [embedToPhase_numEdges, embedToPhase_numEdges, hc]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      linarith
    · -- a small sparse batch
      push Not at hmD
      rw [min_eq_right hmD.le] at hdel
      have hK0 : (0 : ℝ) < K := by
        have : 1 ≤ K := le_trans (by norm_num) (OracleDenseLoop.le_K_of_cutoff hK)
        exact_mod_cast this
      have hGD : (G.numEdges : ℝ) ≤ K * D := by
        have h1 : (G.numEdges : ℝ) ≤ (k : ℝ) * D := by exact_mod_cast numEdges_le_mul_sup G
        have h2 : (k : ℝ) * D ≤ K * D :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hkK) (Nat.cast_nonneg _)
        linarith
      refine .sparseSmallBatch (by rw [embedToPhase_numEdges]; omega) ?_
      rw [embedToPhase_numEdges, embedToPhase_numEdges, hc]
      have h3 : 1 / 64 / (K : ℝ) * G.numEdges ≤ (D : ℝ) / 64 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hK0 (by norm_num)]
        nlinarith
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      nlinarith
  · -- a degree halving
    refine .degreeHalving (inPT l) ?_ ?_
    · rw [OracleDenseLoop.embedToPhase_titleDeg]; exact hl1
    · rw [OracleDenseLoop.embedToPhase_titleDeg, OracleDenseLoop.embedToPhase_titleDeg]; exact hl2

end Charging

/-! ## Part 4: The two callbacks

`UnitLastOutcome.Valid` bounds the number of unspent slots of a division only by
`(1000 (k + 2))^{10}`. A division of a large phase may cost at most `w_1 = C_w K²` queries, and the
lifter reads every unspent slot in every row, so both callbacks also bound the number of slots that
their outcomes record by `O(k)`. -/

section Callbacks

/-- An exit of the completion step records at most `L` slots. -/
def FillReadOK {k : ℕ} (L : ℕ) : FillResult k → Prop
  | .exit out => readLen out ≤ L
  | .filled .. => True


/-- **Interface: the completion step at the last scale** (Section F.4 fixed placements and the
Section F.5 audit up to its calibrated exit, `OracleLastStep2b.CalibratedFiller`), for every
population `k ≥ 2`, stock size `1 ≤ m ≤ k`, graph, reference buyer and minimum-degree depot, with
one query constant `C_fill`. Under `FillPre`, every exit records at most `C_rem (k + 1)` slots. -/
structure FillerProvider where
  C_fill : ℕ
  C_rem : ℕ
  filler : ∀ {k m : ℕ} (_hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k), (∀ l, G.titleDeg d ≤ G.titleDeg l) →
    CalibratedFiller k (lastStockParams k m hm1 hmk G r d)
  C_fill_le : ∀ {k m : ℕ} (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l),
    (filler hk2 hm1 hmk G r d hd).C_fill ≤ C_fill
  exit_readLen : ∀ {k m : ℕ} (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) (r d : Fin k) (hd : ∀ l, G.titleDeg d ≤ G.titleDeg l)
    (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (M : Fin k ≃ Fin k) (S : PreparedStock (lastStockParams k m hm1 hmk G r d))
    (X R : List CakeSlot) (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ),
    FillPre W B (lastStockParams k m hm1 hmk G r d) table M S X R held A0 →
    ∃ q, RWTree.Spec W (FillReadOK (C_rem * (k + 1))) q
      ((filler hk2 hm1 hmk G r d hd).run B table M S X R held A0)

/-- **Interface: the `.fine` branch of the Section F.4 state at the last scale**, on the remaining
chart of a valid tightened state (the signature of `runFineCalibrated`). It returns a valid unit
outcome whose continuations are charged by `LastCharge` and which records at most
`C_rem_fine (k + 1)` slots, within `C_fine (|G| + k m + k)` queries. -/
structure FineRunner where
  C_fine : ℕ
  C_rem_fine : ℕ
  run : ∀ {n k m : ℕ} (_hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k), (Fin k ↪ Fin n) →
    (G : BipOpenGraph (Fin k) (Fin k)) → (r d : Fin k) → TightState k →
    CalibratedLastState (lastStockParams k m hm1 hmk G r d) → RWTree n (UnitLastOutcome k)
  spec : ∀ {n k m : ℕ} (V : Fin n → CakeValuation) (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (scores : Fin k → Fin k → ℝ) (r d : Fin k), (∀ l, G.titleDeg d ≤ G.titleDeg l) →
    G.IsElementary →
    ∀ (st : TightState k), st.Valid V buyers G bank scores →
    (∀ a, 0 < (V (buyers a)).val bank.toSet) →
    ∀ (cs : CalibratedLastState (lastStockParams k m hm1 hmk G r d)),
    CalibratedPost (remEntrance st.remVals) (remProfile V buyers st.rem)
      (lastStockParams k m hm1 hmk G r d) cs →
    IsFineState cs →
    RWTree.Spec V
      (fun out => UnitLastOutcome.Valid (remProfile V buyers st.rem) id (Set.Ioc 0 1) G st.table out ∧
        LastCharge m G out ∧ readLen out ≤ C_rem_fine * (k + 1))
      (C_fine * (G.numEdges + k * m + k)) (run hk2 hm1 hmk buyers G r d st cs)

end Callbacks

/-! ## Part 5: The clamped completion step

A provider bounds the slots recorded by the exits of its filler under `FillPre`. We clamp the filler
(`clampFiller`), so that the bound holds on every leaf of its tree. Then the branches of
`OracleLastStep2b` inherit it (`nonFineInner_leaves`) without a new proof of their query validity,
and we do not have to rebuild their `FillPre` arguments. -/

section Filler

/-- Keep an exit that records at most `L` slots, and replace a longer one by a placeholder. A
filler whose exits satisfy `FillReadOK L` never reaches the placeholder. -/
def clampFill {k : ℕ} (L : ℕ) : FillResult k → FillResult k
  | .exit out =>
      if readLen out ≤ L then .exit out else .exit (.completion (fun _ => []) (Equiv.refl _))
  | .filled g obs M => .filled g obs M

lemma clampFill_ok {k : ℕ} (L : ℕ) (x : FillResult k) : FillReadOK L (clampFill L x) := by
  cases x with
  | exit out =>
      by_cases h : readLen out ≤ L
      · simp only [clampFill, h, ite_true]; exact h
      · simp only [clampFill, h, ite_false]; exact Nat.zero_le _
  | filled => trivial

lemma clampFill_of_ok {k L : ℕ} {x : FillResult k} (h : FillReadOK L x) : clampFill L x = x := by
  cases x with
  | exit out =>
      have h' : readLen out ≤ L := h
      simp only [clampFill, h', ite_true]
  | filled => rfl

/-- The filler `F` with every exit that records more than `L` slots replaced by a placeholder. If
the exits of `F` record at most `L` slots under `FillPre`, the clamped filler has the same
specification. -/
noncomputable def clampFiller {k : ℕ} {P : StockParams (Fin k) (Fin k)}
    (F : CalibratedFiller k P) (L : ℕ)
    (hL : ∀ (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
      (M : Fin k ≃ Fin k) (S : PreparedStock P) (X R : List CakeSlot)
      (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ),
      FillPre W B P table M S X R held A0 →
      ∃ q, RWTree.Spec W (FillReadOK L) q (F.run B table M S X R held A0)) :
    CalibratedFiller k P where
  run B table M S X R held A0 := (F.run B table M S X R held A0).map (clampFill L)
  C_fill := F.C_fill
  spec W B table M S X R held A0 hpre := by
    obtain ⟨q, hq⟩ := hL W B table M S X R held A0 hpre
    exact (spec_and (F.spec W B table M S X R held A0 hpre) hq).map fun x hx => by
      rw [clampFill_of_ok hx.2]; exact hx.1

lemma clampFiller_leaves {k : ℕ} {P : StockParams (Fin k) (Fin k)} (F : CalibratedFiller k P)
    (L : ℕ) (hL) (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
    (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k) (S : PreparedStock P) (X R : List CakeSlot)
    (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ) :
    LegalLeaves W (FillReadOK L) ((clampFiller F L hL).run B table M S X R held A0) :=
  LegalLeaves.map_all _ (clampFill_ok L)

end Filler

/-! ## Part 6: The non-fine branches record few slots -/

section NonFineLeaves

variable {k : ℕ} {W : Fin k → CakeValuation}

lemma unitMeasured_leaves (table : Fin k → Fin k → ℝ) (G : BipOpenGraph (Fin k) (Fin k))
    (M : Fin k ≃ Fin k) (S : CakeSlot) (i₁ i₂ : Fin k) :
    LegalLeaves W (fun u => readLen u ≤ 3) (unitMeasured table G M S i₁ i₂) :=
  LegalLeaves.map_all _ fun _ => le_of_eq (splitAround_length _ _)

lemma graphExitUnit_readLen (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ)
    (G : BipOpenGraph (Fin k) (Fin k)) (M : Fin k ≃ Fin k) :
    readLen (graphExitUnit B table G M) = 1 := rfl

variable {P : StockParams (Fin k) (Fin k)}

lemma compAfterFill_leaves (B : EntranceBank k (Fin k)) (S : PreparedStock P)
    (fgL fgR : Fin S.numForeground → Fin k → ℝ) (site₁ site₂ : Fin S.numForeground → Fin k)
    (table : Fin k → Fin k → ℝ) (dflt : UnitLastOutcome k) (hd : readLen dflt ≤ 3)
    (g : Fin k → List CakeSlot) (obs : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) :
    LegalLeaves W (fun u => readLen u ≤ 3)
      (compAfterFill B S fgL fgR site₁ site₂ table dflt g obs M₀) := by
  unfold compAfterFill
  dsimp only
  split_ifs
  all_goals first
    | exact .pure hd
    | refine LegalLeaves.bind_all _ fun out => ?_
      rcases out with ⟨grants, tail, openVal, tailVal⟩ | ⟨piece, pieceVal, i₁, i₂⟩
      · exact .pure (by simp [readLen])
      · dsimp only
        split_ifs
        · exact LegalLeaves.bind_all _ fun best =>
            LegalLeaves.map_all _ fun _ => le_of_eq (splitAround_length _ _)
        · exact .pure hd

/-- Every leaf of the non-fine branches records at most `L + 3` slots, if every exit of the filler
records at most `L`. -/
theorem nonFineInner_leaves (F : CalibratedFiller k P) (L : ℕ)
    (hF : ∀ (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
      (S : PreparedStock P) (X R : List CakeSlot) (held : Fin k → List CakeSlot)
      (A0 : Fin k → Fin k → ℝ), LegalLeaves W (FillReadOK L) (F.run B table M S X R held A0))
    (B : EntranceBank k (Fin k)) (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (cs : CalibratedLastState P) :
    LegalLeaves W (fun u => readLen u ≤ L + 3) (nonFineInner F B table M cs) := by
  have h3 : ∀ u : UnitLastOutcome k, readLen u ≤ 3 → readLen u ≤ L + 3 := fun _ h => by omega
  have hexit : ∀ out : UnitLastOutcome k, FillReadOK L (.exit out) → readLen out ≤ L + 3 :=
    fun out h => by have : readLen out ≤ L := h; omega
  cases cs with
  | discrepant Wt => exact (unitMeasured_leaves _ _ _ _ _ _).mono h3
  | equal S =>
      refine (hF _ _ _ _ _ _ _ _).map fun x hx => ?_
      rcases x with out | ⟨g, obs, M'⟩
      · exact hexit out hx
      · exact Nat.zero_le _
  | nullReserve S _ _ _ =>
      refine (hF _ _ _ _ _ _ _ _).map fun x hx => ?_
      rcases x with out | ⟨g, obs, M'⟩
      · exact hexit out hx
      · show [S.C0].length ≤ L + 3
        simp
  | comparable S fgL fgR site₁ site₂ =>
      show LegalLeaves W _ (runComparable F B table M S fgL fgR site₁ site₂)
      unfold runComparable
      split_ifs
      · refine (hF _ _ _ _ _ _ _ _).bind fun x hx => ?_
        rcases x with out | ⟨g, obs, M₀⟩
        · exact .pure (hexit out hx)
        · exact (compAfterFill_leaves B S fgL fgR site₁ site₂ table _
            (by rw [graphExitUnit_readLen]; omega) g obs M₀).mono h3
      · exact .pure (by rw [graphExitUnit_readLen]; omega)
  | excessReserve S _ _ _ i₀ => exact (unitMeasured_leaves _ _ _ _ _ _).mono h3
  | fine => exact .pure (by show readLen (graphExitUnit B table P.G M) ≤ L + 3
                            rw [graphExitUnit_readLen]; omega)

end NonFineLeaves

/-- **`runNonFineCalibrated_spec` with a bound on recorded slots.** If every exit of the filler
records at most `L` slots, every outcome of the non-fine branches records at most `L + 3`. -/
theorem runNonFine_spec {n k m : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (scores : Fin k → Fin k → ℝ) (hm1 : 1 ≤ m) (hmk : m ≤ k) (r d : Fin k)
    (F : CalibratedFiller k (lastStockParams k m hm1 hmk G r d)) (L : ℕ)
    (hF : ∀ (W : Fin k → CakeValuation) (B : EntranceBank k (Fin k))
      (table : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
      (S : PreparedStock (lastStockParams k m hm1 hmk G r d)) (X R : List CakeSlot)
      (held : Fin k → List CakeSlot) (A0 : Fin k → Fin k → ℝ),
      LegalLeaves W (FillReadOK L) (F.run B table M S X R held A0))
    (st : TightState k) (hst : st.Valid V buyers G bank scores)
    (hpos : ∀ a, 0 < (V (buyers a)).val bank.toSet)
    (cs : CalibratedLastState (lastStockParams k m hm1 hmk G r d))
    (hcs : CalibratedPost (remEntrance st.remVals) (remProfile V buyers st.rem)
      (lastStockParams k m hm1 hmk G r d) cs)
    (hnf : ¬ IsFineState cs) :
    RWTree.Spec V
      (fun out => UnitLastOutcome.Valid (remProfile V buyers st.rem) id (Set.Ioc 0 1) G st.table out ∧
        LastCharge m G out ∧ readLen out ≤ L + 3)
      (C_2b F * (G.numEdges + k * m + k))
      (runNonFineCalibrated buyers st F cs) := by
  obtain ⟨-, hremv, -, -, -, hvals, -, hM, hshort, hhalf⟩ := hst
  have hk : 1 ≤ k := hm1.trans hmk
  have hrempos : ∀ a, 0 < (V (buyers a)).val st.rem.toSet := fun a => by
    have := hhalf a; have := hpos a; linarith
  have hW : ∀ a, (remProfile V buyers st.rem a).val (Set.Ioc 0 1) =
      (V (buyers a)).val st.rem.toSet := fun a => rv_unitSlot _ hremv
  have C : InnerCtx (remProfile V buyers st.rem) (remEntrance st.remVals)
      (lastStockParams k m hm1 hmk G r d).G st.table st.M :=
    { hk := hk
      hB := remEntrance_validFor hremv hvals hrempos
      hbank := rfl
      hidx := fun _ => rfl
      hM := hM
      hpos := fun a => by rw [hW]; exact hrempos a
      hshort := fun a => by rw [hW]; exact hshort a }
  have hinner := spec_leaves
    (nonFineInner_spec C (lastStockParams_compNumeric hm1 hmk G r d)
      (lastStockParams_gapδ hm1 hmk G r d) (lastStockParams_excess hm1 hmk G r d) F cs hcs hnf)
    (nonFineInner_leaves F L (hF _) (remEntrance st.remVals) st.table st.M cs)
  unfold runNonFineCalibrated
  apply relabel_spec
  refine ((TrialToolkit.TK.liftToChart_spec (fun a => V (buyers a)) st.rem st.remVals hremv hvals
    hinner).mono_post fun _ h => ⟨h.1.1, h.1.2, h.2⟩).mono_budget ?_
  unfold C_2b
  change 3 * ((F.C_fill + 20) * (G.numEdges + k * m + k)) ≤ _
  nlinarith

/-! ## Part 7: The protocol -/

/-- The reference buyer `0`. -/
def refBuyer {k : ℕ} (hk2 : 2 ≤ k) : Fin k := ⟨0, by omega⟩

/-- The minimum-degree depot of `G`. -/
noncomputable def depot {k : ℕ} (hk2 : 2 ≤ k) (G : BipOpenGraph (Fin k) (Fin k)) : Fin k :=
  minDegTitle G (refBuyer hk2)

/-- The stock parameters of a direct trial: stock size `m`, reference buyer `0`, minimum-degree
depot. -/
noncomputable abbrev directParams {k m : ℕ} (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k)) : StockParams (Fin k) (Fin k) :=
  lastStockParams k m hm1 hmk G (refBuyer hk2) (depot hk2 G)

/-- The completion step of a direct trial: the provider's filler, clamped to exits that record at
most `C_rem (k + 1)` slots. -/
noncomputable def directFiller (Fp : FillerProvider) {k m : ℕ} (hk2 : 2 ≤ k) (hm1 : 1 ≤ m)
    (hmk : m ≤ k) (G : BipOpenGraph (Fin k) (Fin k)) :
    CalibratedFiller k (directParams hk2 hm1 hmk G) :=
  clampFiller (Fp.filler hk2 hm1 hmk G (refBuyer hk2) (depot hk2 G) (minDegTitle_spec G _))
    (Fp.C_rem * (k + 1)) (Fp.exit_readLen hk2 hm1 hmk G _ _ (minDegTitle_spec G _))

open scoped Classical in
/-- Dispatch the Section F.4 state: the fine runner for a fine state, and the non-fine branches of
`OracleLastStep2b` with the clamped filler otherwise. -/
noncomputable def runBranch (Fp : FillerProvider) (R : FineRunner) {n k m : ℕ} (hk2 : 2 ≤ k)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k))
    (st : TightState k) (cs : CalibratedLastState (directParams hk2 hm1 hmk G)) :
    RWTree n (UnitLastOutcome k) :=
  if IsFineState cs then R.run hk2 hm1 hmk buyers G (refBuyer hk2) (depot hk2 G) st cs
  else runNonFineCalibrated buyers st (directFiller Fp hk2 hm1 hmk G) cs

/-- After the preparation: an exit is returned as it is, and a prepared state runs its branch and
is lifted to the original bank (`liftUnitOutcome` records the tail or the unspent bank and already
prepends the pre-grants of the tightened state). -/
noncomputable def afterPrep (Fp : FillerProvider) (R : FineRunner) {n k m : ℕ} (hk2 : 2 ≤ k)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) :
    LastPrepResult (directParams hk2 hm1 hmk G) → RWTree n (TrialOutcome k)
  | .exit out => .pure out
  | .ready st cs => (runBranch Fp R hk2 hm1 hmk buyers G st cs).bind (liftUnitOutcome buyers st)

/-- The batch threshold `c_sp m_H` of the pruning payment, so that a pruning continuation is a
large sparse batch. -/
noncomputable def batchThr (K : ℕ) : ℝ :=
  TK.c_sp_trial * (GlobalComplexity.stockM K (GlobalComplexity.levelsH K) : ℝ)

/-- **The direct sparse trial** (Lemma C.5 at `j₀ = H + 1`, stock size `m_H`). The cheap exits and
the stock preparation of `OracleLastStep1.runLastPrep` (which already tightens the entrance
shortfall), then the branch, then the lift to the original bank. Outside a large phase there is
nothing to run, and the tree returns a placeholder that the specification never reaches. -/
noncomputable def runDirect (Fp : FillerProvider) (R : FineRunner) {n K k : ℕ}
    (buyers : Fin k ↪ Fin n) (_inPB _inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k))
    (bank : Chart) (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k) :
    RWTree n (TrialOutcome k) :=
  if h : 2 ≤ k ∧ 1 ≤ GlobalComplexity.stockM K (GlobalComplexity.levelsH K) ∧
      GlobalComplexity.stockM K (GlobalComplexity.levelsH K) ≤ k then
    (runLastPrep bank bankVals buyers G scores M₀ (refBuyer h.1) (batchThr K)
      (directParams h.1 h.2.1 h.2.2 G)).bind (afterPrep Fp R h.1 h.2.1 h.2.2 buyers G)
  else .pure (.completion (fun _ => bank) (Equiv.refl _))

/-! ## Part 8: Specification -/

/-- The constant in front of `|G| + k m + k` for either branch. -/
def branchConst (Fp : FillerProvider) (R : FineRunner) : ℕ := 3 * Fp.C_fill + 60 + R.C_fine

/-- The constant in front of `|G| + k m + k` for a whole run, before the lift reads the slots. -/
def dirConst (Fp : FillerProvider) (R : FineRunner) : ℕ := branchConst Fp R + 12100

/-- The constant in front of `k + 1` in the number of recorded slots. -/
def remConst (Fp : FillerProvider) (R : FineRunner) : ℕ := Fp.C_rem + R.C_rem_fine + 3

/-- The trial weight constant of a direct sparse trial. -/
noncomputable def directCw (Fp : FillerProvider) (R : FineRunner) : ℝ :=
  ((503 * dirConst Fp R + 4 * remConst Fp R : ℕ) : ℝ)

lemma directCw_pos (Fp : FillerProvider) (R : FineRunner) : 0 < directCw Fp R := by
  unfold directCw dirConst
  exact_mod_cast (by omega : 0 < 503 * (branchConst Fp R + 12100) + 4 * remConst Fp R)

/-- The branch returns a valid unit outcome on the remaining chart, charged by `LastCharge` and
recording at most `remConst (k + 1)` slots. -/
theorem runBranch_spec (Fp : FillerProvider) (R : FineRunner) {n k m : ℕ}
    (V : Fin n → CakeValuation) (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (buyers : Fin k ↪ Fin n) (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
    (scores : Fin k → Fin k → ℝ) (hG : G.IsElementary) (st : TightState k)
    (hst : st.Valid V buyers G bank scores) (hpos : ∀ a, 0 < (V (buyers a)).val bank.toSet)
    (cs : CalibratedLastState (directParams hk2 hm1 hmk G))
    (hcs : CalibratedPost (remEntrance st.remVals) (remProfile V buyers st.rem)
      (directParams hk2 hm1 hmk G) cs) :
    RWTree.Spec V
      (fun out => UnitLastOutcome.Valid (remProfile V buyers st.rem) id (Set.Ioc 0 1) G st.table out ∧
        LastCharge m G out ∧ readLen out ≤ remConst Fp R * (k + 1))
      (branchConst Fp R * (G.numEdges + k * m + k)) (runBranch Fp R hk2 hm1 hmk buyers G st cs) := by
  classical
  have hd := minDegTitle_spec G (refBuyer hk2)
  unfold runBranch
  by_cases hf : IsFineState cs
  · rw [ite_eq_left hf]
    refine ((R.spec V hk2 hm1 hmk buyers G bank scores _ _ hd hG st hst hpos cs hcs hf).mono_post
      fun out h => ⟨h.1, h.2.1, h.2.2.trans ?_⟩).mono_budget ?_
    · unfold branchConst
      exact Nat.mul_le_mul_right _ (by omega)
    · unfold remConst
      exact Nat.mul_le_mul_right _ (by omega)
  · rw [ite_eq_right hf]
    have h := runNonFine_spec V buyers G bank scores hm1 hmk (refBuyer hk2) (depot hk2 G)
      (directFiller Fp hk2 hm1 hmk G) (Fp.C_rem * (k + 1)) (clampFiller_leaves _ _ _) st hst hpos
      cs hcs hf
    refine (h.mono_post fun out h => ⟨h.1, h.2.1, h.2.2.trans ?_⟩).mono_budget ?_
    · have hC := Fp.C_fill_le hk2 hm1 hmk G (refBuyer hk2) (depot hk2 G) hd
      change (3 * (Fp.filler hk2 hm1 hmk G (refBuyer hk2) (depot hk2 G) hd).C_fill + 60) *
        (G.numEdges + k * m + k) ≤ _
      unfold branchConst
      exact Nat.mul_le_mul_right _ (by omega)
    · unfold remConst
      nlinarith

/-- The charge of an exit of the preparation: a pruning continuation deletes at least `c_sp m_H`
incidences, a large sparse batch at level `H + 1`. -/
lemma charge_of_exit {C_w : ℝ} (hCw0 : 0 ≤ C_w) {q_small : ℕ} {n K k : ℕ}
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {inPB inPT : Fin k ↪ Fin K}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart} {scores : Fin k → Fin k → ℝ}
    (hK : K_0_cutoff TK.C_star_trial ≤ K)
    (hsp : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    {out : TrialOutcome k} {mt : ℕ}
    (hsem : OutcomeSem TK.c_r_trial TK.c_gap_trial TK.C_ref_trial 10 V buyers G bank scores out)
    (hext : ContExtra (batchThr K) G out)
    (hmt : (mt : ℝ) ≤ GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1)) :
    OutcomeCharge TK.C_star_trial C_w TK.c_ord_trial TK.c_sp_trial q_small inPB inPT G out mt := by
  have hnot : ¬ K < K_0_cutoff TK.C_star_trial := not_lt.mpr hK
  have h1 : (mt : ℝ) ≤ GlobalComplexity.trialW C_w K 1 :=
    hmt.trans (GlobalComplexity.trialW_le_trialW_one hCw0 K _)
  cases out with
  | completion => exact ⟨fun h => absurd h hnot, fun _ => h1⟩
  | continuation grants tail tailVals G' newScores M' =>
      obtain ⟨-, -, -, -, -, -, -, -, hsub, -⟩ := hsem
      exact ⟨fun h => absurd h hnot, fun _ =>
        ⟨_, hmt, chain_of_sparseLargeBatch inPB inPT hsub hsp hext⟩⟩
  | division => exact ⟨fun h => absurd h hnot, fun _ => h1⟩

/-- The charge of a lifted unit outcome after `mt ≤ A + 2 k · readLen u` queries: a completion
or a division is charged to `w_1`, and a continuation (which records one slot) to the leaf at
level `H + 1` given by `lastCharge_to_phaseProgressChain`. -/
lemma charge_of_unit {C_w : ℝ} {q_small : ℕ} {n K k : ℕ}
    {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {inPB inPT : Fin k ↪ Fin K}
    {G : BipOpenGraph (Fin k) (Fin k)} {bank : Chart} {scores : Fin k → Fin k → ℝ}
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k) (hkK : k ≤ K)
    (hsp : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    {A Lr mt : ℕ}
    (hA1 : ((A + 2 * k : ℕ) : ℝ) ≤ GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1))
    (hA2 : ((A + 2 * k * Lr : ℕ) : ℝ) ≤ GlobalComplexity.trialW C_w K 1)
    {u : UnitLastOutcome k} {out : TrialOutcome k}
    (hsem : OutcomeSem TK.c_r_trial TK.c_gap_trial TK.C_ref_trial 10 V buyers G bank scores out)
    (hshape : SameShape u out)
    (hch : LastCharge (GlobalComplexity.stockM K (GlobalComplexity.levelsH K)) G u)
    (hlen : readLen u ≤ Lr) (hmt : mt ≤ A + 2 * k * readLen u) :
    OutcomeCharge TK.C_star_trial C_w TK.c_ord_trial TK.c_sp_trial q_small inPB inPT G out mt := by
  have hnot : ¬ K < K_0_cutoff TK.C_star_trial := not_lt.mpr hK
  have hdiv : mt ≤ A + 2 * k * Lr := hmt.trans (by gcongr)
  have h1 : (mt : ℝ) ≤ GlobalComplexity.trialW C_w K 1 :=
    (Nat.cast_le.mpr hdiv).trans hA2
  cases u with
  | completion =>
      cases out with
      | completion => exact ⟨fun h => absurd h hnot, fun _ => h1⟩
      | continuation => exact absurd hshape id
      | division => exact absurd hshape id
  | continuation g tail tv G' ns M' =>
      cases out with
      | completion => exact absurd hshape id
      | continuation grants tail' tailVals G₂ newScores M₂ =>
          obtain ⟨rfl, -, -⟩ := hshape
          obtain ⟨-, -, -, -, -, -, -, -, hsub, hlt, -⟩ := hsem
          have hc : mt ≤ A + 2 * k := by
            have : readLen (UnitLastOutcome.continuation g tail tv G' ns M') = 1 := rfl
            rw [this, Nat.mul_one] at hmt; exact hmt
          exact ⟨fun h => absurd h hnot, fun _ => ⟨_, (Nat.cast_le.mpr hc).trans hA1,
            lastCharge_to_phaseProgressChain inPB inPT hK hK2 hkK hsp hsub hlt hch⟩⟩
      | division => exact absurd hshape id
  | division =>
      cases out with
      | completion => exact absurd hshape id
      | continuation => exact absurd hshape id
      | division => exact ⟨fun h => absurd h hnot, fun _ => h1⟩

/-- **Specification of the direct sparse trial.** In a large phase with a sparse entrance, every
run returns a valid trial outcome with the trial constants, charged with any
`C_w ≥ directCw Fp R`. -/
theorem runDirect_spec (Fp : FillerProvider) (R : FineRunner) {C_w : ℝ}
    (hCw : directCw Fp R ≤ C_w) (q_small : ℕ) {n K k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K) (G : BipOpenGraph (Fin k) (Fin k))
    (bank : Chart) (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ) (M₀ : Fin k ≃ Fin k)
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2 : K < 2 * k) (hkK : k ≤ K)
    (hsp : (G.numEdges : ℝ) ≤ 500 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K))
    (hE : OracleDenseLoop.TrialEntrance V buyers G bank bankVals scores M₀) :
    SpecDep V (OracleDenseLoop.TrialValid C_w q_small V buyers inPB inPT G bank scores)
      (runDirect Fp R buyers inPB inPT G bank bankVals scores M₀) := by
  obtain ⟨hm1, hmk⟩ := stockM_bounds hK hK2 hkK
  have hk2 := two_le_k hK hK2
  have h : 2 ≤ k ∧ 1 ≤ GlobalComplexity.stockM K (GlobalComplexity.levelsH K) ∧
      GlobalComplexity.stockM K (GlobalComplexity.levelsH K) ≤ k := ⟨hk2, hm1, hmk⟩
  unfold runDirect
  rw [dite_eq_left h]
  obtain ⟨hbank, hbvals, hpos, hG, hM₀, hshort⟩ := hE
  obtain ⟨hb1, hb2⟩ := directSparse_queries_le_trialW (C_const := dirConst Fp R)
    (C_rem := remConst Fp R) hK hkK hsp hCw
  set m := GlobalComplexity.stockM K (GlobalComplexity.levelsH K) with hm
  set P := directParams h.1 h.2.1 h.2.2 G with hP
  have hCw0 : 0 ≤ C_w := (directCw_pos Fp R).le.trans hCw
  -- the budgets
  set s := G.numEdges + k * m + k with hs
  set A := step1Bound k G.numEdges + calibratedBound P + branchConst Fp R * s with hA
  have hcal : calibratedBound P ≤ 12015 * (k * m) + 36 * G.numEdges :=
    calibratedBound_le_of_minDegree P (minDegTitle_spec G _)
  have hAs : A + 2 * k ≤ dirConst Fp R * s := by
    rw [hA]
    unfold dirConst step1Bound
    rw [add_mul, hs]
    have : 1 ≤ k := by omega
    omega
  have hA1 : ((A + 2 * k : ℕ) : ℝ) ≤
      GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1) :=
    (Nat.cast_le.mpr hAs).trans hb1
  have hA2 : ((A + 2 * k * (remConst Fp R * (k + 1)) : ℕ) : ℝ) ≤
      GlobalComplexity.trialW C_w K 1 :=
    (Nat.cast_le.mpr (by omega)).trans hb2
  -- the preparation
  have hprep := SpecDep.of_spec (runLastPrep_spec V bank bankVals buyers G scores M₀
    (refBuyer h.1) (batchThr K) P (by omega) hbank hbvals hpos hM₀ hshort)
  refine hprep.bind fun res m₁ ⟨hres, hm₁⟩ => ?_
  cases res with
  | exit out =>
      refine .pure ?_
      rw [Nat.add_zero]
      refine valid_of_outcomeSem hres.1 (charge_of_exit hCw0 hK hsp hres.1 hres.2 ?_)
      exact (Nat.cast_le.mpr (by omega : m₁ ≤ A + 2 * k)).trans hA1
  | ready st cs =>
      obtain ⟨hst, -, hcs⟩ := hres
      dsimp only [afterPrep]
      refine (SpecDep.of_spec (runBranch_spec Fp R V h.1 h.2.1 h.2.2 buyers G bank scores hG st
        hst hpos cs hcs)).bind fun u m₂ ⟨⟨hu, hch, hlen⟩, hm₂⟩ => ?_
      refine (SpecDep.of_spec (liftUnitOutcome_spec V buyers G bank scores st hst u hu)).mono
        fun out m₃ ⟨⟨hsem, hshape⟩, hm₃⟩ => ?_
      refine valid_of_outcomeSem hsem (charge_of_unit hK hK2 hkK hsp hA1 hA2 hsem hshape hch hlen ?_)
      have hm₂' : m₂ ≤ branchConst Fp R * s := hm₂
      calc m₁ + (m₂ + m₃) ≤ (step1Bound k G.numEdges + calibratedBound P) +
            (branchConst Fp R * s + 2 * k * readLen u) :=
            Nat.add_le_add hm₁ (Nat.add_le_add hm₂' hm₃)
        _ = A + 2 * k * readLen u := by rw [hA]; ring

/-- **The direct sparse trial runner** (`OracleDenseLoop.DirectSparseRunner`), built from a
provider of the completion step and a runner of the fine branch, with trial weight constant
`directCw Fp R`. -/
noncomputable def mkDirectSparseRunner (Fp : FillerProvider) (R : FineRunner) :
    OracleDenseLoop.DirectSparseRunner where
  C_w_ds := directCw Fp R
  C_w_ds_pos := directCw_pos Fp R
  run := runDirect Fp R
  spec := by
    intro C_w hCw q_small n K k V buyers inPB inPT G bank bankVals scores M₀ hK hK2 hkK hsp hE
    exact runDirect_spec Fp R hCw q_small V buyers inPB inPT G bank bankVals scores M₀ hK hK2 hkK
      hsp hE

end LeanCubic.UpperBound.OracleLastDirectGlue
