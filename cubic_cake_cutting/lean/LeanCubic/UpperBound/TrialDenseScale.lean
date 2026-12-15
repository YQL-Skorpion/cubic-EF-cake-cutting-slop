import LeanCubic.UpperBound.ProtocolDriver
import LeanCubic.UpperBound.TrialToolkit

/-!
# Multi-Scale Dense-Level Trial Protocol, Section F.5 Audit/Settlement, and `GenuineTrialOracle`

This file implements and verifies:
1. **`TrialProgressTree → PhaseProgressChain` Charging Bridge**: translates verified multi-scale
   retained-list progress trees (`TrialToolkit.TrialProgressTree`) into linear phase progress
   chains (`PhaseProgressChain`) with `GlobalComplexity.trialW C_w K j ≤ totalCharge`.
2. **Logical-Atom Lifting Lemma (`C_atom = 10`)**: proves that lifting any family of step functions
   from a `[0, 1]` chart `C_unit` onto `TrialToolkit.TK.restrictChart bank C_unit` creates at most
   `max 1 C_unit.segs.length` logical atoms, independent of `bank.segs.length`.
3. **Entrance Shortfall Tightener**: tightens root entrance row shortfalls from
   `tauParam k = (1000 * k)^{-12}` to `tau_0_tol TK.T_trial k = (1000 * k)^{-35}` in at most
   `9 * G.numEdges` queries (or returns an immediate unspent-account division).
4. **Dense-Scale (`1 ≤ j ≤ H`) Protocol & Section F.5 Stopping-Time Audit/Settlement**: implements
   backward structural recursion over `fuel = H + 1 - j` for dense scales `1 ≤ j ≤ H` together with
   clean callback interfaces `SmallSubtreeOracle` (`K < K_0_cutoff TK.C_star_trial`) and
   `EnclosedLastScaleOracle` (`j = H + 1`).
5. **Master Assembler `buildGenuineTrialOracle`**: packages the complete `GenuineTrialOracle` with
   `C_star = TK.C_star_trial`, `c_ord = TK.c_ord_trial`, `c_sp = TK.c_sp_trial`, `c_r = 84`,
   `c_gap = 19000`, `C_ref = 4`, and `C_atom = 10`.
-/

namespace LeanCubic.UpperBound

open Classical MeasureTheory
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.TrialToolkit.TK

noncomputable section

/-! ## Part 1: `RWTree` Buyer Reindexing, Chart-Value Lifting, Logical-Atom Bound, and `H_levels` -/

/-- Reindex an `RWTree k α` on active buyers `Fin k` into `RWTree n α` along `buyers : Fin k ↪ Fin n`,
preserving the exact query count on every execution branch. -/
def reindexRW {k n : ℕ} {α : Type} (buyers : Fin k ↪ Fin n) :
    RWTree k α → RWTree n α
  | .pure x => .pure x
  | .eval a lo hi next => .eval (buyers a) lo hi (fun v => reindexRW buyers (next v))
  | .cut a lo t next => .cut (buyers a) lo t (fun x => reindexRW buyers (next x))

lemma reindexRW_specDep {k n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    (buyers : Fin k ↪ Fin n)
    {post : α → ℕ → Prop} {t : RWTree k α}
    (hs : SpecDep (fun a => V (buyers a)) post t) :
    SpecDep V post (reindexRW buyers t) := by
  induction hs with
  | pure hp => exact .pure hp
  | eval ha0 hab hb1 _ ih => exact .eval ha0 hab hb1 ih
  | cut ha0 ha1 ht0 ht1 _ ih => exact .cut ha0 ha1 ht0 ht1 ih

lemma reindexRW_spec {k n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    (buyers : Fin k ↪ Fin n)
    {P : α → Prop} {q : ℕ} {t : RWTree k α}
    (hs : RWTree.Spec (fun a => V (buyers a)) P q t) :
    RWTree.Spec V P q (reindexRW buyers t) := by
  induction hs with
  | pure hp => exact .pure hp
  | eval ha0 hab hb1 _ ih => exact .eval ha0 hab hb1 ih
  | cut ha0 ha1 ht0 ht1 _ ih => exact .cut ha0 ha1 ht0 ht1 ih

lemma rwSpec_map {n : ℕ} {V : Fin n → CakeValuation} {α β : Type}
    {P : α → Prop} {Q : β → Prop} {q : ℕ} {t : RWTree n α} {f : α → β}
    (hs : RWTree.Spec V P q t) (hf : ∀ x, P x → Q (f x)) :
    RWTree.Spec V Q q (t.map f) := by
  have h := hs.bind (q₂ := 0) (t₂ := fun x => .pure (f x)) fun x hx => .pure (hf x hx)
  simpa [RWTree.map] using h

/-- Dependent `SpecDep` version of `TrialToolkit.TK.liftToChart_spec`: any unit-interval `RWTree k α`
verified against `fun a => restrictValuation (V_act a) bank` lifts onto `bank` multiplying the
branch-dependent query count by at most `3`, independent of `bank.segs.length`. -/
theorem liftToChart_specDep {k : ℕ} (V_act : Fin k → CakeValuation)
    (bank : Chart) (bvals : Fin k → List ℝ)
    (hbank : bank.Valid)
    (hbvals : ∀ a : Fin k, bvals a = bank.segs.map (fun s => (V_act a).val (Set.Icc s.a s.b)))
    {α : Type} {post : α → ℕ → Prop} {t : RWTree k α}
    (hs : SpecDep (fun a => restrictValuation (V_act a) bank) post t) :
    SpecDep V_act (fun x m => ∃ m₀ : ℕ, m ≤ 3 * m₀ ∧ post x m₀) (liftToChart bank bvals t) := by
  induction hs with
  | @pure post' x hp =>
      dsimp [liftToChart]
      exact .pure ⟨0, Nat.zero_le _, hp⟩
  | @eval post' a lo hi next hlo0 hlohi hhi1 _ ih =>
      dsimp [liftToChart]
      have hev := SpecDep.of_spec
        (evalChartInterval_spec V_act bank ⟨lo, hi, true⟩ a (bvals a) hbank (hbvals a))
      refine hev.bind fun v m₁ ⟨hv, hm₁⟩ => ?_
      have hbox : (⟨lo, hi, true⟩ : ChartSeg).toSet = Set.Icc lo hi := by
        simp [ChartSeg.toSet]
      have hv' : v = (restrictValuation (V_act a) bank).val (Set.Icc lo hi) := by
        rw [hv, ← restrictValuation_val_seg (V_act a) bank ⟨lo, hi, true⟩, hbox]
      rw [hv']
      refine ih.mono fun x m₂ ⟨m₀, hm₂, hpost⟩ => ?_
      exact ⟨m₀ + 1, by omega, hpost⟩
  | @cut post' a lo t_val next hlo0 hlo1 ht0 ht1 _ ih =>
      dsimp [liftToChart]
      have hcut := SpecDep.of_spec
        (cutChartIntervalPoint_spec V_act bank lo a (bvals a) t_val hbank hlo0 hlo1
          (hbvals a) ht0 ht1)
      refine hcut.bind fun x m₁ ⟨⟨hlox, hx1, hval⟩, hm₁⟩ => ?_
      refine (ih x hlox hx1 hval).mono fun y m₂ ⟨m₀, hm₂, hpost⟩ => ?_
      exact ⟨m₀ + 1, by omega, hpost⟩

/-- Record the exact segment-value list `(restrictChart bank C_unit).segs.map (v_a([s.a, s.b]))`
for a single buyer `a` in at most `2 * C_unit.segs.length` queries, independent of `bank.segs.length`. -/
def evalRestrictedChartSegsBuyer {k : ℕ} (bank : Chart) (bvals_a : List ℝ) (a : Fin k) :
    List ChartSeg → RWTree k (List ℝ)
  | [] => .pure []
  | box :: rest =>
      (evalChartIntervalWithSegs bank box a bvals_a).bind fun (_, subVals) =>
        (evalRestrictedChartSegsBuyer bank bvals_a a rest).map fun restVals =>
          subVals ++ restVals

lemma evalRestrictedChartSegsBuyer_spec {k : ℕ} (V_act : Fin k → CakeValuation)
    (bank : Chart) (hbank : bank.Valid)
    (bvals_a : List ℝ) (a : Fin k)
    (hbvals : bvals_a = bank.segs.map (fun s => (V_act a).val (Set.Icc s.a s.b))) :
    ∀ (boxes : List ChartSeg),
      RWTree.Spec V_act
        (fun res =>
          res = (boxes.flatMap fun box => (bank.restrict box).segs).map
            (fun s' => (V_act a).val (Set.Icc s'.a s'.b)))
        (2 * boxes.length)
        (evalRestrictedChartSegsBuyer bank bvals_a a boxes)
  | [] => by
      dsimp [evalRestrictedChartSegsBuyer]
      exact .pure rfl
  | box :: rest => by
      dsimp [evalRestrictedChartSegsBuyer]
      have hbud : 2 + 2 * rest.length ≤ 2 * (rest.length + 1) := by omega
      refine ((evalChartIntervalWithSegs_spec V_act bank box a bvals_a hbank hbvals).bind
        ?_).mono_budget hbud
      rintro ⟨_, subVals⟩ ⟨_, hsub⟩
      dsimp only at hsub ⊢
      refine rwSpec_map
        (evalRestrictedChartSegsBuyer_spec V_act bank hbank bvals_a a hbvals rest) ?_
      intro restVals hrest
      have hrest_valid : (bank.restrict box).Valid := bank.restrict_valid hbank box
      have hsub_icc :
          subVals = (bank.restrict box).segs.map (fun s' => (V_act a).val (Set.Icc s'.a s'.b)) := by
        rw [hsub]
        refine List.map_congr_left fun s' hs' => ?_
        exact s'.val_toSet (V_act a) (hrest_valid.1 s' hs').2.1
      rw [List.flatMap_cons, List.map_append, hsub_icc, hrest]

/-- Record `(restrictChart bank C_unit).segs.map (fun s => (V_act a).val (Set.Icc s.a s.b))` for
all active buyers `a : Fin k` in at most `2 * k * C_unit.segs.length` queries. -/
def evalRestrictedChartVals {k : ℕ} (bank C_unit : Chart) (bvals : Fin k → List ℝ) :
    RWTree k (Fin k → List ℝ) :=
  seqFinDep (fun a : Fin k => evalRestrictedChartSegsBuyer bank (bvals a) a C_unit.segs)

theorem evalRestrictedChartVals_spec {k : ℕ} (V_act : Fin k → CakeValuation)
    (bank C_unit : Chart) (bvals : Fin k → List ℝ)
    (hbank : bank.Valid)
    (hbvals : ∀ a : Fin k, bvals a = bank.segs.map (fun s => (V_act a).val (Set.Icc s.a s.b))) :
    RWTree.Spec V_act
      (fun rvals =>
        ∀ a : Fin k,
          rvals a = (restrictChart bank C_unit).segs.map
            (fun s => (V_act a).val (Set.Icc s.a s.b)))
      (2 * k * C_unit.segs.length)
      (evalRestrictedChartVals bank C_unit bvals) := by
  unfold evalRestrictedChartVals
  have hdep := seqFinDep_specDep (V := V_act)
    (post := fun a res q =>
      (res = (restrictChart bank C_unit).segs.map (fun s => (V_act a).val (Set.Icc s.a s.b))) ∧
      q ≤ 2 * C_unit.segs.length)
    (fun a => SpecDep.of_spec
      (evalRestrictedChartSegsBuyer_spec V_act bank hbank (bvals a) a (hbvals a) C_unit.segs))
  refine hdep.to_spec ?_
  rintro rvals q ⟨qs, rfl, hqs⟩
  refine ⟨fun a => (hqs a).1, ?_⟩
  calc ∑ a : Fin k, qs a
      ≤ ∑ _a : Fin k, (2 * C_unit.segs.length) := Finset.sum_le_sum fun a _ => (hqs a).2
    _ = k * (2 * C_unit.segs.length) := by simp
    _ = 2 * k * C_unit.segs.length := by ring

/-! ### Component 2: Logical-Atom Lifting Lemma (`C_atom = 10`) -/

/-- Map each subsegment index of `segs.flatMap (fun s => (bank.restrict s).segs)` to its originating
block index in `Fin segs.length`. -/
def liftBlockIdx (bank : Chart) :
    ∀ (segs : List ChartSeg),
      Fin (segs.flatMap fun s => (bank.restrict s).segs).length → Fin segs.length
  | [], idx => Fin.elim0 idx
  | s :: ss, idx =>
      if _hlt : idx.1 < (bank.restrict s).segs.length then
        ⟨0, Nat.zero_lt_succ _⟩
      else
        (liftBlockIdx bank ss
          ⟨idx.1 - (bank.restrict s).segs.length, by
            have h2 := idx.2
            simp only [List.flatMap_cons, List.length_append] at h2
            omega⟩).succ

lemma liftBlockIdx_mono (bank : Chart) :
    ∀ (segs : List ChartSeg)
      (i j : Fin (segs.flatMap fun s => (bank.restrict s).segs).length),
      i.1 ≤ j.1 → (liftBlockIdx bank segs i).1 ≤ (liftBlockIdx bank segs j).1
  | [], i, _, _ => Fin.elim0 i
  | s :: ss, i, j, hij => by
      dsimp [liftBlockIdx]
      split_ifs with hi hj hj
      · exact le_rfl
      · exact Nat.zero_le _
      · omega
      · simp only [Fin.val_succ]
        have hsub : i.1 - (bank.restrict s).segs.length ≤ j.1 - (bank.restrict s).segs.length :=
          Nat.sub_le_sub_right hij _
        exact Nat.succ_le_succ (liftBlockIdx_mono bank ss _ _ hsub)

lemma liftStepWeights_get_eq_block (bank : Chart) (segs : List ChartSeg)
    (g : Fin segs.length → ℝ)
    (idx : Fin (segs.flatMap fun s => (bank.restrict s).segs).length) :
    (liftStepWeights bank segs g).get
      (idx.cast (liftStepWeights_length bank segs g).symm) =
    g (liftBlockIdx bank segs idx) := by
  suffices h : ∀ (ss : List ChartSeg) (g' : Fin ss.length → ℝ) (k : ℕ)
      (hk1 : k < (liftStepWeights bank ss g').length)
      (hk2 : k < (ss.flatMap fun s => (bank.restrict s).segs).length),
      (liftStepWeights bank ss g')[k]'hk1 = g' (liftBlockIdx bank ss ⟨k, hk2⟩) by
    simpa [List.get_eq_getElem] using h segs g idx.1 _ idx.2
  intro ss
  induction ss with
  | nil => intro _ _ hk; simp [liftStepWeights] at hk
  | cons s rest ih =>
      intro g' k hk1 hk2
      dsimp only [liftStepWeights, liftBlockIdx] at hk1 ⊢
      set m := (bank.restrict s).segs.length
      by_cases hlt : k < m
      · simp only [show k < (bank.restrict s).segs.length from hlt, ↓reduceDIte]
        rw [List.getElem_append_left (by simpa [m] using hlt)]
        simp
      · simp only [show ¬ k < (bank.restrict s).segs.length from hlt, ↓reduceDIte]
        have hge : m ≤ k := le_of_not_gt hlt
        rw [List.getElem_append_right (by simpa [m] using hge)]
        simp only [List.length_replicate]
        exact ih (fun r => g' r.succ) (k - m) _ _

lemma liftStepFn_eq_block (bank C_unit : Chart) (g : StepFn C_unit)
    (idx : Fin (restrictChart bank C_unit).segs.length) :
    liftStepFn bank C_unit g idx = g (liftBlockIdx bank C_unit.segs idx) :=
  liftStepWeights_get_eq_block bank C_unit.segs g idx

/-- **Component 2 (Logical-Atom Lifting Lemma)**:
Lifting any family of step functions `f : Fin m → StepFn C_unit` from a `[0, 1]` chart `C_unit`
onto `restrictChart bank C_unit` produces at most `max 1 C_unit.segs.length` logical atoms,
completely independent of `bank.segs.length`. -/
theorem numLogicalAtoms_restrictChart_liftStepFn {m : ℕ}
    (bank C_unit : Chart) (f : Fin m → StepFn C_unit) :
    numLogicalAtoms (restrictChart bank C_unit)
      (fun c => liftStepFn bank C_unit (f c)) ≤ max 1 C_unit.segs.length := by
  unfold numLogicalAtoms
  let N := (restrictChart bank C_unit).segs.length
  have hN_eq : N = (C_unit.segs.flatMap fun s => (bank.restrict s).segs).length := rfl
  let transSet : Finset (Fin (N - 1)) :=
    Finset.univ.filter fun i : Fin (N - 1) =>
      ∃ c : Fin m,
        liftStepFn bank C_unit (f c) ⟨i.1, by omega⟩ ≠
          liftStepFn bank C_unit (f c) ⟨i.1 + 1, by omega⟩
  by_cases hC : C_unit.segs.length ≤ 1
  · have hemp : transSet = ∅ := by
      ext i
      simp only [transSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists]
      intro c hne
      apply hne
      rw [liftStepFn_eq_block, liftStepFn_eq_block]
      congr 1
      ext
      have h1 := (liftBlockIdx bank C_unit.segs ⟨i.1, by omega⟩).2
      have h2 := (liftBlockIdx bank C_unit.segs ⟨i.1 + 1, by omega⟩).2
      omega
    change 1 + transSet.card ≤ max 1 C_unit.segs.length
    rw [hemp, Finset.card_empty]
    omega
  · -- Map each transition index `i` to `(liftBlockIdx ⟨i⟩).1 < C_unit.segs.length - 1`.
    have hlt_block : ∀ i ∈ transSet,
        (liftBlockIdx bank C_unit.segs ⟨i.1, by omega⟩).1 <
          (liftBlockIdx bank C_unit.segs ⟨i.1 + 1, by omega⟩).1 := by
      intro i hi
      simp only [transSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨c, hne⟩
      rw [liftStepFn_eq_block, liftStepFn_eq_block] at hne
      have hle := liftBlockIdx_mono bank C_unit.segs
        ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Nat.le_succ _)
      have hval_ne :
          (liftBlockIdx bank C_unit.segs ⟨i.1, by omega⟩).1 ≠
            (liftBlockIdx bank C_unit.segs ⟨i.1 + 1, by omega⟩).1 :=
        fun heq => hne (congrArg (f c) (Fin.ext heq))
      omega
    let φ : Fin (N - 1) → ℕ := fun i =>
      (liftBlockIdx bank C_unit.segs ⟨i.1, by omega⟩).1
    have hmaps : Set.MapsTo φ (transSet : Set (Fin (N - 1)))
        (Finset.range (C_unit.segs.length - 1) : Set ℕ) := by
      intro i hi
      rw [Finset.mem_coe] at hi ⊢
      rw [Finset.mem_range]
      have hlt := hlt_block i hi
      have h2 := (liftBlockIdx bank C_unit.segs ⟨i.1 + 1, by omega⟩).2
      dsimp [φ]
      omega
    have hinj : Set.InjOn φ (transSet : Set (Fin (N - 1))) := by
      intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_coe] at hi₁ hi₂
      rcases lt_trichotomy i₁.1 i₂.1 with hlt | hval_eq | hgt
      · have h1 := hlt_block i₁ hi₁
        have h2 := liftBlockIdx_mono bank C_unit.segs
          ⟨i₁.1 + 1, by omega⟩ ⟨i₂.1, by omega⟩ (show i₁.1 + 1 ≤ i₂.1 by omega)
        dsimp [φ] at heq
        omega
      · exact Fin.ext hval_eq
      · have h1 := hlt_block i₂ hi₂
        have h2 := liftBlockIdx_mono bank C_unit.segs
          ⟨i₂.1 + 1, by omega⟩ ⟨i₁.1, by omega⟩ (show i₂.1 + 1 ≤ i₁.1 by omega)
        dsimp [φ] at heq
        omega
    have hcard : transSet.card ≤ C_unit.segs.length - 1 := by
      calc transSet.card
          ≤ (Finset.range (C_unit.segs.length - 1)).card :=
            Finset.card_le_card_of_injOn φ hmaps hinj
        _ = C_unit.segs.length - 1 := Finset.card_range _
    change 1 + transSet.card ≤ max 1 C_unit.segs.length
    omega

/-- Corollary of `numLogicalAtoms_restrictChart_liftStepFn` for `.measured` division evidence,
which prepends `Q_phys = liftStepFn bank C_unit Q_unit` via `consStepFn`. -/
theorem numLogicalAtoms_restrictChart_consStepFn {k : ℕ}
    (bank C_unit : Chart) (Q_unit : StepFn C_unit) (refund_unit : Fin k → StepFn C_unit) :
    numLogicalAtoms (restrictChart bank C_unit)
      (consStepFn (liftStepFn bank C_unit Q_unit)
        (fun b => liftStepFn bank C_unit (refund_unit b))) ≤
      max 1 C_unit.segs.length := by
  have heq :
      consStepFn (liftStepFn bank C_unit Q_unit)
        (fun b => liftStepFn bank C_unit (refund_unit b)) =
      (fun c : Fin (k + 1) => liftStepFn bank C_unit (consStepFn Q_unit refund_unit c)) := by
    funext c
    refine Fin.cases ?_ ?_ c
    · rfl
    · intro _; rfl
  rw [heq]
  exact numLogicalAtoms_restrictChart_liftStepFn bank C_unit (consStepFn Q_unit refund_unit)

/-- For `2 ≤ k` and `K < 2 * k`, `H_levels K ≤ H_levels k + 1`, so `2 * (H_levels K + 1) ≤ 2 * H_levels k + 4`
(discharging `C_ref = 4` for crop refunds accumulated across `j ∈ {1, ..., H + 1}`). -/
lemma H_levels_le_succ_of_lt_two_mul {K k : ℕ} (hk : 2 ≤ k) (hK : K < 2 * k) :
    H_levels K ≤ H_levels k + 1 := by
  have hlog128_pos : 0 < Real.log 128 := Real.log_pos (by norm_num)
  by_cases hK1 : K ≤ 1
  · have hceil0 : ⌈Real.log (Real.log (2 * (K : ℝ))) / Real.log 128⌉₊ = 0 := by
      apply Nat.ceil_eq_zero.mpr
      apply div_nonpos_of_nonpos_of_nonneg _ hlog128_pos.le
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK1 with rfl | rfl
      · simp
      · simp only [Nat.cast_one, mul_one]
        apply Real.log_nonpos (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        have h2_lt : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        simpa using Real.log_le_log (by norm_num) h2_lt
    unfold H_levels
    rw [hceil0]
    have h1 : 1 ≤ max 1 ⌈Real.log (Real.log (2 * (k : ℝ))) / Real.log 128⌉₊ := le_max_left _ _
    omega
  · have hK2 : 2 ≤ K := by omega
    unfold H_levels
    have h4_le_2k : (4 : ℝ) ≤ 2 * (k : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
    have h2K_le_sq : 2 * (K : ℝ) ≤ (2 * (k : ℝ)) ^ (2 : ℕ) := by
      have h1 : (K : ℝ) ≤ 2 * (k : ℝ) - 1 := by
        have : K + 1 ≤ 2 * k := hK
        have hr : (K : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hlog2k_gt1 : 1 < Real.log (2 * (k : ℝ)) := by
      have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp1 h4_le_2k)
    have hlog2k_pos : 0 < Real.log (2 * (k : ℝ)) := lt_trans zero_lt_one hlog2k_gt1
    have hlog_le : Real.log (2 * (K : ℝ)) ≤ 2 * Real.log (2 * (k : ℝ)) := by
      have h1 := Real.log_le_log h2K_pos h2K_le_sq
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlog2K_pos : 0 < Real.log (2 * (K : ℝ)) := by
      apply Real.log_pos
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      linarith
    have hloglog_le :
        Real.log (Real.log (2 * (K : ℝ))) ≤
          Real.log 2 + Real.log (Real.log (2 * (k : ℝ))) := by
      calc Real.log (Real.log (2 * (K : ℝ)))
          ≤ Real.log (2 * Real.log (2 * (k : ℝ))) :=
            Real.log_le_log hlog2K_pos hlog_le
        _ = Real.log 2 + Real.log (Real.log (2 * (k : ℝ))) :=
            Real.log_mul (by norm_num) hlog2k_pos.ne'
    have hlog2_lt_128 : Real.log 2 < Real.log 128 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have hdiv_lt :
        Real.log (Real.log (2 * (K : ℝ))) / Real.log 128 <
          Real.log (Real.log (2 * (k : ℝ))) / Real.log 128 + 1 := by
      calc Real.log (Real.log (2 * (K : ℝ))) / Real.log 128
          ≤ (Real.log 2 + Real.log (Real.log (2 * (k : ℝ)))) / Real.log 128 :=
            div_le_div_of_nonneg_right hloglog_le hlog128_pos.le
        _ = Real.log 2 / Real.log 128 +
              Real.log (Real.log (2 * (k : ℝ))) / Real.log 128 := add_div _ _ _
        _ < 1 + Real.log (Real.log (2 * (k : ℝ))) / Real.log 128 := by
            linarith [(div_lt_one hlog128_pos).mpr hlog2_lt_128]
        _ = Real.log (Real.log (2 * (k : ℝ))) / Real.log 128 + 1 := add_comm _ _
    have hceil_le :
        ⌈Real.log (Real.log (2 * (K : ℝ))) / Real.log 128⌉₊ ≤
          ⌈Real.log (Real.log (2 * (k : ℝ))) / Real.log 128⌉₊ + 1 := by
      apply Nat.ceil_le.mpr
      push_cast
      linarith [Nat.le_ceil (Real.log (Real.log (2 * (k : ℝ))) / Real.log 128)]
    omega

/-! ## Part 2: Component 1 — `TrialProgressTree → PhaseProgressChain` Charging Bridge -/

section ProgressChainBridge

lemma one_le_levelsH (K : ℕ) : 1 ≤ GlobalComplexity.levelsH K :=
  le_max_left 1 _

lemma d_heavy_eq_cutoffD (K j : ℕ) : d_heavy K j = GlobalComplexity.cutoffD K j := rfl

lemma A_budget_eq_budgetA (K j : ℕ) : A_budget K j = GlobalComplexity.budgetA K j := rfl

lemma m_stock_eq_stockM (K j : ℕ) : m_stock K j = GlobalComplexity.stockM K j := rfl

lemma H_levels_eq_levelsH (K : ℕ) : H_levels K = GlobalComplexity.levelsH K := rfl

lemma d_heavy_min_eq_levelCutoff (K j : ℕ) :
    d_heavy K (min j (GlobalComplexity.levelsH K)) = levelCutoff K j := by
  unfold levelCutoff
  split_ifs with hj
  · rw [Nat.min_eq_left hj, d_heavy_eq_cutoffD]
  · rw [Nat.min_eq_right (le_of_not_ge hj), d_heavy_eq_cutoffD]

lemma embedToPhase_mem_edges_iff {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) (a b : Fin u) :
    (inPB a, inPT b) ∈ (embedToPhase inPB inPT G).edges ↔ (a, b) ∈ G.edges := by
  unfold embedToPhase
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨⟨a', b'⟩, hmem, hpair⟩
    have ha : inPB a' = inPB a := (Prod.mk.inj hpair).1
    have hb : inPT b' = inPT b := (Prod.mk.inj hpair).2
    rwa [← inPB.injective ha, ← inPT.injective hb]
  · intro hmem
    exact ⟨(a, b), hmem, rfl⟩

lemma embedToPhase_readers_apply {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) (b : Fin u) :
    (embedToPhase inPB inPT G).readers (inPT b) = (G.readers b).map inPB := by
  ext i
  simp only [BipOpenGraph.mem_readers, Finset.mem_map]
  constructor
  · intro he
    rcases Finset.mem_map.mp he with ⟨⟨a', b'⟩, hab', hpair⟩
    have hi : inPB a' = i := (Prod.mk.inj hpair).1
    have hb : b' = b := inPT.injective (Prod.mk.inj hpair).2
    subst hi hb
    exact ⟨a', hab', rfl⟩
  · rintro ⟨a, hab, rfl⟩
    exact (embedToPhase_mem_edges_iff inPB inPT G a b).mpr hab

lemma embedToPhase_titleDeg_apply {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) (b : Fin u) :
    (embedToPhase inPB inPT G).titleDeg (inPT b) = G.titleDeg b := by
  unfold BipOpenGraph.titleDeg
  rw [embedToPhase_readers_apply, Finset.card_map]

lemma embedToPhase_edgeWeight_apply {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) (e : Fin u × Fin u) :
    (embedToPhase inPB inPT G).edgeWeight (inPB e.1, inPT e.2) = G.edgeWeight e := by
  unfold BipOpenGraph.edgeWeight
  rw [embedToPhase_titleDeg_apply]

lemma embedToPhase_heavyDeg_apply {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) (d : ℕ) (a : Fin u) :
    GlobalComplexity.heavyDeg (embedToPhase inPB inPT G) d (inPB a) =
      GlobalComplexity.heavyDeg G d a := by
  unfold GlobalComplexity.heavyDeg GlobalComplexity.heavyNbrs
  have hmap :
      Finset.univ.filter
          (fun l : Fin K => (inPB a, l) ∈ (embedToPhase inPB inPT G).edges ∧
            d ≤ (embedToPhase inPB inPT G).titleDeg l) =
        (Finset.univ.filter (fun b : Fin u => (a, b) ∈ G.edges ∧ d ≤ G.titleDeg b)).map inPT := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨he, hdeg⟩
      rcases Finset.mem_map.mp he with ⟨⟨a', b⟩, hab, hpair⟩
      have ha : a' = a := inPB.injective (Prod.mk.inj hpair).1
      have hl : inPT b = l := (Prod.mk.inj hpair).2
      subst ha hl
      rw [embedToPhase_titleDeg_apply] at hdeg
      exact ⟨b, ⟨hab, hdeg⟩, rfl⟩
    · rintro ⟨b, ⟨hab, hdeg⟩, rfl⟩
      rw [embedToPhase_mem_edges_iff, embedToPhase_titleDeg_apply]
      exact ⟨hab, hdeg⟩
  rw [hmap, Finset.card_map]

lemma embedToPhase_heavyDeg_eq_zero_of_notMem {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) (d : ℕ) {i : Fin K} (hi : ∀ a : Fin u, inPB a ≠ i) :
    GlobalComplexity.heavyDeg (embedToPhase inPB inPT G) d i = 0 := by
  unfold GlobalComplexity.heavyDeg GlobalComplexity.heavyNbrs
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l _ ⟨he, _⟩
  rcases Finset.mem_map.mp he with ⟨⟨a, _⟩, _, hpair⟩
  exact hi a (Prod.mk.inj hpair).1

private def sumEmbed {K u : ℕ} (inPB inPT : Fin u ↪ Fin K) :
    (Fin u ⊕ Fin u) ↪ (Fin K ⊕ Fin K) where
  toFun := Sum.map inPB inPT
  inj' := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (inPB.injective (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (inPT.injective (Sum.inr.inj h))

lemma embedToPhase_heavyGraph_adj_iff {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) (x y : Fin K ⊕ Fin K) (d : ℕ) :
    (GlobalComplexity.heavyGraph (embedToPhase inPB inPT G) d).Adj x y ↔
      ∃ x₀ y₀ : Fin u ⊕ Fin u,
        sumEmbed inPB inPT x₀ = x ∧
        sumEmbed inPB inPT y₀ = y ∧
        (GlobalComplexity.heavyGraph G d).Adj x₀ y₀ := by
  cases x with
  | inl i =>
      cases y with
      | inl i' =>
          constructor
          · intro h; exact False.elim (GlobalComplexity.heavyGraph_not_adj_inl_inl h)
          · rintro ⟨x₀, y₀, hx, hy, hadj⟩
            cases x₀ with
            | inr _ => cases hx
            | inl _ =>
                cases y₀ with
                | inr _ => cases hy
                | inl _ => exact False.elim (GlobalComplexity.heavyGraph_not_adj_inl_inl hadj)
      | inr l =>
          rw [GlobalComplexity.heavyGraph_adj_inl_inr]
          constructor
          · rintro ⟨he, hdeg⟩
            rcases Finset.mem_map.mp he with ⟨⟨a, b⟩, hab, hpair⟩
            have hi : inPB a = i := (Prod.mk.inj hpair).1
            have hl : inPT b = l := (Prod.mk.inj hpair).2
            subst hi hl
            rw [embedToPhase_titleDeg_apply] at hdeg
            exact ⟨Sum.inl a, Sum.inr b, rfl, rfl,
              GlobalComplexity.heavyGraph_adj_inl_inr.mpr ⟨hab, hdeg⟩⟩
          · rintro ⟨x₀, y₀, hx, hy, hadj⟩
            cases x₀ with
            | inr _ => cases hx
            | inl a =>
                cases y₀ with
                | inl _ => cases hy
                | inr b =>
                    obtain rfl := Sum.inl.inj hx
                    obtain rfl := Sum.inr.inj hy
                    rw [GlobalComplexity.heavyGraph_adj_inl_inr] at hadj
                    rw [embedToPhase_mem_edges_iff, embedToPhase_titleDeg_apply]
                    exact hadj
  | inr l =>
      cases y with
      | inr l' =>
          constructor
          · intro h
            simp [GlobalComplexity.heavyGraph, BipOpenGraph.toSimpleGraph] at h
          · rintro ⟨x₀, y₀, hx, hy, hadj⟩
            cases x₀ with
            | inl _ => cases hx
            | inr _ =>
                cases y₀ with
                | inl _ => cases hy
                | inr _ =>
                    simp [GlobalComplexity.heavyGraph, BipOpenGraph.toSimpleGraph] at hadj
      | inl i =>
          rw [GlobalComplexity.heavyGraph_adj_inr_inl]
          constructor
          · rintro ⟨he, hdeg⟩
            rcases Finset.mem_map.mp he with ⟨⟨a, b⟩, hab, hpair⟩
            have hi : inPB a = i := (Prod.mk.inj hpair).1
            have hl : inPT b = l := (Prod.mk.inj hpair).2
            subst hi hl
            rw [embedToPhase_titleDeg_apply] at hdeg
            exact ⟨Sum.inr b, Sum.inl a, rfl, rfl,
              GlobalComplexity.heavyGraph_adj_inr_inl.mpr ⟨hab, hdeg⟩⟩
          · rintro ⟨x₀, y₀, hx, hy, hadj⟩
            cases x₀ with
            | inl _ => cases hx
            | inr b =>
                cases y₀ with
                | inr _ => cases hy
                | inl a =>
                    obtain rfl := Sum.inr.inj hx
                    obtain rfl := Sum.inl.inj hy
                    rw [GlobalComplexity.heavyGraph_adj_inr_inl] at hadj
                    rw [embedToPhase_mem_edges_iff, embedToPhase_titleDeg_apply]
                    exact hadj

lemma embedToPhase_heavyGraph_reachable_iff {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) (d : ℕ) (x₀ y₀ : Fin u ⊕ Fin u) :
    (GlobalComplexity.heavyGraph (embedToPhase inPB inPT G) d).Reachable
        (sumEmbed inPB inPT x₀) (sumEmbed inPB inPT y₀) ↔
      (GlobalComplexity.heavyGraph G d).Reachable x₀ y₀ := by
  constructor
  · rintro ⟨W⟩
    suffices hwalk : ∀ (p q : Fin K ⊕ Fin K)
        (_ : (GlobalComplexity.heavyGraph (embedToPhase inPB inPT G) d).Walk p q),
        ∀ (p₀ q₀ : Fin u ⊕ Fin u),
          sumEmbed inPB inPT p₀ = p → sumEmbed inPB inPT q₀ = q →
          (GlobalComplexity.heavyGraph G d).Reachable p₀ q₀ from
      hwalk _ _ W x₀ y₀ rfl rfl
    intro p q W'
    induction W' with
    | nil =>
        intro p₀ q₀ hp hq
        obtain rfl := (sumEmbed inPB inPT).injective (hp.trans hq.symm)
        exact SimpleGraph.Reachable.refl _
    | @cons p r q hadj _ ih =>
        intro p₀ q₀ hp hq
        obtain ⟨x₁, r₀, hx₁, hr₀, hadj₀⟩ :=
          (embedToPhase_heavyGraph_adj_iff inPB inPT G p r d).mp hadj
        obtain rfl := (sumEmbed inPB inPT).injective (hx₁.trans hp.symm)
        exact hadj₀.reachable.trans (ih r₀ q₀ hr₀ hq)
  · rintro ⟨W⟩
    induction W with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons p₀ r₀ q₀ hadj _ ih =>
        have hadj' : (GlobalComplexity.heavyGraph (embedToPhase inPB inPT G) d).Adj
            (sumEmbed inPB inPT p₀) (sumEmbed inPB inPT r₀) :=
          (embedToPhase_heavyGraph_adj_iff inPB inPT G _ _ d).mpr ⟨p₀, r₀, rfl, rfl, hadj⟩
        exact hadj'.reachable.trans ih

lemma embedToPhase_isRetainedComp_iff {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    (G : BipOpenGraph (Fin u) (Fin u)) (d θ : ℕ)
    (v₀ : Fin u ⊕ Fin u) :
    GlobalComplexity.IsRetainedComp (embedToPhase inPB inPT G) d θ (sumEmbed inPB inPT v₀) ↔
      GlobalComplexity.IsRetainedComp G d θ v₀ := by
  unfold GlobalComplexity.IsRetainedComp
  constructor
  · rintro ⟨i, hr, hlt⟩
    by_cases hi : ∃ a : Fin u, inPB a = i
    · rcases hi with ⟨a, rfl⟩
      rw [embedToPhase_heavyDeg_apply inPB inPT G d a] at hlt
      have hr' := (embedToPhase_heavyGraph_reachable_iff inPB inPT G d v₀ (Sum.inl a)).mp hr
      exact ⟨a, hr', hlt⟩
    · push Not at hi
      rw [embedToPhase_heavyDeg_eq_zero_of_notMem inPB inPT G d hi] at hlt
      omega
  · rintro ⟨a, hr, hlt⟩
    refine ⟨inPB a, ?_, ?_⟩
    · exact (embedToPhase_heavyGraph_reachable_iff inPB inPT G d v₀ (Sum.inl a)).mpr hr
    · rwa [embedToPhase_heavyDeg_apply inPB inPT G d a]

lemma heavyStructure_ne_imp_isLevelStopStep {K u : ℕ} (inPB inPT : Fin u ↪ Fin K)
    {G_pre G_post : BipOpenGraph (Fin u) (Fin u)}
    (hsub : G_post.edges ⊆ G_pre.edges)
    (j : ℕ)
    (hne : VerifiedReturns.heavyStructure G_post (d_heavy K j)
        (100 * (K : ℝ) / (T_scale j : ℝ)) ≠
      VerifiedReturns.heavyStructure G_pre (d_heavy K j)
        (100 * (K : ℝ) / (T_scale j : ℝ))) :
    IsLevelStopStep K j (embedToPhase inPB inPT G_pre) (embedToPhase inPB inPT G_post) := by
  let d := GlobalComplexity.cutoffD K j
  have hd_eq : d_heavy K j = d := rfl
  let θ_r : ℝ := 100 * (K : ℝ) / (T_scale j : ℝ)
  let hs1 := VerifiedReturns.heavyStructure G_post d θ_r
  let hs0 := VerifiedReturns.heavyStructure G_pre d θ_r
  by_cases h1 : hs1.heavy ≠ hs0.heavy
  · left
    have hsub_h : hs1.heavy ⊆ hs0.heavy := by
      intro l hl
      simp only [hs1, hs0, VerifiedReturns.heavyStructure, VerifiedReturns.heavyTitles,
        Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact le_trans hl (GlobalComplexity.titleDeg_le_of_subset hsub l)
    have hnot : ¬ hs0.heavy ⊆ hs1.heavy := fun h => h1 (Finset.Subset.antisymm hsub_h h)
    rw [Finset.not_subset] at hnot
    obtain ⟨b, hb0, hb1⟩ := hnot
    simp only [hs1, hs0, VerifiedReturns.heavyStructure, VerifiedReturns.heavyTitles,
      Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hb0 hb1
    refine ⟨inPT b, ?_, ?_⟩
    · rwa [embedToPhase_titleDeg_apply]
    · rwa [embedToPhase_titleDeg_apply]
  · push Not at h1
    by_cases h2 : hs1.comp ≠ hs0.comp
    · right; right; left
      have hnot_all : ∃ x y : Fin u ⊕ Fin u, (y ∈ hs1.comp x) ≠ (y ∈ hs0.comp x) := by
        by_contra hall
        push Not at hall
        apply h2
        funext x
        exact Set.ext fun y => eq_iff_iff.mp (hall x y)
      obtain ⟨x, y, hxy⟩ := hnot_all
      have himp : (GlobalComplexity.heavyGraph G_post d).Reachable x y →
          (GlobalComplexity.heavyGraph G_pre d).Reachable x y :=
        fun hr => hr.mono (GlobalComplexity.heavyGraph_mono hsub d)
      have h0 : (GlobalComplexity.heavyGraph G_pre d).Reachable x y := by
        by_contra hn0
        have hn1 : ¬ (GlobalComplexity.heavyGraph G_post d).Reachable x y :=
          fun hr => hn0 (himp hr)
        apply hxy
        change ((GlobalComplexity.heavyGraph G_post d).Reachable x y) =
          ((GlobalComplexity.heavyGraph G_pre d).Reachable x y)
        simp [hn1, hn0]
      have hn1 : ¬ (GlobalComplexity.heavyGraph G_post d).Reachable x y := by
        intro hr1
        apply hxy
        change ((GlobalComplexity.heavyGraph G_post d).Reachable x y) =
          ((GlobalComplexity.heavyGraph G_pre d).Reachable x y)
        simp [hr1, h0]
      refine ⟨sumEmbed inPB inPT x, sumEmbed inPB inPT y, ?_, ?_⟩
      · exact (embedToPhase_heavyGraph_reachable_iff inPB inPT G_pre d x y).mpr h0
      · change ¬ (GlobalComplexity.heavyGraph (embedToPhase inPB inPT G_post) d).Reachable _ _
        rwa [embedToPhase_heavyGraph_reachable_iff inPB inPT G_post d x y]
    · push Not at h2
      have h_ext : ∀ (a b : VerifiedReturns.HeavyStructure (Fin u) (Fin u)),
          a.heavy = b.heavy → a.comp = b.comp → a.retained = b.retained → a = b := by
        rintro ⟨_, _, _⟩ ⟨_, _, _⟩ e1 e2 e3
        simp only at e1 e2 e3
        subst e1 e2 e3
        rfl
      have h3 : hs1.retained ≠ hs0.retained := fun h3 => hne (h_ext hs1 hs0 h1 h2 h3)
      right; right; right; left
      have hnot_all : ∃ v : Fin u ⊕ Fin u, (v ∈ hs1.retained) ≠ (v ∈ hs0.retained) := by
        by_contra hall
        push Not at hall
        apply h3
        exact Set.ext fun v => eq_iff_iff.mp (hall v)
      obtain ⟨v, hv⟩ := hnot_all
      have hRet_iff : ∀ G_cur : BipOpenGraph (Fin u) (Fin u),
          VerifiedReturns.IsRetainedAt G_cur d θ_r v ↔
            GlobalComplexity.IsRetainedComp G_cur d (100 * K / GlobalComplexity.scaleT j) v := by
        intro G_cur
        unfold VerifiedReturns.IsRetainedAt GlobalComplexity.IsRetainedComp
        have hT_pos : 0 < T_scale j := T_scale_pos j
        have hTr_pos : (0 : ℝ) < (T_scale j : ℝ) := Nat.cast_pos.mpr hT_pos
        have hT_eq : GlobalComplexity.scaleT j = T_scale j := rfl
        have hG_eq : VerifiedReturns.heavyGraph G_cur d = GlobalComplexity.heavyGraph G_cur d := rfl
        have hdeg_eq : ∀ a : Fin u,
            VerifiedReturns.heavyDeg G_cur d a = GlobalComplexity.heavyDeg G_cur d a := by
          intro a
          unfold VerifiedReturns.heavyDeg GlobalComplexity.heavyDeg GlobalComplexity.heavyNbrs
          congr 1; ext l; simp [BipOpenGraph.mem_neighbors]
        constructor
        · rintro ⟨a, hr, hlt⟩
          rw [hG_eq] at hr
          rw [hdeg_eq, div_lt_iff₀ hTr_pos] at hlt
          have hnat : 100 * K < GlobalComplexity.heavyDeg G_cur d a * T_scale j := by
            exact_mod_cast hlt
          exact ⟨a, hr, hT_eq ▸ (Nat.div_lt_iff_lt_mul hT_pos).mpr hnat⟩
        · rintro ⟨a, hr, hlt⟩
          refine ⟨a, hG_eq.symm ▸ hr, ?_⟩
          rw [hdeg_eq, div_lt_iff₀ hTr_pos]
          rw [hT_eq, Nat.div_lt_iff_lt_mul hT_pos] at hlt
          exact_mod_cast hlt
      have hiff1 := hRet_iff G_post
      have hiff0 := hRet_iff G_pre
      have himp : GlobalComplexity.IsRetainedComp G_post d
            (100 * K / GlobalComplexity.scaleT j) v →
          GlobalComplexity.IsRetainedComp G_pre d
            (100 * K / GlobalComplexity.scaleT j) v := by
        intro hr1
        by_contra hn0
        exact GlobalComplexity.not_isRetainedComp_of_subset hsub hn0 hr1
      have h0 : GlobalComplexity.IsRetainedComp G_pre d
          (100 * K / GlobalComplexity.scaleT j) v := by
        by_contra hn0
        have hn1 : ¬ GlobalComplexity.IsRetainedComp G_post d
            (100 * K / GlobalComplexity.scaleT j) v := fun hr1 => hn0 (himp hr1)
        apply hv
        change VerifiedReturns.IsRetainedAt G_post d θ_r v =
          VerifiedReturns.IsRetainedAt G_pre d θ_r v
        rw [eq_iff_iff, hiff1, hiff0]
        tauto
      have hn1 : ¬ GlobalComplexity.IsRetainedComp G_post d
          (100 * K / GlobalComplexity.scaleT j) v := by
        intro hr1
        apply hv
        change VerifiedReturns.IsRetainedAt G_post d θ_r v =
          VerifiedReturns.IsRetainedAt G_pre d θ_r v
        rw [eq_iff_iff, hiff1, hiff0]
        tauto
      refine ⟨sumEmbed inPB inPT v, ?_, ?_⟩
      · exact (embedToPhase_isRetainedComp_iff inPB inPT G_pre d _ v).mpr h0
      · change ¬ GlobalComplexity.IsRetainedComp (embedToPhase inPB inPT G_post) d _ _
        rwa [embedToPhase_isRetainedComp_iff inPB inPT G_post d _ v]

/-- Predicate asserting that a `TrialProgressTree` contains no `.divOrComp` leaves (true of every
continuation tree). -/
def TrialProgressTreeNoDivOrComp {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K H j₀ : ℕ} :
    ∀ {j : ℕ} {G G' : BipOpenGraph Buyer Title},
      TrialProgressTree K H j₀ j G G' → Prop
  | _, _, _, .leaf (.divOrComp _) => False
  | _, _, _, .leaf (.ordinaryBatch _ _ _ _ _ _ _ _ _ _) => True
  | _, _, _, .leaf (.certDrop _ _ _ _ _ _ _) => True
  | _, _, _, .leaf (.privatePrice _ _ _ _ _ _ _ _ _ _) => True
  | _, _, _, .leaf (.localStop _ _ _ _ _ _ _) => True
  | _, _, _, .leaf (.cumLossStop _ _ _ _ _ _ _) => True
  | _, _, _, .leaf (.sparseHalving _ _ _ _ _ _) => True
  | _, _, _, .leaf (.sparseLargeBatch _ _ _ _ _ _ _) => True
  | _, _, _, .leaf (.sparseSmallBatch _ _ _ _ _ _ _ _) => True
  | _, _, _, .full _ _ _ children =>
      ∀ p : Fin (128 ^ 3), TrialProgressTreeNoDivOrComp (children p)

lemma trialProgressTree_edges_subset {Buyer Title : Type}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {K H j₀ : ℕ} :
    ∀ {j : ℕ} {G G' : BipOpenGraph Buyer Title},
      TrialProgressTree K H j₀ j G G' → G'.edges ⊆ G.edges
  | _, _, _, .leaf ev => ev.edges_subset
  | _, _, _, .full _ _ Gs children => by
      have hchain : ∀ m : ℕ, (hm : m ≤ 128 ^ 3) →
          (Gs ⟨m, Nat.lt_succ_of_le hm⟩).edges ⊆ (Gs 0).edges := by
        intro m
        induction m with
        | zero => intro _; exact Finset.Subset.refl _
        | succ m ih =>
            intro hm
            have hm' : m < 128 ^ 3 := Nat.lt_of_succ_le hm
            have hstep := trialProgressTree_edges_subset (children ⟨m, hm'⟩)
            exact hstep.trans (ih (le_of_lt hm'))
      exact hchain (128 ^ 3) le_rfl

lemma PhaseProgressChain.trans {C_w c_ord c_sp : ℝ} {K u : ℕ}
    {inPB inPT : Fin u ↪ Fin K}
    {G₁ G₂ G₃ : BipOpenGraph (Fin u) (Fin u)} {c₁ c₂ : ℝ}
    (h₁ : PhaseProgressChain C_w c_ord c_sp inPB inPT G₁ G₂ c₁)
    (h₂ : PhaseProgressChain C_w c_ord c_sp inPB inPT G₂ G₃ c₂) :
    PhaseProgressChain C_w c_ord c_sp inPB inPT G₁ G₃ (c₁ + c₂) := by
  induction h₁ with
  | refl _ =>
      simpa using h₂
  | @step Ga Gb Gc j rest hsub hev _ ih =>
      rw [add_assoc]
      exact .step hsub hev (ih h₂)

/-- Translate a single non-`divOrComp` `TrialProgressEvent` on `Fin k` into a `PhaseLeafEvent`
with exact matching `ledgerCharge`. -/
lemma phaseProgressChain_of_trialProgressEvent
    {K k j₀ j : ℕ} {C_w : ℝ}
    (hK : K_0_cutoff TK.C_star_trial ≤ K)
    (inPB inPT : Fin k ↪ Fin K)
    {G G' : BipOpenGraph (Fin k) (Fin k)}
    (ev : TrialProgressEvent K (GlobalComplexity.levelsH K) j₀ j G G')
    (hno : TrialProgressTreeNoDivOrComp (TrialProgressTree.leaf ev))
    (hPM : G'.perfectMatchings.Nonempty) :
    PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inPB inPT G G'
      ((TrialProgressTree.leaf ev).ledgerCharge C_w) := by
  have h25 : 25600 ^ 50 ≤ K := le_trans TK.cutoff_25600_le_K_0_trial hK
  have hK1 : 1 ≤ K := le_trans (by norm_num : 1 ≤ 25600 ^ 50) h25
  have hH1 : 1 ≤ GlobalComplexity.levelsH K := one_le_levelsH K
  let emb := Function.Embedding.prodMap inPB inPT
  have map_sdiff_sub :
      ∀ (S : Finset (Fin k × Fin k)),
        S ⊆ G.edges \ G'.edges →
        S.map emb ⊆ (embedToPhase inPB inPT G).edges \ (embedToPhase inPB inPT G').edges := by
    intro S hS x hx
    rcases Finset.mem_map.mp hx with ⟨⟨a, b⟩, habS, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp (hS habS)
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · exact (embedToPhase_mem_edges_iff inPB inPT G a b).mpr h1
    · change (inPB a, inPT b) ∉ (embedToPhase inPB inPT G').edges
      rwa [embedToPhase_mem_edges_iff inPB inPT G' a b]
  cases ev with
  | divOrComp _ =>
      exact False.elim hno
  | ordinaryBatch j _ _ S hj1 hjH1 hsub hS hcard helig =>
      simp only [TrialProgressTree.ledgerCharge]
      rw [← add_zero (GlobalComplexity.trialW C_w K j)]
      refine .step hsub ?_ (.refl G')
      by_cases hj_eq1 : j = 1
      · subst hj_eq1
        rw [Nat.min_eq_left hH1, d_heavy_eq_cutoffD] at hcard
        refine .ordinaryBatch1 (S.map emb) (map_sdiff_sub S hS) ?_
        simpa [Finset.card_map] using hcard
      · have hj2 : 2 ≤ j := by omega
        rw [d_heavy_min_eq_levelCutoff] at hcard
        refine .ordinaryBatchDense (S.map emb) hj2 hjH1 (map_sdiff_sub S hS) ?_ ?_
        · simpa [Finset.card_map] using hcard
        · rcases helig with rfl | ⟨_, hnum⟩ | hpub
          · exact False.elim (hj_eq1 rfl)
          · left
            rw [A_budget_eq_budgetA] at hnum
            simpa [embedToPhase_numEdges] using hnum
          · right
            intro e he
            rcases Finset.mem_map.mp he with ⟨⟨a, b⟩, habS, rfl⟩
            intro hret
            have hret' :=
              (embedToPhase_isRetainedComp_iff inPB inPT G
                (GlobalComplexity.cutoffD K (j - 1))
                (100 * K / GlobalComplexity.scaleT (j - 1)) (Sum.inr b)).mp hret
            exact hpub (a, b) habS hret'
  | certDrop j _ _ hj1 hjH hssub hdrop =>
      simp only [TrialProgressTree.ledgerCharge]
      rw [← add_zero (GlobalComplexity.trialW C_w K 1)]
      refine .step hssub.1 (.certDrop (one_le_certPotential hK1 G' hPM) ?_) (.refl G')
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
      have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
      have hrpow : (K : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (K : ℝ))⁻¹ := by
        rw [Real.rpow_neg hK_pos.le, Real.sqrt_eq_rpow]
      rw [hrpow] at hdrop
      have hmul := mul_le_mul_of_nonneg_left hdrop hsqrt_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hmul
  | privatePrice j _ _ S hj1 hjH1 hsub hS hheavy hwt =>
      simp only [TrialProgressTree.ledgerCharge]
      rw [← add_zero (GlobalComplexity.trialW C_w K j)]
      refine .step hsub (.privatePrice (S.map emb) hj1 hjH1 (map_sdiff_sub S hS) ?_ ?_) (.refl G')
      · intro e he
        rcases Finset.mem_map.mp he with ⟨⟨a, b⟩, habS, rfl⟩
        change levelCutoff K j ≤ (embedToPhase inPB inPT G).titleDeg (inPT b)
        rw [← d_heavy_min_eq_levelCutoff, embedToPhase_titleDeg_apply]
        exact hheavy (a, b) habS
      · rw [Finset.sum_map]
        have hsum_eq :
            ∑ x ∈ S, (embedToPhase inPB inPT G).edgeWeight (emb x) =
              ∑ x ∈ S, G.edgeWeight x :=
          Finset.sum_congr rfl fun ⟨a, b⟩ _ => embedToPhase_edgeWeight_apply inPB inPT G (a, b)
        rw [hsum_eq]
        exact hwt.le
  | localStop j _ _ hj1 hjH hssub hev =>
      simp only [TrialProgressTree.ledgerCharge]
      rw [← add_zero (GlobalComplexity.trialW C_w K j)]
      refine .step hssub.1 (.levelStop hj1 (by omega) ?_) (.refl G')
      rcases hev with ⟨hpost_le, hpre_gt⟩ | hstruct_ne | ⟨i, hi_drop⟩
      · right; right; right; right
        rw [A_budget_eq_budgetA] at hpost_le hpre_gt
        simpa [embedToPhase_numEdges] using And.intro hpre_gt hpost_le
      · exact heavyStructure_ne_imp_isLevelStopStep inPB inPT hssub.1 j hstruct_ne
      · right; left
        refine ⟨inPB i, ?_⟩
        rw [embedToPhase_heavyDeg_apply inPB inPT G (GlobalComplexity.cutoffD K j) i,
            embedToPhase_heavyDeg_apply inPB inPT G' (GlobalComplexity.cutoffD K j) i]
        exact hi_drop
  | cumLossStop j _ _ hj1 hjH hsub hloss =>
      simp only [TrialProgressTree.ledgerCharge]
      rw [← add_zero (GlobalComplexity.trialW C_w K j)]
      refine .step hsub (.cumLossStop hj1 (by omega) ?_) (.refl G')
      rw [A_budget_eq_budgetA] at hloss
      simpa [embedToPhase_numEdges] using hloss
  | sparseHalving _ _ l hsub hpos hhalf =>
      simp only [TrialProgressTree.ledgerCharge]
      rw [← add_zero (GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1))]
      refine .step hsub (.degreeHalving (inPT l) ?_ ?_) (.refl G')
      · rwa [embedToPhase_titleDeg_apply]
      · rwa [embedToPhase_titleDeg_apply, embedToPhase_titleDeg_apply]
  | sparseLargeBatch _ _ S hsub hS he0 hlarge =>
      simp only [TrialProgressTree.ledgerCharge]
      rw [← add_zero (GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1))]
      refine .step hsub (.sparseLargeBatch ?_ ?_) (.refl G')
      · rw [A_budget_eq_budgetA] at he0
        simpa [embedToPhase_numEdges] using he0
      · simp only [embedToPhase_numEdges]
        rw [m_stock_eq_stockM] at hlarge
        have hcard_le : S.card ≤ (G.edges \ G'.edges).card := Finset.card_le_card hS
        have hsdiff_eq : (G.edges \ G'.edges).card = G.numEdges - G'.numEdges :=
          Finset.card_sdiff_of_subset hsub
        have hsub_le : G'.numEdges ≤ G.numEdges := Finset.card_le_card hsub
        have hreal : (S.card : ℝ) ≤ (G.numEdges : ℝ) - (G'.numEdges : ℝ) := by
          rw [← Nat.cast_sub hsub_le, ← hsdiff_eq]
          exact_mod_cast hcard_le
        exact hlarge.trans hreal
  | sparseSmallBatch _ _ _ hsub _ _ h1 hcontract =>
      simp only [TrialProgressTree.ledgerCharge]
      rw [← add_zero (GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1))]
      refine .step hsub (.sparseSmallBatch ?_ ?_) (.refl G')
      · simpa [embedToPhase_numEdges] using h1
      · simpa [embedToPhase_numEdges] using hcontract

/-- **Component 1 (`TrialProgressTree → PhaseProgressChain` Bridge)**:
For any large phase `K ≥ K_0_cutoff TK.C_star_trial`, `0 ≤ C_w`, `inPB inPT : Fin k ↪ Fin K`, and
verified continuation tree `T : TrialProgressTree K (GlobalComplexity.levelsH K) j₀ j G G'` (`1 ≤ j`,
no `.divOrComp` leaves, and `G'.perfectMatchings.Nonempty`), `T.ledgerCharge C_w` satisfies both
`GlobalComplexity.trialW C_w K j ≤ T.ledgerCharge C_w` and
`PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inPB inPT G G' (T.ledgerCharge C_w)`. -/
theorem phaseProgressChain_of_trialProgressTree
    {K k j₀ j : ℕ} {C_w : ℝ}
    (hK : K_0_cutoff TK.C_star_trial ≤ K)
    (hCw : 0 ≤ C_w)
    (hj1 : 1 ≤ j)
    (inPB inPT : Fin k ↪ Fin K)
    {G G' : BipOpenGraph (Fin k) (Fin k)}
    (T : TrialProgressTree K (GlobalComplexity.levelsH K) j₀ j G G')
    (hno : TrialProgressTreeNoDivOrComp T)
    (hPM : G'.perfectMatchings.Nonempty) :
    ∃ totalCharge : ℝ,
      totalCharge = T.ledgerCharge C_w ∧
      GlobalComplexity.trialW C_w K j ≤ totalCharge ∧
      PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inPB inPT G G' totalCharge := by
  suffices hchain :
      ∀ {j' : ℕ} {G₁ G₂ : BipOpenGraph (Fin k) (Fin k)}
        (T' : TrialProgressTree K (GlobalComplexity.levelsH K) j₀ j' G₁ G₂),
        TrialProgressTreeNoDivOrComp T' →
        G₂.perfectMatchings.Nonempty →
        PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inPB inPT G₁ G₂
          (T'.ledgerCharge C_w) from
    ⟨T.ledgerCharge C_w, rfl, T.trialW_le_ledgerCharge hCw hj1, hchain T hno hPM⟩
  intro j' G₁ G₂ T'
  induction T' with
  | leaf ev =>
      intro hno' hPM'
      exact phaseProgressChain_of_trialProgressEvent hK inPB inPT ev hno' hPM'
  | @full j_f _ _ Gs children ih =>
      intro hno' hPM'
      simp only [TrialProgressTree.ledgerCharge]
      -- Each intermediate `Gs m` contains `Gs (Fin.last (128^3))`, hence has a perfect matching.
      have hsub_last : ∀ m : ℕ, (hm : m ≤ 128 ^ 3) →
          (Gs (Fin.last (128 ^ 3))).edges ⊆ (Gs ⟨m, Nat.lt_succ_of_le hm⟩).edges := by
        intro m hm
        have hback : ∀ d : ℕ, (hd : m + d ≤ 128 ^ 3) →
            (Gs ⟨m + d, Nat.lt_succ_of_le hd⟩).edges ⊆ (Gs ⟨m, Nat.lt_succ_of_le hm⟩).edges := by
          intro d
          induction d with
          | zero => intro _; exact Finset.Subset.refl _
          | succ d ihd =>
              intro hd
              have hlt : m + d < 128 ^ 3 := Nat.lt_of_succ_le hd
              have hstep := trialProgressTree_edges_subset (children ⟨m + d, hlt⟩)
              exact hstep.trans (ihd (le_of_lt hlt))
        have hfinal := hback (128 ^ 3 - m) (Nat.add_sub_of_le hm).le
        have hfin_eq : (⟨m + (128 ^ 3 - m), Nat.lt_succ_of_le (Nat.add_sub_of_le hm).le⟩ :
            Fin (128 ^ 3 + 1)) = Fin.last (128 ^ 3) :=
          Fin.ext (Nat.add_sub_of_le hm)
        rwa [hfin_eq] at hfinal
      have hPM_at : ∀ m : ℕ, (hm : m ≤ 128 ^ 3) →
          (Gs ⟨m, Nat.lt_succ_of_le hm⟩).perfectMatchings.Nonempty := by
        intro m hm
        rcases hPM' with ⟨M, hM⟩
        refine ⟨M, BipOpenGraph.mem_perfectMatchings.mpr fun a => ?_⟩
        exact hsub_last m hm (BipOpenGraph.mem_perfectMatchings.mp hM a)
      -- Concatenate the `128^3` child `PhaseProgressChain`s by induction on `n ≤ 128^3`.
      have hprefix : ∀ (n : ℕ) (hn : n ≤ 128 ^ 3),
          PhaseProgressChain C_w TK.c_ord_trial TK.c_sp_trial inPB inPT
            (Gs 0) (Gs ⟨n, Nat.lt_succ_of_le hn⟩)
            (∑ p ∈ Finset.univ.filter (fun p : Fin (128 ^ 3) => p.1 < n),
              (children p).ledgerCharge C_w) := by
        intro n
        induction n with
        | zero =>
            intro _
            have hemp : Finset.univ.filter (fun p : Fin (128 ^ 3) => p.1 < 0) = ∅ := by
              ext p; simp
            rw [hemp, Finset.sum_empty]
            exact .refl (Gs 0)
        | succ n ihn =>
            intro hn
            have hn_lt : n < 128 ^ 3 := Nat.lt_of_succ_le hn
            let p_n : Fin (128 ^ 3) := ⟨n, hn_lt⟩
            have hprev := ihn hn_lt.le
            have hchild := ih p_n (hno' p_n) (hPM_at (n + 1) hn)
            have hcomb := hprev.trans hchild
            have hsum_eq :
                (∑ p ∈ Finset.univ.filter (fun p : Fin (128 ^ 3) => p.1 < n + 1),
                  (children p).ledgerCharge C_w) =
                (∑ p ∈ Finset.univ.filter (fun p : Fin (128 ^ 3) => p.1 < n),
                  (children p).ledgerCharge C_w) +
                (children p_n).ledgerCharge C_w := by
              have hfilt :
                  Finset.univ.filter (fun p : Fin (128 ^ 3) => p.1 < n + 1) =
                    insert p_n (Finset.univ.filter (fun p : Fin (128 ^ 3) => p.1 < n)) := by
                ext p
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro hp
                  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hp) with heq | hlt
                  · exact Or.inl (Fin.ext heq)
                  · exact Or.inr hlt
                · rintro (rfl | hlt)
                  · exact Nat.lt_succ_self n
                  · exact Nat.lt_succ_of_lt hlt
              have hnot_mem : p_n ∉ Finset.univ.filter (fun p : Fin (128 ^ 3) => p.1 < n) := by
                simp [p_n]
              rw [hfilt, Finset.sum_insert hnot_mem, add_comm]
            rw [hsum_eq]
            exact hcomb
      have hall := hprefix (128 ^ 3) le_rfl
      have huniv :
          Finset.univ.filter (fun p : Fin (128 ^ 3) => p.1 < 128 ^ 3) = Finset.univ := by
        ext p; simp
      rw [huniv] at hall
      exact hall

end ProgressChainBridge

/-! ## Part 3: Entrance Shortfall Tightener, Unit-to-Physical Compilers, and Scale Oracle Interfaces -/

section EntranceTightenerAndInterfaces

/-! ### 3.1: Unsealing Irreducible Exponent Values & Elementary Graph Degree Bound -/

lemma c_r_trial_eq : TK.c_r_trial = 84 := by
  delta TK.c_r_trial
  rfl

lemma c_gap_trial_eq : TK.c_gap_trial = 19000 := by
  delta TK.c_gap_trial
  rfl

lemma L_trial_eq : TK.L_trial = 83 := by
  delta TK.L_trial
  rfl

/-- In any elementary bipartite open graph `G` on `≥ 2` buyers with a perfect matching `M₀`,
every buyer `a` has degree at least `2` (`2 ≤ G.buyerDeg a`). -/
lemma two_le_buyerDeg_of_isElementary {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hk2 : 2 ≤ Fintype.card Buyer)
    (hElem : G.IsElementary) {M₀ : Buyer ≃ Title} (hM₀ : G.IsPerfectMatching M₀)
    (a : Buyer) :
    2 ≤ G.buyerDeg a := by
  by_contra hlt
  have hle1 : G.buyerDeg a ≤ 1 := by omega
  have haM : M₀ a ∈ G.neighbors a := G.mem_neighbors.mpr (hM₀ a)
  have huniq_nbr : ∀ b : Title, (a, b) ∈ G.edges → b = M₀ a := by
    intro b hab
    have hb : b ∈ G.neighbors a := G.mem_neighbors.mpr hab
    by_contra hne
    have hsub : ({b, M₀ a} : Finset Title) ⊆ G.neighbors a := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hb
      · rcases Finset.mem_singleton.mp hx' with rfl
        exact haM
    have hcard2 : ({b, M₀ a} : Finset Title).card = 2 := Finset.card_pair hne
    have hle : 2 ≤ G.buyerDeg a := hcard2 ▸ Finset.card_le_card hsub
    omega
  have huniq_rd : ∀ a' : Buyer, (a', M₀ a) ∈ G.edges → a' = a := by
    intro a' ha'
    obtain ⟨M, hM_mem, hMa'⟩ := hElem.2 (a', M₀ a) ha'
    have hMa : M a = M₀ a := huniq_nbr (M a) ((G.mem_perfectMatchings.mp hM_mem) a)
    exact M.injective (hMa'.trans hMa.symm)
  have hex_other : ∃ a₁ : Buyer, a₁ ≠ a := by
    by_contra hall
    push Not at hall
    have hcard1 : Fintype.card Buyer ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun x y => (hall x).trans (hall y).symm
    omega
  obtain ⟨a₁, ha₁_ne⟩ := hex_other
  have hreach : G.toSimpleGraph.Reachable (Sum.inl a) (Sum.inl a₁) :=
    hElem.1 (Sum.inl a) (Sum.inl a₁)
  obtain ⟨W⟩ := hreach
  have htrap : ∀ {u v : Buyer ⊕ Title},
      G.toSimpleGraph.Walk u v →
      (u = Sum.inl a ∨ u = Sum.inr (M₀ a)) →
      (v = Sum.inl a ∨ v = Sum.inr (M₀ a)) := by
    intro u v walk
    induction walk with
    | nil => intro hu; exact hu
    | @cons x y z hadj rest ih =>
        intro hx
        apply ih
        rcases hx with rfl | rfl
        · rcases y with a' | b
          · simp [BipOpenGraph.toSimpleGraph] at hadj
          · simp only [BipOpenGraph.toSimpleGraph] at hadj
            exact Or.inr (congrArg Sum.inr (huniq_nbr b hadj))
        · rcases y with a' | b
          · simp only [BipOpenGraph.toSimpleGraph] at hadj
            exact Or.inl (congrArg Sum.inl (huniq_rd a' hadj))
          · simp [BipOpenGraph.toSimpleGraph] at hadj
  rcases htrap W (Or.inl rfl) with h1 | h2
  · exact ha₁_ne (Sum.inl.inj h1)
  · cases h2

/-- Under `2 ≤ Fintype.card Buyer`, `G.IsElementary`, and `G.IsPerfectMatching M₀`,
`2 * Fintype.card Buyer ≤ G.numEdges`. -/
lemma two_mul_card_le_numEdges_of_isElementary {Buyer Title : Type*}
    [Fintype Buyer] [DecidableEq Buyer] [Fintype Title] [DecidableEq Title]
    {G : BipOpenGraph Buyer Title} (hk2 : 2 ≤ Fintype.card Buyer)
    (hElem : G.IsElementary) {M₀ : Buyer ≃ Title} (hM₀ : G.IsPerfectMatching M₀) :
    2 * Fintype.card Buyer ≤ G.numEdges := by
  have hfib : G.edges.card = ∑ a : Buyer, (G.edges.filter fun e => e.1 = a).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun e : Buyer × Title => e.1) (s := G.edges) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    exact h1
  have hdeg_eq : ∀ a : Buyer, (G.edges.filter fun e => e.1 = a).card = G.buyerDeg a := by
    intro a
    unfold BipOpenGraph.buyerDeg BipOpenGraph.neighbors
    refine Finset.card_bij (fun e _ => e.2)
      (fun e he => by
        obtain ⟨heG, rfl⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG⟩)
      (fun e₁ he₁ e₂ he₂ h2 => by
        obtain ⟨_, h1⟩ := Finset.mem_filter.mp he₁
        obtain ⟨_, h1'⟩ := Finset.mem_filter.mp he₂
        exact Prod.ext (h1.trans h1'.symm) h2)
      (fun b hb => by
        have hbG := (Finset.mem_filter.mp hb).2
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨hbG, rfl⟩, rfl⟩)
  change 2 * Fintype.card Buyer ≤ G.edges.card
  rw [hfib]
  calc 2 * Fintype.card Buyer
      = ∑ _a : Buyer, 2 := by simp [mul_comm]
    _ ≤ ∑ a : Buyer, (G.edges.filter fun e => e.1 = a).card := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [hdeg_eq a]
        exact two_le_buyerDeg_of_isElementary hk2 hElem hM₀ a

/-! ### 3.2: Zero-Cost `{1}` Evaluation & Unit-to-Physical Outcome Compilers -/

/-- Canonical full unit `CakeSlot` `(0, 1]`. -/
def unitCakeSlot : CakeSlot :=
  ⟨0, 1, le_rfl, zero_le_one, le_rfl⟩

@[simp]
lemma unitCakeSlot_toSet : unitCakeSlot.toSet = Set.Ioc 0 1 := rfl

lemma restrictValuation_val_Ioc_zero_one (v : CakeValuation) {bank : Chart}
    (hbank : bank.Valid) :
    (restrictValuation v bank).val (Set.Ioc 0 1) = v.val bank.toSet := by
  rw [restrictValuation_val v bank measurableSet_Ioc]
  have hsub : bank.toSet ⊆ ({0} : Set ℝ) ∪ Set.Ioc 0 1 := by
    intro x hx
    have hcake := hbank.subset_cake hx
    rcases eq_or_lt_of_le hcake.1 with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr ⟨hpos, hcake.2⟩
  have hdecomp : bank.toSet = (bank.toSet ∩ {0}) ∪ (bank.toSet ∩ Set.Ioc 0 1) := by
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hsub]
  have hdisj : Disjoint (bank.toSet ∩ {0}) (bank.toSet ∩ Set.Ioc 0 1) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, rfl⟩ ⟨_, hx, _⟩
    exact lt_irrefl 0 hx
  have h0 : v.val (bank.toSet ∩ {0}) = 0 :=
    le_antisymm ((v.val_mono Set.inter_subset_right).trans_eq (v.val_singleton 0))
      (v.val_nonneg _)
  conv_rhs => rw [hdecomp]
  rw [v.val_union_disjoint hdisj (bank.measurableSet_toSet.inter measurableSet_Ioc), h0, zero_add]

lemma bankVals_sum_eq_val_toSet (v : CakeValuation) {bank : Chart} (hbank : bank.Valid)
    {vals : List ℝ} (hvals : vals = bank.segs.map (fun s => v.val (Set.Icc s.a s.b))) :
    vals.sum = v.val bank.toSet := by
  rw [hvals, hbank.val_toSet v]
  congr 1
  exact List.map_congr_left fun s hs => (s.val_toSet v (hbank.1 s hs).2.1).symm

/-- `hitsOpenSeg 1 bank.segs = 0` for every valid `bank : Chart`, so `⟨1, 1, true⟩` in
`appendPointOne C` incurs `0` queries in `evalRestrictedChartVals`! -/
private lemma hitsOpenSeg_one_eq_zero :
    ∀ {segs : List ChartSeg}, (∀ s ∈ segs, s.Valid) → hitsOpenSeg 1 segs = 0
  | [], _ => rfl
  | s :: ss, hv => by
      have hs : s.Valid := hv s List.mem_cons_self
      have hnot : ¬ (s.a < 1 ∧ 1 < s.b) := fun h => not_lt_of_ge hs.2.2 h.2
      simp only [hitsOpenSeg, hnot, ↓reduceIte, zero_add]
      exact hitsOpenSeg_one_eq_zero fun s' hs' => hv s' (List.mem_cons_of_mem _ hs')

lemma evalRestrictedChartSegsBuyer_appendPointOne_spec {k : ℕ}
    (V_act : Fin k → CakeValuation) (bank : Chart) (hbank : bank.Valid)
    (bvals_a : List ℝ) (a : Fin k)
    (hbvals : bvals_a = bank.segs.map (fun s => (V_act a).val (Set.Icc s.a s.b)))
    (C_pos : Chart) :
    RWTree.Spec V_act
      (fun res =>
        res = (restrictChart bank (appendPointOne C_pos)).segs.map
          (fun s' => (V_act a).val (Set.Icc s'.a s'.b)))
      (2 * C_pos.segs.length)
      (evalRestrictedChartSegsBuyer bank bvals_a a (appendPointOne C_pos).segs) := by
  have h1_spec : RWTree.Spec V_act
      (fun res =>
        res.1 = (V_act a).val (bank.restrict ⟨1, 1, true⟩).toSet ∧
        res.2 = (bank.restrict ⟨1, 1, true⟩).segs.map (fun s' => (V_act a).val s'.toSet))
      0
      (evalChartIntervalWithSegs bank ⟨1, 1, true⟩ a bvals_a) := by
    have hwvals' : bvals_a = bank.segs.map (fun s => (V_act a).val s.toSet) := by
      rw [hbvals]
      exact List.map_congr_left fun s hs => (s.val_toSet (V_act a) (hbank.1 s hs).2.1).symm
    have h0 : hitsOpenSeg (⟨1, 1, true⟩ : ChartSeg).a bank.segs +
        hitsOpenSeg (⟨1, 1, true⟩ : ChartSeg).b bank.segs = 0 := by
      simp [hitsOpenSeg_one_eq_zero hbank.1]
    have hraw := evalRestrictSegs_spec V_act a ⟨1, 1, true⟩ bank.segs bvals_a hbank hwvals'
    rw [h0] at hraw
    refine rwSpec_map hraw fun subVals hsub => ⟨?_, hsub⟩
    rw [(bank.restrict_valid hbank ⟨1, 1, true⟩).val_toSet (V_act a)]
    exact congrArg List.sum hsub
  unfold appendPointOne restrictChart
  dsimp only
  let ptOne : ChartSeg := ⟨1, 1, true⟩
  suffices hgen : ∀ (boxes : List ChartSeg),
      RWTree.Spec V_act
        (fun res =>
          res = ((boxes ++ [ptOne]).flatMap fun box => (bank.restrict box).segs).map
            (fun s' => (V_act a).val (Set.Icc s'.a s'.b)))
        (2 * boxes.length)
        (evalRestrictedChartSegsBuyer bank bvals_a a (boxes ++ [ptOne])) from
    hgen C_pos.segs
  intro boxes
  induction boxes with
  | nil =>
      simp only [List.nil_append, List.length_nil, Nat.mul_zero, evalRestrictedChartSegsBuyer]
      have hbud0 : 0 + 0 ≤ 0 := le_rfl
      refine (h1_spec.bind (q₂ := 0) fun ⟨_, subVals⟩ ⟨_, hsub⟩ => ?_).mono_budget hbud0
      dsimp only at hsub ⊢
      refine rwSpec_map (RWTree.Spec.pure (post := fun x => x = ([] : List ℝ)) rfl)
        fun restVals hrest => ?_
      have hrv : (bank.restrict ptOne).Valid := bank.restrict_valid hbank ptOne
      have hsub_icc :
          subVals = (bank.restrict ptOne).segs.map
            (fun s' => (V_act a).val (Set.Icc s'.a s'.b)) := by
        rw [hsub]
        exact List.map_congr_left fun s' hs' => s'.val_toSet (V_act a) (hrv.1 s' hs').2.1
      simp [hrest, hsub_icc]
  | cons box rest ih =>
      simp only [List.cons_append, evalRestrictedChartSegsBuyer]
      have hbud : 2 + 2 * rest.length ≤ 2 * (rest.length + 1) := by omega
      refine ((evalChartIntervalWithSegs_spec V_act bank box a bvals_a hbank hbvals).bind
        ?_).mono_budget hbud
      rintro ⟨_, subVals⟩ ⟨_, hsub⟩
      dsimp only at hsub ⊢
      refine rwSpec_map ih fun restVals hrest => ?_
      have hrv : (bank.restrict box).Valid := bank.restrict_valid hbank box
      have hsub_icc :
          subVals = (bank.restrict box).segs.map (fun s' => (V_act a).val (Set.Icc s'.a s'.b)) := by
        rw [hsub]
        exact List.map_congr_left fun s' hs' => s'.val_toSet (V_act a) (hrv.1 s' hs').2.1
      rw [List.flatMap_cons, List.map_append, hsub_icc, hrest]

/-- Evaluating `evalRestrictedChartVals bank (appendPointOne C_pos) bvals` takes at most
`2 * k * C_pos.segs.length` queries (0 queries for `{1} = [1, 1]`). -/
theorem evalRestrictedChartVals_appendPointOne_spec {k : ℕ}
    (V_act : Fin k → CakeValuation) (bank C_pos : Chart) (bvals : Fin k → List ℝ)
    (hbank : bank.Valid)
    (hbvals : ∀ a : Fin k, bvals a = bank.segs.map (fun s => (V_act a).val (Set.Icc s.a s.b))) :
    RWTree.Spec V_act
      (fun rvals =>
        ∀ a : Fin k,
          rvals a = (restrictChart bank (appendPointOne C_pos)).segs.map
            (fun s => (V_act a).val (Set.Icc s.a s.b)))
      (2 * k * C_pos.segs.length)
      (evalRestrictedChartVals bank (appendPointOne C_pos) bvals) := by
  unfold evalRestrictedChartVals
  have hdep := seqFinDep_specDep (V := V_act)
    (post := fun a res q =>
      (res = (restrictChart bank (appendPointOne C_pos)).segs.map
        (fun s => (V_act a).val (Set.Icc s.a s.b))) ∧
      q ≤ 2 * C_pos.segs.length)
    (fun a => SpecDep.of_spec
      (evalRestrictedChartSegsBuyer_appendPointOne_spec V_act bank hbank (bvals a) a
        (hbvals a) C_pos))
  refine hdep.to_spec ?_
  rintro rvals q ⟨qs, rfl, hqs⟩
  refine ⟨fun a => (hqs a).1, ?_⟩
  calc ∑ a : Fin k, qs a
      ≤ ∑ _a : Fin k, (2 * C_pos.segs.length) := Finset.sum_le_sum fun a _ => (hqs a).2
    _ = k * (2 * C_pos.segs.length) := by simp
    _ = 2 * k * C_pos.segs.length := by ring

/-- Any finite collection of `List CakeSlot`s whose `slotListSet`s cover `Set.Ioc 0 1` has
`slotsToValidChart`s covering `Set.Ico 0 1`. -/
lemma iUnion_slotsToValidChart_eq_Ico_of_iUnion_eq_Ioc {ι : Type*} [Fintype ι]
    (Ls : ι → List CakeSlot)
    (hcov : (⋃ i : ι, slotListSet (Ls i)) = Set.Ioc 0 1) :
    (⋃ i : ι, (slotsToValidChart (Ls i)).toSet) = Set.Ico 0 1 := by
  classical
  let allSlots : List CakeSlot := (Finset.univ : Finset ι).toList.flatMap Ls
  have hall_cov : (⋃ p : Fin allSlots.length, (allSlots[p.1]).toSet) = Set.Ioc 0 1 := by
    rw [← hcov]
    ext x
    simp only [Set.mem_iUnion, slotListSet, allSlots]
    constructor
    · rintro ⟨⟨idx, hidx⟩, hx⟩
      have hmem : allSlots[idx]'hidx ∈ (Finset.univ : Finset ι).toList.flatMap Ls :=
        List.getElem_mem hidx
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨i, _, hSi⟩
      exact ⟨i, _, hSi, hx⟩
    · rintro ⟨i, S, hSi, hx⟩
      have hmem : S ∈ allSlots :=
        List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), hSi⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      exact ⟨⟨idx, hidx⟩, hx⟩
  have hico := iUnion_slotToChart_eq_Ico_of_iUnion_eq_Ioc
    (fun p : Fin allSlots.length => allSlots[p.1]) hall_cov
  rw [← hico]
  ext x
  simp only [Set.mem_iUnion, slotsToValidChart_toSet]
  constructor
  · rintro ⟨i, S, hSi, hx⟩
    have hmem : S ∈ allSlots :=
      List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), hSi⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨idx, hidx⟩, hx⟩
  · rintro ⟨⟨idx, hidx⟩, hx⟩
    have hmem : allSlots[idx]'hidx ∈ (Finset.univ : Finset ι).toList.flatMap Ls :=
      List.getElem_mem hidx
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨i, _, hSi⟩
    exact ⟨i, _, hSi, hx⟩

lemma slotsToValidChart_disjoint {L₁ L₂ : List CakeSlot}
    (hd : Disjoint (slotListSet L₁) (slotListSet L₂)) :
    Disjoint (slotsToValidChart L₁).toSet (slotsToValidChart L₂).toSet := by
  rw [slotsToValidChart_toSet, slotsToValidChart_toSet, Set.disjoint_left]
  intro x hx1 hx2
  simp only [Set.mem_iUnion] at hx1 hx2
  rcases hx1 with ⟨S₁, hS₁, hxS₁⟩
  rcases hx2 with ⟨S₂, hS₂, hxS₂⟩
  have hd_S : Disjoint S₁.toSet S₂.toSet :=
    hd.mono (fun y hy => Set.mem_iUnion₂.mpr ⟨S₁, hS₁, hy⟩)
      (fun y hy => Set.mem_iUnion₂.mpr ⟨S₂, hS₂, hy⟩)
  exact Set.disjoint_left.mp (slotToChart_disjoint hd_S) hxS₁ hxS₂

private lemma liftStepFn_mul (bank C : Chart) (f g : StepFn C) (r : Fin (restrictChart bank C).segs.length) :
    liftStepFn bank C f r * liftStepFn bank C g r =
      liftStepFn bank C (fun idx => f idx * g idx) r := by
  unfold liftStepFn
  rcases C with ⟨segs⟩
  suffices h : ∀ (ss : List ChartSeg) (g₁ g₂ : Fin ss.length → ℝ) (m_idx : ℕ)
      (h1 : m_idx < (liftStepWeights bank ss (fun r => g₁ r * g₂ r)).length)
      (h2 : m_idx < (liftStepWeights bank ss g₁).length)
      (h3 : m_idx < (liftStepWeights bank ss g₂).length),
      (liftStepWeights bank ss (fun r => g₁ r * g₂ r))[m_idx]'h1 =
        (liftStepWeights bank ss g₁)[m_idx]'h2 * (liftStepWeights bank ss g₂)[m_idx]'h3 from
    (h segs f g r.1 _ _ _).symm
  intro ss
  induction ss with
  | nil => intro _ _ _ hk; simp [liftStepWeights] at hk
  | cons s rest ih =>
      intro g₁ g₂ m_idx h1 h2 h3
      dsimp only [liftStepWeights] at h1 h2 h3 ⊢
      set len_s := (bank.restrict s).segs.length
      by_cases hlt : m_idx < len_s
      · rw [List.getElem_append_left (by simpa [len_s] using hlt),
            List.getElem_append_left (by simpa [len_s] using hlt),
            List.getElem_append_left (by simpa [len_s] using hlt)]
        simp
      · have hge : len_s ≤ m_idx := le_of_not_gt hlt
        rw [List.getElem_append_right (by simpa [len_s] using hge),
            List.getElem_append_right (by simpa [len_s] using hge),
            List.getElem_append_right (by simpa [len_s] using hge)]
        simp only [List.length_replicate]
        exact ih _ _ (m_idx - len_s) _ _ _

/-- Compile a unit-interval `WeightedSlot` division `(preGrants, E_div, ...)` covering `(0, 1]`
into a physical `TrialOutcome.division` on `bank`, evaluating `remBankVals` in at most
`2 * k * E_div.length` physical queries and automatically branching on runtime effective-null rows
so `TrialDivisionEvidence.Valid 19000 10` holds across `.graph`, `.null`, and `.measured`! -/
def compileUnitDivision {k : ℕ}
    (bank : Chart) (bvals : Fin k → List ℝ)
    (scores : Fin k → Fin k → ℝ)
    (preGrants : Fin k → List CakeSlot)
    (preOpenVal : Fin k → Fin k → ℝ)
    (E_div : List (WeightedSlot (Fin k)))
    (w_star : ℝ)
    (G_div : BipOpenGraph (Fin k) (Fin k))
    (M_acct : Fin k ≃ Fin k)
    (kind : GenuineDivisionKind)
    (i₁ i₂ : Fin k) : RWTree k (TrialOutcome k) :=
  let C_rem_unit : Chart := wslotsChartWithOne E_div
  let remBank : Chart := restrictChart bank C_rem_unit
  let preCharts : Fin k → Chart := fun b => restrictChart bank (slotsToValidChart (preGrants b))
  let preScores : Fin k → Fin k → ℝ := fun a b => scores a b + preOpenVal a b
  let refund_unit : Fin k → StepFn C_rem_unit := wslotsRefundWithOne E_div
  let refund_phys : Fin k → StepFn remBank :=
    fun b => liftStepFn bank C_rem_unit (refund_unit b)
  let Q_phys : StepFn remBank := liftStepFn bank C_rem_unit (wslotsStatWithOne E_div)
  let w_phys : StepFn remBank := fun r => 1 - ∑ b : Fin k, refund_phys b r
  (evalRestrictedChartVals bank C_rem_unit bvals).map fun remBankVals =>
    let effVal : Fin k → ℝ := fun a =>
      (List.zipWith (· * ·) (List.ofFn w_phys) (remBankVals a)).sum
    let ev : TrialDivisionEvidence k remBank :=
      if ∃ a : Fin k, effVal a ≤ 0 then
        .null
      else
        match kind with
        | .graph => .graph
        | .null => .null
        | .measured => .measured Q_phys ((1000 * (k : ℝ)) ^ (-(19000 : ℤ))) i₁ i₂
    .division preCharts remBank remBankVals preScores G_div M_acct refund_phys w_star ev

theorem compileUnitDivision_spec {k : ℕ}
    (hk2 : 2 ≤ k)
    (V_act : Fin k → CakeValuation)
    (bank : Chart) (bvals : Fin k → List ℝ)
    (hbank : bank.Valid)
    (hbvals : ∀ a : Fin k, bvals a = bank.segs.map (fun s => (V_act a).val (Set.Icc s.a s.b)))
    (G : BipOpenGraph (Fin k) (Fin k))
    (scores : Fin k → Fin k → ℝ)
    (preGrants : Fin k → List CakeSlot)
    (preOpenVal : Fin k → Fin k → ℝ)
    (E_div : List (WeightedSlot (Fin k)))
    (w_star : ℝ)
    (G_div : BipOpenGraph (Fin k) (Fin k))
    (M_acct : Fin k ≃ Fin k)
    (kind : GenuineDivisionKind)
    (i₁ i₂ : Fin k)
    -- Unit-interval hypotheses:
    (hpw_pre : ∀ b : Fin k, (preGrants b).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (hpw_E : (E_div.map WeightedSlot.slot).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (hdisj_pre : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (slotListSet (preGrants b₁)) (slotListSet (preGrants b₂)))
    (hdisj_pre_E : ∀ b : Fin k, Disjoint (slotListSet (preGrants b)) (wslotSet E_div))
    (hcov : (⋃ b : Fin k, slotListSet (preGrants b)) ∪ wslotSet E_div = Set.Ioc 0 1)
    (hpreOpen : ∀ a b : Fin k, (a, b) ∈ G_div.edges →
      preOpenVal a b = (restrictValuation (V_act a) bank).val (slotListSet (preGrants b)))
    (hG_sub : G_div.edges ⊆ G.edges)
    (hguard : ∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G_div.edges →
      ∃ w : Fin k, (a, w) ∈ G_div.edges ∧
        (restrictValuation (V_act a) bank).val (wslotSet E_div) ≤
          (scores a w + (restrictValuation (V_act a) bank).val (slotListSet (preGrants w))) -
            (scores a b + (restrictValuation (V_act a) bank).val (slotListSet (preGrants b))))
    (href_nn : ∀ e ∈ E_div, ∀ b : Fin k, 0 ≤ e.refund b)
    (hw_floor : (1000 * (k : ℝ)) ^ (-(84 : ℤ)) ≤ w_star)
    (hw_le1 : w_star ≤ 1)
    (hres_lo : ∀ e ∈ E_div, w_star ≤ wslotResidual e)
    (hcards : (Finset.univ.filter (fun b : Fin k => ∃ e ∈ E_div, e.refund b ≠ 0)).card ≤
      2 * H_levels k + 4)
    (hE_atoms : E_div.length + 1 ≤ (1000 * (k + 2)) ^ 10)
    (hM_acct : G_div.IsPerfectMatching M_acct)
    (hshort : ∀ a : Fin k,
      G_div.rowShortfall
        (fun a' b' =>
          scores a' b' +
            (restrictValuation (V_act a') bank).val (slotListSet (preGrants b')) +
            wslotRefundVal (restrictValuation (V_act a') bank) E_div b')
        M_acct a ≤
        tauParam k * wslotEffVal (restrictValuation (V_act a) bank) E_div)
    (hex_pos : ∃ a : Fin k, 0 < wslotEffVal (restrictValuation (V_act a) bank) E_div)
    (hwit :
      match kind with
      | .graph => ¬ G_div.IsElementary
      | .null => ∃ a : Fin k, wslotEffVal (restrictValuation (V_act a) bank) E_div = 0
      | .measured =>
          (∀ e ∈ E_div, 0 ≤ e.stat ∧ e.stat ≤ 1) ∧
          0 < wslotEffVal (restrictValuation (V_act i₁) bank) E_div ∧
          0 < wslotEffVal (restrictValuation (V_act i₂) bank) E_div ∧
          (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
            |wslotStatInt (restrictValuation (V_act i₁) bank) E_div /
                wslotEffVal (restrictValuation (V_act i₁) bank) E_div -
              wslotStatInt (restrictValuation (V_act i₂) bank) E_div /
                wslotEffVal (restrictValuation (V_act i₂) bank) E_div|) :
    RWTree.Spec V_act
      (fun out =>
        ∀ {n K : ℕ} {C_star C_w c_ord c_sp : ℝ} {q_small : ℕ}
          (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K),
          (∀ a : Fin k, V (buyers a) = V_act a) →
          ∀ m : ℕ,
            (K < K_0_cutoff C_star → m ≤ q_small) →
            (K_0_cutoff C_star ≤ K → (m : ℝ) ≤ GlobalComplexity.trialW C_w K 1) →
            TrialOutcome.Valid C_star C_w c_ord c_sp q_small 84 19000 4 10
              V buyers inPB inPT G bank scores out m)
      (2 * k * E_div.length)
      (compileUnitDivision bank bvals scores preGrants preOpenVal E_div w_star
        G_div M_acct kind i₁ i₂) := by
  let V_u : Fin k → CakeValuation := fun a => restrictValuation (V_act a) bank
  let C_pos : Chart := slotsToValidChart (E_div.map WeightedSlot.slot)
  let C_rem_unit : Chart := wslotsChartWithOne E_div
  have hC_pos_valid : C_pos.Valid := slotsToValidChart_valid hpw_E
  have hC_pos_sub : C_pos.toSet ⊆ Set.Ico 0 1 := slotsToValidChart_subset_Ico _
  have hC_rem_valid : C_rem_unit.Valid := appendPointOne_valid hC_pos_valid hC_pos_sub
  have hC_pos_len : C_pos.segs.length ≤ E_div.length := by
    dsimp only [C_pos, slotsToValidChart]
    rw [List.length_map, (perm_sortSlots _).length_eq]
    exact (List.length_filter_le _ _).trans (by simp)
  have hC_rem_len : C_rem_unit.segs.length ≤ E_div.length + 1 := by
    dsimp only [C_rem_unit, wslotsChartWithOne, appendPointOne]
    simp only [List.length_append, List.length_singleton]
    exact Nat.succ_le_succ hC_pos_len
  have hev_spec := (evalRestrictedChartVals_appendPointOne_spec V_act bank C_pos bvals
    hbank hbvals).mono_budget (Nat.mul_le_mul_left (2 * k) hC_pos_len)
  unfold compileUnitDivision
  refine rwSpec_map hev_spec fun remBankVals hremVals => ?_
  intro n K C_star C_w c_ord c_sp q_small V buyers inPB inPT hV_eq m hq_sm hq_lg
  let remBank : Chart := restrictChart bank C_rem_unit
  let preCharts : Fin k → Chart := fun b => restrictChart bank (slotsToValidChart (preGrants b))
  let refund_unit : Fin k → StepFn C_rem_unit := wslotsRefundWithOne E_div
  let refund_phys : Fin k → StepFn remBank :=
    fun b => liftStepFn bank C_rem_unit (refund_unit b)
  let Q_unit : StepFn C_rem_unit := wslotsStatWithOne E_div
  let Q_phys : StepFn remBank := liftStepFn bank C_rem_unit Q_unit
  let w_phys : StepFn remBank := fun r => 1 - ∑ b : Fin k, refund_phys b r
  have hrem_valid : remBank.Valid := restrictChart_valid hbank hC_rem_valid
  have hpre_valid : ∀ b : Fin k, (preCharts b).Valid :=
    fun b => restrictChart_valid hbank (slotsToValidChart_valid (hpw_pre b))
  have hpre_val : ∀ a b : Fin k,
      (V_act a).val (preCharts b).toSet = (V_u a).val (slotListSet (preGrants b)) := by
    intro a b
    rw [restrictChart_val, slotsToValidChart_val (V_u a) (hpw_pre b)]
  have hrem_val : ∀ a : Fin k,
      (V_act a).val remBank.toSet = (V_u a).val (wslotSet E_div) := by
    intro a
    rw [restrictChart_val, show C_rem_unit = appendPointOne C_pos from rfl,
      appendPointOne_val (V_u a) hC_pos_sub, slotsToValidChart_val (V_u a) hpw_E]
    rfl
  -- Disjointness & partition of `bank.toSet`
  have hpre_disj : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (preCharts b₁).toSet (preCharts b₂).toSet := by
    intro b₁ b₂ hne
    rw [restrictChart_toSet, restrictChart_toSet]
    exact (slotsToValidChart_disjoint (hdisj_pre hne)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hpre_rem_disj : ∀ b : Fin k, Disjoint (preCharts b).toSet remBank.toSet := by
    intro b
    rw [restrictChart_toSet, restrictChart_toSet]
    refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
    rw [show C_rem_unit = appendPointOne C_pos from rfl, appendPointOne_toSet]
    refine Disjoint.union_right (slotsToValidChart_disjoint (hdisj_pre_E b)) ?_
    rw [Set.disjoint_singleton_right]
    intro h1
    exact lt_irrefl 1 (slotsToValidChart_subset_Ico (preGrants b) h1).2
  have hpart_bank : (⋃ b : Fin k, (preCharts b).toSet) ∪ remBank.toSet = bank.toSet := by
    let fam : Option (Fin k) → List CakeSlot
      | some b => preGrants b
      | none => E_div.map WeightedSlot.slot
    have hfam_cov : (⋃ o : Option (Fin k), slotListSet (fam o)) = Set.Ioc 0 1 := by
      rw [← hcov]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, fam, wslotSet]
      constructor
      · rintro (⟨o, hx⟩)
        cases o with
        | some b => exact Or.inl ⟨b, hx⟩
        | none => exact Or.inr hx
      · rintro (⟨b, hx⟩ | hx)
        · exact ⟨some b, hx⟩
        · exact ⟨none, hx⟩
    have hfam_ico := iUnion_slotsToValidChart_eq_Ico_of_iUnion_eq_Ioc fam hfam_cov
    have hunit_cov :
        (⋃ b : Fin k, (slotsToValidChart (preGrants b)).toSet) ∪ C_rem_unit.toSet =
          Set.Icc 0 1 := by
      rw [show C_rem_unit = appendPointOne C_pos from rfl, appendPointOne_toSet,
        ← Set.union_assoc]
      have hlhs : (⋃ b : Fin k, (slotsToValidChart (preGrants b)).toSet) ∪ C_pos.toSet =
          ⋃ o : Option (Fin k), (slotsToValidChart (fam o)).toSet := by
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, fam, C_pos]
        exact ⟨fun h => h.elim (fun ⟨b, hb⟩ => ⟨some b, hb⟩) (fun hn => ⟨none, hn⟩),
          fun ⟨o, ho⟩ => match o with | some b => Or.inl ⟨b, ho⟩ | none => Or.inr ho⟩
      rw [hlhs, hfam_ico]
      exact Set.Ico_union_right zero_le_one
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, preCharts, remBank, restrictChart_toSet]
    constructor
    · rintro (⟨b, hxb, _⟩ | ⟨hxb, _⟩) <;> exact hxb
    · intro hxb
      have hxicc : x ∈ Set.Icc (0 : ℝ) 1 := hbank.subset_cake hxb
      rw [← hunit_cov] at hxicc
      rcases hxicc with h1 | h2
      · rw [Set.mem_iUnion] at h1
        rcases h1 with ⟨b, hxb'⟩
        exact Or.inl ⟨b, hxb, hxb'⟩
      · exact Or.inr ⟨hxb, h2⟩
  -- Step-function & integral identities
  have href_phys_nn : ∀ b r, 0 ≤ refund_phys b r := by
    intro b r
    dsimp only [refund_phys]
    obtain ⟨idx, hEq⟩ := liftStepFn_eq_some_idx bank C_rem_unit (refund_unit b) r
    rw [hEq]
    dsimp [refund_unit, wslotsRefundWithOne]
    split_ifs with hlt
    · have hmem : (sortedPosWSlots E_div)[idx.val]'hlt ∈ E_div :=
        List.mem_of_mem_filter ((perm_sortWSlots _).mem_iff.mp (List.getElem_mem hlt))
      exact href_nn _ hmem b
    · exact le_rfl
  have hw_phys_eq : ∀ r,
      w_phys r = liftStepFn bank C_rem_unit (fun idx => 1 - ∑ b : Fin k, refund_unit b idx) r := by
    intro r
    dsimp [w_phys, refund_phys]
    rw [← liftStepFn_finset_sum]
    obtain ⟨idx, h1⟩ := liftStepFn_eq_some_idx bank C_rem_unit
      (fun idx => (1 - ∑ b : Fin k, refund_unit b idx) + ∑ b : Fin k, refund_unit b idx) r
    have hadd := liftStepFn_add bank C_rem_unit
      (fun idx => 1 - ∑ b : Fin k, refund_unit b idx)
      (fun idx => ∑ b : Fin k, refund_unit b idx) r
    have hconst1 : (fun idx : Fin C_rem_unit.segs.length =>
        (1 - ∑ b : Fin k, refund_unit b idx) + ∑ b : Fin k, refund_unit b idx) = fun _ => 1 := by
      funext _; ring
    rw [hconst1] at h1 hadd
    linarith
  have hw_phys_ge : ∀ r, w_star ≤ w_phys r := by
    intro r
    rw [hw_phys_eq r]
    obtain ⟨idx, hEq⟩ := liftStepFn_eq_some_idx bank C_rem_unit
      (fun idx => 1 - ∑ b : Fin k, refund_unit b idx) r
    rw [hEq]
    dsimp [refund_unit, wslotsRefundWithOne]
    by_cases hlt : idx.val < (sortedPosWSlots E_div).length
    · simp only [hlt, ↓reduceDIte]
      have hmem : (sortedPosWSlots E_div)[idx.val]'hlt ∈ E_div :=
        List.mem_of_mem_filter ((perm_sortWSlots _).mem_iff.mp (List.getElem_mem hlt))
      exact hres_lo _ hmem
    · simp only [hlt, ↓reduceDIte, Finset.sum_const_zero, sub_zero]
      exact hw_le1
  have href_int : ∀ a b : Fin k,
      stepIntegral remBank (refund_phys b) (V_act a) = wslotRefundVal (V_u a) E_div b := by
    intro a b
    rw [stepIntegral_liftStepFn (V_act a) hbank hC_rem_valid]
    exact stepIntegral_wslotsWithOne (V_u a) E_div (fun e => e.refund b) 0
  have heff_int : ∀ a : Fin k,
      stepIntegral remBank w_phys (V_act a) = wslotEffVal (V_u a) E_div := by
    intro a
    have hfun : w_phys = liftStepFn bank C_rem_unit
        (fun idx => 1 - ∑ b : Fin k, refund_unit b idx) := funext hw_phys_eq
    rw [hfun, stepIntegral_liftStepFn (V_act a) hbank hC_rem_valid]
    have hunit_fn : (fun idx : Fin C_rem_unit.segs.length => 1 - ∑ b : Fin k, refund_unit b idx) =
        (fun idx => if hr : idx.val < (sortedPosWSlots E_div).length then
          wslotResidual ((sortedPosWSlots E_div)[idx.val]'hr) else 1) := by
      funext idx
      dsimp [refund_unit, wslotsRefundWithOne, wslotResidual]
      by_cases hlt : idx.val < (sortedPosWSlots E_div).length
      · simp [hlt]
      · simp [hlt]
    rw [hunit_fn]
    exact stepIntegral_wslotsWithOne (V_u a) E_div wslotResidual 1
  have hstat_int : ∀ a : Fin k,
      stepIntegral remBank (fun r => w_phys r * Q_phys r) (V_act a) =
        wslotStatInt (V_u a) E_div := by
    intro a
    have hmul_lift : (fun r => w_phys r * Q_phys r) =
        liftStepFn bank C_rem_unit
          (fun idx => (1 - ∑ b : Fin k, refund_unit b idx) * Q_unit idx) := by
      funext r
      rw [hw_phys_eq r]
      exact liftStepFn_mul bank C_rem_unit _ Q_unit r
    rw [hmul_lift, stepIntegral_liftStepFn (V_act a) hbank hC_rem_valid]
    have hunit_fn : (fun idx : Fin C_rem_unit.segs.length =>
        (1 - ∑ b : Fin k, refund_unit b idx) * Q_unit idx) =
        (fun idx => if hr : idx.val < (sortedPosWSlots E_div).length then
          (wslotResidual ((sortedPosWSlots E_div)[idx.val]'hr) *
            ((sortedPosWSlots E_div)[idx.val]'hr).stat) else 0) := by
      funext idx
      dsimp [refund_unit, Q_unit, wslotsRefundWithOne, wslotsStatWithOne, wslotResidual]
      by_cases hlt : idx.val < (sortedPosWSlots E_div).length
      · simp [hlt]
      · simp [hlt]
    rw [hunit_fn]
    exact stepIntegral_wslotsWithOne (V_u a) E_div (fun e => wslotResidual e * e.stat) 0
  -- Runtime `effVal a` equals `stepIntegral remBank w_phys (V_act a)`!
  have heffVal_eq : ∀ a : Fin k,
      (List.zipWith (· * ·) (List.ofFn w_phys) (remBankVals a)).sum =
        stepIntegral remBank w_phys (V_act a) := by
    intro a
    have hr_toSet : remBankVals a = remBank.segs.map (fun s => (V_act a).val s.toSet) := by
      rw [hremVals a]
      exact List.map_congr_left fun s hs =>
        (s.val_toSet (V_act a) (hrem_valid.1 s hs).2.1).symm
    rw [hr_toSet]
    have hzip := zipWith_mul_eq_stepIntegral remBank (List.ofFn w_phys) List.length_ofFn (V_act a)
    have hget : (fun r : Fin remBank.segs.length =>
        (List.ofFn w_phys).get (r.cast List.length_ofFn.symm)) = w_phys := by
      funext r; simp
    rw [hget] at hzip
    exact hzip
  -- Nonzero refund card bound
  have href_card_le :
      (Finset.univ.filter (fun b : Fin k => ∃ r, refund_phys b r ≠ 0)).card ≤
        2 * H_levels k + 4 := by
    refine le_trans (Finset.card_le_card ?_) hcards
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rcases hb with ⟨r, hne⟩
    dsimp only [refund_phys] at hne
    obtain ⟨idx, hEq⟩ := liftStepFn_eq_some_idx bank C_rem_unit (refund_unit b) r
    rw [hEq] at hne
    dsimp [refund_unit, wslotsRefundWithOne] at hne
    split_ifs at hne with hlt
    · have hmem : (sortedPosWSlots E_div)[idx.val]'hlt ∈ E_div :=
        List.mem_of_mem_filter ((perm_sortWSlots _).mem_iff.mp (List.getElem_mem hlt))
      exact ⟨_, hmem, hne⟩
    · exact absurd rfl hne
  -- Logical-atom bounds
  have hatom_ref : numLogicalAtoms remBank refund_phys ≤ (1000 * (k + 2)) ^ 10 := by
    calc numLogicalAtoms remBank refund_phys
        ≤ max 1 C_rem_unit.segs.length :=
          numLogicalAtoms_restrictChart_liftStepFn bank C_rem_unit refund_unit
      _ ≤ E_div.length + 1 := max_le (Nat.le_add_left 1 _) hC_rem_len
      _ ≤ (1000 * (k + 2)) ^ 10 := hE_atoms
  have hatom_Q : numLogicalAtoms remBank (consStepFn Q_phys refund_phys) ≤
      (1000 * (k + 2)) ^ 10 := by
    calc numLogicalAtoms remBank (consStepFn Q_phys refund_phys)
        ≤ max 1 C_rem_unit.segs.length :=
          numLogicalAtoms_restrictChart_consStepFn bank C_rem_unit Q_unit refund_unit
      _ ≤ E_div.length + 1 := max_le (Nat.le_add_left 1 _) hC_rem_len
      _ ≤ (1000 * (k + 2)) ^ 10 := hE_atoms
  -- Assemble all 17 conjuncts of `TrialOutcome.Valid` for `.division`!
  simp only [TrialOutcome.Valid, hV_eq]
  refine ⟨hpre_valid, hrem_valid, hpre_disj, hpre_rem_disj, hpart_bank, hremVals, ?_, hG_sub,
    ?_, href_phys_nn, hw_floor, hw_phys_ge, href_card_le, hM_acct, ?_, ?_, hq_sm, hq_lg⟩
  · intro a b hab
    rw [hpreOpen a b hab, hpre_val a b]
  · intro a b habG habNot
    obtain ⟨w, hw_mem, hw_lead⟩ := hguard a b habG habNot
    refine ⟨w, hw_mem, ?_⟩
    rw [hrem_val a, hpre_val a w, hpre_val a b]
    exact hw_lead
  · intro a
    have hne : (G_div.neighbors a).Nonempty := ⟨M_acct a, G_div.mem_neighbors.mpr (hM_acct a)⟩
    have hi_M : (a, M_acct a) ∈ G_div.edges := hM_acct a
    rw [heff_int a]
    refine le_trans ?_ (hshort a)
    simp only [BipOpenGraph.rowShortfall, hne, ↓reduceDIte]
    refine Finset.sup'_le hne _ fun b hb => ?_
    have hab : (a, b) ∈ G_div.edges := G_div.mem_neighbors.mp hb
    rw [hpreOpen a b hab, hpreOpen a (M_acct a) hi_M, href_int a b, href_int a (M_acct a)]
    exact Finset.le_sup'
      (f := fun b' =>
        (scores a b' + (V_u a).val (slotListSet (preGrants b')) + wslotRefundVal (V_u a) E_div b') -
        (scores a (M_acct a) + (V_u a).val (slotListSet (preGrants (M_acct a))) +
          wslotRefundVal (V_u a) E_div (M_acct a))) hb
  · -- `ev.Valid 19000 10`
    have hw_nn : ∀ r, 0 ≤ w_phys r := fun r =>
      le_trans (by positivity : (0 : ℝ) ≤ (1000 * (k : ℝ)) ^ (-(84 : ℤ)))
        (hw_floor.trans (hw_phys_ge r))
    split_ifs with hex_nonpos
    · rcases hex_nonpos with ⟨a₀, ha₀⟩
      rw [heffVal_eq a₀] at ha₀
      have ha₀_eq : stepIntegral remBank w_phys (V_act a₀) = 0 :=
        le_antisymm ha₀ (stepIntegral_nonneg remBank hw_nn (V_act a₀))
      obtain ⟨a₁, ha₁⟩ := hex_pos
      rw [← heff_int a₁] at ha₁
      exact ⟨⟨a₀, ha₀_eq⟩, ⟨a₁, ha₁⟩, hatom_ref⟩
    · push Not at hex_nonpos
      have hall_pos : ∀ a : Fin k, 0 < stepIntegral remBank w_phys (V_act a) := by
        intro a
        rw [← heffVal_eq a]
        exact hex_nonpos a
      cases kind with
      | graph =>
          exact ⟨hall_pos, hwit, hatom_ref⟩
      | null =>
          rcases hwit with ⟨a₀, ha₀⟩
          rw [← heff_int a₀] at ha₀
          exact absurd (hall_pos a₀) (by rw [ha₀]; exact lt_irrefl 0)
      | measured =>
          obtain ⟨hQ_bds, _, _, hgap⟩ := hwit
          refine ⟨hall_pos, ?_, le_rfl, ?_, hatom_Q⟩
          · intro r
            obtain ⟨idx, hEq⟩ := liftStepFn_eq_some_idx bank C_rem_unit Q_unit r
            rw [hEq]
            dsimp [Q_unit, wslotsStatWithOne]
            split_ifs with hlt
            · have hmem : (sortedPosWSlots E_div)[idx.val]'hlt ∈ E_div :=
                List.mem_of_mem_filter ((perm_sortWSlots _).mem_iff.mp (List.getElem_mem hlt))
              exact hQ_bds _ hmem
            · exact ⟨le_rfl, zero_le_one⟩
          · rw [hstat_int i₁, hstat_int i₂, heff_int i₁, heff_int i₂]
            exact hgap

/-- Canonical `[0, 1]` partition charts for a completion `(fullGrants : Fin k → List CakeSlot)`
covering `(0, 1]`, assigning `{1}` to title `0`. -/
def unitCompletionCharts {k : ℕ} (hk1 : 1 ≤ k)
    (fullGrants : Fin k → List CakeSlot) (b : Fin k) : Chart :=
  if b = ⟨0, hk1⟩ then
    appendPointOne (slotsToValidChart (fullGrants b))
  else
    slotsToValidChart (fullGrants b)

/-- Compile a unit-interval completion `(fullGrants, M_fin)` covering `(0, 1]` into a physical
`TrialOutcome.completion` on `bank` using `0` Robertson–Webb queries. -/
def compileUnitCompletion {k : ℕ} (hk1 : 1 ≤ k)
    (bank : Chart)
    (fullGrants : Fin k → List CakeSlot)
    (M_fin : Fin k ≃ Fin k) : TrialOutcome k :=
  .completion (fun b => restrictChart bank (unitCompletionCharts hk1 fullGrants b)) M_fin

theorem compileUnitCompletion_spec {k : ℕ}
    (hk1 : 1 ≤ k)
    (V_act : Fin k → CakeValuation)
    (bank : Chart) (hbank : bank.Valid)
    (G : BipOpenGraph (Fin k) (Fin k))
    (scores : Fin k → Fin k → ℝ)
    (fullGrants : Fin k → List CakeSlot)
    (M_fin : Fin k ≃ Fin k)
    (hpw : ∀ b : Fin k, (fullGrants b).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (hdisj : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (slotListSet (fullGrants b₁)) (slotListSet (fullGrants b₂)))
    (hcov : (⋃ b : Fin k, slotListSet (fullGrants b)) = Set.Ioc 0 1)
    (hM_fin : G.IsPerfectMatching M_fin)
    (hfav : ∀ a b : Fin k, (a, b) ∈ G.edges →
      scores a b + (restrictValuation (V_act a) bank).val (slotListSet (fullGrants b)) ≤
        scores a (M_fin a) +
          (restrictValuation (V_act a) bank).val (slotListSet (fullGrants (M_fin a))))
    {n K : ℕ} {C_star C_w c_ord c_sp : ℝ} {q_small : ℕ}
    (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
    (hV_eq : ∀ a : Fin k, V (buyers a) = V_act a)
    (m : ℕ)
    (hq_sm : K < K_0_cutoff C_star → m ≤ q_small)
    (hq_lg : K_0_cutoff C_star ≤ K → (m : ℝ) ≤ GlobalComplexity.trialW C_w K 1) :
    TrialOutcome.Valid C_star C_w c_ord c_sp q_small 84 19000 4 10
      V buyers inPB inPT G bank scores
      (compileUnitCompletion hk1 bank fullGrants M_fin) m := by
  let V_u : Fin k → CakeValuation := fun a => restrictValuation (V_act a) bank
  let i₀ : Fin k := ⟨0, hk1⟩
  have hunit_valid : ∀ b : Fin k, (unitCompletionCharts hk1 fullGrants b).Valid := by
    intro b
    unfold unitCompletionCharts
    split_ifs
    · exact appendPointOne_valid (slotsToValidChart_valid (hpw b))
        (slotsToValidChart_subset_Ico _)
    · exact slotsToValidChart_valid (hpw b)
  have hunit_disj : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (unitCompletionCharts hk1 fullGrants b₁).toSet
        (unitCompletionCharts hk1 fullGrants b₂).toSet := by
    intro b₁ b₂ hne
    have hd0 := slotsToValidChart_disjoint (hdisj hne)
    have hnot1 : ∀ b : Fin k, (1 : ℝ) ∉ (slotsToValidChart (fullGrants b)).toSet :=
      fun b h1 => lt_irrefl 1 (slotsToValidChart_subset_Ico (fullGrants b) h1).2
    unfold unitCompletionCharts
    by_cases h1 : b₁ = i₀
    · have h2 : b₂ ≠ i₀ := fun h => hne (h1.trans h.symm)
      simp only [show i₀ = ⟨0, hk1⟩ from rfl] at h1 h2
      simp only [h1, h2, ↓reduceIte, appendPointOne_toSet]
      refine Disjoint.union_left (h1 ▸ hd0) ?_
      rw [Set.disjoint_singleton_left]
      exact hnot1 b₂
    · by_cases h2 : b₂ = i₀
      · simp only [show i₀ = ⟨0, hk1⟩ from rfl] at h1 h2
        simp only [h1, h2, ↓reduceIte, appendPointOne_toSet]
        refine Disjoint.union_right (h2 ▸ hd0) ?_
        rw [Set.disjoint_singleton_right]
        exact hnot1 b₁
      · simp only [show i₀ = ⟨0, hk1⟩ from rfl] at h1 h2
        simp only [h1, h2, ↓reduceIte]
        exact hd0
  have hunit_cov : (⋃ b : Fin k, (unitCompletionCharts hk1 fullGrants b).toSet) = Set.Icc 0 1 := by
    have hico := iUnion_slotsToValidChart_eq_Ico_of_iUnion_eq_Ioc fullGrants hcov
    have hsplit : (⋃ b : Fin k, (unitCompletionCharts hk1 fullGrants b).toSet) =
        (⋃ b : Fin k, (slotsToValidChart (fullGrants b)).toSet) ∪ {1} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_singleton_iff, unitCompletionCharts]
      constructor
      · rintro ⟨b, hxb⟩
        split_ifs at hxb with hb
        · rw [appendPointOne_toSet] at hxb
          exact hxb.elim (fun h => Or.inl ⟨b, h⟩) Or.inr
        · exact Or.inl ⟨b, hxb⟩
      · rintro (⟨b, hxb⟩ | rfl)
        · refine ⟨b, ?_⟩
          split_ifs
          · rw [appendPointOne_toSet]; exact Or.inl hxb
          · exact hxb
        · refine ⟨⟨0, hk1⟩, ?_⟩
          simp [appendPointOne_toSet]
    rw [hsplit, hico]
    exact Set.Ico_union_right zero_le_one
  have hunit_val : ∀ a b : Fin k,
      (V_act a).val (restrictChart bank (unitCompletionCharts hk1 fullGrants b)).toSet =
        (V_u a).val (slotListSet (fullGrants b)) := by
    intro a b
    rw [restrictChart_val]
    unfold unitCompletionCharts
    split_ifs
    · rw [appendPointOne_val (V_u a) (slotsToValidChart_subset_Ico _),
        slotsToValidChart_val (V_u a) (hpw b)]
    · exact slotsToValidChart_val (V_u a) (hpw b)
  simp only [compileUnitCompletion, TrialOutcome.Valid, hV_eq]
  refine ⟨fun b => restrictChart_valid hbank (hunit_valid b), ?_, ?_, hM_fin, ?_, hq_sm, hq_lg⟩
  · intro b₁ b₂ hne
    rw [restrictChart_toSet, restrictChart_toSet]
    exact (hunit_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  · ext x
    simp only [Set.mem_iUnion, restrictChart_toSet]
    constructor
    · rintro ⟨b, hxb, _⟩; exact hxb
    · intro hxb
      have hxicc : x ∈ Set.Icc (0 : ℝ) 1 := hbank.subset_cake hxb
      rw [← hunit_cov, Set.mem_iUnion] at hxicc
      rcases hxicc with ⟨b, hxb'⟩
      exact ⟨b, hxb, hxb'⟩
  · intro a b hab
    rw [hunit_val a b, hunit_val a (M_fin a)]
    exact hfav a b hab

/-- Compile a unit-interval continuation `(fullGrants, tail, G', newScores, M')` covering `(0, 1]`
into a physical `TrialOutcome.continuation` on `bank`, evaluating `tailVals` in at most `2 * k`
physical Robertson–Webb queries. -/
def compileUnitContinuation {k : ℕ}
    (bank : Chart) (bvals : Fin k → List ℝ)
    (fullGrants : Fin k → List CakeSlot)
    (tail : CakeSlot)
    (G' : BipOpenGraph (Fin k) (Fin k))
    (newScores : Fin k → Fin k → ℝ)
    (M' : Fin k ≃ Fin k) : RWTree k (TrialOutcome k) :=
  let C_tail_pos : Chart := slotsToValidChart [tail]
  let C_tail_unit : Chart := appendPointOne C_tail_pos
  let tail_phys : Chart := restrictChart bank C_tail_unit
  let grants_phys : Fin k → Chart :=
    fun b => restrictChart bank (slotsToValidChart (fullGrants b))
  (evalRestrictedChartVals bank C_tail_unit bvals).map fun tailVals =>
    .continuation grants_phys tail_phys tailVals G' newScores M'

theorem compileUnitContinuation_spec {k : ℕ}
    (V_act : Fin k → CakeValuation)
    (bank : Chart) (bvals : Fin k → List ℝ)
    (hbank : bank.Valid)
    (hbvals : ∀ a : Fin k, bvals a = bank.segs.map (fun s => (V_act a).val (Set.Icc s.a s.b)))
    (G G' : BipOpenGraph (Fin k) (Fin k))
    (scores newScores : Fin k → Fin k → ℝ)
    (fullGrants : Fin k → List CakeSlot)
    (tail : CakeSlot)
    (M' : Fin k ≃ Fin k)
    (hpw : ∀ b : Fin k, (fullGrants b).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet))
    (hdisj : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (slotListSet (fullGrants b₁)) (slotListSet (fullGrants b₂)))
    (hdisj_tail : ∀ b : Fin k, Disjoint (slotListSet (fullGrants b)) tail.toSet)
    (hcov : (⋃ b : Fin k, slotListSet (fullGrants b)) ∪ tail.toSet = Set.Ioc 0 1)
    (htail_pos : ∀ a : Fin k, 0 < (restrictValuation (V_act a) bank).val tail.toSet)
    (hopen : ∀ a b : Fin k, (a, b) ∈ G'.edges →
      newScores a b = scores a b + (restrictValuation (V_act a) bank).val (slotListSet (fullGrants b)))
    (hG'_sub : G'.edges ⊆ G.edges)
    (hG'_lt : G'.numEdges < G.numEdges)
    (hM' : G'.IsPerfectMatching M')
    (hshort : ∀ a : Fin k,
      G'.rowShortfall newScores M' a ≤
        tauParam k * (restrictValuation (V_act a) bank).val tail.toSet)
    (hlead : ∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G'.edges →
      12 * (restrictValuation (V_act a) bank).val tail.toSet <
        (scores a (M' a) +
            (restrictValuation (V_act a) bank).val (slotListSet (fullGrants (M' a)))) -
          (scores a b + (restrictValuation (V_act a) bank).val (slotListSet (fullGrants b)))) :
    RWTree.Spec V_act
      (fun out =>
        ∀ {n K : ℕ} {C_star C_w c_ord c_sp : ℝ} {q_small : ℕ}
          (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K),
          (∀ a : Fin k, V (buyers a) = V_act a) →
          ∀ m : ℕ,
            (K < K_0_cutoff C_star → m ≤ q_small) →
            (K_0_cutoff C_star ≤ K →
              ∃ totalCharge : ℝ,
                (m : ℝ) ≤ totalCharge ∧
                PhaseProgressChain C_w c_ord c_sp inPB inPT G G' totalCharge) →
            TrialOutcome.Valid C_star C_w c_ord c_sp q_small 84 19000 4 10
              V buyers inPB inPT G bank scores out m)
      (2 * k)
      (compileUnitContinuation bank bvals fullGrants tail G' newScores M') := by
  let V_u : Fin k → CakeValuation := fun a => restrictValuation (V_act a) bank
  set C_tail_pos : Chart := slotsToValidChart [tail]
  set C_tail_unit : Chart := appendPointOne C_tail_pos
  have hpw_tail : ([tail] : List CakeSlot).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
    List.pairwise_singleton _ tail
  have hC_pos_valid : C_tail_pos.Valid := slotsToValidChart_valid hpw_tail
  have hC_pos_sub : C_tail_pos.toSet ⊆ Set.Ico 0 1 := slotsToValidChart_subset_Ico [tail]
  have hC_unit_valid : C_tail_unit.Valid := appendPointOne_valid hC_pos_valid hC_pos_sub
  have hC_pos_len : C_tail_pos.segs.length ≤ 1 := by
    dsimp only [C_tail_pos, slotsToValidChart]
    rw [List.length_map, (perm_sortSlots _).length_eq]
    exact (List.length_filter_le _ [tail]).trans (by simp)
  have hev_spec := (evalRestrictedChartVals_appendPointOne_spec V_act bank C_tail_pos bvals
    hbank hbvals).mono_budget
    (calc 2 * k * C_tail_pos.segs.length ≤ 2 * k * 1 := Nat.mul_le_mul_left (2 * k) hC_pos_len
      _ = 2 * k := Nat.mul_one _)
  unfold compileUnitContinuation
  refine rwSpec_map hev_spec fun tailVals htailVals => ?_
  intro n K C_star C_w c_ord c_sp q_small V buyers inPB inPT hV_eq m hq_sm hq_lg
  set tail_phys : Chart := restrictChart bank C_tail_unit
  set grants_phys : Fin k → Chart :=
    fun b => restrictChart bank (slotsToValidChart (fullGrants b))
  have hgrants_val : ∀ a b : Fin k,
      (V_act a).val (grants_phys b).toSet = (V_u a).val (slotListSet (fullGrants b)) := by
    intro a b
    rw [restrictChart_val, slotsToValidChart_val (V_u a) (hpw b)]
  have htail_val : ∀ a : Fin k,
      (V_act a).val tail_phys.toSet = (V_u a).val tail.toSet := by
    intro a
    rw [restrictChart_val, show C_tail_unit = appendPointOne C_tail_pos from rfl,
      appendPointOne_val (V_u a) hC_pos_sub, slotsToValidChart_val (V_u a) hpw_tail,
      slotListSet_singleton]
  have hgrants_disj : Pairwise fun b₁ b₂ : Fin k =>
      Disjoint (grants_phys b₁).toSet (grants_phys b₂).toSet := by
    intro b₁ b₂ hne
    rw [restrictChart_toSet, restrictChart_toSet]
    exact (slotsToValidChart_disjoint (hdisj hne)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hgrants_tail_disj : ∀ b : Fin k, Disjoint (grants_phys b).toSet tail_phys.toSet := by
    intro b
    rw [restrictChart_toSet, restrictChart_toSet]
    refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
    rw [show C_tail_unit = appendPointOne C_tail_pos from rfl, appendPointOne_toSet]
    have hd_slot : Disjoint (slotListSet (fullGrants b)) (slotListSet [tail]) := by
      rw [slotListSet_singleton]; exact hdisj_tail b
    refine Disjoint.union_right (slotsToValidChart_disjoint hd_slot) ?_
    rw [Set.disjoint_singleton_right]
    exact fun h1 => lt_irrefl 1 (slotsToValidChart_subset_Ico (fullGrants b) h1).2
  have hpart_bank : (⋃ b : Fin k, (grants_phys b).toSet) ∪ tail_phys.toSet = bank.toSet := by
    let fam : Option (Fin k) → List CakeSlot
      | some b => fullGrants b
      | none => [tail]
    have hfam_cov : (⋃ o : Option (Fin k), slotListSet (fam o)) = Set.Ioc 0 1 := by
      rw [← hcov]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro ⟨o, hx⟩
        cases o with
        | some b => exact Or.inl ⟨b, hx⟩
        | none =>
            dsimp only [fam] at hx
            rw [slotListSet_singleton] at hx
            exact Or.inr hx
      · rintro (⟨b, hx⟩ | hx)
        · exact ⟨some b, hx⟩
        · refine ⟨none, ?_⟩
          dsimp only [fam]
          rwa [slotListSet_singleton]
    have hfam_ico := iUnion_slotsToValidChart_eq_Ico_of_iUnion_eq_Ioc fam hfam_cov
    have hunit_cov :
        (⋃ b : Fin k, (slotsToValidChart (fullGrants b)).toSet) ∪ C_tail_unit.toSet =
          Set.Icc 0 1 := by
      rw [show C_tail_unit = appendPointOne C_tail_pos from rfl, appendPointOne_toSet,
        ← Set.union_assoc]
      have hlhs : (⋃ b : Fin k, (slotsToValidChart (fullGrants b)).toSet) ∪ C_tail_pos.toSet =
          ⋃ o : Option (Fin k), (slotsToValidChart (fam o)).toSet := by
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, fam, C_tail_pos]
        exact ⟨fun h => h.elim (fun ⟨b, hb⟩ => ⟨some b, hb⟩) (fun hn => ⟨none, hn⟩),
          fun ⟨o, ho⟩ => match o with | some b => Or.inl ⟨b, ho⟩ | none => Or.inr ho⟩
      rw [hlhs, hfam_ico]
      exact Set.Ico_union_right zero_le_one
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, grants_phys, tail_phys, restrictChart_toSet]
    constructor
    · rintro (⟨b, hxb, _⟩ | ⟨hxb, _⟩) <;> exact hxb
    · intro hxb
      have hxicc : x ∈ Set.Icc (0 : ℝ) 1 := hbank.subset_cake hxb
      rw [← hunit_cov] at hxicc
      rcases hxicc with h1 | h2
      · rw [Set.mem_iUnion] at h1
        rcases h1 with ⟨b, hxb'⟩
        exact Or.inl ⟨b, hxb, hxb'⟩
      · exact Or.inr ⟨hxb, h2⟩
  simp only [TrialOutcome.Valid, hV_eq]
  refine ⟨fun b => restrictChart_valid hbank (slotsToValidChart_valid (hpw b)),
    restrictChart_valid hbank hC_unit_valid,
    fun a => (htail_val a).symm ▸ htail_pos a,
    hgrants_disj, hgrants_tail_disj, hpart_bank, htailVals,
    fun a b hab => by rw [hopen a b hab, hgrants_val a b],
    hG'_sub, hG'_lt, hM',
    fun a => by rw [htail_val a]; exact hshort a,
    fun a b hab hnot => by
      rw [htail_val a, hgrants_val a (M' a), hgrants_val a b]
      exact hlead a b hab hnot,
    hq_sm, hq_lg⟩

/-! ### 3.3: Component 3 — Entrance Shortfall Tightener (`tauParam k` → `uContBudget` ≤ `tau_0_tol`) -/

/-- Per-level continuation settlement allowance `ε_g = τ_0(k) / (100 * k)` (Section G.2). -/
def continuationEpsG (k : ℕ) : ℝ :=
  tau_0_tol TK.T_trial k / (100 * (k : ℝ))

/-- Depth-`j` continuation shortfall budget `u_j = (H + 2 - j) * ε_g` (Section G.2 / G.3). -/
def uContBudget (H k j : ℕ) : ℝ :=
  continuationBudget H j (continuationEpsG k)

lemma uContBudget_step {H k j : ℕ} (hj : j ≤ H + 1) :
    uContBudget H k (j + 1) + continuationEpsG k = uContBudget H k j :=
  (continuation_shortfall_step_eq_u_j hj (continuationEpsG k)).1

lemma four_mul_ent_tol_le_uContBudget (H : ℕ) {k j : ℕ} (hk1 : 1 ≤ k) (hj : j ≤ H + 1) :
    4 * (N_prec k)⁻¹ ^ 40 ≤ uContBudget H k j := by
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hN_ge : (1000 : ℝ) ≤ N_prec k := by unfold N_prec; linarith
  have hN_pos : 0 < N_prec k := by linarith
  have h1_le_sub : (1 : ℝ) ≤ ((H + 2 - j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ H + 2 - j)
  have h100k_le_N : 100 * (k : ℝ) ≤ N_prec k := by unfold N_prec; linarith
  have h4_le_N4 : (4 : ℝ) ≤ (N_prec k) ^ 4 := by
    have : (1000 : ℝ) ^ 4 ≤ (N_prec k) ^ 4 := pow_le_pow_left₀ (by norm_num) hN_ge 4
    linarith [show (4 : ℝ) ≤ 1000 ^ 4 by norm_num]
  have heps_ge : (N_prec k)⁻¹ ^ 36 ≤ continuationEpsG k := by
    unfold continuationEpsG tau_0_tol TK.T_trial
    rw [pow_succ (N_prec k)⁻¹ 35, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h100k_le_N
  have h4_le_36 : 4 * (N_prec k)⁻¹ ^ 40 ≤ (N_prec k)⁻¹ ^ 36 := by
    have hsplit : (N_prec k)⁻¹ ^ 40 = (N_prec k)⁻¹ ^ 36 * ((N_prec k) ^ 4)⁻¹ := by
      rw [← inv_pow, show (40 : ℕ) = 36 + 4 from rfl, pow_add, inv_pow]
    rw [hsplit, ← mul_assoc, mul_comm 4, mul_assoc]
    have hmul : 4 * ((N_prec k) ^ 4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact h4_le_N4
    exact mul_le_of_le_one_right (by positivity) hmul
  calc 4 * (N_prec k)⁻¹ ^ 40
      ≤ (N_prec k)⁻¹ ^ 36 := h4_le_36
    _ ≤ continuationEpsG k := heps_ge
    _ = 1 * continuationEpsG k := (one_mul _).symm
    _ ≤ ((H + 2 - j : ℕ) : ℝ) * continuationEpsG k :=
        mul_le_mul_of_nonneg_right h1_le_sub (by unfold continuationEpsG tau_0_tol N_prec; positivity)
    _ = uContBudget H k j := rfl

lemma uContBudget_le_tau_0_tol {H k j : ℕ} (hk1 : 1 ≤ k) (hj1 : 1 ≤ j) (hHk : H + 1 < 100 * k) :
    uContBudget H k j ≤ tau_0_tol TK.T_trial k := by
  unfold uContBudget continuationBudget continuationEpsG
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hτ_nn : 0 ≤ tau_0_tol TK.T_trial k := by unfold tau_0_tol N_prec; positivity
  have hsub : ((H + 2 - j : ℕ) : ℝ) ≤ 100 * (k : ℝ) := by
    have : H + 2 - j ≤ 100 * k := by omega
    exact_mod_cast this
  calc ((H + 2 - j : ℕ) : ℝ) * (tau_0_tol TK.T_trial k / (100 * (k : ℝ)))
      ≤ (100 * (k : ℝ)) * (tau_0_tol TK.T_trial k / (100 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hsub (by positivity)
    _ = tau_0_tol TK.T_trial k := mul_div_cancel₀ _ (by positivity)

lemma tau_0_tol_le_tauParam {k : ℕ} (hk1 : 1 ≤ k) :
    tau_0_tol TK.T_trial k ≤ tauParam k := by
  unfold tau_0_tol TK.T_trial tauParam N_prec
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hN1 : (1 : ℝ) ≤ 1000 * (k : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < 1000 * (k : ℝ) := by linarith
  have hz : (1000 * (k : ℝ)) ^ (-12 : ℤ) = (1000 * (k : ℝ))⁻¹ ^ 12 := by
    rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  change (1000 * (k : ℝ))⁻¹ ^ 35 ≤ (1000 * (k : ℝ)) ^ (-12 : ℤ)
  rw [hz]
  exact pow_le_pow_of_le_one (inv_nonneg.mpr hN_pos.le) (inv_le_one_of_one_le₀ hN1) (by norm_num)

/-- Result of the unit-interval entrance shortfall tightener (`tightenEntranceUnit`). -/
inductive EntranceTightenResult (k : ℕ)
  | passed
      (preGrants : Fin k → CakeSlot)
      (remSlot : CakeSlot)
      (remVal : Fin k → ℝ)
      (newOpenScores : Fin k → Fin k → ℝ)
      (M_opt : Fin k ≃ Fin k)
  | failed
      (E_div : List (WeightedSlot (Fin k)))
      (i₁ i₂ : Fin k)

/-- Tighten root entrance row shortfalls from `tauParam k = (1000 * k)^{-12}` to
`4 * (1000 * k)^{-40} ≤ uContBudget ≤ tau_0_tol TK.T_trial k` on the unit interval `(0, 1]`
using `2 * k + G.numEdges` unit Robertson–Webb queries! -/
def tightenEntranceUnit {k : ℕ} (hk2 : 2 ≤ k)
    (G : BipOpenGraph (Fin k) (Fin k))
    (B_init : Fin k → ℝ)
    (scores : Fin k → Fin k → ℝ)
    (M₀ : Fin k ≃ Fin k) : RWTree k (EntranceTightenResult k) :=
  let hk1 : 1 ≤ k := le_trans (by norm_num) hk2
  let i₀ : Fin k := ⟨0, by omega⟩
  let a_norm : Fin k → Fin k → ℝ := fun a b => scores a b / B_init a
  let M_opt : Fin k ≃ Fin k :=
    if hok : ∃ (M_star : Fin k ≃ Fin k) (p : Fin k → ℝ),
        G.IsPerfectMatching M_star ∧
        G.IsSupportingSubsidy a_norm M_star p ∧
        (∑ b : Fin k, p b) ≤ 1 / 4 then
      Classical.choose hok
    else
      M₀
  let p : Fin k → ℝ :=
    if hok : ∃ (M_star : Fin k ≃ Fin k) (p : Fin k → ℝ),
        G.IsPerfectMatching M_star ∧
        G.IsSupportingSubsidy a_norm M_star p ∧
        (∑ b : Fin k, p b) ≤ 1 / 4 then
      Classical.choose (Classical.choose_spec hok)
    else
      fun _ => 0
  let refFrac : Fin k → ℝ := fun b => p b + ((1 / 4 : ℝ) - ∑ b' : Fin k, p b') / (k : ℝ)
  let quota : Fin k → ℝ := fun b => refFrac b * B_init i₀
  let ε_ent : ℝ := (N_prec k)⁻¹ ^ 40
  (RWTree.cut i₀ 0 ((1 / 4 : ℝ) * B_init i₀) RWTree.pure).bind fun x_head =>
    let headSlot : CakeSlot := unitCakeSlot.prefixAt x_head
    let remSlot : CakeSlot := unitCakeSlot.suffixAt x_head
    (cutConsecutiveSubslots i₀ k hk1 headSlot quota).bind fun preSub =>
      (evalSlotListOnFinset [remSlot] Finset.univ).bind fun remVal =>
        (runFin k (fun b => evalSlotListOnFinset [preSub b] (G.readers b))).map fun obs =>
          let openVal : Fin k → Fin k → ℝ := fun a b => obs b a
          if hFailRem : ∃ a : Fin k, ε_ent < |remVal a / B_init a - (3 / 4 : ℝ)| then
            let a_bad := Classical.choose hFailRem
            let qa := remVal a_bad / B_init a_bad
            let qb : ℝ := 3 / 4
            let E₀ : List (WeightedSlot (Fin k)) := [⟨unitCakeSlot, fun _ => 0, 0⟩]
            let E' := buildIndicatorUnspent E₀ [remSlot] 1 ((qa + qb) / 2)
            .failed E' a_bad i₀
          else if hFailEdge : ∃ e ∈ G.edges,
              ε_ent < |openVal e.1 e.2 / B_init e.1 - refFrac e.2| then
            let e_bad := Classical.choose hFailEdge
            let qa := openVal e_bad.1 e_bad.2 / B_init e_bad.1
            let qb := refFrac e_bad.2
            let E₀ : List (WeightedSlot (Fin k)) := [⟨unitCakeSlot, fun _ => 0, 0⟩]
            let E' := buildIndicatorUnspent E₀ [preSub e_bad.2] 1 ((qa + qb) / 2)
            .failed E' e_bad.1 i₀
          else
            let newScores : Fin k → Fin k → ℝ := fun a b => scores a b + openVal a b
            .passed preSub remSlot remVal newScores M_opt

theorem tightenEntranceUnit_spec {k : ℕ} (hk2 : 2 ≤ k)
    (V_u : Fin k → CakeValuation)
    (G : BipOpenGraph (Fin k) (Fin k))
    (B_init : Fin k → ℝ)
    (scores : Fin k → Fin k → ℝ)
    (M₀ : Fin k ≃ Fin k)
    (hB_init : ∀ a : Fin k, B_init a = (V_u a).val (Set.Ioc 0 1))
    (hB_pos : ∀ a : Fin k, 0 < B_init a)
    (hM₀ : G.IsPerfectMatching M₀)
    (hshort₀ : ∀ a : Fin k, G.rowShortfall scores M₀ a ≤ tauParam k * B_init a) :
    RWTree.Spec V_u
      (fun out =>
        match out with
        | .passed preGrants remSlot remVal newOpenScores M_opt =>
            Pairwise (fun b₁ b₂ : Fin k => Disjoint (preGrants b₁).toSet (preGrants b₂).toSet) ∧
            (∀ b : Fin k, Disjoint (preGrants b).toSet remSlot.toSet) ∧
            (⋃ b : Fin k, (preGrants b).toSet) ∪ remSlot.toSet = Set.Ioc 0 1 ∧
            (∀ a : Fin k, remVal a = (V_u a).val remSlot.toSet) ∧
            (∀ a : Fin k, (1 / 2 : ℝ) * B_init a ≤ remVal a ∧ 0 < remVal a) ∧
            G.IsPerfectMatching M_opt ∧
            (∀ a b : Fin k, (a, b) ∈ G.edges →
              newOpenScores a b = scores a b + (V_u a).val (preGrants b).toSet) ∧
            (∀ a : Fin k, G.rowShortfall newOpenScores M_opt a ≤
              4 * (N_prec k)⁻¹ ^ 40 * remVal a)
        | .failed E_div i₁ i₂ =>
            E_div.length ≤ 3 ∧
            (E_div.map WeightedSlot.slot).Pairwise
              (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
            wslotSet E_div = Set.Ioc 0 1 ∧
            (∀ e ∈ E_div, ∀ b : Fin k, e.refund b = 0) ∧
            (∀ e ∈ E_div, wslotResidual e = 1) ∧
            (∀ e ∈ E_div, 0 ≤ e.stat ∧ e.stat ≤ 1) ∧
            (∀ a : Fin k, wslotEffVal (V_u a) E_div = B_init a ∧
              0 < wslotEffVal (V_u a) E_div) ∧
            (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
              |wslotStatInt (V_u i₁) E_div / wslotEffVal (V_u i₁) E_div -
                wslotStatInt (V_u i₂) E_div / wslotEffVal (V_u i₂) E_div|)
      (2 * k + G.numEdges)
      (tightenEntranceUnit hk2 G B_init scores M₀) := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  let i₀ : Fin k := ⟨0, by omega⟩
  let a_norm : Fin k → Fin k → ℝ := fun a b => scores a b / B_init a
  have hshort_norm : ∀ a : Fin k, G.rowShortfall a_norm M₀ a ≤ tauParam k := by
    intro a
    have hBa := hB_pos a
    unfold BipOpenGraph.rowShortfall
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun b hb => ?_
      have h1 := (G.sub_le_rowShortfall scores M₀ (G.mem_neighbors.mp hb)).trans (hshort₀ a)
      dsimp [a_norm]
      rw [← sub_div, div_le_iff₀ hBa]
      exact h1
    · exact tauParam_nonneg k
  have hok_ex : ∃ (M_star : Fin k ≃ Fin k) (p : Fin k → ℝ),
      G.IsPerfectMatching M_star ∧
      G.IsSupportingSubsidy a_norm M_star p ∧
      (∑ b : Fin k, p b) ≤ 1 / 4 := by
    obtain ⟨M_star, p, hM, hsupp, _, hsum⟩ :=
      exists_supporting_subsidy_of_shortfall G a_norm M₀ hM₀ (tauParam_nonneg k) hshort_norm
    refine ⟨M_star, p, hM, hsupp, hsum.trans ?_⟩
    rw [Fintype.card_fin]
    unfold tauParam
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    change (k : ℝ) ^ 2 * ((1000 * (k : ℝ)) ^ 12)⁻¹ ≤ 1 / 4
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hk2_12 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 12 := pow_le_pow_right₀ hk_r (by norm_num)
    have h1000 : (4 : ℝ) ≤ (1000 : ℝ) ^ 12 := by norm_num
    calc (k : ℝ) ^ 2 * 4 = 4 * (k : ℝ) ^ 2 := mul_comm _ _
      _ ≤ (1000 : ℝ) ^ 12 * (k : ℝ) ^ 12 :=
          mul_le_mul h1000 hk2_12 (by positivity) (by positivity)
      _ = 1 * (1000 * (k : ℝ)) ^ 12 := by rw [← mul_pow, one_mul]
  unfold tightenEntranceUnit
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hok_ex), dite_eq_left_of_eq_true (eq_true hok_ex)]
  set M_opt : Fin k ≃ Fin k := Classical.choose hok_ex
  set p : Fin k → ℝ := Classical.choose (Classical.choose_spec hok_ex)
  obtain ⟨hM_opt, hp_supp, hp_sum⟩ := Classical.choose_spec (Classical.choose_spec hok_ex)
  set refFrac : Fin k → ℝ := fun b => p b + ((1 / 4 : ℝ) - ∑ b' : Fin k, p b') / (k : ℝ)
  set quota : Fin k → ℝ := fun b => refFrac b * B_init i₀
  set ε_ent : ℝ := (N_prec k)⁻¹ ^ 40
  have hrefFrac_nn : ∀ b : Fin k, 0 ≤ refFrac b := fun b =>
    add_nonneg (hp_supp.1 b) (div_nonneg (by linarith) hk_pos.le)
  have hrefFrac_sum : ∑ b : Fin k, refFrac b = 1 / 4 := by
    dsimp [refFrac]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hk_pos.ne']
    ring
  have hquota_nn : ∀ b : Fin k, 0 ≤ quota b :=
    fun b => mul_nonneg (hrefFrac_nn b) (hB_pos i₀).le
  have hBi0_icc : B_init i₀ = (V_u i₀).val (Set.Icc 0 1) := by
    rw [hB_init i₀, LastScale.val_Ioc_eq_val_Icc (V_u i₀) zero_le_one]
  -- Step 1: Cut `x_head` (`1` query)
  have hcut1 : RWTree.Spec V_u
      (fun x_head =>
        0 ≤ x_head ∧ x_head ≤ 1 ∧
        (V_u i₀).val (unitCakeSlot.prefixAt x_head).toSet = (1 / 4 : ℝ) * B_init i₀ ∧
        (V_u i₀).val (unitCakeSlot.suffixAt x_head).toSet = (3 / 4 : ℝ) * B_init i₀)
      1
      (RWTree.cut i₀ 0 ((1 / 4 : ℝ) * B_init i₀) RWTree.pure) := by
    refine .cut le_rfl zero_le_one (by linarith [hB_pos i₀])
      (by rw [← hBi0_icc]; linarith [hB_pos i₀])
      fun x hx0 hx1 hxval => .pure ⟨hx0, hx1, ?_, ?_⟩
    · have hc : unitCakeSlot.clamp x = x := by
        unfold CakeSlot.clamp unitCakeSlot; simp [min_eq_left hx1, max_eq_right hx0]
      have hp_val : (V_u i₀).val (unitCakeSlot.prefixAt x).toSet = (1 / 4 : ℝ) * B_init i₀ := by
        change (V_u i₀).val (Set.Ioc 0 (unitCakeSlot.clamp x)) = _
        rw [hc, LastScale.val_Ioc_eq_val_Icc (V_u i₀) hx0, hxval]
      exact hp_val
    · have hc : unitCakeSlot.clamp x = x := by
        unfold CakeSlot.clamp unitCakeSlot; simp [min_eq_left hx1, max_eq_right hx0]
      have hp_val : (V_u i₀).val (unitCakeSlot.prefixAt x).toSet = (1 / 4 : ℝ) * B_init i₀ := by
        change (V_u i₀).val (Set.Ioc 0 (unitCakeSlot.clamp x)) = _
        rw [hc, LastScale.val_Ioc_eq_val_Icc (V_u i₀) hx0, hxval]
      have hu := cakeSlot_prefix_suffix_union unitCakeSlot x
      have hd := cakeSlot_prefix_suffix_disjoint unitCakeSlot x
      have htot : (V_u i₀).val (unitCakeSlot.prefixAt x).toSet +
          (V_u i₀).val (unitCakeSlot.suffixAt x).toSet = B_init i₀ := by
        rw [← (V_u i₀).val_union_disjoint hd (unitCakeSlot.suffixAt x).measurableSet, hu,
          unitCakeSlot_toSet, ← hB_init i₀]
      linarith
  have hbud : 1 + ((k - 1) + (k + G.numEdges)) = 2 * k + G.numEdges := by omega
  rw [← hbud]
  refine hcut1.bind fun x_head ⟨_, _, hhead_i0, hrem_i0⟩ => ?_
  set headSlot : CakeSlot := unitCakeSlot.prefixAt x_head
  set remSlot : CakeSlot := unitCakeSlot.suffixAt x_head
  have hHR_disj : Disjoint headSlot.toSet remSlot.toSet :=
    cakeSlot_prefix_suffix_disjoint unitCakeSlot x_head
  have hHR_union : headSlot.toSet ∪ remSlot.toSet = Set.Ioc 0 1 :=
    cakeSlot_prefix_suffix_union unitCakeSlot x_head
  -- Step 2: Cut `headSlot` into `k` consecutive subslots (`k - 1` queries)
  have hquota_sum : ∑ b : Fin k, quota b = (V_u i₀).val headSlot.toSet := by
    dsimp [quota]
    rw [← Finset.sum_mul, hrefFrac_sum, hhead_i0]
  refine (cutConsecutiveSubslots_spec V_u i₀ k hk1 headSlot quota hquota_nn hquota_sum).bind
    fun preSub ⟨hpart_sub, hunion_sub, hvals_sub⟩ => ?_
  -- Step 3: Evaluate `remSlot` on all `k` buyers (`k` queries)
  have hrem_ev : RWTree.Spec V_u
      (fun remVal => ∀ a : Fin k, remVal a = (V_u a).val remSlot.toSet)
      k
      (evalSlotListOnFinset [remSlot] Finset.univ) := by
    have h1 := evalSlotListOnFinset_spec V_u [remSlot] (Finset.univ : Finset (Fin k))
    simp only [List.length_singleton, Finset.card_univ, Fintype.card_fin, Nat.one_mul,
      List.map_singleton, List.sum_singleton] at h1
    exact h1.mono_post fun fn hfn a => hfn a (Finset.mem_univ a)
  refine hrem_ev.bind fun remVal hremVal => ?_
  -- Step 4: Evaluate `preSub b` on `G.readers b` (`G.numEdges` queries)
  have hsum_readers : (∑ b : Fin k, 1 * (G.readers b).card) = G.numEdges := by
    simp only [one_mul]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun e : Fin k × Fin k => e.2) (s := G.edges) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    change (∑ b : Fin k, (G.readers b).card) = G.edges.card
    rw [hfib]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold BipOpenGraph.readers
    refine Finset.card_bij (fun a _ => (a, b))
      (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl⟩)
      (fun a₁ _ a₂ _ h => (Prod.mk.inj h).1)
      (fun e he => by
        obtain ⟨heG, rfl⟩ := Finset.mem_filter.mp he
        exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG⟩, rfl⟩)
  have hopen_ev := (spec_runFin (V := V_u) k
    (fun b fn => ∀ a ∈ G.readers b, fn a = (V_u a).val (preSub b).toSet)
    (fun b => 1 * (G.readers b).card)
    (fun b => evalSlotListOnFinset [preSub b] (G.readers b))
    (fun b => by
      have hs := evalSlotListOnFinset_spec V_u [preSub b] (G.readers b)
      simpa using hs)).mono_budget hsum_readers.le
  refine rwSpec_map hopen_ev fun obs hobs => ?_
  -- Helper for both failure branches via `wslot_lemma_F2_full_bank`!
  have hfail_helper : ∀ (S_bad : CakeSlot) (a_bad : Fin k),
      S_bad.toSet ⊆ Set.Ioc 0 1 →
      ε_ent < |(V_u a_bad).val S_bad.toSet / B_init a_bad -
        (V_u i₀).val S_bad.toSet / B_init i₀| →
      let qa := (V_u a_bad).val S_bad.toSet / B_init a_bad
      let qb := (V_u i₀).val S_bad.toSet / B_init i₀
      let E₀ : List (WeightedSlot (Fin k)) := [⟨unitCakeSlot, fun _ => 0, 0⟩]
      let E' := buildIndicatorUnspent E₀ [S_bad] 1 ((qa + qb) / 2)
      E'.length ≤ 3 ∧
      (E'.map WeightedSlot.slot).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
      wslotSet E' = Set.Ioc 0 1 ∧
      (∀ e ∈ E', ∀ b : Fin k, e.refund b = 0) ∧
      (∀ e ∈ E', wslotResidual e = 1) ∧
      (∀ e ∈ E', 0 ≤ e.stat ∧ e.stat ≤ 1) ∧
      (∀ a : Fin k, wslotEffVal (V_u a) E' = B_init a ∧ 0 < wslotEffVal (V_u a) E') ∧
      (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
        |wslotStatInt (V_u a_bad) E' / wslotEffVal (V_u a_bad) E' -
          wslotStatInt (V_u i₀) E' / wslotEffVal (V_u i₀) E'| := by
    intro S_bad a_bad hS_sub hgap_bad
    dsimp only
    let E₀ : List (WeightedSlot (Fin k)) := [⟨unitCakeSlot, fun _ => 0, 0⟩]
    have hE0_set : wslotSet E₀ = Set.Ioc 0 1 := by
      simp [E₀, wslotSet, unitCakeSlot_toSet]
    have hpw0 : (E₀.map WeightedSlot.slot).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) :=
      List.pairwise_singleton _ _
    have hXs_sub : slotListSet [S_bad] ⊆ wslotSet E₀ := by
      rw [slotListSet_singleton, hE0_set]; exact hS_sub
    have hres0 : ∀ e ∈ E₀, wslotResidual e = 1 := by
      intro e he; rcases List.mem_singleton.mp he with rfl; simp [wslotResidual]
    have hva_pos : 0 < (V_u a_bad).val (wslotSet E₀) := by
      rw [hE0_set, ← hB_init a_bad]; exact hB_pos a_bad
    have hvb_pos : 0 < (V_u i₀).val (wslotSet E₀) := by
      rw [hE0_set, ← hB_init i₀]; exact hB_pos i₀
    have hF2 := wslot_lemma_F2_full_bank [S_bad] zero_lt_one hpw0 hXs_sub
      (fun e he => (hres0 e he).ge) (fun e he => (hres0 e he).le)
      (fun e he _ => by rcases List.mem_singleton.mp he with rfl; exact le_rfl)
      (V_u a_bad) (V_u i₀) hva_pos hvb_pos
    simp only [slotListSet_singleton, hE0_set, ← hB_init a_bad, ← hB_init i₀] at hF2
    set qa := (V_u a_bad).val S_bad.toSet / B_init a_bad
    set qb := (V_u i₀).val S_bad.toSet / B_init i₀
    set E' := buildIndicatorUnspent E₀ [S_bad] 1 ((qa + qb) / 2)
    obtain ⟨hpw', hset', heff', _, hmem', _, _, hstat', _, _, hgap'⟩ := hF2
    have hlen' : E'.length ≤ 3 := by
      dsimp [E', E₀, buildIndicatorUnspent, splitFlaggedByList, splitFlaggedBy]
      simp
    have href0 : ∀ e' ∈ E', ∀ b : Fin k, e'.refund b = 0 := by
      intro e' he' b
      obtain ⟨e, he, hEq⟩ := hmem' e' he'
      rcases List.mem_singleton.mp he with rfl
      exact congrFun hEq b
    have hres1 : ∀ e' ∈ E', wslotResidual e' = 1 := by
      intro e' he'
      unfold wslotResidual
      simp [href0 e' he']
    have heff_all : ∀ a : Fin k, wslotEffVal (V_u a) E' = B_init a ∧ 0 < wslotEffVal (V_u a) E' := by
      intro a
      have h1 : wslotEffVal (V_u a) E' = B_init a := by
        rw [heff' (V_u a)]
        simp [E₀, wslotEffVal, wslotResidual, unitCakeSlot_toSet, hB_init a]
      exact ⟨h1, h1 ▸ hB_pos a⟩
    have hgap_19000 : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤ 1 * |qa - qb| / 2 := by
      have hN_ge : (1000 : ℝ) ≤ N_prec k := by
        unfold N_prec
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        linarith
      have hN1 : (1 : ℝ) ≤ N_prec k := by linarith
      have hN_pos : 0 < N_prec k := by linarith
      have hz : (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) = (N_prec k)⁻¹ ^ 19000 := by
        unfold N_prec
        rw [show (-(19000 : ℤ)) = -((19000 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
      rw [hz, one_mul]
      have h19000 : (N_prec k)⁻¹ ^ 19000 ≤ (N_prec k)⁻¹ ^ 41 :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hN_pos.le) (inv_le_one_of_one_le₀ hN1) (by norm_num)
      have h41 : (N_prec k)⁻¹ ^ 41 ≤ ε_ent / 2 := by
        dsimp [ε_ent]
        rw [pow_succ, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      linarith
    exact ⟨hlen', hpw', hset', href0, hres1, hstat', heff_all,
      hgap_19000.trans hgap'⟩
  -- Branch on Test A (`hFailRem`), Test B (`hFailEdge`), or Pass!
  split_ifs with hFailRem hFailEdge
  · set a_bad := Classical.choose hFailRem
    have hbad : ε_ent < |remVal a_bad / B_init a_bad - (3 / 4 : ℝ)| :=
      Classical.choose_spec hFailRem
    have hi0_share : (V_u i₀).val remSlot.toSet / B_init i₀ = 3 / 4 := by
      rw [hrem_i0, mul_div_cancel_right₀ _ (hB_pos i₀).ne']
    have hrem_sub : remSlot.toSet ⊆ Set.Ioc 0 1 := by
      rw [← hHR_union]; exact Set.subset_union_right
    have hres := hfail_helper remSlot a_bad hrem_sub (by rwa [← hremVal a_bad, hi0_share])
    dsimp only at hres ⊢
    rwa [← hremVal a_bad, hi0_share] at hres
  · set e_bad := Classical.choose hFailEdge
    obtain ⟨he_mem, he_gt⟩ := Classical.choose_spec hFailEdge
    have hobs_bad : obs e_bad.2 e_bad.1 = (V_u e_bad.1).val (preSub e_bad.2).toSet :=
      hobs e_bad.2 e_bad.1 (G.mem_readers.mpr he_mem)
    have hi0_share : (V_u i₀).val (preSub e_bad.2).toSet / B_init i₀ = refFrac e_bad.2 := by
      rw [hvals_sub e_bad.2, mul_div_cancel_right₀ _ (hB_pos i₀).ne']
    have hsub_ioc : (preSub e_bad.2).toSet ⊆ Set.Ioc 0 1 :=
      (hpart_sub.subset_shell e_bad.2).trans (by rw [← hHR_union]; exact Set.subset_union_left)
    have hres := hfail_helper (preSub e_bad.2) e_bad.1 hsub_ioc
      (by rwa [← hobs_bad, hi0_share])
    dsimp only at hres ⊢
    rwa [← hobs_bad, hi0_share] at hres
  · -- Both tests passed!
    push Not at hFailRem hFailEdge
    have hpw_pre : Pairwise fun b₁ b₂ : Fin k => Disjoint (preSub b₁).toSet (preSub b₂).toSet :=
      fun _ _ hne => hpart_sub.pairwise_disjoint hne
    have hdisj_rem : ∀ b : Fin k, Disjoint (preSub b).toSet remSlot.toSet :=
      fun b => hHR_disj.mono_left (hpart_sub.subset_shell b)
    have hunion_all : (⋃ b : Fin k, (preSub b).toSet) ∪ remSlot.toSet = Set.Ioc 0 1 := by
      rw [hunion_sub, hHR_union]
    have hε_le_quarter : ε_ent ≤ 1 / 4 := by
      dsimp [ε_ent]
      have hN_ge : (1000 : ℝ) ≤ N_prec k := by
        unfold N_prec
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        linarith
      have hinv_le : (N_prec k)⁻¹ ≤ 1 / 4 := by
        rw [← inv_eq_one_div]
        exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
      calc (N_prec k)⁻¹ ^ 40
          ≤ (N_prec k)⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity)
              (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
        _ ≤ 1 / 4 := by rw [pow_one]; exact hinv_le
    have hrem_floor : ∀ a : Fin k, (1 / 2 : ℝ) * B_init a ≤ remVal a ∧ 0 < remVal a := by
      intro a
      have hBa := hB_pos a
      have hlo := (abs_le.mp (hFailRem a)).1
      have h1 : ((3 / 4 : ℝ) - ε_ent) * B_init a ≤ remVal a := by
        have := mul_le_mul_of_nonneg_right (by linarith : (3 / 4 : ℝ) - ε_ent ≤ remVal a / B_init a)
          hBa.le
        rwa [div_mul_cancel₀ _ hBa.ne'] at this
      have h2 : (1 / 2 : ℝ) * B_init a ≤ ((3 / 4 : ℝ) - ε_ent) * B_init a :=
        mul_le_mul_of_nonneg_right (by linarith) hBa.le
      exact ⟨h2.trans h1, lt_of_lt_of_le (by positivity) (h2.trans h1)⟩
    have hopen_eq : ∀ a b : Fin k, (a, b) ∈ G.edges →
        scores a b + obs b a = scores a b + (V_u a).val (preSub b).toSet := by
      intro a b hab
      rw [hobs b a (G.mem_readers.mpr hab)]
    refine ⟨hpw_pre, hdisj_rem, hunion_all, hremVal, hrem_floor, hM_opt, hopen_eq, ?_⟩
    intro a
    have hBa := hB_pos a
    have haM : (a, M_opt a) ∈ G.edges := hM_opt a
    have hne : (G.neighbors a).Nonempty := ⟨M_opt a, G.mem_neighbors.mpr haM⟩
    simp only [BipOpenGraph.rowShortfall, hne, ↓reduceDIte]
    refine Finset.sup'_le hne _ fun b hb => ?_
    have hab : (a, b) ∈ G.edges := G.mem_neighbors.mp hb
    have hsupp_ab : scores a b / B_init a + refFrac b ≤
        scores a (M_opt a) / B_init a + refFrac (M_opt a) := by
      have hs := hp_supp.2 a b hab
      dsimp [a_norm, refFrac] at hs ⊢
      linarith
    have herr_b := (abs_le.mp (hFailEdge (a, b) hab)).2
    have herr_M := (abs_le.mp (hFailEdge (a, M_opt a) haM)).1
    have hdiv : ((scores a b + obs b a) - (scores a (M_opt a) + obs (M_opt a) a)) / B_init a ≤
        2 * ε_ent := by
      have hrew : ((scores a b + obs b a) - (scores a (M_opt a) + obs (M_opt a) a)) / B_init a =
          (scores a b / B_init a + obs b a / B_init a) -
            (scores a (M_opt a) / B_init a + obs (M_opt a) a / B_init a) := by
        field_simp [hBa.ne']
      rw [hrew]
      linarith
    have hmul : (scores a b + obs b a) - (scores a (M_opt a) + obs (M_opt a) a) ≤
        2 * ε_ent * B_init a := by
      have := mul_le_mul_of_nonneg_right hdiv hBa.le
      rwa [div_mul_cancel₀ _ hBa.ne'] at this
    have hB_le_2rem : B_init a ≤ 2 * remVal a := by linarith [(hrem_floor a).1]
    calc (scores a b + obs b a) - (scores a (M_opt a) + obs (M_opt a) a)
        ≤ 2 * ε_ent * B_init a := hmul
      _ ≤ 2 * ε_ent * (2 * remVal a) :=
          mul_le_mul_of_nonneg_left hB_le_2rem (by dsimp [ε_ent]; unfold N_prec; positivity)
      _ = 4 * (N_prec k)⁻¹ ^ 40 * remVal a := by dsimp [ε_ent]; ring

/-! ### 3.4: Parent-Class Consistency, Deduplicated Audience Bound, & Scale Fragmentation Caps -/

/-- `A` forms a single contiguous index range `[lo, hi)` under `titleOrder : Fin k ≃ Fin k`. -/
def IsBlockInOrder {k : ℕ} (titleOrder : Fin k ≃ Fin k) (A : Finset (Fin k)) : Prop :=
  ∃ lo hi : ℕ, ∀ t : Fin k, titleOrder t ∈ A ↔ (lo ≤ t.val ∧ t.val < hi)

lemma isBlockInOrder_singleton {k : ℕ} (titleOrder : Fin k ≃ Fin k) (l : Fin k) :
    IsBlockInOrder titleOrder {l} := by
  let t₀ := titleOrder.symm l
  refine ⟨t₀.val, t₀.val + 1, fun t => ?_⟩
  rw [Finset.mem_singleton]
  constructor
  · intro h
    have ht : t = t₀ := titleOrder.injective (h.trans (titleOrder.apply_symm_apply l).symm)
    subst ht; omega
  · intro ⟨h1, h2⟩
    have ht : t = t₀ := Fin.ext (by omega)
    rw [ht, titleOrder.apply_symm_apply]

/-- Incoming reader consistency at level `j` (`1 ≤ j₀ ≤ j ≤ H + 1`): either `j = 1`, or `j = j₀` is
a direct root entrance (`|G| ≤ 500 A_{j-1}`), or every title `l` in a retained component of `G` at
the parent cutoff `(d_{j-1}, 100 K / T_{j-1})` has a single incoming reader `rd` across `G.readers l`. -/
def ParentClassConsistent (K j₀ j : ℕ) {k n_v : ℕ}
    (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n_v) : Prop :=
  j = 1 ∨
  (j = j₀ ∧ (G.numEdges : ℝ) ≤ 500 * A_budget K (j - 1)) ∨
  ∀ l : Fin k,
    GlobalComplexity.IsRetainedComp G (GlobalComplexity.cutoffD K (j - 1))
      (100 * K / GlobalComplexity.scaleT (j - 1)) (Sum.inr l) →
    ∀ a ∈ G.readers l, ∀ b ∈ G.readers l, rd a = rd b

/-- Under `ParentClassConsistent K j₀ j G rd`, the deduplicated reader sum
`∑ l : Fin k, ((G.readers l).image rd).card` is always at most `500 * A_budget K (j - 1)`! -/
theorem sum_image_readers_le_of_parentClassConsistent
    {K k n_v j₀ j : ℕ}
    (hK : K_0_cutoff TK.C_star_trial ≤ K)
    (hkK : k ≤ K)
    (hj1 : 1 ≤ j) (hjH1 : j ≤ H_levels K + 1)
    (G : BipOpenGraph (Fin k) (Fin k)) (rd : Fin k → Fin n_v)
    (hcons : ParentClassConsistent K j₀ j G rd) :
    ((∑ l : Fin k, ((G.readers l).image rd).card : ℕ) : ℝ) ≤ 500 * A_budget K (j - 1) := by
  have h25 : 25600 ^ 50 ≤ K := le_trans TK.cutoff_25600_le_K_0_trial hK
  have hsum_le_edges : (∑ l : Fin k, ((G.readers l).image rd).card) ≤ G.numEdges := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun e : Fin k × Fin k => e.2) (s := G.edges) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    change (∑ l : Fin k, ((G.readers l).image rd).card) ≤ G.edges.card
    rw [hfib]
    refine Finset.sum_le_sum fun l _ => ?_
    refine Finset.card_image_le.trans ?_
    unfold BipOpenGraph.readers
    refine le_of_eq (Finset.card_bij (fun a _ => (a, l))
      (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl⟩)
      (fun a₁ _ a₂ _ h => (Prod.mk.inj h).1)
      (fun e he => by
        obtain ⟨heG, rfl⟩ := Finset.mem_filter.mp he
        exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG⟩, rfl⟩))
  rcases hcons with rfl | ⟨_, hroot⟩ | hret_const
  · -- `j = 1`: `G.numEdges ≤ k^2 ≤ K^2 = A_budget K 0 ≤ 500 * A_budget K 0`
    have hed : G.numEdges ≤ K ^ 2 := by
      calc G.edges.card ≤ Fintype.card (Fin k × Fin k) := Finset.card_le_univ _
        _ = k ^ 2 := by rw [Fintype.card_prod, Fintype.card_fin, sq]
        _ ≤ K ^ 2 := Nat.pow_le_pow_left hkK 2
    have h1 : ((∑ l : Fin k, ((G.readers l).image rd).card : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
      exact_mod_cast hsum_le_edges.trans hed
    simp only [Nat.sub_self, A_budget_zero]
    linarith [sq_nonneg (K : ℝ)]
  · exact (Nat.cast_le.mpr hsum_le_edges).trans hroot
  · -- Enclosed `j`: split into retained-private titles (`card ≤ 1`), light titles (`< d_{j-1}`),
    -- and unretained heavy titles (`heavyDeg ≤ 100 K / T_{j-1}`)!
    set d := GlobalComplexity.cutoffD K (j - 1)
    set deg_cap := 100 * K / GlobalComplexity.scaleT (j - 1)
    let T_ret : Finset (Fin k) :=
      Finset.univ.filter fun l => GlobalComplexity.IsRetainedComp G d deg_cap (Sum.inr l)
    let T_light : Finset (Fin k) :=
      (Finset.univ \ T_ret).filter fun l => G.titleDeg l < d
    let T_unret : Finset (Fin k) :=
      (Finset.univ \ T_ret).filter fun l => d ≤ G.titleDeg l
    have hret_le : (∑ l ∈ T_ret, ((G.readers l).image rd).card) ≤ k := by
      calc (∑ l ∈ T_ret, ((G.readers l).image rd).card)
          ≤ ∑ _l ∈ T_ret, 1 := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hrc := hret_const l (Finset.mem_filter.mp hl).2
            rw [Finset.card_le_one_iff]
            intro r₁ r₂ hr₁ hr₂
            rcases Finset.mem_image.mp hr₁ with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp hr₂ with ⟨b, hb, rfl⟩
            exact hrc a ha b hb
        _ = T_ret.card := by simp
        _ ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have hlight_le : (∑ l ∈ T_light, ((G.readers l).image rd).card) ≤ k * d := by
      calc (∑ l ∈ T_light, ((G.readers l).image rd).card)
          ≤ ∑ l ∈ T_light, G.titleDeg l :=
            Finset.sum_le_sum fun l _ => Finset.card_image_le
        _ ≤ ∑ _l ∈ T_light, d :=
            Finset.sum_le_sum fun l hl => (Finset.mem_filter.mp hl).2.le
        _ = T_light.card * d := by simp
        _ ≤ k * d := Nat.mul_le_mul_right d
            ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))
    have hunret_le : (∑ l ∈ T_unret, ((G.readers l).image rd).card) ≤ k * deg_cap := by
      calc (∑ l ∈ T_unret, ((G.readers l).image rd).card)
          ≤ ∑ l ∈ T_unret, G.titleDeg l :=
            Finset.sum_le_sum fun l _ => Finset.card_image_le
        _ = ∑ l ∈ T_unret, ∑ a ∈ Finset.univ, (if a ∈ G.readers l then 1 else 0) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            unfold BipOpenGraph.titleDeg BipOpenGraph.readers
            simp [Finset.sum_boole]
        _ = ∑ a : Fin k, (T_unret.filter fun l => a ∈ G.readers l).card := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [Finset.sum_boole]
        _ ≤ ∑ a : Fin k, deg_cap := by
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases hne : (T_unret.filter fun l => a ∈ G.readers l).Nonempty
            · obtain ⟨l₀, hl₀⟩ := hne
              obtain ⟨hl₀_unret, ha_l₀⟩ := Finset.mem_filter.mp hl₀
              obtain ⟨hl₀_sdiff, hl₀_heavy⟩ := Finset.mem_filter.mp hl₀_unret
              have hnot_ret : ¬ GlobalComplexity.IsRetainedComp G d deg_cap (Sum.inr l₀) := by
                have := (Finset.mem_sdiff.mp hl₀_sdiff).2
                simpa [T_ret] using this
              have hadj : (GlobalComplexity.heavyGraph G d).Adj (Sum.inr l₀) (Sum.inl a) :=
                (GlobalComplexity.heavyGraph_adj_inl_inr.mpr ⟨G.mem_readers.mp ha_l₀, hl₀_heavy⟩).symm
              have ha_deg_le : GlobalComplexity.heavyDeg G d a ≤ deg_cap := by
                by_contra hgt
                exact hnot_ret ⟨a, hadj.reachable, lt_of_not_ge hgt⟩
              have hsub_nbrs : (T_unret.filter fun l => a ∈ G.readers l) ⊆
                  GlobalComplexity.heavyNbrs G d a := by
                intro l hl
                obtain ⟨hl_u, ha_l⟩ := Finset.mem_filter.mp hl
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, G.mem_readers.mp ha_l, (Finset.mem_filter.mp hl_u).2⟩
              exact (Finset.card_le_card hsub_nbrs).trans ha_deg_le
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
              exact Nat.zero_le _
        _ = k * deg_cap := by simp
    have hpart_sum :
        (∑ l : Fin k, ((G.readers l).image rd).card) =
          (∑ l ∈ T_ret, ((G.readers l).image rd).card) +
          ((∑ l ∈ T_light, ((G.readers l).image rd).card) +
           (∑ l ∈ T_unret, ((G.readers l).image rd).card)) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ \ T_ret)
        (fun l : Fin k => G.titleDeg l < d) (fun l => ((G.readers l).image rd).card)).symm
      have hnot_eq : (Finset.univ \ T_ret).filter (fun l => ¬ G.titleDeg l < d) = T_unret := by
        ext l; simp [T_unret]
      rw [hnot_eq] at h1
      change (∑ l ∈ Finset.univ, _) = _
      rw [← h1]
      have h2 := (Finset.sum_sdiff (Finset.subset_univ T_ret)
        (f := fun l => ((G.readers l).image rd).card)).symm
      linarith
    have htot_nat :
        (∑ l : Fin k, ((G.readers l).image rd).card) ≤ k + k * d + k * deg_cap := by
      omega
    -- Bound `(k : ℝ) + k * d + k * deg_cap ≤ 103 * A_budget K (j - 1) ≤ 500 * A_budget K (j - 1)`!
    have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hkK
    have hd_le : (d : ℝ) ≤ (K : ℝ) / (T_scale (j - 1) : ℝ) := d_heavy_cast_le K (j - 1)
    have hdeg_le : (deg_cap : ℝ) ≤ 100 * (K : ℝ) / (T_scale (j - 1) : ℝ) := by
      dsimp [deg_cap]
      have hT_eq : GlobalComplexity.scaleT (j - 1) = T_scale (j - 1) := rfl
      rw [hT_eq]
      have hT_pos : (0 : ℝ) < (T_scale (j - 1) : ℝ) := Nat.cast_pos.mpr (T_scale_pos _)
      rw [le_div_iff₀ hT_pos]
      exact_mod_cast Nat.div_mul_le_self (100 * K) (T_scale (j - 1))
    have hk_A : (k : ℝ) ≤ 2 * A_budget K (j - 1) := by
      have hkm := k_mul_m_stock_le_two_A_budget h25 hkK hj1 hjH1
      have hK1 : 1 ≤ K := le_trans (by norm_num : 1 ≤ 25600 ^ 50) h25
      have hm_pos : 1 ≤ m_stock K (j - 1) := by
        by_contra h0
        have hm0 : m_stock K (j - 1) = 0 := by omega
        have := le_m_stock_mul_T_scale K (j - 1)
        rw [hm0, zero_mul] at this
        omega
      have hm1 : (1 : ℝ) ≤ (m_stock K (j - 1) : ℝ) := Nat.one_le_cast.mpr hm_pos
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hkd_A : (k : ℝ) * (d : ℝ) ≤ A_budget K (j - 1) := by
      calc (k : ℝ) * (d : ℝ)
          ≤ (K : ℝ) * ((K : ℝ) / (T_scale (j - 1) : ℝ)) :=
            mul_le_mul hk_le hd_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = A_budget K (j - 1) := by unfold A_budget; ring
    have hkdeg_A : (k : ℝ) * (deg_cap : ℝ) ≤ 100 * A_budget K (j - 1) := by
      calc (k : ℝ) * (deg_cap : ℝ)
          ≤ (K : ℝ) * (100 * (K : ℝ) / (T_scale (j - 1) : ℝ)) :=
            mul_le_mul hk_le hdeg_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = 100 * A_budget K (j - 1) := by unfold A_budget; ring
    have hcast : ((∑ l : Fin k, ((G.readers l).image rd).card : ℕ) : ℝ) ≤
        (k : ℝ) + (k : ℝ) * (d : ℝ) + (k : ℝ) * (deg_cap : ℝ) := by
      exact_mod_cast htot_nat
    have hA_nn : 0 ≤ A_budget K (j - 1) := A_budget_nonneg K (j - 1)
    linarith

/-- Unspent-slot fragmentation cap `100 * 100 ^ (H_levels K + 1 - j)` at depth `j`. -/
def divSlotCap (K j : ℕ) : ℕ :=
  100 * 100 ^ (H_levels K + 1 - j)

lemma divSlotCap_last (K : ℕ) :
    divSlotCap K (H_levels K + 1) = 100 := by
  simp [divSlotCap]

lemma divSlotCap_step {K j : ℕ} (hj : j ≤ H_levels K) :
    divSlotCap K j = 100 * divSlotCap K (j + 1) := by
  unfold divSlotCap
  have hsub : H_levels K + 1 - j = (H_levels K + 1 - (j + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  ring

/-- Above `K_0_trial`, `divSlotCap K j ≤ 50 * K` at every depth `j`! -/
lemma divSlotCap_le_fifty_mul_K {K : ℕ} (hK : K_0_cutoff TK.C_star_trial ≤ K) (j : ℕ) :
    divSlotCap K j ≤ 50 * K := by
  have h25 : 25600 ^ 50 ≤ K := le_trans TK.cutoff_25600_le_K_0_trial hK
  have hsub : H_levels K + 1 - j ≤ H_levels K + 1 := Nat.sub_le _ _
  have hpow : (100 : ℝ) ^ (H_levels K + 1 - j) ≤ (K : ℝ) / 2 := by
    calc (100 : ℝ) ^ (H_levels K + 1 - j)
        ≤ (100 : ℝ) ^ (H_levels K + 1) := pow_le_pow_right₀ (by norm_num) hsub
      _ ≤ (1 + 2 * 128 ^ 3 : ℝ) ^ (H_levels K + 1) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ (K : ℝ) / 2 := trial_tree_calls_le_half_K h25
  have hreal : ((divSlotCap K j : ℕ) : ℝ) ≤ ((50 * K : ℕ) : ℝ) := by
    unfold divSlotCap
    push_cast
    linarith
  exact Nat.cast_le.mp hreal

lemma divSlotCap_add_one_le_atoms_cap {K k : ℕ}
    (hK : K_0_cutoff TK.C_star_trial ≤ K) (hK2k : K < 2 * k) (j : ℕ) :
    divSlotCap K j + 1 ≤ (1000 * (k + 2)) ^ 10 := by
  have h1 : divSlotCap K j ≤ 50 * K := divSlotCap_le_fifty_mul_K hK j
  have h2 : 50 * K + 1 ≤ 100 * (k + 2) := by omega
  have h3 : 100 * (k + 2) ≤ 1000 * (k + 2) := by omega
  have h4 : 1000 * (k + 2) ≤ (1000 * (k + 2)) ^ 10 :=
    Nat.le_self_pow (by norm_num) (1000 * (k + 2))
  omega

/-- Pure algebraic absorption `(1 + 2 * 128^3)^{H + 1 - j} * A_budget K H ≤ A_budget K (j - 1)`
valid for all `K` and `1 ≤ j ≤ H_levels K + 1` via `4 * (H + 1 - j) + 5 * (j - 1) ≤ 5 * H`! -/
lemma calls_pow_mul_A_budget_H_le {K j : ℕ} (_hj1 : 1 ≤ j) (hjH1 : j ≤ H_levels K + 1) :
    ((1 + 2 * 128 ^ 3 : ℝ) ^ (H_levels K + 1 - j)) * A_budget K (H_levels K) ≤
      A_budget K (j - 1) := by
  set H := H_levels K
  have h1 : (1 + 2 * 128 ^ 3 : ℝ) ^ (H + 1 - j) ≤ (128 : ℝ) ^ (4 * (H + 1 - j)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (1 + 2 * 128 ^ 3 : ℝ) ≤ (128 : ℝ) ^ 4) _
  have hexp : 4 * (H + 1 - j) + 5 * (j - 1) ≤ 5 * H := by
    have : 1 ≤ H := one_le_H_levels K
    omega
  have hpow_le : (128 : ℝ) ^ (4 * (H + 1 - j)) * (128 : ℝ) ^ (5 * (j - 1)) ≤
      (128 : ℝ) ^ (5 * H) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hexp
  unfold A_budget T_scale
  push_cast
  calc ((1 + 2 * 128 ^ 3 : ℝ) ^ (H + 1 - j)) * ((K : ℝ) ^ 2 / (128 : ℝ) ^ (5 * H))
      ≤ (128 : ℝ) ^ (4 * (H + 1 - j)) * ((K : ℝ) ^ 2 / (128 : ℝ) ^ (5 * H)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (K : ℝ) ^ 2 / (128 : ℝ) ^ (5 * (j - 1)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        calc (128 : ℝ) ^ (4 * (H + 1 - j)) * (K : ℝ) ^ 2 * (128 : ℝ) ^ (5 * (j - 1))
            = (K : ℝ) ^ 2 * ((128 : ℝ) ^ (4 * (H + 1 - j)) * (128 : ℝ) ^ (5 * (j - 1))) := by
              ring
          _ ≤ (K : ℝ) ^ 2 * (128 : ℝ) ^ (5 * H) :=
              mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)

/-- Pass-count cap `10 * (1 + 2 * 128^3)^{H + 1 - j}` on coalesced contiguous-block grant slots. -/
def grantPassCap (K j : ℕ) : ℕ :=
  10 * (1 + 2 * 128 ^ 3) ^ (H_levels K + 1 - j)

/-- Break-count cap on coalesced contiguous-block grant slots beyond `r * grantPassCap K j`,
defined downward from `j = H_levels K + 1`. -/
def grantBreakCapAux (K : ℕ) : ℕ → ℕ
  | 0 => 2000 * m_stock K (H_levels K) + 500
  | fuel + 1 =>
      let j := H_levels K - fuel
      2000 * m_stock K (j - 1) + 500 +
        128 ^ 3 * (2 * T_scale (H_levels K) * grantPassCap K (j + 1) + grantBreakCapAux K fuel)

def grantBreakCap (K j : ℕ) : ℕ :=
  grantBreakCapAux K (H_levels K + 1 - j)

/-! ### 3.5: Callback Oracle Interfaces (`SmallSubtreeOracle`, `ScaleCallOutcome`, `EnclosedLastScaleOracle`) -/

/-- Bounded-population callback oracle handling `K < K_0_cutoff TK.C_star_trial` in at most
`q_small` Robertson–Webb queries, certified directly in terms of `TrialOutcome.Valid`. -/
structure SmallSubtreeOracle where
  q_small : ℕ
  smallRun :
    ∀ {n K k : ℕ},
      (buyers : Fin k ↪ Fin n) →
      (inPB inPT : Fin k ↪ Fin K) →
      (G : BipOpenGraph (Fin k) (Fin k)) →
      (bank : Chart) →
      (bankVals : Fin k → List ℝ) →
      (scores : Fin k → Fin k → ℝ) →
      (M₀ : Fin k ≃ Fin k) →
      RWTree n (TrialOutcome k)
  smallSpec :
    ∀ {n K k : ℕ} (C_w : ℝ) (V : Fin n → CakeValuation)
      (buyers : Fin k ↪ Fin n) (inPB inPT : Fin k ↪ Fin K)
      (G : BipOpenGraph (Fin k) (Fin k)) (bank : Chart)
      (bankVals : Fin k → List ℝ) (scores : Fin k → Fin k → ℝ)
      (M₀ : Fin k ≃ Fin k),
      2 ≤ k → k ≤ K → K < K_0_cutoff TK.C_star_trial →
      bank.Valid →
      (∀ a : Fin k, bankVals a =
        bank.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b))) →
      (∀ a : Fin k, 0 < (V (buyers a)).val bank.toSet) →
      G.IsElementary →
      G.IsPerfectMatching M₀ →
      (∀ a : Fin k, G.rowShortfall scores M₀ a ≤
        tauParam k * (V (buyers a)).val bank.toSet) →
      SpecDep V
        (TrialOutcome.Valid TK.C_star_trial C_w TK.c_ord_trial TK.c_sp_trial
          q_small 84 19000 4 10 V buyers inPB inPT G bank scores)
        (smallRun buyers inPB inPT G bank bankVals scores M₀)

/-- Internal multi-scale outcome on a single `CakeSlot` `bankSlot` at scale `j` (`1 ≤ j₀ ≤ j ≤ H + 1`)
with incoming reader map `rd : Fin k → Fin n_v` and phase size `K ≥ K_0_cutoff TK.C_star_trial`. -/
inductive ScaleCallOutcome (K k j₀ j : ℕ) (G : BipOpenGraph (Fin k) (Fin k)) : Type
  | completion
      (grants : Fin k → List CakeSlot)
      (M_fin : Fin k ≃ Fin k)
  | continuation
      (grants : Fin k → List CakeSlot)
      (tail : CakeSlot)
      (tailVal : Fin k → ℝ)
      (newOpenScores : Fin k → Fin k → ℝ)
      (G' : BipOpenGraph (Fin k) (Fin k))
      (M' : Fin k ≃ Fin k)
      (tree : TrialProgressTree K (GlobalComplexity.levelsH K) j₀ j G G')
  | division
      (preGrants : Fin k → List CakeSlot)
      (preOpenVal : Fin k → Fin k → ℝ)
      (E_div : List (WeightedSlot (Fin k)))
      (w_star : ℝ)
      (G_div : BipOpenGraph (Fin k) (Fin k))
      (M_acct : Fin k ≃ Fin k)
      (kind : GenuineDivisionKind)
      (i₁ i₂ : Fin k)

/-- Block-coalesced and degree-weighted fragmentation predicate on `grants : Fin k → List CakeSlot`
at scale `j`, maintaining `O(A_{j-1})` recut, Lemma F.1, and open-reader evaluation costs across
all levels `1 ≤ j ≤ H + 1`. -/
def GrantsFragmentationOK (K k j : ℕ) (C_psi : ℝ)
    (G : BipOpenGraph (Fin k) (Fin k))
    (titleOrder : Fin k ≃ Fin k)
    (grants : Fin k → List CakeSlot) : Prop :=
  (∀ {r : ℕ} (As : Fin r → Finset (Fin k)),
    Pairwise (fun c₁ c₂ : Fin r => Disjoint (As c₁) (As c₂)) →
    (∀ c : Fin r, IsBlockInOrder titleOrder (As c)) →
    (∑ c : Fin r,
      (coalesceSortedSlots (sortSlots ((As c).toList.flatMap grants))).length) ≤
      r * grantPassCap K j + grantBreakCap K j) ∧
  ((∑ l : Fin k, ((grants l).length - 1) * (G.titleDeg l + 1) : ℕ) : ℝ) ≤
    C_psi * A_budget K (j - 1)

/-- Full semantic, precision, and fragmentation validity of a `ScaleCallOutcome` on `bankSlot`
at scale `j` (`1 ≤ j₀ ≤ j ≤ H_levels K + 1`) with reader map `rd : Fin k → Fin n_v` and maximum
refund budget `maxRefundTitles` (`= 2 * (H_levels K + 1 - j) + 2`). -/
def ScaleCallOutcome.Valid {K k n_v j₀ j : ℕ}
    (C_psi : ℝ)
    (V : Fin n_v → CakeValuation)
    (rd : Fin k → Fin n_v)
    (G : BipOpenGraph (Fin k) (Fin k))
    (bankSlot : CakeSlot)
    (scores : Fin k → Fin k → ℝ)
    (titleOrder : Fin k ≃ Fin k) :
    ScaleCallOutcome K k j₀ j G → Prop
  | .completion grants M_fin =>
      (∀ b : Fin k, (grants b).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet)) ∧
      Pairwise (fun b₁ b₂ : Fin k =>
        Disjoint (slotListSet (grants b₁)) (slotListSet (grants b₂))) ∧
      (⋃ b : Fin k, slotListSet (grants b)) = bankSlot.toSet ∧
      GrantsFragmentationOK K k j C_psi G titleOrder grants ∧
      G.IsPerfectMatching M_fin ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges →
        scores a b + (V (rd a)).val (slotListSet (grants b)) ≤
          scores a (M_fin a) + (V (rd a)).val (slotListSet (grants (M_fin a))))
  | .continuation grants tail tailVal newOpenScores G' M' tree =>
      (∀ b : Fin k, (grants b).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet)) ∧
      Pairwise (fun b₁ b₂ : Fin k =>
        Disjoint (slotListSet (grants b₁)) (slotListSet (grants b₂))) ∧
      (∀ b : Fin k, Disjoint (slotListSet (grants b)) tail.toSet) ∧
      (⋃ b : Fin k, slotListSet (grants b)) ∪ tail.toSet = bankSlot.toSet ∧
      GrantsFragmentationOK K k j C_psi G titleOrder grants ∧
      (∀ a : Fin k, tailVal a = (V (rd a)).val tail.toSet ∧ 0 < tailVal a) ∧
      (∀ a b : Fin k, (a, b) ∈ G'.edges →
        newOpenScores a b = scores a b + (V (rd a)).val (slotListSet (grants b))) ∧
      G'.edges ⊆ G.edges ∧
      G'.numEdges < G.numEdges ∧
      G'.IsPerfectMatching M' ∧
      (∀ a : Fin k, G'.rowShortfall newOpenScores M' a ≤
        uContBudget (H_levels K) k j * tailVal a) ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G'.edges →
        depthMargin (H_levels K) j * tailVal a ≤
          (scores a (M' a) + (V (rd a)).val (slotListSet (grants (M' a)))) -
            (scores a b + (V (rd a)).val (slotListSet (grants b)))) ∧
      TrialProgressTreeNoDivOrComp tree
  | .division preGrants preOpenVal E_div w_star G_div M_acct kind i₁ i₂ =>
      (∀ b : Fin k, (preGrants b).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet)) ∧
      (E_div.map WeightedSlot.slot).Pairwise (fun S₁ S₂ => Disjoint S₁.toSet S₂.toSet) ∧
      Pairwise (fun b₁ b₂ : Fin k =>
        Disjoint (slotListSet (preGrants b₁)) (slotListSet (preGrants b₂))) ∧
      (∀ b : Fin k, Disjoint (slotListSet (preGrants b)) (wslotSet E_div)) ∧
      (⋃ b : Fin k, slotListSet (preGrants b)) ∪ wslotSet E_div = bankSlot.toSet ∧
      GrantsFragmentationOK K k j C_psi G titleOrder preGrants ∧
      E_div.length ≤ divSlotCap K j ∧
      (∀ a b : Fin k, (a, b) ∈ G_div.edges →
        preOpenVal a b = (V (rd a)).val (slotListSet (preGrants b))) ∧
      G_div.edges ⊆ G.edges ∧
      (∀ a b : Fin k, (a, b) ∈ G.edges → (a, b) ∉ G_div.edges →
        ∃ w : Fin k, (a, w) ∈ G_div.edges ∧
          depthMargin (H_levels K) j * (V (rd a)).val (wslotSet E_div) ≤
            (scores a w + (V (rd a)).val (slotListSet (preGrants w))) -
              (scores a b + (V (rd a)).val (slotListSet (preGrants b)))) ∧
      (∀ e ∈ E_div, ∀ b : Fin k, 0 ≤ e.refund b) ∧
      (1000 * (k : ℝ)) ^ (-(84 : ℤ)) ≤ w_star ∧
      w_star ≤ 1 ∧
      (∀ e ∈ E_div, w_star ≤ wslotResidual e) ∧
      (Finset.univ.filter (fun b : Fin k => ∃ e ∈ E_div, e.refund b ≠ 0)).card ≤
        2 * (H_levels K + 1 - j) + 2 ∧
      G_div.IsPerfectMatching M_acct ∧
      (∀ a : Fin k,
        G_div.rowShortfall
          (fun a' b' =>
            scores a' b' +
              (V (rd a')).val (slotListSet (preGrants b')) +
              wslotRefundVal (V (rd a')) E_div b')
          M_acct a ≤
          (a_tol TK.A_trial k j / (k : ℝ)) * wslotEffVal (V (rd a)) E_div) ∧
      (∃ a : Fin k, 0 < wslotEffVal (V (rd a)) E_div) ∧
      (match kind with
       | .graph => ¬ G_div.IsElementary
       | .null => ∃ a : Fin k, wslotEffVal (V (rd a)) E_div = 0
       | .measured =>
           (∀ e ∈ E_div, 0 ≤ e.stat ∧ e.stat ≤ 1) ∧
           0 < wslotEffVal (V (rd i₁)) E_div ∧
           0 < wslotEffVal (V (rd i₂)) E_div ∧
           (1000 * (k : ℝ)) ^ (-(19000 : ℤ)) ≤
             |wslotStatInt (V (rd i₁)) E_div / wslotEffVal (V (rd i₁)) E_div -
               wslotStatInt (V (rd i₂)) E_div / wslotEffVal (V (rd i₂)) E_div|)

/-- Base-case callback oracle for the last scale `j = H_levels K + 1` (Lemma C.5), uniformly
covering both direct sparse root entrances (`j₀ = H_levels K + 1` with `|G| ≤ 500 * A_H`) and
enclosed recursive calls (`1 ≤ j₀ ≤ H_levels K`) inside a level-`H` frame! -/
structure EnclosedLastScaleOracle where
  C_last : ℝ
  C_psi_last : ℝ
  C_last_pos : 0 < C_last
  C_psi_last_nonneg : 0 ≤ C_psi_last
  runLastScale :
    ∀ {k n_v : ℕ} (K j₀ : ℕ),
      (rd : Fin k → Fin n_v) →
      (G : BipOpenGraph (Fin k) (Fin k)) →
      (bankSlot : CakeSlot) →
      (bankVal : Fin k → ℝ) →
      (scores : Fin k → Fin k → ℝ) →
      (M₀ : Fin k ≃ Fin k) →
      (titleOrder : Fin k ≃ Fin k) →
      RWTree n_v (ScaleCallOutcome K k j₀ (H_levels K + 1) G)
  lastScaleSpec :
    ∀ {k n_v : ℕ} (K j₀ : ℕ) (V : Fin n_v → CakeValuation)
      (rd : Fin k → Fin n_v)
      (G : BipOpenGraph (Fin k) (Fin k))
      (bankSlot : CakeSlot) (bankVal : Fin k → ℝ)
      (scores : Fin k → Fin k → ℝ)
      (M₀ : Fin k ≃ Fin k) (titleOrder : Fin k ≃ Fin k),
      K_0_cutoff TK.C_star_trial ≤ K →
      2 ≤ k → k ≤ K → K < 2 * k →
      1 ≤ j₀ → j₀ ≤ H_levels K + 1 →
      ParentClassConsistent K j₀ (H_levels K + 1) G rd →
      (∀ a : Fin k, bankVal a = (V (rd a)).val bankSlot.toSet) →
      (∀ a : Fin k, 0 < bankVal a) →
      G.IsElementary →
      G.IsPerfectMatching M₀ →
      (∀ a : Fin k, G.rowShortfall scores M₀ a ≤
        uContBudget (H_levels K) k (H_levels K + 1) * bankVal a) →
      SpecDep V
        (fun out m =>
          ScaleCallOutcome.Valid C_psi_last V rd G bankSlot scores titleOrder out ∧
          (m : ℝ) ≤ C_last * A_budget K (H_levels K))
        (runLastScale K j₀ rd G bankSlot bankVal scores M₀ titleOrder)

end EntranceTightenerAndInterfaces

end

end LeanCubic.UpperBound
