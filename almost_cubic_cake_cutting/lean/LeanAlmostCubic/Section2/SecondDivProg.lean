import LeanAlmostCubic.ProgM
import LeanAlmostCubic.ProgSortMedian
import LeanAlmostCubic.Section1.MatchingProg
import LeanAlmostCubic.Section1.ChartsProg
import LeanAlmostCubic.Section2.ParametersAndBase
import LeanAlmostCubic.Section2.MedianSecondDiv

/-!
# Section 2.2 as a register program: the median prepares a second division

This file runs Section 2.2 of `good_docs/near_cubic.tex` ("Using the median to prepare a second
division", lines 186–271, PDF pp. 4–5) inside `ProgM n`, and proves with `ProgSpec` that it uses
no query and polynomially many operations. The mathematics is `Section2.SecondDiv`
(`MedianSecondDiv.lean`). Here we compute every quantity there from registers, and we check that
the registers hold exactly the quantities of `SecondDiv`, so that `SecondDiv.Rematch.prescribed_plan`
applies to the result.

* `buildOptionRatesM` (lines 198–203). From the recorded values of the `p` positive buyers on the
  `m` recorded cells and the step function `Q`, it computes the scores `q_i = ∑_c Q_c v_i(c)`, the
  median score `q₀` at rank `⌈p/2⌉`, and the two option rates `λ(1 ± (Q - q₀)/4)`
  (`buildOptionRatesM_spec`). The rates lie between `λ/2` and `3λ/2` and together use the constant
  rate `2pλ < S/4` (`buildOptionRatesM_spec_bounds`).
* `settleSecondDivisionM` (lines 204–271). After a successful restart attempt, it matches each
  family by maximum weight with subtractive prices (Step A), sorts the premiums and finds the
  maximal block of small gaps around the median rank (Step B), gives every positive buyer her
  first and second piece by the rank rule, rematches the augmented bases inside the positive
  groups (Step C), and turns the combined credits on `C` into constant child rates (Step D).
  `settleSecondDivisionM_spec` proves that it uses no query and at most `C_sec2 (k + 1)⁵`
  operations, and collects the outcome in `SecondDivPost`: the label bundles and the child banks
  partition the parent labels together with the unallocated cake, every positive buyer is
  covered across groups by her physical outside margin and has pre-grant shortfall at most
  `τ_{|G|}` in units of her child bank, and `C` receives a valid prescribed plan whose two sides
  each hold more than `3u/8` buyers of `C`.

We take as given what earlier sections produce: the recorded values of the rounded pieces with
the accuracy of a successful attempt (Section 2.1), the statistic `Q` with its separation of the
designated pairs (`Section2.stepQ_display`), and the base labels with their shortfalls and
margins (`Section2.Rematch.baseGrants_spec`). They are the fields of `SecondDivFacts`.
-/

open Finset

namespace LeanAlmostCubic.Section2

open Section1

variable {n : ℕ} {V : Fin n → CakeValuation}

/-! ## Tools -/

section Tools

/-- The parameter `λ = P^{-D}` as a rational constant of the protocol. -/
def lamQ (k : ℕ) : ℚ := ((P_scale k : ℚ))⁻¹ ^ D_exp

theorem lamQ_cast (k : ℕ) : ((lamQ k : ℚ) : ℝ) = lam k := by
  rw [lam_eq, pinv, lamQ]
  push_cast
  rfl

/-- The scale `P^{-3}`, so that `γ = β P^{-3}`. -/
def gamScaleQ (k : ℕ) : ℚ := ((P_scale k : ℚ) ^ 3)⁻¹

/-- The scale `λ^{13} P^{-3}`, so that `g = λ³η = β λ^{13} P^{-3}`. -/
def gScaleQ (k : ℕ) : ℚ := lamQ k ^ 13 * gamScaleQ k

theorem gam_eq_mul_scale (k : ℕ) (beta : ℝ) : gam k beta = beta * ((gamScaleQ k : ℚ) : ℝ) := by
  rw [gam, gamScaleQ]
  push_cast
  rw [div_eq_mul_inv]

theorem gap_g_eq_mul_scale (k : ℕ) (beta : ℝ) :
    gap_g k beta = beta * ((gScaleQ k : ℚ) : ℝ) := by
  rw [gap_g, eta_eq, gam_eq_mul_scale, gScaleQ]
  push_cast
  rw [lamQ_cast]
  ring

/-- The two definitions of `τ_k` agree. -/
theorem secondDiv_tau_eq (k : ℕ) : SecondDiv.tau k = tau k := by
  rw [SecondDiv.tau, tau, one_div, inv_pow]

/-- With `λ = P^{-D}`, the single smallness condition of `SecondDiv` holds. -/
theorem secondDiv_hsmall {k : ℕ} (hk : 1 ≤ k) :
    20 * (k : ℝ) ^ 2 * lam k ^ 5 ≤ SecondDiv.tau k := by
  refine SecondDiv.lam_small_of_P (D := D_exp) (P := (P_scale k : ℝ)) hk ?_
    (by unfold D_exp; norm_num) ?_
  · rw [P_scale_cast]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · rw [lam_eq, pinv, inv_pow, one_div]

/-- A bijection of `Fin p` as a permutation (the identity if `f` is not bijective). -/
noncomputable def permOf {p : ℕ} (f : Fin p → Fin p) : Equiv.Perm (Fin p) := by
  classical
  exact if h : Function.Bijective f then Equiv.ofBijective f h else Equiv.refl _

theorem permOf_apply {p : ℕ} {f : Fin p → Fin p} (h : Function.Bijective f) (r : Fin p) :
    permOf f r = f r := by
  unfold permOf
  split_ifs
  rfl

/-- `∑_c a_c b_c` on registers. -/
def dotRegM {m : ℕ} (a b : Fin m → Reg) : ProgM n Reg := do
  let z ← emitConst 0
  (List.finRange m).foldlM (fun acc c => do
    let t ← emitMul (a c) (b c)
    emitAdd acc t) z

theorem dotRegM_spec {m : ℕ} {a b : Fin m → Reg} {A B : Fin m → ℝ} {regs : List ℝ}
    (ha : ∀ c, RegHolds regs (a c) (A c)) (hb : ∀ c, RegHolds regs (b c) (B c)) :
    ProgSpec (dotRegM (n := n) a b) V regs 0 (1 + m * 2) fun r regs' =>
      RegHolds regs' r (∑ c, A c * B c) := by
  unfold dotRegM
  refine progSpec_bind0 (emitConst_spec 0) (by omega) fun z regs₁ hp₁ hz => ?_
  have hz₁ : RegHolds regs₁ z 0 := ⟨hz.1, by rw [hz.2]; simp⟩
  have h := foldlM_sim (V := V)
    (fM := fun acc c => do
      let t ← emitMul (a c) (b c)
      emitAdd acc t)
    (f := fun s c => s + A c * B c) (fun r regs' s => RegHolds regs' r s) (opStep := 2)
    (regs := regs₁) ?_ (List.finRange m) z 0 regs₁ (List.prefix_refl _) hz₁
  · rw [List.length_finRange] at h
    refine h.mono le_rfl (by omega) fun r regs' _ hr => ?_
    rwa [foldl_add_eq_add_sum, zero_add, ← Fin.sum_univ_def] at hr
  · intro c accR acc regsCur hpc hacc
    have ha' := (ha c).mono (hp₁.trans hpc)
    have hb' := (hb c).mono (hp₁.trans hpc)
    refine progSpec_bind0 (emitMul_spec ha'.1 hb'.1) (by norm_num) fun t regs₂ hp₂ ht => ?_
    have hacc₂ := hacc.mono hp₂
    refine (emitAdd_spec hacc₂.1 ht.1).weaken fun r regs₃ _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, hacc₂.2, ht.2, ha'.2, hb'.2]

end Tools

/-! ## Make the pieces before setting the price (lines 198–203) -/

section OptionRates

/-- **The option rates.** Compute the scores `q_i = ∑_c Q_c v_i(c)`, the median score `q₀` at
rank `⌈p/2⌉`, and the rates `λ(1 + (Q - q₀)/4)` of `X` and `λ(1 - (Q - q₀)/4)` of `Y` on every
recorded cell. It returns the register of `q₀` and the registers of the two rates. -/
def buildOptionRatesM (k p m : ℕ) (hp : 1 ≤ p) (valReg : Fin p → Fin m → Reg)
    (QReg : Fin m → Reg) : ProgM n (Reg × (Fin m → Reg) × (Fin m → Reg)) := do
  let qR ← tabulateM p fun i => dotRegM QReg (valReg i)
  let res ← orderStatRegM qR (SecondDiv.midRank p hp)
  let lamR ← emitConst (lamQ k)
  let one ← emitConst 1
  let four ← emitConst 4
  let rX ← tabulateM m fun c => do
    let d ← emitSub (QReg c) res.2.2
    let e ← emitDiv d four
    let f ← emitAdd one e
    emitMul lamR f
  let rY ← tabulateM m fun c => do
    let d ← emitSub (QReg c) res.2.2
    let e ← emitDiv d four
    let f ← emitSub one e
    emitMul lamR f
  pure (res.2.2, rX, rY)

/-- The operations of `buildOptionRatesM`. -/
def optionRatesOps (p m : ℕ) : ℕ := p * (1 + m * 2) + p ^ 2 + 3 + m * 4 + m * 4

theorem optionRatesOps_le (p m : ℕ) : optionRatesOps p m ≤ 11 * (p * m + p ^ 2 + m + 1) := by
  unfold optionRatesOps
  nlinarith [Nat.zero_le (p * m), Nat.zero_le p]

variable {k p m : ℕ} {regs : List ℝ}

/-- **The option rates on registers.** With `Q c` and `v_i(c)` read from the registers `QReg`
and `valReg`, `buildOptionRatesM` uses no query and `optionRatesOps p m = O(pm + p²)`
operations. Its first register holds the median score `q₀ = SecondDiv.medScore`, and the others
hold `SecondDiv.rateX λ Q q₀` and `SecondDiv.rateY λ Q q₀`. -/
theorem buildOptionRatesM_spec (hp : 1 ≤ p) (valReg : Fin p → Fin m → Reg) (QReg : Fin m → Reg)
    (hval : ∀ i c, valReg i c < regs.length) (hQ : ∀ c, QReg c < regs.length) :
    ProgSpec (buildOptionRatesM (n := n) k p m hp valReg QReg) V regs 0 (optionRatesOps p m)
      fun out regs' =>
        RegHolds regs' out.1 (SecondDiv.medScore hp (fun c => evalReg regs (QReg c))
          (fun i c => evalReg regs (valReg i c))) ∧
        (∀ c, RegHolds regs' (out.2.1 c) (SecondDiv.rateX (lam k) (fun c => evalReg regs (QReg c))
          (SecondDiv.medScore hp (fun c => evalReg regs (QReg c))
            (fun i c => evalReg regs (valReg i c))) c)) ∧
        (∀ c, RegHolds regs' (out.2.2 c) (SecondDiv.rateY (lam k) (fun c => evalReg regs (QReg c))
          (SecondDiv.medScore hp (fun c => evalReg regs (QReg c))
            (fun i c => evalReg regs (valReg i c))) c)) := by
  set Q : Fin m → ℝ := fun c => evalReg regs (QReg c) with hQdef
  set val : Fin p → Fin m → ℝ := fun i c => evalReg regs (valReg i c) with hvaldef
  set q₀ := SecondDiv.medScore hp Q val with hq₀
  have hQR : ∀ c, RegHolds regs (QReg c) (Q c) := fun c => ⟨hQ c, rfl⟩
  unfold buildOptionRatesM optionRatesOps
  -- the scores
  refine progSpec_bind0 (tabulateM_spec (op := 1 + m * 2)
      (fun i r regs' => RegHolds regs' r (SecondDiv.qScore Q val i))
      (fun _ _ _ _ h hr => hr.mono h) fun i regsCur hpc => ?_) (by omega)
    fun qR regs₁ hp₁ hqR => ?_
  · exact dotRegM_spec (fun c => (hQR c).mono hpc) fun c => RegHolds.mono hpc ⟨hval i c, rfl⟩
  -- the median score
  refine progSpec_bind0 (orderStatRegM_spec qR (SecondDiv.midRank p hp) fun i => (hqR i).1)
    (by omega) fun res regs₂ hp₂ ⟨hregs₂, _, hsorted, hout, _, hmed, _⟩ => ?_
  subst regs₂
  have hscore : (fun i => evalReg regs₁ (qR i)) = SecondDiv.qScore Q val :=
    funext fun i => (hqR i).2
  have hmedR : RegHolds regs₁ res.2.2 q₀ := by
    refine ⟨by rw [hout, hsorted]; exact (hqR _).1, ?_⟩
    rw [hmed, hscore, hq₀, SecondDiv.medScore, SecondDiv.sorted, Function.comp_apply,
      ← (hqR _).2]
  -- the constants
  refine progSpec_bind0 (emitConst_spec (lamQ k)) (by omega) fun lamR regs₃ hp₃ hlamR => ?_
  refine progSpec_bind0 (emitConst_spec 1) (by omega) fun one regs₄ hp₄ hone => ?_
  refine progSpec_bind0 (emitConst_spec 4) (by omega) fun four regs₅ hp₅ hfour => ?_
  have hp₁₅ : regs₁.IsPrefix regs₅ := hp₃.trans (hp₄.trans hp₅)
  have hlam₅ : RegHolds regs₅ lamR (lam k) :=
    RegHolds.mono (hp₄.trans hp₅) ⟨hlamR.1, by rw [hlamR.2, lamQ_cast]⟩
  have hone₅ : RegHolds regs₅ one 1 := RegHolds.mono hp₅ ⟨hone.1, by rw [hone.2]; simp⟩
  have hfour₅ : RegHolds regs₅ four 4 := ⟨hfour.1, by rw [hfour.2]; norm_num⟩
  have hmed₅ := hmedR.mono hp₁₅
  have hQ₅ : ∀ c, RegHolds regs₅ (QReg c) (Q c) :=
    fun c => (hQR c).mono (hp₁.trans hp₁₅)
  -- one rate on one cell
  have hrate : ∀ (sgn : Bool) (c : Fin m) (regsCur : List ℝ), regs₅.IsPrefix regsCur →
      ProgSpec (do
          let d ← emitSub (QReg c) res.2.2
          let e ← emitDiv d four
          let f ← (if sgn then emitAdd one e else emitSub one e)
          emitMul lamR f) V regsCur 0 4 fun r regs' =>
        RegHolds regs' r (lam k * (if sgn then 1 + (Q c - q₀) / 4 else 1 - (Q c - q₀) / 4)) := by
    intro sgn c regsCur hpc
    have hQc := (hQ₅ c).mono hpc
    have hmedc := hmed₅.mono hpc
    refine progSpec_bind0 (emitSub_spec hQc.1 hmedc.1) (by norm_num) fun d regs₆ hp₆ hd => ?_
    have hfour₆ := (hfour₅.mono hpc).mono hp₆
    refine progSpec_bind0 (emitDiv_spec hd.1 hfour₆.1 (by rw [hfour₆.2]; norm_num)) (by norm_num)
      fun e regs₇ hp₇ he => ?_
    have hone₇ := ((hone₅.mono hpc).mono hp₆).mono hp₇
    have hev : evalReg regs₇ e = (Q c - q₀) / 4 := by rw [he.2, hd.2, hfour₆.2, hQc.2, hmedc.2]
    refine progSpec_bind0 (m := if sgn then emitAdd one e else emitSub one e)
      (Post₁ := fun f regs' => RegHolds regs' f
        (if sgn then 1 + (Q c - q₀) / 4 else 1 - (Q c - q₀) / 4))
      (op₁ := 1) ?_ (by norm_num) fun f regs₈ hp₈ hf => ?_
    · refine ProgSpec.ite' (fun hs => ?_) (fun hs => ?_)
      · refine (emitAdd_spec hone₇.1 he.1).weaken fun r regs' _ hr => ⟨hr.1, ?_⟩
        rw [hr.2, hone₇.2, hev]; simp [hs]
      · refine (emitSub_spec hone₇.1 he.1).weaken fun r regs' _ hr => ⟨hr.1, ?_⟩
        rw [hr.2, hone₇.2, hev]; simp [hs]
    · have hlam₈ := (((hlam₅.mono hpc).mono hp₆).mono hp₇).mono hp₈
      exact (emitMul_spec hlam₈.1 hf.1).weaken fun r regs' _ hr => ⟨hr.1, by rw [hr.2, hlam₈.2, hf.2]⟩
  refine progSpec_bind0 (tabulateM_spec (op := 4)
      (fun c r regs' => RegHolds regs' r (SecondDiv.rateX (lam k) Q q₀ c))
      (fun _ _ _ _ h hr => hr.mono h) fun c regsCur hpc => ?_) (by omega)
    fun rX regs₆ hp₆ hrX => ?_
  · refine (hrate true c regsCur hpc).weaken fun r regs' _ hr => ?_
    simpa [SecondDiv.rateX] using hr
  refine progSpec_bind0 (tabulateM_spec (op := 4)
      (fun c r regs' => RegHolds regs' r (SecondDiv.rateY (lam k) Q q₀ c))
      (fun _ _ _ _ h hr => hr.mono h) fun c regsCur hpc => ?_) (by omega)
    fun rY regs₇ hp₇ hrY => ?_
  · refine (hrate false c regsCur (hp₆.trans hpc)).weaken fun r regs' _ hr => ?_
    simpa [SecondDiv.rateY] using hr
  exact ProgSpec.pure_le ⟨(hmed₅.mono hp₆).mono hp₇, fun c => (hrX c).mono hp₇, hrY⟩

/-- **The option rates and their bounds.** If `|Q| ≤ 1` and every positive buyer's recorded
values are nonnegative and sum to one, both rates lie between `λ/2` and `3λ/2`, the `p` copies of
the two families together use the constant rate `2pλ`, and this is less than `S/4` in the regime
of a division with `p ≤ k` positive buyers. -/
theorem buildOptionRatesM_spec_bounds {S beta : ℝ} (hreg : ValidDivRegime k S beta) (hpk : p ≤ k)
    (hp : 1 ≤ p) (valReg : Fin p → Fin m → Reg) (QReg : Fin m → Reg)
    (hval : ∀ i c, valReg i c < regs.length) (hQ : ∀ c, QReg c < regs.length)
    (hQ1 : ∀ c, |evalReg regs (QReg c)| ≤ 1) (hv0 : ∀ i c, 0 ≤ evalReg regs (valReg i c))
    (hv1 : ∀ i, ∑ c, evalReg regs (valReg i c) = 1) :
    ProgSpec (buildOptionRatesM (n := n) k p m hp valReg QReg) V regs 0 (optionRatesOps p m)
      fun out regs' =>
        (∀ c, out.2.1 c < regs'.length ∧ out.2.2 c < regs'.length) ∧
        (∀ c, lam k / 2 ≤ evalReg regs' (out.2.1 c) ∧ evalReg regs' (out.2.1 c) ≤ 3 * lam k / 2) ∧
        (∀ c, lam k / 2 ≤ evalReg regs' (out.2.2 c) ∧ evalReg regs' (out.2.2 c) ≤ 3 * lam k / 2) ∧
        (∀ c, (p : ℝ) * evalReg regs' (out.2.1 c) + (p : ℝ) * evalReg regs' (out.2.2 c)
          = 2 * (p : ℝ) * lam k) ∧
        2 * (p : ℝ) * lam k < S / 4 := by
  have hq₀ := SecondDiv.abs_medScore_le hp hQ1 hv0 hv1
  refine (buildOptionRatesM_spec hp valReg QReg hval hQ).weaken fun out regs' _ ⟨_, hX, hY⟩ =>
    ⟨fun c => ⟨(hX c).1, (hY c).1⟩, fun c => ?_, fun c => ?_, fun c => ?_,
      hreg.options_rate_lt hpk⟩
  · rw [(hX c).2]; exact SecondDiv.rateX_mem (lam_pos k).le hQ1 hq₀ c
  · rw [(hY c).2]; exact SecondDiv.rateY_mem (lam_pos k).le hQ1 hq₀ c
  · rw [(hX c).2, (hY c).2]; exact SecondDiv.rate_total p _ _ _ c

end OptionRates

/-! ## The rank rule for the two pieces (lines 233–243) -/

/-- What fixes the two pieces of every positive buyer: the maximum-weight matchings `MX` and `MY`
of the two families, the sorted order `perm` of the premiums (`perm r` is the buyer of rank `r`),
and the maximal block `[lo, hi]` of small gaps. -/
structure RankSplit (p : ℕ) where
  MX : Equiv.Perm (Fin p)
  MY : Equiv.Perm (Fin p)
  perm : Equiv.Perm (Fin p)
  lo : Fin p
  hi : Fin p

namespace RankSplit

variable {p : ℕ} (R : RankSplit p)

/-- The rank of buyer `i`. -/
def pos (i : Fin p) : Fin p := R.perm.symm i

/-- The number `a` of buyers above the block. -/
def a : ℕ := p - 1 - R.hi

/-- The number `b` of buyers below the block. -/
def b : ℕ := R.lo

/-- The first `tF` ranks take their `Y` piece first, the others their `X` piece. -/
def tF : ℕ := if R.b ≤ R.a then (R.hi : ℕ) + 1 else R.lo

/-- The first `tS` ranks receive a second `Y`, the others a second `X`. -/
def tS : ℕ := if R.b ≤ R.a then R.a else p - R.b

/-- The family of buyer `i`'s first piece. -/
def firstFam (i : Fin p) : SecondDiv.Fam := if (R.pos i : ℕ) < R.tF then .Y else .X

/-- The family of buyer `i`'s second piece. -/
def secFam (i : Fin p) : SecondDiv.Fam := if (R.pos i : ℕ) < R.tS then .Y else .X

/-- The matching of a family. -/
def M : SecondDiv.Fam → Equiv.Perm (Fin p)
  | .X => R.MX
  | .Y => R.MY

/-- Buyer `i`'s first piece is her assigned copy of her first family. -/
def firstCopy (i : Fin p) : Fin p := R.M (R.firstFam i) i

/-- The buyer of rank `t` (the default `d` if there is none). -/
def atRank (d : Fin p) (t : ℕ) : Fin p := if h : t < p then R.perm ⟨t, h⟩ else d

/-- **The rank rule for second copies.** A buyer of rank `t < tS` receives the `Y` copy assigned
to the buyer of rank `t + tF`, whose first piece is an `X`. A buyer of rank `t ≥ tS` receives the
`X` copy assigned to the buyer of rank `t - tS`, whose first piece is a `Y`. -/
def secCopy (i : Fin p) : Fin p :=
  if (R.pos i : ℕ) < R.tS then R.MY (R.atRank i ((R.pos i : ℕ) + R.tF))
  else R.MX (R.atRank i ((R.pos i : ℕ) - R.tS))

theorem pos_atRank (d : Fin p) {t : ℕ} (ht : t < p) : (R.pos (R.atRank d t) : ℕ) = t := by
  simp [pos, atRank, ht]

theorem pos_inj {i i' : Fin p} (h : (R.pos i : ℕ) = R.pos i') : i = i' :=
  R.perm.symm.injective (Fin.ext h)

theorem firstFam_eq_Y_iff (i : Fin p) : R.firstFam i = .Y ↔ (R.pos i : ℕ) < R.tF := by
  unfold firstFam; split_ifs with h <;> simp [h]

theorem firstFam_eq_X_iff (i : Fin p) : R.firstFam i = .X ↔ R.tF ≤ (R.pos i : ℕ) := by
  unfold firstFam; split_ifs with h <;> simp [h]; omega

theorem secFam_eq_Y_iff (i : Fin p) : R.secFam i = .Y ↔ (R.pos i : ℕ) < R.tS := by
  unfold secFam; split_ifs with h <;> simp [h]

theorem secFam_eq_X_iff (i : Fin p) : R.secFam i = .X ↔ R.tS ≤ (R.pos i : ℕ) := by
  unfold secFam; split_ifs with h <;> simp [h]; omega

theorem firstCopy_of_X {i : Fin p} (h : R.firstFam i = .X) : R.firstCopy i = R.MX i := by
  simp [firstCopy, h, M]

theorem firstCopy_of_Y {i : Fin p} (h : R.firstFam i = .Y) : R.firstCopy i = R.MY i := by
  simp [firstCopy, h, M]

theorem secCopy_of_lt {i : Fin p} (h : (R.pos i : ℕ) < R.tS) :
    R.secCopy i = R.MY (R.atRank i ((R.pos i : ℕ) + R.tF)) := by
  simp [secCopy, h]

theorem secCopy_of_ge {i : Fin p} (h : R.tS ≤ (R.pos i : ℕ)) :
    R.secCopy i = R.MX (R.atRank i ((R.pos i : ℕ) - R.tS)) := by
  simp [secCopy, not_lt.mpr h]

variable {R}

/-- A first piece is never a second piece. -/
theorem first_ne_sec (htt : R.tF + R.tS = p) (i i' : Fin p) :
    (R.firstFam i, R.firstCopy i) ≠ (R.secFam i', R.secCopy i') := by
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hi' := (R.pos i').isLt
  by_cases hs : (R.pos i' : ℕ) < R.tS
  · have hY : R.secFam i' = .Y := (R.secFam_eq_Y_iff i').mpr hs
    have hfY : R.firstFam i = .Y := h1.trans hY
    rw [R.firstCopy_of_Y hfY, R.secCopy_of_lt hs] at h2
    have h3 := congrArg (fun x => (R.pos x : ℕ)) (R.MY.injective h2)
    rw [R.pos_atRank i' (by omega)] at h3
    have := (R.firstFam_eq_Y_iff i).mp hfY
    omega
  · push Not at hs
    have hX : R.secFam i' = .X := (R.secFam_eq_X_iff i').mpr hs
    have hfX : R.firstFam i = .X := h1.trans hX
    rw [R.firstCopy_of_X hfX, R.secCopy_of_ge hs] at h2
    have h3 := congrArg (fun x => (R.pos x : ℕ)) (R.MX.injective h2)
    rw [R.pos_atRank i' (by omega)] at h3
    have := (R.firstFam_eq_X_iff i).mp hfX
    omega

/-- **The supply matches exactly** (lines 241–243). When the first and second `Y` pieces together
use `p` copies, every one of the `2p` option pieces goes to exactly one buyer, as her first or her
second piece. -/
theorem pieces_bijective (htt : R.tF + R.tS = p) :
    Function.Bijective (Sum.elim (fun i => (R.firstFam i, R.firstCopy i))
      (fun i => (R.secFam i, R.secCopy i))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [SecondDiv.Fam.card]; ring⟩
  rintro (i | i) (i' | i') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    unfold firstCopy at h2
    rw [h1] at h2
    rw [(R.M _).injective h2]
  · exact absurd h (first_ne_sec htt i i')
  · exact absurd h.symm (first_ne_sec htt i' i)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    congr 1
    have hi := (R.pos i).isLt
    have hi' := (R.pos i').isLt
    by_cases hs : (R.pos i : ℕ) < R.tS <;> by_cases hs' : (R.pos i' : ℕ) < R.tS
    · rw [R.secCopy_of_lt hs, R.secCopy_of_lt hs'] at h2
      have h3 := congrArg (fun x => (R.pos x : ℕ)) (R.MY.injective h2)
      rw [R.pos_atRank i (by omega), R.pos_atRank i' (by omega)] at h3
      exact R.pos_inj (by omega)
    · rw [(R.secFam_eq_Y_iff i).mpr hs, (R.secFam_eq_X_iff i').mpr (not_lt.mp hs')] at h1
      exact absurd h1 (by decide)
    · rw [(R.secFam_eq_X_iff i).mpr (not_lt.mp hs), (R.secFam_eq_Y_iff i').mpr hs'] at h1
      exact absurd h1 (by decide)
    · push Not at hs hs'
      rw [R.secCopy_of_ge hs, R.secCopy_of_ge hs'] at h2
      have h3 := congrArg (fun x => (R.pos x : ℕ)) (R.MX.injective h2)
      rw [R.pos_atRank i (by omega), R.pos_atRank i' (by omega)] at h3
      exact R.pos_inj (by omega)

end RankSplit

/-! ## The maximal block of small gaps (lines 222–226) -/

section Scans

/-- Scan upward from rank `r` while the successive gaps of the sorted premiums `dR` are at most
the value in `gR`, with at most `fuel` steps. It returns the last rank reached. -/
def scanUpM {p : ℕ} (dR : Fin p → Reg) (gR : Reg) : ℕ → Fin p → ProgM n (Fin p)
  | 0, r => pure r
  | fuel + 1, r =>
    if h : (r : ℕ) + 1 < p then do
      let diff ← emitSub (dR ⟨r + 1, h⟩) (dR r)
      let b ← emitLe diff gR
      if b then scanUpM dR gR fuel ⟨r + 1, h⟩ else pure r
    else pure r

/-- Scan downward from rank `r` while the successive gaps are at most the value in `gR`. -/
def scanDownM {p : ℕ} (dR : Fin p → Reg) (gR : Reg) : ℕ → Fin p → ProgM n (Fin p)
  | 0, r => pure r
  | fuel + 1, r =>
    if h : 0 < (r : ℕ) then do
      let diff ← emitSub (dR r) (dR ⟨r - 1, by omega⟩)
      let b ← emitLe diff gR
      if b then scanDownM dR gR fuel ⟨r - 1, by omega⟩ else pure r
    else pure r

variable {p : ℕ} {dR : Fin p → Reg} {gR : Reg} {d : Fin p → ℝ} {g : ℝ}

/-- The upward scan stops at a rank `hi ≥ r` such that all gaps from `r` to `hi` are at most `g`.
With enough fuel, the gap just above `hi` exceeds `g` (or `hi` is the top rank). -/
theorem scanUpM_spec : ∀ (fuel : ℕ) (r : Fin p) (regs : List ℝ),
    (∀ t, RegHolds regs (dR t) (d t)) → RegHolds regs gR g →
    ProgSpec (scanUpM (n := n) dR gR fuel r) V regs 0 (2 * fuel) fun hi _ =>
      r ≤ hi ∧ (∀ s t : Fin p, r ≤ s → (t : ℕ) = s + 1 → t ≤ hi → d t - d s ≤ g) ∧
      (p ≤ (r : ℕ) + fuel → ∀ t : Fin p, (t : ℕ) = hi + 1 → g < d t - d hi)
  | 0, r, regs, _, _ => by
    rw [scanUpM]
    refine ProgSpec.pure_le ⟨le_rfl, fun s t h1 h2 h3 => ?_, fun hfuel t ht => ?_⟩
    · rw [Fin.le_def] at h1 h3; omega
    · have := t.isLt; omega
  | fuel + 1, r, regs, hd, hg => by
    rw [scanUpM]
    refine ProgSpec.dite' (fun h => ?_) (fun h => ?_)
    · refine progSpec_bind0 (emitSub_spec (hd _).1 (hd _).1) (by omega)
        fun diff regs₁ hp₁ hdiff => ?_
      have hg₁ := hg.mono hp₁
      refine progSpec_bind0 (emitLe_spec hdiff.1 hg₁.1) (by omega)
        fun b regs₂ _ ⟨hregs₂, hle, hgt⟩ => ?_
      subst regs₂
      have hval : evalReg regs₁ diff = d ⟨r + 1, h⟩ - d r := by
        rw [hdiff.2, (hd _).2, (hd _).2]
      refine ProgSpec.ite' (fun hb => ?_) (fun hb => ?_)
      · have hgap : d ⟨r + 1, h⟩ - d r ≤ g := by
          have := hle.mp hb; rwa [hval, hg₁.2] at this
        refine (scanUpM_spec fuel ⟨r + 1, h⟩ regs₁ (fun t => (hd t).mono hp₁) hg₁).mono le_rfl
          (by omega) fun hi _ _ ⟨h1, h2, h3⟩ => ⟨?_, fun s t hs ht hth => ?_, fun hf => h3 (by
            simp only; omega)⟩
        · rw [Fin.le_def] at h1 ⊢; simp only at h1; omega
        · by_cases hsr : s = r
          · subst s
            have : t = ⟨r + 1, h⟩ := Fin.ext ht
            subst this
            exact hgap
          · have hs' : (⟨r + 1, h⟩ : Fin p) ≤ s := by
              rw [Fin.le_def] at hs ⊢; simp only
              have : (s : ℕ) ≠ r := fun h' => hsr (Fin.ext h')
              omega
            exact h2 s t hs' ht hth
      · have hgap : g < d ⟨r + 1, h⟩ - d r := by
          have := hgt.mp (by simpa using hb); rwa [hval, hg₁.2] at this
        refine ProgSpec.pure_le ⟨le_rfl, fun s t hs ht hth => ?_, fun _ t ht => ?_⟩
        · rw [Fin.le_def] at hs hth; omega
        · have : t = ⟨r + 1, h⟩ := Fin.ext ht
          subst this
          exact hgap
    · refine ProgSpec.pure_le ⟨le_rfl, fun s t hs ht hth => ?_, fun _ t ht => ?_⟩
      · rw [Fin.le_def] at hs hth; omega
      · have := t.isLt; omega

/-- The downward scan stops at a rank `lo ≤ r` such that all gaps from `lo` to `r` are at most
`g`. With enough fuel, the gap just below `lo` exceeds `g` (or `lo` is the bottom rank). -/
theorem scanDownM_spec : ∀ (fuel : ℕ) (r : Fin p) (regs : List ℝ),
    (∀ t, RegHolds regs (dR t) (d t)) → RegHolds regs gR g →
    ProgSpec (scanDownM (n := n) dR gR fuel r) V regs 0 (2 * fuel) fun lo _ =>
      lo ≤ r ∧ (∀ s t : Fin p, lo ≤ s → (t : ℕ) = s + 1 → t ≤ r → d t - d s ≤ g) ∧
      ((r : ℕ) ≤ fuel → ∀ s : Fin p, (s : ℕ) + 1 = lo → g < d lo - d s)
  | 0, r, regs, _, _ => by
    rw [scanDownM]
    refine ProgSpec.pure_le ⟨le_rfl, fun s t h1 h2 h3 => ?_, fun hfuel s hs => ?_⟩
    · rw [Fin.le_def] at h1 h3; omega
    · omega
  | fuel + 1, r, regs, hd, hg => by
    rw [scanDownM]
    refine ProgSpec.dite' (fun h => ?_) (fun h => ?_)
    · refine progSpec_bind0 (emitSub_spec (hd _).1 (hd _).1) (by omega)
        fun diff regs₁ hp₁ hdiff => ?_
      have hg₁ := hg.mono hp₁
      refine progSpec_bind0 (emitLe_spec hdiff.1 hg₁.1) (by omega)
        fun b regs₂ _ ⟨hregs₂, hle, hgt⟩ => ?_
      subst regs₂
      have hval : evalReg regs₁ diff = d r - d ⟨r - 1, by omega⟩ := by
        rw [hdiff.2, (hd _).2, (hd _).2]
      refine ProgSpec.ite' (fun hb => ?_) (fun hb => ?_)
      · have hgap : d r - d ⟨r - 1, by omega⟩ ≤ g := by
          have := hle.mp hb; rwa [hval, hg₁.2] at this
        refine (scanDownM_spec fuel ⟨r - 1, by omega⟩ regs₁ (fun t => (hd t).mono hp₁)
          hg₁).mono le_rfl (by omega) fun lo _ _ ⟨h1, h2, h3⟩ =>
            ⟨?_, fun s t hs ht hth => ?_, fun hf => h3 (by simp only; omega)⟩
        · rw [Fin.le_def] at h1 ⊢; simp only at h1; omega
        · by_cases htr : (t : ℕ) = r
          · have e1 : t = r := Fin.ext htr
            have e2 : s = ⟨r - 1, by omega⟩ := Fin.ext (by simp only; omega)
            rw [e1, e2]
            exact hgap
          · exact h2 s t hs ht (by rw [Fin.le_def] at hth ⊢; simp only; omega)
      · have hgap : g < d r - d ⟨r - 1, by omega⟩ := by
          have := hgt.mp (by simpa using hb); rwa [hval, hg₁.2] at this
        refine ProgSpec.pure_le ⟨le_rfl, fun s t hs ht hth => ?_, fun _ s hs => ?_⟩
        · rw [Fin.le_def] at hs hth; omega
        · have : s = ⟨r - 1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [this]
          exact hgap
    · refine ProgSpec.pure_le ⟨le_rfl, fun s t hs ht hth => ?_, fun _ s hs => ?_⟩
      · rw [Fin.le_def] at hs hth; omega
      · omega

end Scans

/-! ## The data of the second division -/

/-- The choice between the two families. -/
def famSel {α : Type*} (x y : α) : SecondDiv.Fam → α
  | .X => x
  | .Y => y

theorem attempt_raw_eq {p m u : ℕ} (A : SecondDiv.Attempt p m u) (F : SecondDiv.Fam) :
    A.raw F = famSel A.rawX A.rawY F := by
  cases F <;> rfl

/-- The registers and the combinatorial data that `settleSecondDivisionM` reads. There are `p`
positive buyers, and positive label `j` is the base label of positive buyer `j`. The positive
groups are indexed by `Fin r`, and `cGrp` is the group `C` that the second division splits.
* `rawXR i j` and `rawYR i j` hold buyer `i`'s recorded value of copy `j` of `X` and `Y`;
* `baseR i j` holds buyer `i`'s recorded value of the base label `j`;
* `betaR` holds `β`;
* `openB i j` says that buyer `i` still has to compare her share with label `j`.
All values are in normalized parent bank units. -/
structure SecondDivInput (p r : ℕ) where
  rawXR : Fin p → Fin p → Reg
  rawYR : Fin p → Fin p → Reg
  baseR : Fin p → Fin p → Reg
  betaR : Reg
  grp : Fin p → Fin r
  openB : Fin p → Fin p → Bool
  cGrp : Fin r

namespace SecondDivInput

variable {p r : ℕ} (I : SecondDivInput p r)

/-- The recorded values of a family. -/
def rawR (F : SecondDiv.Fam) : Fin p → Fin p → Reg := famSel I.rawXR I.rawYR F

/-- The open graph of the rematching: the open edges inside the positive groups. -/
def G (i j : Fin p) : Bool := I.openB i j && decide (I.grp j = I.grp i)

theorem G_eq_true {i j : Fin p} : I.G i j = true ↔ I.openB i j = true ∧ I.grp j = I.grp i := by
  simp [G]

/-- The labels of `C`. -/
def cSet : Finset (Fin p) := univ.filter fun j => I.grp j = I.cGrp

/-- The labels of `C`, in order. -/
def cList : List (Fin p) := (List.finRange p).filter fun j => decide (I.grp j = I.cGrp)

theorem mem_cList {j : Fin p} : j ∈ I.cList ↔ j ∈ I.cSet := by
  simp [cList, cSet]

end SecondDivInput

/-- The physical pieces after a successful restart attempt, as charts: the base labels, the null
labels (frozen in the terminal group), the group banks, the `p` copies of each option family,
and, for the record, the parent labels and the unallocated cake `U` that the attempt rounded. -/
structure SecondDivCharts (n p q r : ℕ) where
  baseCh : Fin p → Chart n
  nullCh : Fin q → Chart n
  bankCh : Fin r → Chart n
  copyCh : SecondDiv.Fam → Fin p → Chart n
  parentCh : Fin p ⊕ Fin q → Chart n
  U_chart : Chart n

/-- The index of a rounded piece: a base label, a null label, a bank, or a copy of an option. -/
abbrev InPiece (p q r : ℕ) := Fin p ⊕ Fin q ⊕ Fin r ⊕ (SecondDiv.Fam × Fin p)

/-- The index of a bundle after the second division: a positive label, a null label, or a
child bank. -/
abbrev OutPiece (p q r : ℕ) := Fin p ⊕ Fin q ⊕ Fin r

namespace SecondDivCharts

variable {p q r : ℕ} (Ch : SecondDivCharts n p q r)

/-- The chart of a rounded piece. -/
def inCh : InPiece p q r → Chart n
  | .inl j => Ch.baseCh j
  | .inr (.inl t) => Ch.nullCh t
  | .inr (.inr (.inl g)) => Ch.bankCh g
  | .inr (.inr (.inr e)) => Ch.copyCh e.1 e.2

/-- The parent labels together with the unallocated cake `U`. -/
def parentSet (regs : List ℝ) : Set ℝ :=
  (⋃ ℓ, chartSet regs (Ch.parentCh ℓ)) ∪ chartSet regs Ch.U_chart

end SecondDivCharts

/-- What `settleSecondDivisionM` returns: the rank split that fixes the two pieces of every
positive buyer, the rematching `σ` (label `σ i` is buyer `i`'s new label), and the registers of
the prices, the premiums, the gap `g`, the price shift `c`, the rematching credits, the combined
credits, `γ`, and the child rates. -/
structure SecondDivOut (p : ℕ) where
  rs : RankSplit p
  σ : Equiv.Perm (Fin p)
  priceXR : Fin p → Reg
  priceYR : Fin p → Reg
  premR : Fin p → Reg
  gR : Reg
  cR : Reg
  credR : Fin p → Reg
  combR : Fin p → Reg
  gamR : Reg
  childR : Fin p → Reg

namespace SecondDivCharts

variable {p q r : ℕ} (Ch : SecondDivCharts n p q r)

/-- The new contents of positive label `j`: its base, the second piece of its old holder `j`,
and the first piece of its new holder `σ⁻¹ j`. -/
def labelCh (out : SecondDivOut p) (j : Fin p) : Chart n :=
  Ch.baseCh j ++ (Ch.copyCh (out.rs.secFam j) (out.rs.secCopy j) ++
    Ch.copyCh (out.rs.firstFam (out.σ.symm j)) (out.rs.firstCopy (out.σ.symm j)))

/-- The bundles after the second division: the positive labels with their option pieces, the
unchanged null labels, and the group banks, which become the child banks. -/
def outCh (out : SecondDivOut p) : OutPiece p q r → Chart n
  | .inl j => Ch.labelCh out j
  | .inr (.inl t) => Ch.nullCh t
  | .inr (.inr g) => Ch.bankCh g

end SecondDivCharts

/-! ## Step A: matching each family with subtractive prices (lines 205–214) -/

section StepA

variable {p : ℕ} {regs : List ℝ}

/-- The result of Step A. -/
structure StepAOut (p : ℕ) where
  MX : Equiv.Perm (Fin p)
  MY : Equiv.Perm (Fin p)
  priceXR : Fin p → Reg
  priceYR : Fin p → Reg
  premR : Fin p → Reg

/-- Match each family to the `p` buyers by maximum weight with subtractive prices of minimum
zero, and compute the premiums `d_i`, best net value in `X` minus best net value in `Y`. -/
def stepAM (p : ℕ) (hp : 1 ≤ p) (rawXR rawYR : Fin p → Fin p → Reg) : ProgM n (StepAOut p) := do
  let solX ← solveCompleteSubtractiveMatchingM p hp rawXR
  let solY ← solveCompleteSubtractiveMatchingM p hp rawYR
  let premR ← tabulateM p fun i => emitSub (solX.2.2.2 i) (solY.2.2.2 i)
  pure ⟨solX.1, solY.1, solX.2.2.1, solY.2.2.1, premR⟩

/-- The operations of Step A. -/
def stepAOps (p : ℕ) : ℕ := subtractiveOps p + subtractiveOps p + p * 1

theorem subtractivePrices_of_facts {T : Fin p → Fin p → ℝ} {M : Equiv.Perm (Fin p)}
    {cred price bestNet : Fin p → ℝ} (h : SubtractiveMatchingFacts T M cred price bestNet) :
    SecondDiv.SubtractivePrices T M price :=
  ⟨h.price_nonneg, h.exists_price_zero, fun i j => by
    have := h.net_le i j
    rwa [h.bestNet_eq] at this⟩

theorem stepAM_spec (hp : 1 ≤ p) (rawXR rawYR : Fin p → Fin p → Reg)
    (hX : ∀ i j, rawXR i j < regs.length) (hY : ∀ i j, rawYR i j < regs.length) :
    ProgSpec (stepAM (n := n) p hp rawXR rawYR) V regs 0 (stepAOps p) fun out regs' =>
      (∀ j, out.priceXR j < regs'.length) ∧ (∀ j, out.priceYR j < regs'.length) ∧
      (∀ i, out.premR i < regs'.length) ∧
      SecondDiv.SubtractivePrices (fun i j => evalReg regs (rawXR i j)) out.MX
        (fun j => evalReg regs' (out.priceXR j)) ∧
      SecondDiv.SubtractivePrices (fun i j => evalReg regs (rawYR i j)) out.MY
        (fun j => evalReg regs' (out.priceYR j)) ∧
      ∀ i, evalReg regs' (out.premR i) =
        SecondDiv.SubtractivePrices.bestNet (fun i j => evalReg regs (rawXR i j)) out.MX
            (fun j => evalReg regs' (out.priceXR j)) i -
          SecondDiv.SubtractivePrices.bestNet (fun i j => evalReg regs (rawYR i j)) out.MY
            (fun j => evalReg regs' (out.priceYR j)) i := by
  unfold stepAM stepAOps
  refine progSpec_bind0 (solveCompleteSubtractiveMatchingM_spec p hp rawXR hX) (by omega)
    fun solX regs₁ hp₁ ⟨_, hpX, hnX, hfX⟩ => ?_
  refine progSpec_bind0 (solveCompleteSubtractiveMatchingM_spec p hp rawYR
    fun i j => lt_length_of_isPrefix hp₁ (hY i j)) (by omega)
    fun solY regs₂ hp₂ ⟨_, hpY, hnY, hfY⟩ => ?_
  have hnX₂ : ∀ i, RegHolds regs₂ (solX.2.2.2 i) (evalReg regs₁ (solX.2.2.2 i)) :=
    fun i => RegHolds.mono hp₂ ⟨hnX i, rfl⟩
  refine progSpec_bind0 (tabulateM_spec (op := 1)
      (fun i r regs' => RegHolds regs' r
        (evalReg regs₁ (solX.2.2.2 i) - evalReg regs₂ (solY.2.2.2 i)))
      (fun _ _ _ _ h hr => hr.mono h) fun i regsCur hpc => ?_) (by omega)
    fun premR regs₃ hp₃ hprem => ?_
  · have h₁ := (hnX₂ i).mono hpc
    have h₂ : RegHolds regsCur (solY.2.2.2 i) (evalReg regs₂ (solY.2.2.2 i)) :=
      RegHolds.mono hpc ⟨hnY i, rfl⟩
    exact (emitSub_spec h₁.1 h₂.1).weaken fun r regs' _ h => ⟨h.1, by rw [h.2, h₁.2, h₂.2]⟩
  refine ProgSpec.pure_le ⟨fun j => lt_length_of_isPrefix (hp₂.trans hp₃) (hpX j),
    fun j => lt_length_of_isPrefix hp₃ (hpY j), fun i => (hprem i).1, ?_, ?_, fun i => ?_⟩
  · -- the prices of `X`, read at the end
    have hpr : (fun j => evalReg regs₃ (solX.2.2.1 j)) = fun j => evalReg regs₁ (solX.2.2.1 j) :=
      funext fun j => evalReg_of_isPrefix (hp₂.trans hp₃) (hpX j)
    rw [hpr]
    exact subtractivePrices_of_facts hfX
  · have hT : (fun i j => evalReg regs₁ (rawYR i j)) = fun i j => evalReg regs (rawYR i j) :=
      funext fun i => funext fun j => evalReg_of_isPrefix hp₁ (hY i j)
    have hpr : (fun j => evalReg regs₃ (solY.2.2.1 j)) = fun j => evalReg regs₂ (solY.2.2.1 j) :=
      funext fun j => evalReg_of_isPrefix hp₃ (hpY j)
    rw [hpr, ← hT]
    exact subtractivePrices_of_facts hfY
  · rw [(hprem i).2, hfX.bestNet_eq i, hfY.bestNet_eq i]
    have hT : ∀ i j, evalReg regs₁ (rawYR i j) = evalReg regs (rawYR i j) :=
      fun i j => evalReg_of_isPrefix hp₁ (hY i j)
    simp only [SecondDiv.SubtractivePrices.bestNet, hT,
      evalReg_of_isPrefix (hp₂.trans hp₃) (hpX _), evalReg_of_isPrefix hp₃ (hpY _)]

end StepA

/-! ## Step B: sorting the premiums and the price shift (lines 218–232) -/

section StepB

variable {p : ℕ} {regs : List ℝ}

/-- The result of Step B. -/
structure StepBOut (p : ℕ) where
  perm : Fin p → Fin p
  lo : Fin p
  hi : Fin p
  gR : Reg
  cR : Reg

/-- The price shift `c = d_hi + g/2` if `b ≤ a`, and `c = d_lo - g/2` otherwise, where `halfg`
holds `g/2` and `dR` holds the sorted premiums. -/
def shiftRegM {p : ℕ} (lo hi : Fin p) (dR : Fin p → Reg) (halfg : Reg) : ProgM n Reg :=
  if (lo : ℕ) ≤ p - 1 - hi then emitAdd (dR hi) halfg else emitSub (dR lo) halfg

/-- Compute `g = λ³η`, sort the premiums, find the maximal block of gaps at most `g` around the
median rank, and compute the price shift `c` on the side with more buyers. -/
def stepBM (k p : ℕ) (hp : 1 ≤ p) (betaR : Reg) (premR : Fin p → Reg) : ProgM n (StepBOut p) := do
  let gs ← emitConst (gScaleQ k)
  let gR ← emitMul betaR gs
  let res ← orderStatRegM premR (SecondDiv.midRank p hp)
  let hi ← scanUpM res.2.1 gR p (SecondDiv.midRank p hp)
  let lo ← scanDownM res.2.1 gR p (SecondDiv.midRank p hp)
  let two ← emitConst 2
  let halfg ← emitDiv gR two
  let cR ← shiftRegM lo hi res.2.1 halfg
  pure ⟨res.1, lo, hi, gR, cR⟩

/-- The operations of Step B. -/
def stepBOps (p : ℕ) : ℕ := 1 + 1 + p ^ 2 + 2 * p + 2 * p + 1 + 1 + 1

theorem stepBM_spec (k : ℕ) (hp : 1 ≤ p) {betaR : Reg} {premR : Fin p → Reg} {beta : ℝ}
    {d₀ : Fin p → ℝ} (hbeta : RegHolds regs betaR beta)
    (hprem : ∀ i, RegHolds regs (premR i) (d₀ i)) :
    ProgSpec (stepBM (n := n) k p hp betaR premR) V regs 0 (stepBOps p) fun out regs' =>
      Function.Bijective out.perm ∧ Monotone (fun r => d₀ (out.perm r)) ∧
      out.lo ≤ SecondDiv.midRank p hp ∧ SecondDiv.midRank p hp ≤ out.hi ∧
      (∀ r s : Fin p, out.lo ≤ r → s ≤ out.hi → (s : ℕ) = r + 1 →
        d₀ (out.perm s) - d₀ (out.perm r) ≤ gap_g k beta) ∧
      (∀ r : Fin p, (r : ℕ) + 1 = out.lo → gap_g k beta < d₀ (out.perm out.lo) - d₀ (out.perm r)) ∧
      (∀ s : Fin p, (s : ℕ) = out.hi + 1 →
        gap_g k beta < d₀ (out.perm s) - d₀ (out.perm out.hi)) ∧
      RegHolds regs' out.gR (gap_g k beta) ∧
      RegHolds regs' out.cR (if (out.lo : ℕ) ≤ p - 1 - out.hi
        then d₀ (out.perm out.hi) + gap_g k beta / 2
        else d₀ (out.perm out.lo) - gap_g k beta / 2) := by
  unfold stepBM stepBOps
  refine progSpec_bind0 (emitConst_spec (gScaleQ k)) (by omega) fun gs regs₁ hp₁ hgs => ?_
  have hbeta₁ := hbeta.mono hp₁
  refine progSpec_bind0 (emitMul_spec hbeta₁.1 hgs.1) (by omega) fun gR regs₂ hp₂ hgR => ?_
  have hg₂ : RegHolds regs₂ gR (gap_g k beta) :=
    ⟨hgR.1, by rw [hgR.2, hbeta₁.2, hgs.2, gap_g_eq_mul_scale]⟩
  have hprem₂ : ∀ i, RegHolds regs₂ (premR i) (d₀ i) := fun i => ((hprem i).mono hp₁).mono hp₂
  refine progSpec_bind0 (orderStatRegM_spec premR (SecondDiv.midRank p hp)
    fun i => (hprem₂ i).1) (by omega) fun res regs₃ _ ⟨hregs₃, hbij, hsorted, _, hmono, _⟩ => ?_
  subst regs₃
  have hd : ∀ t, RegHolds regs₂ (res.2.1 t) (d₀ (res.1 t)) := fun t => by
    rw [hsorted t]; exact hprem₂ _
  have hmono' : Monotone fun r => d₀ (res.1 r) := fun r s hrs => by
    have := hmono hrs
    simp only at this
    rwa [(hd r).2, (hd s).2] at this
  refine progSpec_bind0 (scanUpM_spec p (SecondDiv.midRank p hp) regs₂ hd hg₂) (by omega)
    fun hi regs₄ hp₄ ⟨hhi1, hhi2, hhi3⟩ => ?_
  refine progSpec_bind0 (scanDownM_spec p (SecondDiv.midRank p hp) regs₄
    (fun t => (hd t).mono hp₄) (hg₂.mono hp₄)) (by omega)
    fun lo regs₅ hp₅ ⟨hlo1, hlo2, hlo3⟩ => ?_
  refine progSpec_bind0 (emitConst_spec 2) (by omega) fun two regs₆ hp₆ htwo => ?_
  have hp₂₆ : regs₂.IsPrefix regs₆ := hp₄.trans (hp₅.trans hp₆)
  have hg₆ := hg₂.mono hp₂₆
  refine progSpec_bind0 (emitDiv_spec hg₆.1 htwo.1 (by rw [htwo.2]; norm_num)) (by omega)
    fun halfg regs₇ hp₇ hhalf => ?_
  have hhalf' : RegHolds regs₇ halfg (gap_g k beta / 2) :=
    ⟨hhalf.1, by rw [hhalf.2, hg₆.2, htwo.2]; norm_num⟩
  have hd₇ : ∀ t, RegHolds regs₇ (res.2.1 t) (d₀ (res.1 t)) :=
    fun t => ((hd t).mono hp₂₆).mono hp₇
  refine progSpec_bind0 (op₁ := 1) (Post₁ := fun cR regs' => RegHolds regs' cR
      (if (lo : ℕ) ≤ p - 1 - hi then d₀ (res.1 hi) + gap_g k beta / 2
        else d₀ (res.1 lo) - gap_g k beta / 2)) ?_ (by omega) fun cR regs₈ hp₈ hc => ?_
  · unfold shiftRegM
    refine ProgSpec.ite' (fun h => ?_) (fun h => ?_)
    · refine (emitAdd_spec (hd₇ hi).1 hhalf'.1).weaken fun r regs' _ hr => ⟨hr.1, ?_⟩
      rw [hr.2, (hd₇ hi).2, hhalf'.2]; simp [h]
    · refine (emitSub_spec (hd₇ lo).1 hhalf'.1).weaken fun r regs' _ hr => ⟨hr.1, ?_⟩
      rw [hr.2, (hd₇ lo).2, hhalf'.2]; simp [h]
  refine ProgSpec.pure_le ⟨hbij, hmono', hlo1, hhi1, fun r s h1 h2 h3 => ?_,
    fun r hr => hlo3 (by have := (SecondDiv.midRank p hp).isLt; omega) r hr,
    fun s hs => hhi3 (by omega) s hs, (hg₆.mono hp₇).mono hp₈, hc⟩
  by_cases hs : s ≤ SecondDiv.midRank p hp
  · exact hlo2 r s h1 h3 hs
  · refine hhi2 r s ?_ h3 h2
    rw [not_le, Fin.lt_def] at hs
    rw [Fin.le_def]
    omega

end StepB

/-! ## Step C: the second piece moves with the base (lines 233–254) -/

section StepC

variable {p r : ℕ} {regs : List ℝ}

/-- The result of Step C. -/
structure StepCOut (p : ℕ) where
  σ : Equiv.Perm (Fin p)
  credR : Fin p → Reg
  combR : Fin p → Reg

/-- Compute the adjusted price of every first piece, attach the second pieces to the base labels,
rematch the augmented bases inside the positive groups by maximum weight with least credits, and
subtract from each credit the adjusted price of the new holder's first piece. -/
def stepCM (p : ℕ) (I : SecondDivInput p r) (R : RankSplit p) (priceXR priceYR : Fin p → Reg)
    (cR : Reg) : ProgM n (StepCOut p) := do
  let fadjR ← tabulateM p fun i =>
    if R.firstFam i = .X then emitAdd (priceXR (R.MX i)) cR else pure (priceYR (R.MY i))
  let augR ← tabulateM p fun i => tabulateM p fun j =>
    emitAdd (I.baseR i j) (I.rawR (R.secFam j) i (R.secCopy j))
  let sol ← solveMaxMatchingCreditsM p I.G augR
  let combR ← tabulateM p fun j => emitSub (sol.2.1 j) (fadjR (sol.1.symm j))
  pure ⟨sol.1, sol.2.1, combR⟩

/-- The operations of Step C. -/
def stepCOps (p : ℕ) : ℕ := p * 1 + p * (p * 1) + matchCreditsOps p + p * 1

/-- The adjusted price of buyer `i`'s first piece: `c` is added to every `X` price. -/
def firstAdjOf {p : ℕ} (R : RankSplit p) (px py : Fin p → ℝ) (c : ℝ) (i : Fin p) : ℝ :=
  if R.firstFam i = .X then px (R.MX i) + c else py (R.MY i)

theorem stepCM_spec (I : SecondDivInput p r) (R : RankSplit p) {priceXR priceYR : Fin p → Reg}
    {cR : Reg} {px py : Fin p → ℝ} {c : ℝ} {base rawX rawY : Fin p → Fin p → ℝ}
    (hpx : ∀ j, RegHolds regs (priceXR j) (px j)) (hpy : ∀ j, RegHolds regs (priceYR j) (py j))
    (hc : RegHolds regs cR c) (hbase : ∀ i j, RegHolds regs (I.baseR i j) (base i j))
    (hrX : ∀ i j, RegHolds regs (I.rawXR i j) (rawX i j))
    (hrY : ∀ i j, RegHolds regs (I.rawYR i j) (rawY i j)) (hopen : ∀ i, I.G i i = true) :
    ProgSpec (stepCM (n := n) p I R priceXR priceYR cR) V regs 0 (stepCOps p) fun out regs' =>
      (∀ i, I.G i (out.σ i) = true) ∧ (∀ j, out.credR j < regs'.length) ∧
      (∀ j, out.combR j < regs'.length) ∧
      (∃ slack, MatchingCreditsFacts I.G
        (fun i j => base i j + famSel rawX rawY (R.secFam j) i (R.secCopy j)) out.σ
        (fun j => evalReg regs' (out.credR j)) slack) ∧
      ∀ j, evalReg regs' (out.combR j) =
        evalReg regs' (out.credR j) - firstAdjOf R px py c (out.σ.symm j) := by
  unfold stepCM stepCOps
  -- the adjusted prices of the first pieces
  refine progSpec_bind0 (tabulateM_spec (op := 1)
      (fun i r regs' => RegHolds regs' r (firstAdjOf R px py c i))
      (fun _ _ _ _ h hr => hr.mono h) fun i regsCur hpc => ?_) (by omega)
    fun fadjR regs₁ hp₁ hfadj => ?_
  · refine ProgSpec.ite' (fun h => ?_) (fun h => ProgSpec.pure_le ?_)
    · have h₁ := (hpx (R.MX i)).mono hpc
      have h₂ := hc.mono hpc
      refine (emitAdd_spec h₁.1 h₂.1).weaken fun r regs' _ hr => ⟨hr.1, ?_⟩
      rw [hr.2, h₁.2, h₂.2]; simp [firstAdjOf, h]
    · have h₁ := (hpy (R.MY i)).mono hpc
      exact ⟨h₁.1, by rw [h₁.2]; simp [firstAdjOf, h]⟩
  -- the augmented bases
  have hraw : ∀ F i j, RegHolds regs (I.rawR F i j) (famSel rawX rawY F i j) := by
    intro F i j; cases F
    exacts [hrX i j, hrY i j]
  refine progSpec_bind0 (tabulateM_spec (op := p * 1)
      (fun i (f : Fin p → Reg) regs' => ∀ j, RegHolds regs' (f j)
        (base i j + famSel rawX rawY (R.secFam j) i (R.secCopy j)))
      (fun _ _ _ _ h hr j => (hr j).mono h) fun i regsCur hpc => ?_) (by omega)
    fun augR regs₂ hp₂ haug => ?_
  · refine tabulateM_spec (fun j r regs' => RegHolds regs' r
        (base i j + famSel rawX rawY (R.secFam j) i (R.secCopy j)))
      (fun _ _ _ _ h hr => hr.mono h) fun j regs₀ hp₀ => ?_
    have h₁ := (hbase i j).mono (hp₁.trans (hpc.trans hp₀))
    have h₂ := (hraw (R.secFam j) i (R.secCopy j)).mono (hp₁.trans (hpc.trans hp₀))
    exact (emitAdd_spec h₁.1 h₂.1).weaken fun r regs' _ hr => ⟨hr.1, by rw [hr.2, h₁.2, h₂.2]⟩
  -- the rematching
  refine progSpec_bind0 (solveMaxMatchingCreditsM_spec I.G augR (fun i j => (haug i j).1)
      ⟨Equiv.refl _, hopen⟩) (by omega)
    fun sol regs₃ hp₃ ⟨hcredlt, _, _, hfacts⟩ => ?_
  have hT : (fun i j => evalReg regs₂ (augR i j)) =
      fun i j => base i j + famSel rawX rawY (R.secFam j) i (R.secCopy j) :=
    funext fun i => funext fun j => (haug i j).2
  rw [hT] at hfacts
  -- the combined credits
  refine progSpec_bind0 (tabulateM_spec (op := 1)
      (fun j r regs' => RegHolds regs' r
        (evalReg regs₃ (sol.2.1 j) - firstAdjOf R px py c (sol.1.symm j)))
      (fun _ _ _ _ h hr => hr.mono h) fun j regsCur hpc => ?_) (by omega)
    fun combR regs₄ hp₄ hcomb => ?_
  · have h₁ : RegHolds regsCur (sol.2.1 j) (evalReg regs₃ (sol.2.1 j)) :=
      RegHolds.mono hpc ⟨hcredlt j, rfl⟩
    have h₂ := (hfadj (sol.1.symm j)).mono ((hp₂.trans hp₃).trans hpc)
    exact (emitSub_spec h₁.1 h₂.1).weaken fun r regs' _ hr => ⟨hr.1, by rw [hr.2, h₁.2, h₂.2]⟩
  have hcred₄ : ∀ j, evalReg regs₄ (sol.2.1 j) = evalReg regs₃ (sol.2.1 j) :=
    fun j => evalReg_of_isPrefix hp₄ (hcredlt j)
  refine ProgSpec.pure_le ⟨fun i => hfacts.isOpen i, fun j => lt_length_of_isPrefix hp₄ (hcredlt j),
    fun j => (hcomb j).1, ⟨_, hfacts.congr (fun j => hcred₄ j) fun _ _ => rfl⟩, fun j => ?_⟩
  simp only
  rw [(hcomb j).2, hcred₄]

end StepC

/-! ## Step D: changing units just once (lines 256–271) -/

section StepD

variable {p r : ℕ} {regs : List ℝ}

/-- The register of the least value among the registers of the indices in a nonempty list (the
default `d` for the empty list). -/
def minOverM {p : ℕ} (vR : Fin p → Reg) (d : Reg) : List (Fin p) → ProgM n Reg
  | [] => pure d
  | j :: L => L.foldlM (fun acc j' => emitMin acc (vR j')) (vR j)

theorem foldl_min_spec {p : ℕ} (w : Fin p → ℝ) : ∀ (L : List (Fin p)) (a : ℝ),
    L.foldl (fun v j => min v (w j)) a ≤ a ∧ (∀ x ∈ L, L.foldl (fun v j => min v (w j)) a ≤ w x) ∧
      (L.foldl (fun v j => min v (w j)) a = a ∨ ∃ x ∈ L, L.foldl (fun v j => min v (w j)) a = w x)
  | [], a => by simp
  | j :: L, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_min_spec w L (min a (w j))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨h1.trans (min_le_left _ _), ⟨h1.trans (min_le_right _ _), h2⟩, ?_⟩
    rcases h3 with h3 | ⟨x, hx, h3⟩
    · rw [h3]
      rcases min_choice a (w j) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨j, Or.inl rfl, h⟩
    · exact Or.inr ⟨x, Or.inr hx, h3⟩

theorem minOverM_spec {vR : Fin p → Reg} {w : Fin p → ℝ} {d : Reg} {L : List (Fin p)}
    (hL : L ≠ []) (hv : ∀ j, RegHolds regs (vR j) (w j)) :
    ProgSpec (minOverM (n := n) vR d L) V regs 0 L.length fun out regs' =>
      ∃ v, RegHolds regs' out v ∧ (∃ x ∈ L, v = w x) ∧ ∀ x ∈ L, v ≤ w x := by
  cases L with
  | nil => exact absurd rfl hL
  | cons j L =>
    rw [minOverM]
    have h := foldlM_sim (V := V) (fM := fun acc j' => emitMin acc (vR j'))
      (f := fun v j' => min v (w j')) (fun r regs' v => RegHolds regs' r v) (opStep := 1)
      (regs := regs) ?_ L (vR j) (w j) regs (List.prefix_refl _) (hv j)
    · refine h.mono le_rfl (by simp) fun out regs' _ hout => ⟨_, hout, ?_, ?_⟩
      · obtain ⟨-, -, h3 | ⟨x, hx, h3⟩⟩ := foldl_min_spec w L (w j)
        · exact ⟨j, List.mem_cons_self, h3⟩
        · exact ⟨x, List.mem_cons_of_mem _ hx, h3⟩
      · obtain ⟨h1, h2, -⟩ := foldl_min_spec w L (w j)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1
        · exact h2 x hx
    · intro j' accR acc regsCur hpc hacc
      have hj' := (hv j').mono hpc
      exact (emitMin_spec hacc.1 hj'.1).weaken fun r regs' _ hr =>
        ⟨hr.1, by rw [hr.2, hacc.2, hj'.2]⟩

/-- The result of Step D. -/
structure StepDOut (p : ℕ) where
  gamR : Reg
  childR : Fin p → Reg

/-- Compute `γ = β P^{-3}`, shift the combined credits on `C` to minimum zero, and divide by `γ`
to obtain the constant child rates. -/
def stepDM (k p : ℕ) (I : SecondDivInput p r) (combR : Fin p → Reg) : ProgM n (StepDOut p) := do
  let gs ← emitConst (gamScaleQ k)
  let gamR ← emitMul I.betaR gs
  let mn ← minOverM combR gamR I.cList
  let childR ← tabulateM p fun j => do
    let d ← emitSub (combR j) mn
    emitDiv d gamR
  pure ⟨gamR, childR⟩

/-- The operations of Step D. -/
def stepDOps (p : ℕ) : ℕ := 1 + 1 + p + p * 2

theorem cList_length_le (I : SecondDivInput p r) : I.cList.length ≤ p := by
  unfold SecondDivInput.cList
  exact (List.length_filter_le _ _).trans (by simp)

theorem stepDM_spec (k : ℕ) (I : SecondDivInput p r) {combR : Fin p → Reg} {comb : Fin p → ℝ}
    {beta : ℝ} (hbeta : RegHolds regs I.betaR beta) (hbeta0 : 0 < beta)
    (hcomb : ∀ j, RegHolds regs (combR j) (comb j)) (hC : I.cList ≠ []) :
    ProgSpec (stepDM (n := n) k p I combR) V regs 0 (stepDOps p) fun out regs' =>
      RegHolds regs' out.gamR (gam k beta) ∧
      ∃ v, (∃ x ∈ I.cList, v = comb x) ∧ (∀ x ∈ I.cList, v ≤ comb x) ∧
        ∀ j, RegHolds regs' (out.childR j) ((comb j - v) / gam k beta) := by
  unfold stepDM stepDOps
  refine progSpec_bind0 (emitConst_spec (gamScaleQ k)) (by omega) fun gs regs₁ hp₁ hgs => ?_
  have hbeta₁ := hbeta.mono hp₁
  refine progSpec_bind0 (emitMul_spec hbeta₁.1 hgs.1) (by omega) fun gamR regs₂ hp₂ hgamR => ?_
  have hgam₂ : RegHolds regs₂ gamR (gam k beta) :=
    ⟨hgamR.1, by rw [hgamR.2, hbeta₁.2, hgs.2, gam_eq_mul_scale]⟩
  have hgam0 : 0 < gam k beta := by
    rw [gam_eq]; exact mul_pos hbeta0 (pow_pos (pinv_pos k) 3)
  have hcomb₂ : ∀ j, RegHolds regs₂ (combR j) (comb j) := fun j => ((hcomb j).mono hp₁).mono hp₂
  have hlen := cList_length_le I
  refine progSpec_bind0 (minOverM_spec (d := gamR) hC hcomb₂) (by omega)
    fun mn regs₃ hp₃ ⟨v, hv, hvmem, hvle⟩ => ?_
  refine progSpec_bind0 (tabulateM_spec (op := 2)
      (fun j r regs' => RegHolds regs' r ((comb j - v) / gam k beta))
      (fun _ _ _ _ h hr => hr.mono h) fun j regsCur hpc => ?_) (by omega)
    fun childR regs₄ hp₄ hchild => ?_
  · have h₁ := ((hcomb₂ j).mono hp₃).mono hpc
    have h₂ := hv.mono hpc
    refine progSpec_bind0 (emitSub_spec h₁.1 h₂.1) (by norm_num) fun dR regs₅ hp₅ hd => ?_
    have h₃ := ((hgam₂.mono hp₃).mono hpc).mono hp₅
    refine (emitDiv_spec hd.1 h₃.1 (by rw [h₃.2]; exact hgam0.ne')).weaken
      fun r regs' _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, hd.2, h₁.2, h₂.2, h₃.2]
  exact ProgSpec.pure_le ⟨(hgam₂.mono hp₃).mono hp₄, v, hvmem, hvle, hchild⟩

end StepD

/-! ## What a successful restart attempt provides -/

/-- What the earlier sections give us after a successful restart attempt on a group of `k`
buyers with `p` positive buyers, `m` recorded cells and `u` designated pairs.
* The regime: `ValidDivRegime k S β`, `p ≤ k`, `m ≤ 64 k² J`, `|C| > k/2` and `u > 8(s + 1)`
  for `s = k - |C|` (Section 2.1, lines 165–169).
* The statistic `Q` with `|Q| ≤ 1` on the recorded cells, every positive buyer's normalized
  values `val` of the cells, and the separation `|q_i - q_j| ≥ ξ/(2mu)` of every designated pair,
  in the form of `Section2.stepQ_display`.
* The accuracy of the successful attempt: every recorded value of a copy of `X` or `Y` is within
  `η` of the plan `λ(1 ± (Q - q₀)/4)`, and within `ε` for the designated buyers.
* The base labels: shortfalls at most `2η` inside each positive group and outside margins at least
  `20γ - 2η` (line 165), also against the open null labels.
* The group banks: every positive buyer values every bank at `z = γ ± η` in normalized units.
* The physical pieces: valid, pairwise disjoint charts that together form the parent labels and
  the unallocated cake `U`, whose recorded values are the true values in the normalized units
  `unit i > 0` of positive buyer `i` (the model buyer `pb i`). -/
structure SecondDivFacts {p q r : ℕ} (I : SecondDivInput p r) (Ch : SecondDivCharts n p q r)
    (V : Fin n → CakeValuation) (regs : List ℝ) (hp : 1 ≤ p) (k m u : ℕ) (S beta : ℝ) where
  regime : ValidDivRegime k S beta
  p_le : p ≤ k
  m_le : m ≤ 64 * k ^ 2 * rounds_J k
  C_card : k < 2 * #I.cSet
  u_gt : 8 * (k - #I.cSet + 1) < u
  rawXR_lt : ∀ i j, I.rawXR i j < regs.length
  rawYR_lt : ∀ i j, I.rawYR i j < regs.length
  baseR_lt : ∀ i j, I.baseR i j < regs.length
  betaR_lt : I.betaR < regs.length
  beta_eq : evalReg regs I.betaR = beta
  Q : Fin m → ℝ
  val : Fin p → Fin m → ℝ
  abs_Q_le : ∀ c, |Q c| ≤ 1
  val_nonneg : ∀ i c, 0 ≤ val i c
  val_sum : ∀ i, ∑ c, val i c = 1
  pairs : SecondDiv.DesigPairs p u
  pairs_in_C : ∀ t, pairs.pa t ∈ I.cSet ∧ pairs.pb t ∈ I.cSet
  q_sep : ∀ t, xi k beta / (2 * (m : ℝ) * (u : ℝ)) ≤
    |Section2.qScore Q (val (pairs.pa t)) - Section2.qScore Q (val (pairs.pb t))|
  rawX_close : ∀ i j, |evalReg regs (I.rawXR i j) -
    SecondDiv.planVal (SecondDiv.rateX (lam k) Q (SecondDiv.medScore hp Q val)) val i| ≤ eta k beta
  rawY_close : ∀ i j, |evalReg regs (I.rawYR i j) -
    SecondDiv.planVal (SecondDiv.rateY (lam k) Q (SecondDiv.medScore hp Q val)) val i| ≤ eta k beta
  rawX_close_desig : ∀ i, pairs.IsDesig i → ∀ j, |evalReg regs (I.rawXR i j) -
    SecondDiv.planVal (SecondDiv.rateX (lam k) Q (SecondDiv.medScore hp Q val)) val i| ≤ eps k beta
  rawY_close_desig : ∀ i, pairs.IsDesig i → ∀ j, |evalReg regs (I.rawYR i j) -
    SecondDiv.planVal (SecondDiv.rateY (lam k) Q (SecondDiv.medScore hp Q val)) val i| ≤ eps k beta
  openNull : Fin p → Fin q → Prop
  baseNull : Fin p → Fin q → ℝ
  open_self : ∀ i, I.openB i i = true
  short : ∀ i j, I.openB i j = true → I.grp j = I.grp i →
    evalReg regs (I.baseR i j) - evalReg regs (I.baseR i i) ≤ 2 * eta k beta
  margin : ∀ i j, I.openB i j = true → I.grp j ≠ I.grp i →
    evalReg regs (I.baseR i j) ≤ evalReg regs (I.baseR i i) - (20 * gam k beta - 2 * eta k beta)
  marginNull : ∀ i t, openNull i t →
    baseNull i t ≤ evalReg regs (I.baseR i i) - (20 * gam k beta - 2 * eta k beta)
  zB : Fin p → Fin r → ℝ
  zB_close : ∀ i g, |zB i g - gam k beta| ≤ eta k beta
  B : Finset (Fin n)
  pb : Fin p → Fin n
  unit : Fin p → ℝ
  unit_pos : ∀ i, 0 < unit i
  in_valid : ∀ a, ChartValid regs V B (Ch.inCh a)
  in_disjoint : Pairwise fun a b => Disjoint (chartSet regs (Ch.inCh a)) (chartSet regs (Ch.inCh b))
  in_cover : ⋃ a, chartSet regs (Ch.inCh a) = Ch.parentSet regs
  phys_base : ∀ i j,
    (V (pb i)).val (chartSet regs (Ch.baseCh j)) = unit i * evalReg regs (I.baseR i j)
  phys_copyX : ∀ i j,
    (V (pb i)).val (chartSet regs (Ch.copyCh .X j)) = unit i * evalReg regs (I.rawXR i j)
  phys_copyY : ∀ i j,
    (V (pb i)).val (chartSet regs (Ch.copyCh .Y j)) = unit i * evalReg regs (I.rawYR i j)
  phys_null : ∀ i t, (V (pb i)).val (chartSet regs (Ch.nullCh t)) = unit i * baseNull i t
  phys_bank : ∀ i g, (V (pb i)).val (chartSet regs (Ch.bankCh g)) = unit i * zB i g

namespace SecondDivFacts

variable {p q r : ℕ} {I : SecondDivInput p r} {Ch : SecondDivCharts n p q r} {regs : List ℝ}
  {hp : 1 ≤ p} {k m u : ℕ} {S beta : ℝ} (F : SecondDivFacts I Ch V regs hp k m u S beta)

/-- Positive buyer `i`'s value of the new positive label `j`. -/
noncomputable def vLabel (out : SecondDivOut p) (regs' : List ℝ) (i j : Fin p) : ℝ :=
  (V (F.pb i)).val (chartSet regs' (Ch.labelCh out j))

/-- Positive buyer `i`'s value of the child bank of group `g`. -/
noncomputable def vBank (regs' : List ℝ) (i : Fin p) (g : Fin r) : ℝ :=
  (V (F.pb i)).val (chartSet regs' (Ch.bankCh g))

/-- Positive buyer `i`'s value of the null label `t`. -/
noncomputable def vNull (regs' : List ℝ) (i : Fin p) (t : Fin q) : ℝ :=
  (V (F.pb i)).val (chartSet regs' (Ch.nullCh t))

end SecondDivFacts

/-- **The outcome of the second division.**
* *Partition.* The new positive labels, the null labels and the child banks are valid charts
  that partition the parent labels together with `U`.
* *Rematching.* Every positive buyer `i` holds the new label `σ i`, an open label of her group.
* *Child banks.* Every positive buyer is strictly positive on her child bank.
* *Pre-grant shortfalls.* Inside each positive group `G`, the actual shortfall is at most
  `τ_{|G|}` in units of the child bank.
* *Cross-group witness covering.* Against an open label of another group or an open null label,
  the physical margin exceeds `18γ` in normalized units, which exceeds the value `γ + η` of every
  rival child bank, so the margin covers any child bank.
* *The prescribed plan on `C`.* The constant child rates `f` are nonnegative on `C` and leave
  `S' = 1 - ∑_C f > 3/4` unspent, so that `ValidDivRegime |C| S' λ^{15}` holds. In child units,
  inside each side of `C` the planned shortfall is at most `τ_{|C|} λ^{15}`, and across the two
  sides the planned advantage is at least `4λ^{15}`. Each side holds more than `3u/8` buyers
  of `C`. -/
structure SecondDivPost {p q r : ℕ} {I : SecondDivInput p r} {Ch : SecondDivCharts n p q r}
    {regs : List ℝ} {hp : 1 ≤ p} {k m u : ℕ} {S beta : ℝ}
    (F : SecondDivFacts I Ch V regs hp k m u S beta) (out : SecondDivOut p) (regs' : List ℝ) :
    Prop where
  childR_lt : ∀ j, out.childR j < regs'.length
  grp_σ : ∀ i, I.grp (out.σ i) = I.grp i
  open_σ : ∀ i, I.openB i (out.σ i) = true
  out_valid : ∀ a, ChartValid regs' V F.B (Ch.outCh out a)
  out_disjoint : Pairwise fun a b =>
    Disjoint (chartSet regs' (Ch.outCh out a)) (chartSet regs' (Ch.outCh out b))
  out_cover : ⋃ a, chartSet regs' (Ch.outCh out a) = Ch.parentSet regs
  bank_pos : ∀ i, 0 < F.vBank regs' i (I.grp i)
  within_short : ∀ i j, I.openB i j = true → I.grp j = I.grp i →
    F.vLabel out regs' i j - F.vLabel out regs' i (out.σ i) ≤
      tau #(univ.filter fun j' => I.grp j' = I.grp i) * F.vBank regs' i (I.grp i)
  cross_margin : ∀ i j, I.openB i j = true → I.grp j ≠ I.grp i →
    F.vLabel out regs' i j < F.vLabel out regs' i (out.σ i) - 18 * gam k beta * F.unit i
  cross_cover : ∀ i j, I.openB i j = true → I.grp j ≠ I.grp i → ∀ g,
    F.vLabel out regs' i j + F.vBank regs' i g < F.vLabel out regs' i (out.σ i)
  null_margin : ∀ i t, F.openNull i t →
    F.vNull regs' i t < F.vLabel out regs' i (out.σ i) - 18 * gam k beta * F.unit i
  null_cover : ∀ i t, F.openNull i t → ∀ g,
    F.vNull regs' i t + F.vBank regs' i g < F.vLabel out regs' i (out.σ i)
  child_nonneg : ∀ j ∈ I.cSet, 0 ≤ evalReg regs' (out.childR j)
  spend : 3 / 4 < 1 - ∑ j ∈ I.cSet, evalReg regs' (out.childR j)
  regime' : ValidDivRegime #I.cSet (1 - ∑ j ∈ I.cSet, evalReg regs' (out.childR j)) (lam k ^ 15)
  plan_within : ∀ i j, i ∈ I.cSet → j ∈ I.cSet → I.openB i j = true →
    out.rs.firstFam (out.σ.symm j) = out.rs.firstFam i →
    (F.vLabel out regs' i j - F.vLabel out regs' i (out.σ i)) / F.vBank regs' i I.cGrp +
      evalReg regs' (out.childR j) - evalReg regs' (out.childR (out.σ i)) ≤ tau #I.cSet * lam k ^ 15
  plan_cross : ∀ i j, i ∈ I.cSet → j ∈ I.cSet → I.openB i j = true →
    out.rs.firstFam (out.σ.symm j) ≠ out.rs.firstFam i →
    (F.vLabel out regs' i j - F.vLabel out regs' i (out.σ i)) / F.vBank regs' i I.cGrp +
      evalReg regs' (out.childR j) - evalReg regs' (out.childR (out.σ i)) ≤ -(4 * lam k ^ 15)
  sides : ∀ F' : SecondDiv.Fam, (3 * u : ℝ) / 8 < #(I.cSet.filter fun i => out.rs.firstFam i = F')

/-- What the registers hold at the end of `settleSecondDivisionM`, read off the four steps. -/
structure SecondDivOutcome {p r : ℕ} (I : SecondDivInput p r) (regs : List ℝ) (hp : 1 ≤ p)
    (k : ℕ) (beta : ℝ) (out : SecondDivOut p) (regs' : List ℝ) : Prop where
  pricesX : SecondDiv.SubtractivePrices (fun i j => evalReg regs (I.rawXR i j)) out.rs.MX
    (fun j => evalReg regs' (out.priceXR j))
  pricesY : SecondDiv.SubtractivePrices (fun i j => evalReg regs (I.rawYR i j)) out.rs.MY
    (fun j => evalReg regs' (out.priceYR j))
  prem_eq : ∀ i, evalReg regs' (out.premR i) =
    SecondDiv.SubtractivePrices.bestNet (fun i j => evalReg regs (I.rawXR i j)) out.rs.MX
        (fun j => evalReg regs' (out.priceXR j)) i -
      SecondDiv.SubtractivePrices.bestNet (fun i j => evalReg regs (I.rawYR i j)) out.rs.MY
        (fun j => evalReg regs' (out.priceYR j)) i
  mono : Monotone fun t => evalReg regs' (out.premR (out.rs.perm t))
  lo_le : out.rs.lo ≤ SecondDiv.midRank p hp
  le_hi : SecondDiv.midRank p hp ≤ out.rs.hi
  gap_le : ∀ t s : Fin p, out.rs.lo ≤ t → s ≤ out.rs.hi → (s : ℕ) = t + 1 →
    evalReg regs' (out.premR (out.rs.perm s)) - evalReg regs' (out.premR (out.rs.perm t)) ≤
      gap_g k beta
  gap_lo : ∀ t : Fin p, (t : ℕ) + 1 = out.rs.lo → gap_g k beta <
    evalReg regs' (out.premR (out.rs.perm out.rs.lo)) - evalReg regs' (out.premR (out.rs.perm t))
  gap_hi : ∀ s : Fin p, (s : ℕ) = out.rs.hi + 1 → gap_g k beta <
    evalReg regs' (out.premR (out.rs.perm s)) - evalReg regs' (out.premR (out.rs.perm out.rs.hi))
  c_eq : evalReg regs' out.cR = if (out.rs.lo : ℕ) ≤ p - 1 - out.rs.hi
    then evalReg regs' (out.premR (out.rs.perm out.rs.hi)) + gap_g k beta / 2
    else evalReg regs' (out.premR (out.rs.perm out.rs.lo)) - gap_g k beta / 2
  G_σ : ∀ i, I.G i (out.σ i) = true
  credits : ∃ slack, MatchingCreditsFacts I.G
    (fun i j => evalReg regs (I.baseR i j) + famSel (fun i j => evalReg regs (I.rawXR i j))
      (fun i j => evalReg regs (I.rawYR i j)) (out.rs.secFam j) i (out.rs.secCopy j))
    out.σ (fun j => evalReg regs' (out.credR j)) slack
  comb_eq : ∀ j, evalReg regs' (out.combR j) = evalReg regs' (out.credR j) -
    firstAdjOf out.rs (fun j => evalReg regs' (out.priceXR j))
      (fun j => evalReg regs' (out.priceYR j)) (evalReg regs' out.cR) (out.σ.symm j)
  childR_lt : ∀ j, out.childR j < regs'.length
  child_eq : ∃ v, (∃ x ∈ I.cList, v = evalReg regs' (out.combR x)) ∧
    (∀ x ∈ I.cList, v ≤ evalReg regs' (out.combR x)) ∧
    ∀ j, evalReg regs' (out.childR j) = (evalReg regs' (out.combR j) - v) / gam k beta

/-! ## The physical bundles partition the parent labels with `U` -/

section Partition

variable {ι κ : Type*} {regs : List ℝ} {B : Finset (Fin n)}

private theorem chartSet_flatMap (regs : List ℝ) (f : ι → Chart n) :
    ∀ L : List ι, chartSet regs (L.flatMap f) = ⋃ x ∈ L, chartSet regs (f x)
  | [] => by simp
  | x :: L => by
    rw [List.flatMap_cons, chartSet_append, chartSet_flatMap regs f L]
    ext y; simp

private theorem chartValid_flatMap {f : ι → Chart n} (hv : ∀ x, ChartValid regs V B (f x))
    (hd : Pairwise fun x y => Disjoint (chartSet regs (f x)) (chartSet regs (f y))) :
    ∀ L : List ι, L.Nodup → ChartValid regs V B (L.flatMap f)
  | [], _ => by simpa using (ChartValid.nil : ChartValid regs V B ([] : Chart n))
  | x :: L, hnd => by
    rw [List.flatMap_cons]
    obtain ⟨hx, hL⟩ := List.nodup_cons.mp hnd
    refine (hv x).append (chartValid_flatMap hv hd L hL) ?_
    rw [chartSet_flatMap]
    exact Set.disjoint_iUnion₂_right.mpr fun y hy => hd fun h => hx (h ▸ hy)

/-- If every piece goes into exactly one bundle, exactly once, then the bundles are valid
charts, pairwise disjoint, and they cover what the pieces cover. -/
theorem partition_of_parts {inC : ι → Chart n} {parts : κ → List ι}
    (hv : ∀ x, ChartValid regs V B (inC x))
    (hd : Pairwise fun x y => Disjoint (chartSet regs (inC x)) (chartSet regs (inC y)))
    (hnd : ∀ a, (parts a).Nodup) (huniq : ∀ a b x, x ∈ parts a → x ∈ parts b → a = b)
    (hcov : ∀ x, ∃ a, x ∈ parts a) :
    (∀ a, ChartValid regs V B ((parts a).flatMap inC)) ∧
    (Pairwise fun a b => Disjoint (chartSet regs ((parts a).flatMap inC))
      (chartSet regs ((parts b).flatMap inC))) ∧
    ⋃ a, chartSet regs ((parts a).flatMap inC) = ⋃ x, chartSet regs (inC x) := by
  refine ⟨fun a => chartValid_flatMap hv hd _ (hnd a), fun a b hab => ?_, ?_⟩
  · show Disjoint (chartSet regs ((parts a).flatMap inC)) (chartSet regs ((parts b).flatMap inC))
    rw [chartSet_flatMap, chartSet_flatMap]
    refine Set.disjoint_iUnion₂_left.mpr fun x hx =>
      Set.disjoint_iUnion₂_right.mpr fun y hy => hd ?_
    rintro rfl
    exact hab (huniq a b x hx hy)
  · ext y
    simp only [chartSet_flatMap, Set.mem_iUnion]
    constructor
    · rintro ⟨a, x, _, hy⟩
      exact ⟨x, hy⟩
    · rintro ⟨x, hy⟩
      obtain ⟨a, ha⟩ := hcov x
      exact ⟨a, x, ha, hy⟩

end Partition

/-- The rounded pieces that make up each bundle after the second division: a positive label gets
its base, the second piece of its old holder and the first piece of its new holder. -/
def SecondDivOut.parts {p q r : ℕ} (out : SecondDivOut p) : OutPiece p q r → List (InPiece p q r)
  | .inl j => [.inl j, .inr (.inr (.inr (out.rs.secFam j, out.rs.secCopy j))),
      .inr (.inr (.inr (out.rs.firstFam (out.σ.symm j), out.rs.firstCopy (out.σ.symm j))))]
  | .inr (.inl t) => [.inr (.inl t)]
  | .inr (.inr g) => [.inr (.inr (.inl g))]

theorem SecondDivCharts.outCh_eq_flatMap {p q r : ℕ} (Ch : SecondDivCharts n p q r)
    (out : SecondDivOut p) (a : OutPiece p q r) : Ch.outCh out a = (out.parts a).flatMap Ch.inCh := by
  rcases a with j | t | g <;>
    simp [SecondDivCharts.outCh, SecondDivOut.parts, SecondDivCharts.labelCh,
      SecondDivCharts.inCh]

/-- **Every rounded piece goes into exactly one bundle, exactly once**, by the exact supply of
the option pieces (`RankSplit.pieces_bijective`). -/
theorem SecondDivOut.parts_spec {p q r : ℕ} (out : SecondDivOut p)
    (htt : out.rs.tF + out.rs.tS = p) :
    (∀ a : OutPiece p q r, (out.parts a).Nodup) ∧
    (∀ (a b : OutPiece p q r) x, x ∈ out.parts a → x ∈ out.parts b → a = b) ∧
    (∀ x : InPiece p q r, ∃ a, x ∈ out.parts a) := by
  have hbij := RankSplit.pieces_bijective htt
  have hne : ∀ j j' : Fin p, (out.rs.secFam j, out.rs.secCopy j) ≠
      (out.rs.firstFam (out.σ.symm j'), out.rs.firstCopy (out.σ.symm j')) :=
    fun j j' h => RankSplit.first_ne_sec htt _ _ h.symm
  have key : ∀ (j j' : Fin p) (e : SecondDiv.Fam × Fin p),
      (e = (out.rs.secFam j, out.rs.secCopy j) ∨
        e = (out.rs.firstFam (out.σ.symm j), out.rs.firstCopy (out.σ.symm j))) →
      (e = (out.rs.secFam j', out.rs.secCopy j') ∨
        e = (out.rs.firstFam (out.σ.symm j'), out.rs.firstCopy (out.σ.symm j'))) → j = j' := by
    intro j j' e h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    · exact Sum.inr_injective (hbij.1 (a₁ := Sum.inr j) (a₂ := Sum.inr j') h2)
    · exact absurd h2 (hne _ _)
    · exact absurd h2.symm (hne _ _)
    · exact out.σ.symm.injective
        (Sum.inl_injective (hbij.1 (a₁ := Sum.inl (out.σ.symm j)) (a₂ := Sum.inl (out.σ.symm j')) h2))
  refine ⟨?_, ?_, ?_⟩
  · rintro (j | t | g)
    · simp only [SecondDivOut.parts, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        List.nodup_nil, reduceCtorEq, or_false, not_false_eq_true, and_true, true_and,
        Sum.inr.injEq]
      exact hne j j
    · simp [SecondDivOut.parts]
    · simp [SecondDivOut.parts]
  · rintro a b x hxa hxb
    rcases x with j₀ | t₀ | g₀ | e <;> rcases a with j | t | g <;> rcases b with j' | t' | g' <;>
      simp [SecondDivOut.parts] at hxa hxb ⊢
    · exact hxa.symm.trans hxb
    · exact hxa.symm.trans hxb
    · exact hxa.symm.trans hxb
    · exact key j j' e hxa hxb
  · rintro (j₀ | t₀ | g₀ | e)
    · exact ⟨.inl j₀, by simp [SecondDivOut.parts]⟩
    · exact ⟨.inr (.inl t₀), by simp [SecondDivOut.parts]⟩
    · exact ⟨.inr (.inr g₀), by simp [SecondDivOut.parts]⟩
    · obtain ⟨y, hy⟩ := hbij.2 e
      rcases y with i | i
      · refine ⟨.inl (out.σ i), ?_⟩
        simp only [Sum.elim_inl] at hy
        simp [SecondDivOut.parts, ← hy]
      · refine ⟨.inl i, ?_⟩
        simp only [Sum.elim_inr] at hy
        simp [SecondDivOut.parts, ← hy]

/-! ## The mathematics of the outcome -/

/-- The value of a chart made of three disjoint valid charts is the sum of their values. -/
theorem val_chartSet_append₃ {regs : List ℝ} {B : Finset (Fin n)} {C₁ C₂ C₃ : Chart n}
    (v : CakeValuation) (h₂ : ChartValid regs V B C₂) (h₃ : ChartValid regs V B C₃)
    (d₁₂ : Disjoint (chartSet regs C₁) (chartSet regs C₂))
    (d₁₃ : Disjoint (chartSet regs C₁) (chartSet regs C₃))
    (d₂₃ : Disjoint (chartSet regs C₂) (chartSet regs C₃)) :
    v.val (chartSet regs (C₁ ++ (C₂ ++ C₃))) =
      v.val (chartSet regs C₁) + v.val (chartSet regs C₂) + v.val (chartSet regs C₃) := by
  rw [chartSet_append, chartSet_append,
    v.val_union_disjoint (Disjoint.union_right d₁₂ d₁₃) (h₂.measurableSet.union h₃.measurableSet),
    v.val_union_disjoint d₂₃ h₃.measurableSet]
  ring

/-- **The mathematics of the second division.** From what the registers hold at the end
(`SecondDivOutcome`) and what the earlier sections provide (`SecondDivFacts`), we build the
objects of `Section2.SecondDiv`: the successful attempt `A`, the division `D` given by the sorted
premiums and the maximal block, the base labels `Lb`, and the rematching `W` with the rank rule
for second copies. Then `SecondDiv.Rematch.prescribed_plan` and `SecondDiv.Division.sides_in_C`
give the outcome, and the exact supply of the option pieces gives the partition. -/
theorem post_of_outcome {p q r k m u : ℕ} {S beta : ℝ} {hp : 1 ≤ p} {I : SecondDivInput p r}
    {Ch : SecondDivCharts n p q r} {regs : List ℝ} (F : SecondDivFacts I Ch V regs hp k m u S beta)
    {out : SecondDivOut p} {regs' : List ℝ} (hpre : regs.IsPrefix regs')
    (hO : SecondDivOutcome I regs hp k beta out regs') : SecondDivPost F out regs' := by
  obtain ⟨v, hvmem, hvle, hchild⟩ := hO.child_eq
  have hreg := F.regime
  have hk : 1 ≤ k := hreg.one_le
  have hpk := F.p_le
  have hlam : 0 < lam k := lam_pos k
  have hgam : 0 < gam k beta := hreg.gam_pos
  have heta : 0 < eta k beta := hreg.eta_pos
  have hsmall := secondDiv_hsmall hk
  have hu1 : 1 ≤ u := by have := F.u_gt; omega
  have hup : u ≤ p := by simpa using Fintype.card_le_of_injective _ F.pairs.pa_inj
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have := F.val_sum ⟨0, hp⟩
      simp at this
    · exact hm
  have hgam1 : gam k beta ≤ 1 := by
    rw [gam_eq]
    have h1 : beta ≤ 1 := hreg.beta_le.trans hreg.S_le_one
    have h2 : pinv k ^ 3 ≤ 1 := pow_le_one₀ (pinv_pos k).le (pinv_le_one k)
    nlinarith [hreg.beta_pos, pow_pos (pinv_pos k) 3]
  /- The successful attempt. -/
  let A : SecondDiv.Attempt p m u :=
    { hp := hp, lam := lam k, eta := eta k beta, eps := eps k beta, g := gap_g k beta,
      Q := F.Q, val := F.val, pairs := F.pairs,
      rawX := fun i j => evalReg regs (I.rawXR i j), rawY := fun i j => evalReg regs (I.rawYR i j),
      MX := out.rs.MX, MY := out.rs.MY,
      priceX := fun j => evalReg regs' (out.priceXR j),
      priceY := fun j => evalReg regs' (out.priceYR j),
      lam_nonneg := hlam.le, g_pos := hreg.gap_g_pos,
      pg_le := SecondDiv.pg_le_eta hk hpk hlam heta.le hsmall,
      two_eta_le := SecondDiv.two_eta_le_lam hk hlam hgam hgam1 hsmall,
      abs_Q_le := F.abs_Q_le, val_nonneg := F.val_nonneg, val_sum := F.val_sum,
      rawX_close := F.rawX_close, rawY_close := F.rawY_close,
      rawX_close_desig := F.rawX_close_desig, rawY_close_desig := F.rawY_close_desig,
      desig_sep := fun t => by
        have h1 := hreg.designated_sep_gt_pg hm1 F.m_le hu1 (hup.trans hpk) hpk
        have h2 := half_lam_mul_sep_eq k beta m u
        have h3 : lam k / 2 * (xi k beta / (2 * (m : ℝ) * (u : ℝ))) ≤ lam k / 2 *
            |SecondDiv.qScore F.Q F.val (F.pairs.pa t) - SecondDiv.qScore F.Q F.val (F.pairs.pb t)| :=
          mul_le_mul_of_nonneg_left (F.q_sep t) (by linarith)
        show (p : ℝ) * gap_g k beta < lam k / 2 *
          |SecondDiv.qScore F.Q F.val (F.pairs.pa t) - SecondDiv.qScore F.Q F.val (F.pairs.pb t)| -
            4 * eps k beta
        linarith
      pricesX := hO.pricesX, pricesY := hO.pricesY }
  have hAprem : ∀ i, A.prem i = evalReg regs' (out.premR i) := fun i => (hO.prem_eq i).symm
  /- The division given by the sorted premiums and the maximal block. -/
  let D : SecondDiv.Division A :=
    { perm := out.rs.perm
      mono := fun a b hab => by
        simp only [Function.comp_apply, hAprem]
        exact hO.mono hab
      blk :=
        { lo := out.rs.lo, hi := out.rs.hi, lo_le := hO.lo_le, le_hi := hO.le_hi
          gap_le := fun t s h1 h2 h3 => by
            simp only [Function.comp_apply, hAprem]
            exact hO.gap_le t s h1 h2 h3
          gap_lo := fun t ht => by
            simp only [Function.comp_apply, hAprem]
            exact hO.gap_lo t ht
          gap_hi := fun s hs => by
            simp only [Function.comp_apply, hAprem]
            exact hO.gap_hi s hs } }
  have hff : ∀ i, D.firstFam i = out.rs.firstFam i := fun i => rfl
  have hsf : ∀ i, D.secFam i = out.rs.secFam i := fun i => rfl
  have htt : out.rs.tF + out.rs.tS = p := D.tF_add_tS
  have hfc : ∀ i, D.firstCopy i = out.rs.firstCopy i := fun i => by
    show A.M (D.firstFam i) i = out.rs.M (out.rs.firstFam i) i
    rw [hff]
    cases out.rs.firstFam i <;> rfl
  have hbij := RankSplit.pieces_bijective htt
  /- The base labels. -/
  let Lb : SecondDiv.BaseLabels p (Fin r) (Fin q) A.eta (gam k beta) :=
    { grp := I.grp, isOpen := fun i j => I.openB i j = true, isOpenNull := F.openNull,
      base := fun i j => evalReg regs (I.baseR i j), baseNull := F.baseNull,
      open_self := F.open_self, short := F.short, margin := F.margin, marginNull := F.marginNull }
  /- The rematching of the augmented bases. -/
  obtain ⟨sl, hcred⟩ := hO.credits
  set T : Fin p → Fin p → ℝ := fun i j => evalReg regs (I.baseR i j) +
    famSel (fun i j => evalReg regs (I.rawXR i j)) (fun i j => evalReg regs (I.rawYR i j))
      (out.rs.secFam j) i (out.rs.secCopy j)
  have hT : ∀ i j, T i j = D.augVal Lb out.rs.secCopy i j := by
    intro i j
    show _ = Lb.base i j + A.raw (D.secFam j) i (out.rs.secCopy j)
    rw [attempt_raw_eq, hsf]
  have hGii : ∀ i, I.G i i = true := fun i => I.G_eq_true.mpr ⟨F.open_self i, rfl⟩
  have hshort0 : ∀ i, shortfall (fun i j => I.G i j = true) T (Equiv.refl (Fin p)) i ≤
      9 * eta k beta := by
    intro i
    obtain ⟨j, hj, hmax⟩ := exists_rowMax_eq (G := fun i j => I.G i j = true) (T := T) ⟨i, hGii i⟩
    unfold shortfall
    rw [hmax, Equiv.refl_apply, hT, hT]
    obtain ⟨ho, hg⟩ := I.G_eq_true.mp hj
    exact D.aug_short Lb out.rs.secCopy ho hg
  have hamp := hcred.amplification (Equiv.refl _) (9 * eta k beta) hGii hshort0
  have hcred_le : ∀ j, evalReg regs' (out.credR j) ≤ k * (9 * eta k beta) := fun j =>
    (hamp.2 j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hpk) (by positivity))
  let W : SecondDiv.Rematch D Lb k :=
    { secCopy := out.rs.secCopy
      secCopy_bij := by
        have e : (fun i => (D.firstFam i, D.firstCopy i)) =
            fun i => (out.rs.firstFam i, out.rs.firstCopy i) :=
          funext fun i => by rw [hff, hfc]
        rw [e]
        exact hbij
      σ := out.σ
      grp_σ := fun i => (I.G_eq_true.mp (hO.G_σ i)).2
      open_σ := fun i => (I.G_eq_true.mp (hO.G_σ i)).1
      cred := fun j => evalReg regs' (out.credR j)
      cred_nonneg := hcred.credits_nonneg
      cred_le := hcred_le
      support := fun i j ho hg => by
        have := hcred.supported i j (I.G_eq_true.mpr ⟨ho, hg⟩)
        rw [hT, hT] at this
        exact this }
  /- The prescribed plan on `C`. -/
  have hC : (Lb.labelsIn I.cGrp).Nonempty :=
    Finset.card_pos.mp (show 0 < #I.cSet by have := F.C_card; omega)
  have hz : ∀ i, |F.zB i (I.grp i) - gam k beta| ≤ A.eta := fun i => F.zB_close i (I.grp i)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ :=
    W.prescribed_plan I.cGrp hC hk hpk hgam hlam rfl rfl hsmall (fun i => F.zB i (I.grp i)) hz
  /- The registers hold the credits and the child rates of `SecondDiv`. -/
  have hc : evalReg regs' out.cR = D.c := by
    rw [hO.c_eq]
    show _ = if D.b ≤ D.a then A.prem (D.perm D.hi) + A.g / 2 else A.prem (D.perm D.lo) - A.g / 2
    rw [hAprem, hAprem]
    rfl
  have hfadj : ∀ i, firstAdjOf out.rs (fun j => evalReg regs' (out.priceXR j))
      (fun j => evalReg regs' (out.priceYR j)) (evalReg regs' out.cR) i = D.firstAdj i := by
    intro i
    rw [hc]
    show _ = A.price (D.firstFam i) (D.firstCopy i) + D.shift (D.firstFam i)
    rw [hfc, hff]
    unfold firstAdjOf
    cases h : out.rs.firstFam i
    · rw [out.rs.firstCopy_of_X h]
      simp [SecondDiv.Division.shift]
      rfl
    · rw [out.rs.firstCopy_of_Y h]
      simp [SecondDiv.Division.shift]
      rfl
  have hcombW : ∀ j, evalReg regs' (out.combR j) = W.combCred j := by
    intro j
    rw [hO.comb_eq, hfadj]
    rfl
  have hv : v = W.credMin I.cGrp hC := by
    apply le_antisymm
    · exact Finset.le_inf' _ _ fun j hj => by
        rw [← hcombW]
        exact hvle j ((I.mem_cList).mpr hj)
    · obtain ⟨x, hx, rfl⟩ := hvmem
      rw [hcombW]
      exact Finset.inf'_le _ ((I.mem_cList).mp hx)
  have hchildW : ∀ j, evalReg regs' (out.childR j) = W.childRate I.cGrp hC j := by
    intro j
    rw [hchild, hcombW, hv]
    rfl
  have hsum : ∑ j ∈ I.cSet, evalReg regs' (out.childR j) =
      ∑ j ∈ Lb.labelsIn I.cGrp, W.childRate I.cGrp hC j :=
    Finset.sum_congr rfl fun j _ => hchildW j
  /- The physical values. -/
  have hin' : ∀ a, chartSet regs' (Ch.inCh a) = chartSet regs (Ch.inCh a) :=
    fun a => (F.in_valid a).chartSet_of_isPrefix hpre
  have hbase' : ∀ j, chartSet regs' (Ch.baseCh j) = chartSet regs (Ch.baseCh j) :=
    fun j => hin' (.inl j)
  have hcopy' : ∀ Fm c, chartSet regs' (Ch.copyCh Fm c) = chartSet regs (Ch.copyCh Fm c) :=
    fun Fm c => hin' (.inr (.inr (.inr (Fm, c))))
  have hbank' : ∀ g, chartSet regs' (Ch.bankCh g) = chartSet regs (Ch.bankCh g) :=
    fun g => hin' (.inr (.inr (.inl g)))
  have hnull' : ∀ t, chartSet regs' (Ch.nullCh t) = chartSet regs (Ch.nullCh t) :=
    fun t => hin' (.inr (.inl t))
  have hdisj' : ∀ a b : InPiece p q r, a ≠ b →
      Disjoint (chartSet regs' (Ch.inCh a)) (chartSet regs' (Ch.inCh b)) := fun a b h => by
    rw [hin', hin']
    exact F.in_disjoint h
  have hcopyv : ∀ i (Fm : SecondDiv.Fam) c,
      (V (F.pb i)).val (chartSet regs (Ch.copyCh Fm c)) = F.unit i * A.raw Fm i c := by
    intro i Fm c
    cases Fm
    · exact F.phys_copyX i c
    · exact F.phys_copyY i c
  have hlab : ∀ i j, F.vLabel out regs' i j = F.unit i * W.finVal i j := by
    intro i j
    have hne := RankSplit.first_ne_sec htt (out.σ.symm j) j
    set es : SecondDiv.Fam × Fin p := (out.rs.secFam j, out.rs.secCopy j)
    set ef : SecondDiv.Fam × Fin p :=
      (out.rs.firstFam (out.σ.symm j), out.rs.firstCopy (out.σ.symm j))
    have h2 : ChartValid regs' V F.B (Ch.copyCh (out.rs.secFam j) (out.rs.secCopy j)) :=
      (F.in_valid (.inr (.inr (.inr es)))).of_isPrefix hpre
    have h3 : ChartValid regs' V F.B
        (Ch.copyCh (out.rs.firstFam (out.σ.symm j)) (out.rs.firstCopy (out.σ.symm j))) :=
      (F.in_valid (.inr (.inr (.inr ef)))).of_isPrefix hpre
    have d12 : Disjoint (chartSet regs' (Ch.baseCh j))
        (chartSet regs' (Ch.copyCh (out.rs.secFam j) (out.rs.secCopy j))) :=
      hdisj' (.inl j) (.inr (.inr (.inr es))) Sum.inl_ne_inr
    have d13 : Disjoint (chartSet regs' (Ch.baseCh j)) (chartSet regs'
        (Ch.copyCh (out.rs.firstFam (out.σ.symm j)) (out.rs.firstCopy (out.σ.symm j)))) :=
      hdisj' (.inl j) (.inr (.inr (.inr ef))) Sum.inl_ne_inr
    have d23 : Disjoint (chartSet regs' (Ch.copyCh (out.rs.secFam j) (out.rs.secCopy j)))
        (chartSet regs'
          (Ch.copyCh (out.rs.firstFam (out.σ.symm j)) (out.rs.firstCopy (out.σ.symm j)))) :=
      hdisj' (.inr (.inr (.inr es))) (.inr (.inr (.inr ef))) fun h =>
        hne (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))).symm
    unfold SecondDivFacts.vLabel SecondDivCharts.labelCh
    rw [val_chartSet_append₃ (V (F.pb i)) h2 h3 d12 d13 d23, hbase', hcopy', hcopy', F.phys_base,
      hcopyv, hcopyv]
    show _ = F.unit i * ((evalReg regs (I.baseR i j) + A.raw (out.rs.secFam j) i (out.rs.secCopy j)) +
      A.raw (out.rs.firstFam (out.σ.symm j)) i (D.firstCopy (out.σ.symm j)))
    rw [hfc]
    ring
  have hbankv : ∀ i g, F.vBank regs' i g = F.unit i * F.zB i g := fun i g => by
    unfold SecondDivFacts.vBank
    rw [hbank', F.phys_bank]
  have hnullv : ∀ i t, F.vNull regs' i t = F.unit i * F.baseNull i t := fun i t => by
    unfold SecondDivFacts.vNull
    rw [hnull', F.phys_null]
  have hzlo : ∀ i g, gam k beta - eta k beta ≤ F.zB i g := fun i g => by
    linarith [(abs_le.mp (F.zB_close i g)).1]
  have hzhi : ∀ i g, F.zB i g ≤ gam k beta + eta k beta := fun i g => by
    linarith [(abs_le.mp (F.zB_close i g)).2]
  have hzpos : ∀ i g, 0 < F.zB i g := fun i g => lt_of_lt_of_le hreg.gam_sub_eta_pos (hzlo i g)
  have h18 := hreg.eighteen_gam_bounds
  /- The partition. -/
  obtain ⟨hnd, huniq, hcov⟩ := out.parts_spec (q := q) (r := r) htt
  obtain ⟨hpv, hpd, hpc⟩ := partition_of_parts (V := V) (inC := Ch.inCh) (parts := out.parts)
    F.in_valid F.in_disjoint hnd huniq hcov
  have hout' : ∀ a, chartSet regs' (Ch.outCh out a) =
      chartSet regs ((out.parts a).flatMap Ch.inCh) := fun a => by
    rw [Ch.outCh_eq_flatMap]
    exact (hpv a).chartSet_of_isPrefix hpre
  refine
    { childR_lt := hO.childR_lt
      grp_σ := W.grp_σ
      open_σ := W.open_σ
      out_valid := fun a => by
        rw [Ch.outCh_eq_flatMap]
        exact (hpv a).of_isPrefix hpre
      out_disjoint := fun a b hab => by
        show Disjoint (chartSet regs' (Ch.outCh out a)) (chartSet regs' (Ch.outCh out b))
        rw [hout', hout']
        exact hpd hab
      out_cover := by
        simp only [hout']
        rw [hpc, F.in_cover]
      bank_pos := fun i => by
        rw [hbankv]
        exact mul_pos (F.unit_pos i) (hzpos i _)
      within_short := fun i j ho hg => by
        have hz0 := hzpos i (I.grp i)
        have h1 : W.finVal i j - W.finVal i (out.σ i) ≤ tau k * F.zB i (I.grp i) := by
          have := p5 i j ho hg
          rw [div_le_iff₀ hz0, secondDiv_tau_eq] at this
          exact this
        have hG1 : 1 ≤ #(univ.filter fun j' => I.grp j' = I.grp i) :=
          card_pos.mpr ⟨i, by simp⟩
        have hGk : #(univ.filter fun j' => I.grp j' = I.grp i) ≤ k :=
          (card_le_univ _).trans (by simpa using hpk)
        have htau := tau_anti hG1 hGk
        have hu := F.unit_pos i
        have hb : 0 ≤ F.unit i * F.zB i (I.grp i) := (mul_pos hu hz0).le
        rw [hlab, hlab, hbankv]
        calc F.unit i * W.finVal i j - F.unit i * W.finVal i (out.σ i)
            = F.unit i * (W.finVal i j - W.finVal i (out.σ i)) := by ring
          _ ≤ F.unit i * (tau k * F.zB i (I.grp i)) := mul_le_mul_of_nonneg_left h1 hu.le
          _ = tau k * (F.unit i * F.zB i (I.grp i)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right htau hb
      cross_margin := fun i j ho hg => by
        have h1 := p6 i j ho hg
        have hu := F.unit_pos i
        rw [hlab, hlab]
        nlinarith [mul_lt_mul_of_pos_left h1 hu]
      cross_cover := fun i j ho hg g => by
        have h1 := p6 i j ho hg
        have hu := F.unit_pos i
        have h2 : F.zB i g < 18 * gam k beta := lt_of_le_of_lt (hzhi i g) h18.1
        rw [hlab, hlab, hbankv]
        nlinarith [mul_lt_mul_of_pos_left h1 hu, mul_lt_mul_of_pos_left h2 hu]
      null_margin := fun i t ho => by
        have h1 := p7 i t ho
        have hu := F.unit_pos i
        rw [hnullv, hlab]
        nlinarith [mul_lt_mul_of_pos_left h1 hu]
      null_cover := fun i t ho g => by
        have h1 := p7 i t ho
        have hu := F.unit_pos i
        have h2 : F.zB i g < 18 * gam k beta := lt_of_le_of_lt (hzhi i g) h18.1
        rw [hnullv, hlab, hbankv]
        nlinarith [mul_lt_mul_of_pos_left h1 hu, mul_lt_mul_of_pos_left h2 hu]
      child_nonneg := fun j hj => by
        rw [hchildW]
        exact p2 j (Finset.mem_filter.mp hj).2
      spend := by
        rw [hsum]
        exact p1
      regime' := by
        have h0 : 0 ≤ ∑ j ∈ Lb.labelsIn I.cGrp, W.childRate I.cGrp hC j :=
          Finset.sum_nonneg fun j hj => p2 j (Finset.mem_filter.mp hj).2
        refine hreg.prescribed_regime F.C_card ?_ ?_ <;> rw [hsum] <;> linarith
      plan_within := fun i j hi hj ho hside => by
        have hgi : I.grp i = I.cGrp := (Finset.mem_filter.mp hi).2
        have h1 := p3 i j hgi ho (Finset.mem_filter.mp hj).2 hside
        have hu := F.unit_pos i
        rw [hlab, hlab, hbankv, hchildW, hchildW, ← secondDiv_tau_eq]
        have e : (F.unit i * W.finVal i j - F.unit i * W.finVal i (out.σ i)) /
            (F.unit i * F.zB i I.cGrp) = (W.finVal i j - W.finVal i (out.σ i)) / F.zB i (I.grp i) := by
          rw [hgi, ← mul_sub, mul_div_mul_left _ _ hu.ne']
        rw [e]
        exact h1
      plan_cross := fun i j hi hj ho hside => by
        have hgi : I.grp i = I.cGrp := (Finset.mem_filter.mp hi).2
        have h1 := p4 i j hgi ho (Finset.mem_filter.mp hj).2 hside
        have hu := F.unit_pos i
        rw [hlab, hlab, hbankv, hchildW, hchildW]
        have e : (F.unit i * W.finVal i j - F.unit i * W.finVal i (out.σ i)) /
            (F.unit i * F.zB i I.cGrp) = (W.finVal i j - W.finVal i (out.σ i)) / F.zB i (I.grp i) := by
          rw [hgi, ← mul_sub, mul_div_mul_left _ _ hu.ne']
        rw [e]
        exact h1
      sides := fun F' => by
        have hs : #(univ \ I.cSet) ≤ k - #I.cSet := by
          rw [Finset.card_univ_sdiff, Fintype.card_fin]
          omega
        have h1 := (D.sides_in_C I.cSet (k - #I.cSet) hs F.u_gt F').1
        have e : I.cSet.filter (fun i => out.rs.firstFam i = F') =
            (univ.filter fun i => out.rs.firstFam i = F') ∩ I.cSet := by
          ext i
          simp [SecondDivInput.cSet, and_comm]
        rw [e]
        exact h1 }

/-! ## The whole step -/

/-- **Section 2.2 on registers.** After a successful restart attempt:
* Step A: match each family by maximum weight with subtractive prices, and compute the premiums;
* Step B: sort the premiums, find the maximal block of gaps at most `g` around the median rank,
  and set the price shift `c`;
* Step C: give every positive buyer her first and second piece by the rank rule, rematch the
  augmented bases inside the positive groups, and combine the credits;
* Step D: on `C`, shift the combined credits to minimum zero and divide by `γ`. -/
noncomputable def settleSecondDivisionM (k p : ℕ) (hp : 1 ≤ p) {r : ℕ} (I : SecondDivInput p r) :
    ProgM n (SecondDivOut p) := do
  let A ← stepAM p hp I.rawXR I.rawYR
  let B ← stepBM k p hp I.betaR A.premR
  let C ← stepCM p I ⟨A.MX, A.MY, permOf B.perm, B.lo, B.hi⟩ A.priceXR A.priceYR B.cR
  let D ← stepDM k p I C.combR
  pure ⟨⟨A.MX, A.MY, permOf B.perm, B.lo, B.hi⟩, C.σ, A.priceXR, A.priceYR, A.premR, B.gR, B.cR,
    C.credR, C.combR, D.gamR, D.childR⟩

/-- The operations of `settleSecondDivisionM`. -/
def settleOps (p : ℕ) : ℕ := stepAOps p + stepBOps p + stepCOps p + stepDOps p

/-- The constant of the polynomial bound on the operations of `settleSecondDivisionM`. -/
def C_sec2 : ℕ := 25

theorem settleOps_le {k p : ℕ} (hpk : p ≤ k) : settleOps p ≤ C_sec2 * (k + 1) ^ 5 := by
  have h1 := subtractiveOps_le p
  have h2 := matchCreditsOps_le p
  have e : p * (p * 1) = p ^ 2 := by ring
  have h3 : 2 * p ^ 2 + 10 * p + 7 ≤ 8 * (p + 1) ^ 4 := by
    have : (p + 1) ^ 4 = p ^ 4 + 4 * p ^ 3 + 6 * p ^ 2 + 4 * p + 1 := by ring
    nlinarith [Nat.zero_le (p ^ 4), Nat.zero_le (p ^ 3)]
  have h4 : (p + 1) ^ 4 ≤ (k + 1) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  unfold settleOps stepAOps stepBOps stepCOps stepDOps C_sec2
  unfold C_subtractive at h1
  unfold C_match at h2
  omega

/-- **Section 2.2 on registers, the specification.** After a successful restart attempt
(`SecondDivFacts`), `settleSecondDivisionM` uses no query and at most `C_sec2 (k + 1)⁵`
operations, and its result satisfies `SecondDivPost`: the new labels and the child banks
partition the parent labels with `U`, every positive buyer is covered across groups and has
pre-grant shortfall at most `τ_{|G|}` in units of her child bank, and `C` receives a valid
prescribed plan whose two sides each hold more than `3u/8` buyers of `C`. -/
theorem settleSecondDivisionM_spec {p q r k m u : ℕ} {S beta : ℝ} (hp : 1 ≤ p)
    (I : SecondDivInput p r) (Ch : SecondDivCharts n p q r) {regs : List ℝ}
    (F : SecondDivFacts I Ch V regs hp k m u S beta) :
    ProgSpec (settleSecondDivisionM (n := n) k p hp I) V regs 0 (C_sec2 * (k + 1) ^ 5)
      fun out regs' => SecondDivPost F out regs' := by
  refine ProgSpec.mono le_rfl (settleOps_le F.p_le) (fun _ _ _ h => h)
    (?_ : ProgSpec _ V regs 0 (settleOps p) _)
  unfold settleSecondDivisionM settleOps
  have hbeta : RegHolds regs I.betaR beta := ⟨F.betaR_lt, F.beta_eq⟩
  have hbeta0 : 0 < beta := F.regime.beta_pos
  -- Step A
  refine progSpec_bind0 (stepAM_spec hp I.rawXR I.rawYR F.rawXR_lt F.rawYR_lt) (by omega)
    fun A regs₁ hp₁ ⟨hpxlt, hpylt, hpremlt, hpX, hpY, hprem⟩ => ?_
  -- Step B
  refine progSpec_bind0 (stepBM_spec k hp (d₀ := fun i => evalReg regs₁ (A.premR i))
      (hbeta.mono hp₁) fun i => ⟨hpremlt i, rfl⟩) (by omega)
    fun Bo regs₂ hp₂ ⟨hbij, hmono, hlo, hhi, hgap, hgaplo, hgaphi, hgR, hcR⟩ => ?_
  have hp₁₂ := hp₁.trans hp₂
  -- Step C
  refine progSpec_bind0 (stepCM_spec I ⟨A.MX, A.MY, permOf Bo.perm, Bo.lo, Bo.hi⟩
      (px := fun j => evalReg regs₁ (A.priceXR j)) (py := fun j => evalReg regs₁ (A.priceYR j))
      (base := fun i j => evalReg regs (I.baseR i j))
      (rawX := fun i j => evalReg regs (I.rawXR i j))
      (rawY := fun i j => evalReg regs (I.rawYR i j))
      (fun j => RegHolds.mono hp₂ ⟨hpxlt j, rfl⟩) (fun j => RegHolds.mono hp₂ ⟨hpylt j, rfl⟩) hcR
      (fun i j => RegHolds.mono hp₁₂ ⟨F.baseR_lt i j, rfl⟩)
      (fun i j => RegHolds.mono hp₁₂ ⟨F.rawXR_lt i j, rfl⟩)
      (fun i j => RegHolds.mono hp₁₂ ⟨F.rawYR_lt i j, rfl⟩)
      fun i => (I.G_eq_true).mpr ⟨F.open_self i, rfl⟩) (by omega)
    fun Co regs₃ hp₃ ⟨hGσ, hcredlt, hcomblt, hcred, hcomb⟩ => ?_
  -- Step D
  refine progSpec_bind0 (stepDM_spec k I (comb := fun j => evalReg regs₃ (Co.combR j))
      ((hbeta.mono hp₁₂).mono hp₃) hbeta0 (fun j => ⟨hcomblt j, rfl⟩) ?_) (by omega)
    fun Do regs₄ hp₄ ⟨_, v, hvmem, hvle, hchild⟩ => ?_
  · obtain ⟨j, hj⟩ : I.cSet.Nonempty := Finset.card_pos.mp (by have := F.C_card; omega)
    exact List.ne_nil_of_mem ((I.mem_cList).mpr hj)
  refine ProgSpec.pure_le (post_of_outcome F (hp₁₂.trans (hp₃.trans hp₄)) ?_)
  -- the registers read at the end
  have hp₂₄ := hp₃.trans hp₄
  have hpx₄ : ∀ j, evalReg regs₄ (A.priceXR j) = evalReg regs₁ (A.priceXR j) :=
    fun j => evalReg_of_isPrefix (hp₂.trans hp₂₄) (hpxlt j)
  have hpy₄ : ∀ j, evalReg regs₄ (A.priceYR j) = evalReg regs₁ (A.priceYR j) :=
    fun j => evalReg_of_isPrefix (hp₂.trans hp₂₄) (hpylt j)
  have hprem₄ : ∀ i, evalReg regs₄ (A.premR i) = evalReg regs₁ (A.premR i) :=
    fun i => evalReg_of_isPrefix (hp₂.trans hp₂₄) (hpremlt i)
  have hcv : evalReg regs₄ Bo.cR = if (Bo.lo : ℕ) ≤ p - 1 - Bo.hi
      then evalReg regs₁ (A.premR (Bo.perm Bo.hi)) + gap_g k beta / 2
      else evalReg regs₁ (A.premR (Bo.perm Bo.lo)) - gap_g k beta / 2 := by
    rw [evalReg_of_isPrefix hp₂₄ hcR.1, hcR.2]
  have hcred₄ : ∀ j, evalReg regs₄ (Co.credR j) = evalReg regs₃ (Co.credR j) :=
    fun j => evalReg_of_isPrefix hp₄ (hcredlt j)
  have hcomb₄ : ∀ j, evalReg regs₄ (Co.combR j) = evalReg regs₃ (Co.combR j) :=
    fun j => evalReg_of_isPrefix hp₄ (hcomblt j)
  have hperm : ∀ t, permOf Bo.perm t = Bo.perm t := permOf_apply hbij
  have hpX' : (fun j => evalReg regs₄ (A.priceXR j)) = fun j => evalReg regs₁ (A.priceXR j) :=
    funext hpx₄
  have hpY' : (fun j => evalReg regs₄ (A.priceYR j)) = fun j => evalReg regs₁ (A.priceYR j) :=
    funext hpy₄
  refine
    { pricesX := by show SecondDiv.SubtractivePrices _ _ _; rw [hpX']; exact hpX
      pricesY := by show SecondDiv.SubtractivePrices _ _ _; rw [hpY']; exact hpY
      prem_eq := fun i => by
        show evalReg regs₄ (A.premR i) = _
        rw [hprem₄, hprem i]
        simp only [SecondDiv.SubtractivePrices.bestNet, hpx₄, hpy₄]
      mono := fun a b hab => by
        show evalReg regs₄ (A.premR (permOf Bo.perm a)) ≤ evalReg regs₄ (A.premR (permOf Bo.perm b))
        rw [hperm, hperm, hprem₄, hprem₄]
        exact hmono hab
      lo_le := hlo
      le_hi := hhi
      gap_le := fun t s h1 h2 h3 => by
        show evalReg regs₄ (A.premR (permOf Bo.perm s)) -
          evalReg regs₄ (A.premR (permOf Bo.perm t)) ≤ _
        rw [hperm, hperm, hprem₄, hprem₄]
        exact hgap t s h1 h2 h3
      gap_lo := fun t ht => by
        show _ < evalReg regs₄ (A.premR (permOf Bo.perm Bo.lo)) -
          evalReg regs₄ (A.premR (permOf Bo.perm t))
        rw [hperm, hperm, hprem₄, hprem₄]
        exact hgaplo t ht
      gap_hi := fun t ht => by
        show _ < evalReg regs₄ (A.premR (permOf Bo.perm t)) -
          evalReg regs₄ (A.premR (permOf Bo.perm Bo.hi))
        rw [hperm, hperm, hprem₄, hprem₄]
        exact hgaphi t ht
      c_eq := by
        show evalReg regs₄ Bo.cR = if (Bo.lo : ℕ) ≤ p - 1 - Bo.hi
          then evalReg regs₄ (A.premR (permOf Bo.perm Bo.hi)) + gap_g k beta / 2
          else evalReg regs₄ (A.premR (permOf Bo.perm Bo.lo)) - gap_g k beta / 2
        rw [hcv, hperm, hperm, hprem₄, hprem₄]
      G_σ := hGσ
      credits := by
        obtain ⟨sl, hf⟩ := hcred
        exact ⟨sl, hf.congr hcred₄ fun _ _ => rfl⟩
      comb_eq := fun j => by
        show evalReg regs₄ (Co.combR j) = evalReg regs₄ (Co.credR j) - _
        rw [hcomb₄, hcred₄, hcomb j]
        simp only [firstAdjOf, hpx₄, hpy₄, hcv]
      childR_lt := fun j => (hchild j).1
      child_eq := ⟨v, by simpa only [hcomb₄] using hvmem, by simpa only [hcomb₄] using hvle,
        fun j => by rw [(hchild j).2, hcomb₄]⟩ }

end LeanAlmostCubic.Section2
