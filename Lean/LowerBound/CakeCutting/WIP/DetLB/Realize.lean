import CakeCutting.WIP.DetLB.Consistency

/-!
# The realized profile is in the hard class (paper: Lemma `detlb:smooth-realization`)

* `agentV_axioms`, `profOf_V` — for a reachable state, `profOf st a` has cumulative function
  `agentV st a`.
* `profOf_mem` — if `η 4^{Q+2} ≤ ε`, the realized profile lies in `HardClass n ε` (step densities
  with values strictly inside `(1-ε, 1+ε)`).
* `st0_inv`, `st0_runInv` — the initial state satisfies the invariants.
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset Classical

lemma stepVal_congr {v v' : Valuation} (h : v.V = v'.V) (hv : StepVal v) : StepVal v' := by
  obtain ⟨l, hl, hV⟩ := hv; exact ⟨l, hl, fun x => by rw [← h]; exact hV x⟩

lemma band_congr {ε : ℝ} {v v' : Valuation} (h : v.V = v'.V) (hv : Band ε v) : Band ε v' := by
  obtain ⟨δ, hδ, hb⟩ := hv; exact ⟨δ, hδ, fun x y h1 h2 h3 => by rw [← h]; exact hb x y h1 h2 h3⟩

namespace Par

variable {pr : Par} {n : ℕ}

lemma Vσ_zero {G : GGrid} (hG : G.WF) (σ : ℝ) : G.Vσ σ 0 = 0 := by
  unfold GGrid.Vσ; rw [GGrid.Ψ_zero hG, clamp01_of_mem le_rfl zero_le_one]; ring

lemma Vσ_one {G : GGrid} (hG : G.WF) (σ : ℝ) : G.Vσ σ 1 = 1 := by
  unfold GGrid.Vσ; rw [GGrid.Ψ_one hG, clamp01_of_mem zero_le_one le_rfl]; ring

lemma agentV_axioms (hg : pr.Good) {st : St n} (hI : pr.Inv st) (a : Fin n) :
    Continuous (agentV st a) ∧ (∀ x, agentV st a (clamp01 x) = agentV st a x) ∧
      agentV st a 0 = 0 ∧ agentV st a 1 = 1 ∧
      (∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → agentV st a x ≤ agentV st a y) := by
  refine ⟨?_, agentV_clamp hI a, ?_⟩
  · cases hr : st.role a with
    | none => rw [agentV_none hr]; exact GGrid.clamp01_continuous
    | some p =>
      obtain ⟨g, j⟩ := p
      rw [agentV_some hr]
      exact GGrid.clamp01_continuous.add (continuous_const.mul GGrid.Ψ_continuous)
  · cases hr : st.role a with
    | none =>
      rw [agentV_none hr]
      refine ⟨clamp01_of_mem le_rfl zero_le_one, clamp01_of_mem zero_le_one le_rfl, ?_⟩
      intro x y hx hxy hy
      rw [clamp01_of_mem hx (hxy.trans hy), clamp01_of_mem (hx.trans hxy) hy]; exact hxy
    | some p =>
      obtain ⟨g, j⟩ := p
      obtain ⟨hg1, hgn, -⟩ := (hI.role_mem a g j).mp hr
      have hwf := hI.wf g hg1 hgn
      have hrat := hI.ratio g hg1 hgn
      have hA := acoef_lt hg hI.cnt_le
      rw [agentV_some hr]
      refine ⟨Vσ_zero hwf _, Vσ_one hwf _, fun x y hx hxy hy => ?_⟩
      have := (GGrid.Vσ_band hwf hrat (abs_sgn_le j) hx hxy hy).1
      have : 0 ≤ (1 - pr.acoef st.cnt) * (y - x) := mul_nonneg (by linarith) (by linarith)
      linarith

lemma profOf_V (hg : pr.Good) {st : St n} (hI : pr.Inv st) (a : Fin n) :
    (profOf st a).V = agentV st a := toVal_V (agentV_axioms hg hI a)

/-- The realized profile lies in the hard class (paper: Lemma `detlb:smooth-realization`). -/
theorem profOf_mem (hg : pr.Good) {st : St n} (hI : pr.Inv st) {ε : ℝ}
    (hε : pr.η * 4 ^ (pr.Q + 2) ≤ ε) : profOf st ∈ HardClass n ε := by
  intro a
  have hV := profOf_V hg hI a
  have hε0 : 0 < ε := lt_of_lt_of_le (mul_pos hg.hη0 (by positivity)) hε
  cases hr : st.role a with
  | none =>
    rw [agentV_none hr] at hV
    refine ⟨⟨[], by simp [BoxesOK], fun x => by rw [hV, boxSum_nil]; ring⟩, ε, hε0, ?_⟩
    intro x y hx hxy hy
    rw [hV, clamp01_of_mem hx (hxy.trans hy), clamp01_of_mem (hx.trans hxy) hy]
    constructor <;> nlinarith
  | some p =>
    obtain ⟨g, j⟩ := p
    obtain ⟨hg1, hgn, -⟩ := (hI.role_mem a g j).mp hr
    have hwf := hI.wf g hg1 hgn
    have hrat := hI.ratio g hg1 hgn
    have hA1 : pr.acoef st.cnt < 1 := by have := acoef_lt hg hI.cnt_le; linarith
    have hAε : pr.acoef st.cnt < ε := by
      have h1 := acoef_mono hg hI.cnt_le
      have h2 := acoef_Q_bound hg
      have h3 := acoef_nonneg hg st.cnt
      linarith
    rw [agentV_some hr] at hV
    have e : (GGrid.realize _ hwf (sgn j) hrat hA1 (abs_sgn_le j)).V = (profOf st a).V := by
      rw [hV]; rfl
    exact ⟨stepVal_congr e (GGrid.realize_stepVal _ _ _ _ _ _),
      band_congr e (GGrid.realize_band _ _ _ _ _ _ hAε)⟩

/-! ### The initial state -/

theorem st0_inv (a0 : Fin n) : pr.Inv (st0 a0 : St n) := by
  unfold Inv
  constructor <;> simp [st0, used] <;> intros <;> omega

theorem st0_runInv (a0 : Fin n) : pr.RunInv (st0 a0 : St n) := by
  constructor <;> simp [st0]

end Par

end CakeCutting.DetLB
