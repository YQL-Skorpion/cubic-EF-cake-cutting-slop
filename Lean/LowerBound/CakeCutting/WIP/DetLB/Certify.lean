import CakeCutting.WIP.DetLB.Basic

/-!
# Boundary certification (paper: Lemma `detlb:boundary-certification`)

If a correct protocol's output gives agent `a` a tie between her own share and the share of `b`,
then the function `1_{A_b} - 1_{A_a}` takes the same value on any two allocation cells that meet
(with positive length) an interval `[x₁,x₂]` containing no query point of `a`.  Proof: a step
perturbation of `a`'s density moving mass from one of the two cells to the other inside `[x₁,x₂]`
keeps all of `a`'s answers, hence the output, but breaks the tie.
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset

/-- `1_{A_b} - 1_{A_a}` on allocation cell `c`. -/
def fab {n : ℕ} (A : Allocation n) (a b : Fin n) (c : Fin A.m) : ℝ :=
  (if A.owner c = b then 1 else 0) - (if A.owner c = a then 1 else 0)

/-- The part of allocation cell `c` inside `[x₁,x₂]` is `[u,w]` with `w - u = ovd`. -/
lemma ovd_window {n : ℕ} (A : Allocation n) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (c : Fin A.m)
    (hc : 0 < ovd A x₁ x₂ c) :
    ∃ u, x₁ ≤ u ∧ u + ovd A x₁ x₂ c ≤ x₂ ∧ A.pts c.castSucc ≤ u ∧
      u + ovd A x₁ x₂ c ≤ A.pts c.succ := by
  set p := A.pts c.castSucc
  set p' := A.pts c.succ
  have hpp : p ≤ p' := A.mono (Fin.castSucc_le_succ c)
  unfold ovd at hc ⊢
  rw [← show p = A.pts c.castSucc from rfl, ← show p' = A.pts c.succ from rfl] at *
  unfold ov at hc ⊢
  refine ⟨min x₂ (max x₁ p), ?_, ?_, ?_, ?_⟩
  · exact le_min h12 (le_max_left _ _)
  · have := min_le_left x₂ (max x₁ p'); linarith
  · rcases le_total p x₂ with h | h
    · rw [min_eq_right (max_le h12 h)]; exact le_max_right _ _
    · exfalso
      rw [min_eq_left (le_max_of_le_right h), min_eq_left (le_max_of_le_right (h.trans hpp))] at hc
      linarith
  · rcases le_total x₁ p' with h | h
    · have : min x₂ (max x₁ p') ≤ p' := by rw [max_eq_right h]; exact min_le_right _ _
      linarith
    · exfalso
      rw [max_eq_left h, max_eq_left ((hpp).trans h)] at hc
      linarith

/-- One direction of boundary certification. -/
theorem certify_lt {n : ℕ} {ε : ℝ} (hε : ε ≤ 1) (P : Protocol n) (hP : Correct P (HardClass n ε))
    (prof : Profile n) (hprof : prof ∈ HardClass n ε) (O : Oracle n) (hO : Legal prof O)
    (A : Allocation n) (hA : P.run O = A)
    (a b : Fin n) (htie : A.value (prof a) b = A.value (prof a) a)
    (T : Set ℝ) (hT : QPin P O a T) {x₁ x₂ : ℝ} (h0 : 0 ≤ x₁) (h12 : x₁ ≤ x₂) (h1 : x₂ ≤ 1)
    (hfree : ∀ t ∈ T, t ≤ x₁ ∨ x₂ ≤ t)
    (c c' : Fin A.m) (hc : 0 < ovd A x₁ x₂ c)
    (hc' : 0 < ovd A x₁ x₂ c') :
    ¬ fab A a b c < fab A a b c' := by
  intro hlt
  obtain ⟨u₁, hu₁, hu₁', hp₁, hp₁'⟩ := ovd_window A h12 c hc
  obtain ⟨u₂, hu₂, hu₂', hp₂, hp₂'⟩ := ovd_window A h12 c' hc'
  set ℓ := min (ovd A x₁ x₂ c) (ovd A x₁ x₂ c') with hℓdef
  have hℓ : 0 < ℓ := lt_min hc hc'
  have hℓ1 : ℓ ≤ ovd A x₁ x₂ c := min_le_left _ _
  have hℓ2 : ℓ ≤ ovd A x₁ x₂ c' := min_le_right _ _
  obtain ⟨hstep, δ, hδ, hbd⟩ := hprof a
  set θ := δ / 2
  have hθ : 0 ≤ θ := by positivity
  set v' := perturb (prof a) hε δ hδ hbd u₁ u₂ ℓ θ (h0.trans hu₁) (by linarith) (h0.trans hu₂)
    (by linarith) hℓ.le hθ le_rfl with hv'
  set prof' := Function.update prof a v'
  have hprof' : prof' ∈ HardClass n ε := by
    intro i
    by_cases hi : i = a
    · subst hi
      simp only [prof', Function.update_self]
      exact ⟨perturb_stepVal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstep,
        perturb_band _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
    · simp only [prof', Function.update_of_ne hi]; exact hprof i
  have hTv : ∀ x ∈ T, v'.V x = (prof a).V x := by
    intro x hx
    rw [hv', perturb_V]
    rcases hfree x hx with h | h
    · rw [ov_of_le (by linarith) (h.trans hu₂), ov_of_le (by linarith) (h.trans hu₁)]; ring
    · rw [ov_of_ge (by linarith) (by linarith), ov_of_ge (by linarith) (by linarith)]; ring
  have hagree := run_update prof O hO a v' T hTv P hT
  have hrun : P.run (patchOracle prof' O) = A := (Protocol.run_congr P O _ hagree).trans hA
  have hEF := hP prof' hprof' _ (patchOracle_legal prof' O) a b
  rw [hrun] at hEF
  simp only [prof', Function.update_self] at hEF
  -- compute the perturbed values
  have hval : ∀ j, A.value v' j = A.value (prof a) j +
      θ * ((if A.owner c' = j then ℓ else 0) - (if A.owner c = j then ℓ else 0)) := by
    intro j
    rw [value_eq_shareVal, value_eq_shareVal]
    have : v'.V = fun x => (prof a).V x + θ * (ov u₂ (u₂ + ℓ) x - ov u₁ (u₁ + ℓ) x) := by
      funext x; rw [hv', perturb_V]
    rw [this, shareVal_add, shareVal_smul, shareVal_sub,
      shareVal_ov_of_sub A (by linarith) c' hp₂ (by linarith),
      shareVal_ov_of_sub A (by linarith) c hp₁ (by linarith)]
    simp
  rw [hval b, hval a, htie] at hEF
  have key : (if A.owner c' = b then ℓ else 0) - (if A.owner c = b then ℓ else 0) -
      ((if A.owner c' = a then ℓ else 0) - (if A.owner c = a then ℓ else 0)) =
      ℓ * (fab A a b c' - fab A a b c) := by
    unfold fab; split_ifs <;> ring
  have hθpos : 0 < θ := by positivity
  have : 0 < θ * (ℓ * (fab A a b c' - fab A a b c)) := by
    apply mul_pos hθpos (mul_pos hℓ (by linarith))
  nlinarith

/-- Boundary certification. -/
theorem certify {n : ℕ} {ε : ℝ} (hε : ε ≤ 1) (P : Protocol n) (hP : Correct P (HardClass n ε))
    (prof : Profile n) (hprof : prof ∈ HardClass n ε) (O : Oracle n) (hO : Legal prof O)
    (A : Allocation n) (hA : P.run O = A)
    (a b : Fin n) (htie : A.value (prof a) b = A.value (prof a) a)
    (T : Set ℝ) (hT : QPin P O a T) {x₁ x₂ : ℝ} (h0 : 0 ≤ x₁) (h12 : x₁ ≤ x₂) (h1 : x₂ ≤ 1)
    (hfree : ∀ t ∈ T, t ≤ x₁ ∨ x₂ ≤ t)
    (c c' : Fin A.m) (hc : 0 < ovd A x₁ x₂ c)
    (hc' : 0 < ovd A x₁ x₂ c') :
    fab A a b c = fab A a b c' := by
  have h1' := certify_lt hε P hP prof hprof O hO A hA a b htie T hT h0 h12 h1 hfree c c' hc hc'
  have h2' := certify_lt hε P hP prof hprof O hO A hA a b htie T hT h0 h12 h1 hfree c' c hc' hc
  push Not at h1' h2'
  exact le_antisymm h2' h1'

end CakeCutting.DetLB
