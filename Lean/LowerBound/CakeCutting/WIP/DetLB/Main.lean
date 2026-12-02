import CakeCutting.WIP.DetLB.Digits

/-!
# The deterministic cubic lower bound (paper: Theorem `detlb:main`)

`det_lower_bound` is the general-ε form: for `n ≥ 10`, `ε > 0` and `k = ⌊n/10⌋`, every deterministic RW protocol that
outputs a complete envy-free allocation (bundles: arbitrary finite unions of intervals) on every
profile of the hard class `HardClass n ε` asks more than `k³/2` RW queries on some profile of the
class, against every legal oracle (all legal oracles agree there, since the valuations are
strictly increasing).

**Valuation model:** the hard class consists of normalized
valuations with *piecewise-constant* (step) densities with values strictly inside `(1-ε, 1+ε)`,
instead of smooth densities.  The adversary's profile is such a step-density profile.
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset Classical

namespace Par

/-- The parameters used for `n` and `ε`. -/
noncomputable def ofNE (n : ℕ) (ε : ℝ) : Par :=
  let k := n / 10
  let Q := k ^ 3
  let D := 2 * 2 ^ ((Q + 2) ^ 2) + 1
  let η := min ε 1 / 4 ^ (Q + 2)
  { n := n, k := k, Q := Q, D := D, η := η
    B := ⌈100 * (n : ℝ) * (Q + 1) * D / η⌉₊ + 16 * n * D + 2 * D + 2 }

lemma ofNE_good {n : ℕ} (hn : 10 ≤ n) {ε : ℝ} (hε : 0 < ε) : (ofNE n ε).Good := by
  have hε1 : 0 < min ε 1 := lt_min hε one_pos
  constructor
  · show 1 ≤ n / 10; omega
  · show 10 * (n / 10) ≤ n; exact Nat.mul_div_le n 10
  · rfl
  · show 0 < min ε 1 / 4 ^ ((n / 10) ^ 3 + 2); positivity
  · show min ε 1 / 4 ^ ((n / 10) ^ 3 + 2) * 4 ^ ((n / 10) ^ 3 + 2) ≤ 1
    rw [div_mul_cancel₀ _ (by positivity)]; exact min_le_right _ _
  · rfl
  · show 2 * (2 * 2 ^ (((n / 10) ^ 3 + 2) ^ 2) + 1) < _
    simp only [ofNE]; omega
  · simp only [ofNE]
    push_cast
    have := Nat.le_ceil (100 * (n : ℝ) * (((n / 10) ^ 3 : ℕ) + 1) *
      ((2 * 2 ^ (((n / 10) ^ 3 + 2) ^ 2) + 1 : ℕ)) / (min ε 1 / 4 ^ ((n / 10) ^ 3 + 2)))
    push_cast at this
    have : (0 : ℝ) ≤ 16 * n * (2 * 2 ^ (((n / 10) ^ 3 + 2) ^ 2) + 1) +
      2 * (2 * 2 ^ (((n / 10) ^ 3 + 2) ^ 2) + 1) := by positivity
    linarith
  · simp only [ofNE]
    push_cast
    have : (0 : ℝ) ≤ ⌈100 * (n : ℝ) * (((n / 10) ^ 3 : ℕ) + 1) *
      ((2 * 2 ^ (((n / 10) ^ 3 + 2) ^ 2) + 1 : ℕ)) / (min ε 1 / 4 ^ ((n / 10) ^ 3 + 2))⌉₊ :=
      Nat.cast_nonneg _
    have : (0 : ℝ) ≤ 2 * (2 * 2 ^ (((n / 10) ^ 3 + 2) ^ 2) + 1) := by positivity
    push_cast at *
    linarith

end Par

open Par in
/-- **Theorem `detlb:main`** (deterministic cubic lower bound), general-ε form with the step-density hard class.
For `n ≥ 10`, `ε > 0`, every deterministic RW protocol `P` that is correct (outputs an envy-free
complete allocation for every legal oracle) on `HardClass n ε` has a profile in the class on which
it asks more than `k³/2` RW queries, `k = ⌊n/10⌋`, i.e. `k³ < 2 · cost`, for every legal
oracle of that profile. -/
theorem det_lower_bound {n : ℕ} (hn : 10 ≤ n) {ε : ℝ} (hε : 0 < ε) (P : Protocol n)
    (hP : Correct P (HardClass n ε)) :
    ∃ prof ∈ HardClass n ε, (∃ O, Legal prof O) ∧
      ∀ O, Legal prof O → (n / 10) ^ 3 < 2 * P.cost O := by
  set pr := ofNE n ε
  have hg : pr.Good := ofNE_good hn hε
  have hN : n = pr.n := rfl
  set ε' := min ε 1
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hsub : HardClass n ε' ⊆ HardClass n ε := hardClass_mono (min_le_left _ _)
  have hP' : Correct P (HardClass n ε') := fun prof h => hP prof (hsub h)
  let a0 : Fin n := ⟨0, by omega⟩
  have hI0 := st0_inv (pr := pr) a0
  have hR0 := st0_runInv (pr := pr) a0
  obtain ⟨hIF, -, hnselF⟩ := adv_inv hg hN P (st0 a0) hI0 hR0
  set F := (pr.adv P (st0 a0)).st
  set prof := profOf F
  have hηε : pr.η * 4 ^ (pr.Q + 2) ≤ ε' := by
    show min ε 1 / 4 ^ ((n / 10) ^ 3 + 2) * 4 ^ ((n / 10) ^ 3 + 2) ≤ ε'
    rw [div_mul_cancel₀ _ (by positivity)]
  have hmem' : prof ∈ HardClass n ε' := profOf_mem hg hIF hηε
  have hstrict : ∀ b, (prof b).StrictMonoOn01 := fun b => strictMonoOn_of_band hε'1 (hmem' b).2
  have hvF : ∀ b, ∀ y ∈ F.qp b, (prof b).V y = agentV F b y := fun b y _ => by
    simp only [prof]; rw [profOf_V hg hIF]
  have hrun := fun O hO => adv_run hg hN P (st0 a0) hI0 hR0 prof hstrict hvF O hO
  refine ⟨prof, hsub hmem', ⟨_, canonicalOracle_legal prof⟩, fun O hO => ?_⟩
  cases hres : pr.adv P (st0 a0) with
  | fin A F' =>
    exfalso
    have hF' : F = F' := by simp only [F, hres, Res.st]
    set O₀ := canonicalOracle prof
    have hO₀ := canonicalOracle_legal prof
    obtain ⟨hrunA, hqp⟩ := (hrun O₀ hO₀).1 A F' hres
    rw [← hF'] at hqp
    have hfin : pr.Final F A :=
      { good := hg
        hN := hN
        inv := hIF
        nsel := hnselF A F' hres ▸ (by rw [hF'])
        ef := by have := hP' prof hmem' O₀ hO₀; rwa [hrunA] at this
        cert := fun a b htie x₁ x₂ h0 h12 h1 hfree c c' hc hc' =>
          certify hε'1 P hP' prof hmem' O₀ hO₀ A hrunA a b htie {y | y ∈ F.qp a} (hqp a)
            h0 h12 h1 (fun t ht => hfree t ht) c c' hc hc' }
    exact hfin.contra
  | exc F' =>
    have := (hrun O hO).2 F' hres
    simp only [st0] at this
    have hQ : pr.Q = (n / 10) ^ 3 := rfl
    omega

open Par in
/-- The special case ε = 1 of `det_lower_bound`:
hard profiles are normalized step densities with values in `(0,2)`. -/
theorem det_lower_bound_eps1 {n : ℕ} (hn : 10 ≤ n) (P : Protocol n)
    (hP : Correct P (HardClass n 1)) :
    ∃ prof ∈ HardClass n 1, (∃ O, Legal prof O) ∧
      ∀ O, Legal prof O → (n / 10) ^ 3 < 2 * P.cost O :=
  det_lower_bound hn one_pos P hP

/-- The paper's deterministic RW lower bound for protocols correct on all profiles. -/
theorem det_lower_bound_all_profiles {n : ℕ} (hn : 10 ≤ n) (P : Protocol n)
    (hP : Correct P Set.univ) :
    ∃ prof, (∃ O, Legal prof O) ∧
      ∀ O, Legal prof O → (n / 10) ^ 3 < 2 * P.cost O := by
  obtain ⟨prof, _, hlegal, hcost⟩ :=
    det_lower_bound_eps1 hn P (fun prof _ => hP prof (Set.mem_univ prof))
  exact ⟨prof, hlegal, hcost⟩

/-- An explicit real cubic lower bound for the worst-case query
complexity of every deterministic protocol correct on all profiles. -/
theorem det_lower_bound_cubic {n : ℕ} (hn : 20 ≤ n) (P : Protocol n)
    (hP : Correct P Set.univ) :
    ∃ prof, (∃ O, Legal prof O) ∧
      ∀ O, Legal prof O → (n : ℝ) ^ 3 / 16000 < P.cost O := by
  obtain ⟨prof, hlegal, hb⟩ := det_lower_bound_all_profiles (by omega) P hP
  refine ⟨prof, hlegal, fun O hO => ?_⟩
  have hd : n ≤ 20 * (n / 10) := by omega
  have hd' : (n : ℝ) ≤ 20 * ((n / 10 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd'' : (n : ℝ) / 20 ≤ ((n / 10 : ℕ) : ℝ) := by linarith
  have hcube : ((n : ℝ) / 20) ^ 3 ≤ ((n / 10 : ℕ) : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hd'' 3
  have hb' : (((n / 10 : ℕ) : ℝ) ^ 3) < 2 * (P.cost O : ℝ) := by exact_mod_cast hb O hO
  ring_nf at hcube
  linarith

end CakeCutting.DetLB
