import Cake.Cubic.MarketOwners
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! Construct a clearing from a minimum of the finite market potential.
The proof uses directional derivatives and separates zero from the convex
hull of the gradient vectors of the tight ownership maps. -/

namespace Cake.Cubic.Market
open scoped BigOperators Topology
open Set Filter

noncomputable section

variable {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]

def Table.gradients (T : Table I P) (a : ℝ) (β : I → ℝ) : Set (I → ℝ) :=
  Set.range fun owner : {owner : P → I // T.TightOwners β owner} =>
    T.ownerGradient a β owner.val

theorem Table.zero_mem_convexHull_gradients (T : Table I P) {a : ℝ} (ha : 0 ≤ a)
    (β : I → ℝ) (hmin : ∀ γ, T.logPotential a β ≤ T.logPotential a γ) :
    0 ∈ convexHull ℝ (T.gradients a β) := by
  classical
  let G := T.gradients a β
  have hfinite : G.Finite := Set.finite_range _
  by_contra hz
  obtain ⟨f, c, hc, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ G) (hfinite.isCompact_convexHull ℝ).isClosed hz
  have hcpos : 0 < c := by simpa using hc
  let d i := -f (Pi.single i (1 : ℝ))
  have hd (v : I → ℝ) : (∑ i, v i * d i) = -f v := by
    have hv : f v = ∑ i, v i * f (Pi.single i (1 : ℝ)) := by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, smul_eq_mul]
    simp only [d, mul_neg, Finset.sum_neg_distrib, hv]
  have hpath : Continuous (fun t : ℝ => fun i => β i + t * d i) := by
    apply continuous_pi
    intro i
    fun_prop
  have hevent (owner : P → I) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      T.ownerPotential a owner (fun i => β i + t * d i) < T.logPotential a β := by
    by_cases howner : T.TightOwners β owner
    · have hmem : T.ownerGradient a β owner ∈ G := ⟨⟨owner, howner⟩, rfl⟩
      have hpos := hcpos.trans (hf _ (subset_convexHull ℝ G hmem))
      have hneg : (∑ i, T.ownerGradient a β owner i * d i) < 0 := by
        rw [hd]
        linarith
      have h := eventually_lt_value_of_deriv_neg
        (T.hasDerivAt_ownerPotential ha howner d) hneg
      simpa only [zero_mul, add_zero, T.ownerPotential_eq a howner] using h
    · have h := T.ownerPotential_lt ha howner
      have hvalue : (fun t : ℝ => T.ownerPotential a owner (fun i => β i + t * d i)) 0 <
          (fun _ : ℝ => T.logPotential a β) 0 := by
        simpa only [zero_mul, add_zero] using h
      have hcont : ContinuousAt
          (fun t : ℝ => T.ownerPotential a owner (fun i => β i + t * d i)) 0 :=
        ((T.continuous_ownerPotential ha owner).comp hpath).continuousAt
      exact (hcont.eventually_lt continuousAt_const hvalue).filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ owner : P → I,
      T.ownerPotential a owner (fun i => β i + t * d i) < T.logPotential a β :=
    eventually_all.mpr hevent
  obtain ⟨t, ht⟩ := hall.exists
  obtain ⟨owner, howner⟩ := T.exists_tightOwners (fun i => β i + t * d i)
  have h := ht owner
  rw [T.ownerPotential_eq a howner] at h
  exact (not_lt_of_ge (hmin _)) h

/-- A minimum produces tight fractions balancing the modified spending
exactly. The construction allows zero-price cells, whose fractions carry
zero spending in every row. -/
theorem Table.nonempty_clearing_of_nonneg (T : Table I P) {a : ℝ} (ha : 0 ≤ a) :
    Nonempty (T.Clearing a) := by
  classical
  obtain ⟨β, hmin⟩ := T.exists_logPotential_minimum_of_nonneg ha
  obtain ⟨J, inst, w, z, hw₀, hw₁, hz, hzero⟩ :=
    mem_convexHull_iff_exists_fintype.mp (T.zero_mem_convexHull_gradients ha β hmin)
  have howner (j : J) : ∃ owner, T.TightOwners β owner ∧ T.ownerGradient a β owner = z j := by
    obtain ⟨owner, h⟩ := hz j
    exact ⟨owner.val, owner.property, h⟩
  choose owner htight hgrad using howner
  let scale i := Real.exp (β i)
  let fraction i p := ∑ j, if owner j p = i then w j else 0
  let cost p := charge a (T.price scale p)
  refine ⟨{
    scale := scale
    fraction := fraction
    scale_pos := fun _ => Real.exp_pos _
    nonneg := ?_
    complete := ?_
    tight := ?_
    spending := ?_
  }⟩
  · intro i p
    unfold fraction
    exact Finset.sum_nonneg fun j _ => by
      split
      · exact hw₀ j
      · exact le_rfl
  · intro p
    unfold fraction
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, if_true] using hw₁
  · intro i p hnonzero
    by_contra h
    apply hnonzero
    unfold fraction
    apply Finset.sum_eq_zero
    intro j _
    have hne : owner j p ≠ i := by
      intro heq
      apply h
      have hgood := htight j p
      rw [heq] at hgood
      exact hgood
    simp [hne]
  · intro i
    have hcoord : (∑ j, w j * ((∑ p, if owner j p = i then cost p else 0) - budget I)) = 0 := by
      have h := congr_fun hzero i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hgrad] at h
      exact h
    have hsum : (∑ p, fraction i p * cost p) =
        ∑ j, w j * (∑ p, if owner j p = i then cost p else 0) := by
      unfold fraction
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by split <;> simp_all
    change (∑ p, fraction i p * cost p) = budget I
    rw [hsum]
    simp only [mul_sub, Finset.sum_sub_distrib] at hcoord
    rw [← Finset.sum_mul, hw₁, one_mul] at hcoord
    exact sub_eq_zero.mp hcoord

theorem Table.nonempty_clearing (T : Table I P) {a : ℝ} (ha : 0 < a) :
    Nonempty (T.Clearing a) := T.nonempty_clearing_of_nonneg ha.le

end
end Cake.Cubic.Market
