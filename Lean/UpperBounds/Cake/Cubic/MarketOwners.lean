import Cake.Cubic.MarketDerivative

/-! Express the log potential as a finite maximum over all cell owners. -/

namespace Cake.Cubic.Market
open scoped BigOperators Topology
open Set Filter

noncomputable section

variable {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]

theorem tariff_strictMono {a : ℝ} (ha : 0 ≤ a) : StrictMono (tariff a) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    intro p q hpq
    rw [tariff_zero, tariff_zero]
    exact add_lt_add_of_lt_of_le hpq (min_le_min_right 0 hpq.le)
  · intro p q hpq
    exact add_lt_add_of_lt_of_le hpq (premium_mono h hpq.le)

def Table.TightOwners (T : Table I P) (β : I → ℝ) (owner : P → I) : Prop :=
  ∀ p, Real.exp (β (owner p)) * T.raw (owner p) p = T.price (fun i => Real.exp (β i)) p

theorem Table.exists_tightOwners (T : Table I P) (β : I → ℝ) :
    ∃ owner, T.TightOwners β owner := by
  classical
  have h (p : P) : ∃ i, Real.exp (β i) * T.raw i p = T.price (fun j => Real.exp (β j)) p := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset I))
      Finset.univ_nonempty fun i => Real.exp (β i) * T.raw i p
    exact ⟨i, hi.symm⟩
  choose owner howner using h
  exact ⟨owner, howner⟩

def Table.ownerPotential (T : Table I P) (a : ℝ) (owner : P → I) (β : I → ℝ) : ℝ :=
  (∑ p, tariff a (Real.exp (β (owner p)) * T.raw (owner p) p)) - budget I * ∑ i, β i

omit [Nonempty I] in
theorem Table.continuous_ownerPotential (T : Table I P) {a : ℝ} (ha : 0 ≤ a) (owner : P → I) :
    Continuous (T.ownerPotential a owner) := by
  unfold Table.ownerPotential
  exact (continuous_finsetSum _ fun p _ =>
    (continuous_tariff_of_nonneg ha).comp ((Real.continuous_exp.comp (continuous_apply _)).mul
      continuous_const)).sub
    (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i))

theorem Table.ownerPotential_eq (T : Table I P) (a : ℝ) {owner : P → I} {β : I → ℝ}
    (h : T.TightOwners β owner) : T.ownerPotential a owner β = T.logPotential a β := by
  unfold Table.TightOwners at h
  simp only [Table.ownerPotential, Table.logPotential, h]

theorem Table.ownerPotential_lt (T : Table I P) {a : ℝ} (ha : 0 ≤ a) {owner : P → I} {β : I → ℝ}
    (h : ¬ T.TightOwners β owner) : T.ownerPotential a owner β < T.logPotential a β := by
  classical
  unfold Table.ownerPotential Table.logPotential
  apply sub_lt_sub_right
  unfold Table.TightOwners at h
  push Not at h
  obtain ⟨p, hp⟩ := h
  have hval (q : P) := T.scaled_le_price (fun i => Real.exp (β i)) (owner q) q
  refine Finset.sum_lt_sum (fun q _ => tariff_mono_of_nonneg ha (hval q)) ⟨p, Finset.mem_univ p, ?_⟩
  exact tariff_strictMono ha ((hval p).lt_of_ne hp)

/-- The charge received by one row under one tight ownership map, minus
that row's target spending. -/
def Table.ownerGradient (T : Table I P) (a : ℝ) (β : I → ℝ) (owner : P → I) (i : I) : ℝ :=
  open Classical in
  (∑ p, if owner p = i then charge a (T.price (fun j => Real.exp (β j)) p) else 0) - budget I

theorem Table.hasDerivAt_ownerPotential (T : Table I P) {a : ℝ} (ha : 0 ≤ a)
    {owner : P → I} {β : I → ℝ} (howner : T.TightOwners β owner) (d : I → ℝ) :
    HasDerivAt (fun t : ℝ => T.ownerPotential a owner (fun i => β i + t * d i))
      (∑ i, T.ownerGradient a β owner i * d i) 0 := by
  classical
  let A p := charge a (T.price (fun j => Real.exp (β j)) p)
  have hterms (p : P) : HasDerivAt
      (fun t : ℝ => tariff a (Real.exp (β (owner p) + t * d (owner p)) * T.raw (owner p) p))
      (A p * d (owner p)) 0 := by
    rw [show A p = charge a (Real.exp (β (owner p)) * T.raw (owner p) p) by
      dsimp [A]; rw [howner]]
    exact hasDerivAt_tariff_along_of_nonneg ha (T.raw_nonneg (owner p) p)
  have hline (i : I) : HasDerivAt (fun t : ℝ => β i + t * d i) (d i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d i)).const_add (β i)
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun p _ => hterms p).sub
    ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hline i).const_mul (budget I))
  refine h.congr_deriv ?_
  have hsingle (p : P) :
      (∑ i, (if owner p = i then A p else 0) * d i) = A p * d (owner p) := by
    classical
    simp [eq_comm]
  symm
  change (∑ i, ((∑ p, if owner p = i then A p else 0) - budget I) * d i) =
    (∑ p, A p * d (owner p)) - budget I * ∑ i, d i
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact congrArg (fun x : ℝ => x - budget I * ∑ i, d i)
    (Finset.sum_congr rfl fun p _ => hsingle p)

end
end Cake.Cubic.Market
