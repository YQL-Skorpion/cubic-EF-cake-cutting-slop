import Cake.SingleLog.PhysicalAssembly

/-! The ordinary stage guarantee and cross-group protection on the first
physical split. Only same-group edges may be used to rematch base labels. -/
namespace Cake.SingleLog.PhysicalSplit
open Cake.NearCubic.Matching Finset Classical
noncomputable section
variable {I B : Type*} [Fintype I]

/-- Maximizing on a restricted graph loses at most k times the old per-row
shortfall in any one row, even when comparing to a label outside that graph. -/
theorem optimum_loss (G : I → I → Prop) (a : I → I → ℝ)
    (M : Equiv.Perm I) (opt : Optimal G a M) (feas : Feasible G (Equiv.refl I))
    {e : ℝ} (e0 : 0 ≤ e) (near : NearFavorite G a (Equiv.refl I) e) (i : I) :
    a i i - (Fintype.card I : ℝ)*e ≤ a i (M i) := by
  let loss := fun j => a j j + e - a j (M j)
  have low (j) : 0 ≤ loss j := sub_nonneg.mpr (near j (M j) (opt.1 j))
  have old := opt.2 _ feas
  simp only [welfare,Equiv.refl_apply] at old
  have sum : (∑ j, loss j) ≤ (Fintype.card I : ℝ)*e := by
    simp only [loss,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    linarith
  have hi := (Finset.single_le_sum (f := loss) (fun j _ => low j) (mem_univ i)).trans sum
  dsimp [loss] at hi
  linarith

/-- The coarse total price range fits the ordinary stage tolerance in the
new child even before starting its prescribed next division. -/
theorem Precision.ordinary_budget {k scale γ τ : ℝ} (prec : Precision k scale γ)
    (τbig : scale ≤ τ) :
    10*k^2*(scale^10*γ) ≤ τ*(γ-scale^10*γ) := by
  have k0 : 0 ≤ k := by linarith [prec.size]
  have t0 := prec.positive.le
  have sc1 : scale ≤ 1 := by linarith [prec.small]
  have sq := pow_le_pow_left₀ (mul_nonneg k0 t0) prec.scaled 2
  have coef : 10*(k*scale)^2 ≤ 1/2 := by norm_num at sq ⊢; linarith
  have small := pow_le_one₀ t0 sc1 (n:=7)
  have coef' : 10*(k*scale)^2*scale^7 ≤ 1/2 :=
    (mul_le_mul coef small (pow_nonneg t0 _) (by norm_num)).trans (by norm_num)
  have mul := mul_le_mul_of_nonneg_right coef' (mul_nonneg t0 prec.bank.le)
  have τ0 := t0.trans τbig
  have use := mul_le_mul_of_nonneg_right τbig (show 0 ≤ γ/2 by linarith [prec.bank])
  have room := mul_le_mul_of_nonneg_left (show γ/2 ≤ γ-scale^10*γ by linarith [prec.coarse_half]) τ0
  linarith only [mul,use,room]

/-- The initial twenty-bank lead survives both the base rematching and the
uncredited values of the two assignments. -/
theorem Precision.outside_budget {k scale γ : ℝ} (prec : Precision k scale γ) :
    let η := scale^10*γ
    γ+η+(2*k+2)*η+3*k^2*η+4*η ≤ 20*γ := by
  intro η
  have s0 := prec.positive.le
  have k1 := prec.size
  have k0 : 0 ≤ k := by linarith
  have η0 : 0 ≤ η := mul_nonneg (pow_nonneg s0 _) prec.bank.le
  have coarse := prec.coarse_half
  have ksq : k ≤ k^2 := by nlinarith [mul_nonneg k0 (sub_nonneg.mpr k1)]
  have sq := pow_le_pow_left₀ (mul_nonneg k0 s0) prec.scaled 2
  have sq1 : (k*scale)^2 ≤ 1 := by norm_num at sq; linarith
  have small := pow_le_one₀ s0 (show scale ≤ 1 by linarith [prec.small]) (n:=8)
  have tiny := mul_le_mul sq1 small (pow_nonneg s0 _) zero_le_one
  have b := mul_le_mul_of_nonneg_right tiny prec.bank.le
  have cap : k^2*η ≤ γ := by dsimp [η]; linarith only [b]
  have kcap := mul_le_mul_of_nonneg_right ksq η0
  change η ≤ γ/2 at coarse
  linarith

/-- All open cross edges are protected by the buyer's physically matched
label. The `base` and `selected` tables are in original bank units. The
two matching inputs are the actual optimizers returned by the assignments.
The side margin is supplied by a selected piece even on the physical table
after the leftover payment. No approximate support enters the conclusion. -/
theorem outer_guarantees [Nonempty I] (G : I → I → Prop) (group : I → B)
    (base picked aug : I → I → ℝ) (M N : Equiv.Perm I) (q t : I → ℝ)
    {k scale γ τ η : ℝ} (prec : Precision k scale γ) (τbig : scale ≤ τ)
    (size : (Fintype.card I : ℝ) ≤ k) (ηeq : η=scale^10*γ)
    (openId : ∀ i, G i i)
    (opt : Optimal (fun i j => G i j ∧ group i=group j) base M)
    (near : NearFavorite (fun i j => G i j ∧ group i=group j) base (Equiv.refl I) (2*η))
    (cross : ∀ i j, G i j → group i ≠ group j → base i j + 20*γ-2*η ≤ base i i)
    (pickedSupport : ∀ i j, picked i j + q j ≤ picked i i + q i)
    (pickedRange : ∀ i j, q i - q j ≤ 4*η)
    (augSupport : ∀ i j, aug i j + t j ≤ aug i (N i) + t (N i))
    (augBound : ∀ j, 0 ≤ t j ∧ t j ≤ 3*k^2*η)
    (bank : I → I → ℝ) (bankAcc : ∀ i j, |bank i j - γ| ≤ η) :
    let actual := fun i j => base i (M j) + picked i j + aug i (N j)
    (∀ i, 0 < bank i i) ∧
    (∀ i j, G i (M j) → group i=group j → actual i j/bank i i ≤ actual i i/bank i i + τ) ∧
    (∀ i j, G i (M j) → group i≠group j → actual i j + bank i j ≤ actual i i) := by
  intro actual
  have η0 : 0 ≤ η := ηeq ▸ mul_nonneg (pow_nonneg prec.positive.le _) prec.bank.le
  have half := prec.coarse_half
  rw [←ηeq] at half
  have bp (i) : 0 < bank i i := by linarith [(abs_le.mp (bankAcc i i)).1,prec.bank]
  have feas : Feasible (fun i j => G i j ∧ group i = group j) (Equiv.refl I) := fun i => ⟨openId i,rfl⟩
  obtain ⟨p,p0,ps,pcap,_⟩ := supporting_matching _ base M (Equiv.refl I) opt feas (by positivity) near
  have pc (j) : p j ≤ 2*k^2*η := (pcap j).trans (by
    have bound := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) size 2) (by positivity : 0 ≤ 2*η)
    linarith)
  have k0 : 0 ≤ k := by linarith [prec.size]
  have ksq : 1 ≤ k^2 := one_le_pow₀ prec.size
  refine ⟨bp,?_,?_⟩
  · intro i j e same
    have graph : G i (M j) ∧ group i = group (M j) := ⟨e,same.trans (opt.1 j).2⟩
    have valid := ps i (M j) graph
    have rounding := prec.ordinary_budget τbig
    rw [←ηeq] at rounding
    have paid := mul_le_mul_of_nonneg_left
      (show γ-η ≤ bank i i by linarith [(abs_le.mp (bankAcc i i)).1]) (prec.positive.le.trans τbig)
    have d : actual i j - actual i i ≤ τ * bank i i := by
      dsimp [actual]
      linarith [pc (M i),p0 (M j),pickedSupport i j,pickedRange i j,augSupport i (N j),
        (augBound (N i)).2,(augBound (N j)).1,mul_le_mul_of_nonneg_right ksq η0]
    rw [←sub_le_iff_le_add', ←sub_div, div_le_iff₀ (bp i)]
    exact d
  · intro i j e diff
    have other : group i ≠ group (M j) := fun eq => diff (eq.trans (opt.1 j).2.symm)
    have loses := optimum_loss _ base M opt feas (by positivity) near i
    have kcap := mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ 2*η)
    have cover := prec.outside_budget
    dsimp only at cover
    rw [←ηeq] at cover
    dsimp only [actual]
    linarith [cross i (M j) e other, pickedSupport i j,pickedRange i j,augSupport i (N j),
      (augBound (N i)).2,(augBound (N j)).1,(abs_le.mp (bankAcc i j)).2]

end
end Cake.SingleLog.PhysicalSplit
