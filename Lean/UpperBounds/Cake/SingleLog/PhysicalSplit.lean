import Cake.SingleLog.PhysicalPayment
import Cake.SingleLog.PhysicalScale
import Cake.NearCubic.StageDiscrepancy

/-! The physical-payment and immediate-child argument on pp. 5–7. A child plan
retains its full unspent rate. It can also be converted to the earlier `Stage.Seed`
representation, which distributes all discretionary surplus equally. -/
namespace Cake.SingleLog.PhysicalSplit
open Cake.NearCubic Cake.NearCubic.Matching Finset Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Nonempty I]

/-- Fractions on one recorded child-bank cell and its division into two
groups. The child table has already been divided by each buyer's bank value. -/
structure ChildPlan (G : I → I → Prop) (a : I → I → ℝ) (side : I → Bool)
    (τ β : ℝ) where
  rate : I → ℝ
  nonneg : ∀ j, 0 ≤ rate j
  spent : (∑ j, rate j) ≤ 1/4
  separates : ∃ i j, side i ≠ side j
  internal : ∀ i j, G i j → side i = side j → a i j + rate j ≤ a i i + rate i + τ*β
  apart : ∀ i j, G i j → side i ≠ side j → a i j + rate j + 4*β ≤ a i i + rate i

/-- Existing seeds store exactly β in reserve. Equal grants consume any
surplus without altering even a single comparison. -/
def ChildPlan.toSeed [DecidableEq I] {G : I → I → Prop} {a : I → I → ℝ}
    {side : I → Bool} {τ β : ℝ} (P : ChildPlan G a side τ β) (small : β ≤ 3/4) :
    Stage.Seed Bool G a (fun _ (_ : Unit) => 1) τ β := by
  let common := (1-β-∑ j, P.rate j)/(Fintype.card I : ℝ)
  have kpos : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have c0 : 0 ≤ common := div_nonneg (by linarith [P.spent]) kpos.le
  let rate := fun j (_ : Unit) => P.rate j + common
  refine ⟨side,P.separates,rate,fun j _ => add_nonneg (P.nonneg j) c0,?_,?_,?_⟩
  · intro _
    simp only [rate,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    dsimp [common]
    field_simp
    ring
  · intro i j edge same
    simpa [GroupPlan.expected,rate,add_assoc,add_comm,add_left_comm] using
      add_le_add_right (P.internal i j edge same) common
  · intro i j edge diff
    simpa [GroupPlan.expected,rate,add_assoc,add_comm,add_left_comm] using
      add_le_add_right (P.apart i j edge diff) common

/-- Normalize the combined support credits on the child bank. The three
parent assignments may have much larger individual rounding errors than h. -/
theorem child_plan_of_support (G : I → I → Prop) (a : I → I → ℝ)
    (side : I → Bool) (z p : I → ℝ) {k scale γ τ h : ℝ}
    (prec : Precision k scale γ) (size : (Fintype.card I : ℝ) ≤ k) (τbig : scale ≤ τ)
    (banks : ∀ i, |z i - γ| ≤ scale^10*γ)
    (rangeP : ∀ j l, p j - p l ≤ 10*k^2*(scale^10*γ))
    (gap : scale^4*(scale^10*γ) ≤ h) (separates : ∃ i j, side i ≠ side j)
    (supports : ∀ i j, G i j → a i j + p j + (if side i = side j then 0 else h) ≤ a i i + p i) :
    Nonempty (ChildPlan G (fun i j => a i j / z i) side τ (scale^15)) := by
  classical
  obtain ⟨low,_,lo⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  let credit := fun j => p j - p low
  have nonneg (j) : 0 ≤ credit j := sub_nonneg.mpr (lo j (mem_univ _))
  have cap (j) : credit j ≤ 10*k^2*(scale^10*γ) := rangeP j low
  have sc0 := prec.positive
  have γ0 := prec.bank
  have half := prec.coarse_half
  have small : scale^10*γ < γ := by linarith
  have rateBound : (∑ j, credit j/γ) ≤ 1/4 := by
    calc
      (∑ j, credit j/γ) ≤ ∑ _j : I, (10*k^2*(scale^10*γ))/γ :=
        Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (cap j) γ0.le
      _ = (Fintype.card I : ℝ)*((10*k^2*(scale^10*γ))/γ) := by simp
      _ ≤ k*((10*k^2*(scale^10*γ))/γ) := mul_le_mul_of_nonneg_right size (by positivity)
      _ ≤ 1/4 := by simpa only [mul_div_assoc] using prec.reserve
  have convert (i j : I) :
      (a i i + credit i - (a i j + credit j))/z i - 20*k^2*scale^20 ≤
      (a i i/z i+credit i/γ)-(a i j/z i+credit j/γ) := by
    have diff : |credit i - credit j| ≤ 10*k^2*(scale^10*γ) :=
      abs_le.mpr ⟨by linarith [cap j,nonneg i],by linarith [cap i,nonneg j]⟩
    have ce := (abs_le.mp (credit_conversion (a:=a i i) (b:=a i j) γ0 small (banks i) diff)).1
    linarith [prec.conversion_error]
  have pos (i : I) : 0 < z i := by linarith [(abs_le.mp (banks i)).1]
  refine ⟨⟨fun j => credit j/γ,fun j => div_nonneg (nonneg j) γ0.le,rateBound,separates,?_,?_⟩⟩
  · intro i j edge same
    have h := supports i j edge
    simp only [if_pos same,add_zero] at h
    have d : 0 ≤ (a i i + credit i - (a i j + credit j)) / z i :=
      div_nonneg (by dsimp [credit]; linarith) (pos i).le
    linarith [convert i j, prec.error_for_child τbig]
  · intro i j edge diff
    have s := supports i j edge
    rw [if_neg diff] at s
    have bound : h/z i ≤ (a i i + credit i - (a i j + credit j))/z i :=
      div_le_div_of_nonneg_right (by dsimp [credit]; linarith) (pos i).le
    linarith [convert i j, prec.margin_in_child (banks i) gap, prec.cross_after_error]

/-- Complete assembly on the prescribed child. The grants are actual values
returned by the coarse pass on the auxiliary bank; they need not realize the
fractional invoice exactly. The base and augmented matchings are constructed
from their actual tables. The returned groups use the original buyers' sides. -/
theorem paid_child_plan [Fintype J] [Nonempty J] (embed : I ↪ J)
    (G : I → I → Prop) (base : I → I → ℝ) (baseOpen : ∀ i, G i i)
    {x y : J → J → ℝ} {k scale γ η c h τ r d : ℝ}
    (prec : Precision k scale γ) (ηeq : η = scale^10*γ)
    (size : (Fintype.card J : ℝ) ≤ k) (τbig : scale ≤ τ)
    (X : Assignment x (2*η)) (Y : Assignment y (2*η))
    (threshold : |c| ≤ η) (clear : ∀ i, h ≤ |X.utility i-Y.utility i-c|)
    (gap : scale^4*η ≤ h)
    (split : ∃ i j, decide (chooseFirst X Y c (embed i)) ≠ decide (chooseFirst X Y c (embed j)))
    (L : Assignment (leftover X Y c) d) (rpos : 0 < r)
    (dsmall : d ≤ r) (afford : (Fintype.card J : ℝ)*d ≤ r)
    (auxBank : J → ℝ) (auxAcc : ∀ i, |auxBank i-r| ≤ η)
    (grant : J → J → ℝ) (accuracy : ∀ i j,
      |grant i j - auxBank i * paymentRate (fun l => d-L.price l) r j| ≤ η)
    (baseNear : NearFavorite G base (Equiv.refl I) (2*η))
    (z : I → ℝ) (childBank : ∀ i, |z i-γ| ≤ η) :
    ∃ (M : Equiv.Perm I) (N : Equiv.Perm J),
      Optimal G base M ∧ Optimal (fun _ _ => True)
        (fun i j => leftover X Y c i j + grant i j) N ∧
      Nonempty (ChildPlan (fun i j => G i (M j))
        (fun i j => (base i (M j) + selected X Y c (embed i) (embed j) +
          (leftover X Y c (embed i) (N (embed j)) + grant (embed i) (N (embed j)))) / z i)
        (fun i => decide (chooseFirst X Y c (embed i))) τ (scale^15)) := by
  have smallSize : (Fintype.card I : ℝ) ≤ k := (by
    exact_mod_cast Fintype.card_le_of_embedding embed : (Fintype.card I : ℝ) ≤ Fintype.card J).trans size
  have η0 : 0 ≤ η := by rw [ηeq]; exact mul_nonneg (pow_nonneg prec.positive.le _) prec.bank.le
  have idOpen : Feasible G (Equiv.refl I) := baseOpen
  obtain ⟨M,baseOpt⟩ := optimal_exists G base idOpen
  obtain ⟨pb,pb0,pbSupport,pbCap,_⟩ :=
    supporting_matching G base M (Equiv.refl I) baseOpt idOpen (by positivity) baseNear
  obtain ⟨_,_,priceDiff,invoiceSupport⟩ := L.invoice dsmall afford
  obtain ⟨N,pl,leftOpt,plCap,plSupport⟩ := reassign_paid (leftover X Y c) grant auxBank
    (fun l => d-L.price l) L.ownerPiece rpos η0 invoiceSupport priceDiff auxAcc accuracy
  refine ⟨M,N,baseOpt,leftOpt,?_⟩
  let p := fun j : I => pb (M j) + selectedCredit X Y c (embed j) + pl (N (embed j))
  apply child_plan_of_support _ _ _ z p prec smallSize τbig (ηeq ▸ childBank) _ (ηeq ▸ gap) split
  · intro i j edge
    have s := selected_margin X Y clear (embed i) (embed j)
    simpa only [decide_eq_decide] using (show
        base i (M j) + selected X Y c (embed i) (embed j) +
            (leftover X Y c (embed i) (N (embed j)) + grant (embed i) (N (embed j))) + p j +
            (if chooseFirst X Y c (embed i) ↔ chooseFirst X Y c (embed j) then 0 else h) ≤
        base i (M i) + selected X Y c (embed i) (embed i) +
            (leftover X Y c (embed i) (N (embed i)) + grant (embed i) (N (embed i))) + p i
        from by dsimp [p]; linarith [pbSupport i _ edge,plSupport (embed i) (N (embed j))])
  · intro j l
    have k0 : 0 ≤ k := by linarith [prec.size]
    have icap := pow_le_pow_left₀ (Nat.cast_nonneg (Fintype.card I)) smallSize 2
    have jcap := pow_le_pow_left₀ (Nat.cast_nonneg (Fintype.card J)) size 2
    have ksq : 1 ≤ k^2 := one_le_pow₀ prec.size
    have bc := (pbCap (M j)).trans (mul_le_mul_of_nonneg_right icap (by positivity))
    have lc := (plCap (N (embed j))).2
    have lc' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left jcap (by norm_num : (0:ℝ) ≤ 3)) η0
    have sc := selected_credit_range X Y threshold (embed j) (embed l)
    dsimp only [p]
    rw [←ηeq]
    linarith [pb0 (M l),(plCap (N (embed l))).1,mul_le_mul_of_nonneg_right ksq η0]


end
end Cake.SingleLog.PhysicalSplit
