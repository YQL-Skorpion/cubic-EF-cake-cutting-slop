import Cake.SingleLog.PhysicalOuter

/-! One successful two-pass placement, simultaneously protecting all the
original positive groups and supplying the next seed on the largest child. -/
namespace Cake.SingleLog.PhysicalSplit
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Matching Finset Classical
noncomputable section
variable {n : ℕ} {I B : Type*} [Fintype I] [Nonempty I]

/-- All entries are actual recorded stock values in the parent units. The base
stock is the old fixed stock together with the newly minted base grant. -/
structure Stocks (n : ℕ) (I B : Type*) where
  row : I → Fin n
  base : I → Stock n
  left : I → Stock n
  right : I → Stock n
  bank : B → Stock n
  auxiliary : Stock n
  payment : I → Stock n

namespace Stocks
variable (s : Stocks n I B)

def baseValue (i j : I) := total (s.row i) (s.base j)
def leftValue (i j : I) := total (s.row i) (s.left j)
def rightValue (i j : I) := total (s.row i) (s.right j)
def paid (i j : I) := total (s.row i) (s.payment j)
def bankValue (i : I) (b : B) := total (s.row i) (s.bank b)

end Stocks

/-- The same two actual matchings are used for both the first split and its
prescribed child. The child is indexed by any enumeration of its positive
buyers; no disjointness or additional support assumptions are needed there. -/
structure Placement (s : Stocks n I B) (G : I → I → Prop) (home : I → B)
    {d : ℝ} (X : Assignment s.leftValue d) (Y : Assignment s.rightValue d) (c τ β : ℝ) where
  baseMatch : Equiv.Perm I
  extraMatch : Equiv.Perm I
  baseOptimal : Optimal (fun i j => G i j ∧ home i=home j) s.baseValue baseMatch
  extraOptimal : Optimal (fun _ _ => True) (fun i j => leftover X Y c i j + s.paid i j) extraMatch
  openMatch : ∀ i, G i (baseMatch i)
  groupMatch : ∀ i, home i = home (baseMatch i)
  bankPositive : ∀ i, 0 < s.bankValue i (home i)
  internal : ∀ i j, G i (baseMatch j) → home i=home j →
    let v := fun j => total (s.row i) (finalStock X Y c s.base s.left s.right s.payment baseMatch extraMatch j)
    v j / s.bankValue i (home i) ≤ v i / s.bankValue i (home i) + τ
  outside : ∀ i j, G i (baseMatch j) → home i≠home j →
    let v := fun j => total (s.row i) (finalStock X Y c s.base s.left s.right s.payment baseMatch extraMatch j)
    v j + s.bankValue i (home j) ≤ v i
  childPlan : ∀ {m : ℕ} [NeZero m] (child : Fin m ↪ I) (τchild : ℝ), τ ≤ τchild →
    (∀ i j, home (child i) = home (child j)) →
    (∃ i j, decide (chooseFirst X Y c (child i)) ≠ decide (chooseFirst X Y c (child j))) →
    Nonempty (ChildPlan (fun i j => G (child i) (baseMatch (child j)))
      (fun i j => total (s.row (child i)) (finalStock X Y c s.base s.left s.right s.payment
        baseMatch extraMatch (child j)) / s.bankValue (child i) (home (child i)))
      (fun i => decide (chooseFirst X Y c (child i))) τchild β)

theorem place_successful (s : Stocks n I B) (G : I → I → Prop) (home : I → B)
    (openId : ∀ i, G i i) {k scale γ η c h τ r d : ℝ}
    (prec : Precision k scale γ) (ηeq : η=scale^10*γ)
    (size : (Fintype.card I : ℝ) ≤ k) (τbig : scale ≤ τ)
    (X : Assignment s.leftValue (2*η)) (Y : Assignment s.rightValue (2*η))
    (threshold : |c| ≤ η) (clear : ∀ i, h ≤ |X.utility i-Y.utility i-c|)
    (gap : scale^4*η ≤ h) (L : Assignment (leftover X Y c) d)
    (rpos : 0 < r) (dsmall : d ≤ r) (afford : (Fintype.card I : ℝ)*d ≤ r)
    (auxAcc : ∀ i, |total (s.row i) s.auxiliary-r| ≤ η)
    (accuracy : ∀ i j, |s.paid i j - total (s.row i) s.auxiliary *
      paymentRate (fun l => d-L.price l) r j| ≤ η)
    (baseNear : NearFavorite (fun i j => G i j ∧ home i=home j) s.baseValue (Equiv.refl I) (2*η))
    (baseMargin : ∀ i j, G i j → home i ≠ home j → s.baseValue i j + 20*γ-2*η ≤ s.baseValue i i)
    (bankAcc : ∀ i j, |s.bankValue i (home j)-γ| ≤ η) :
    Nonempty (Placement s G home X Y c τ (scale^15)) := by
  classical
  let H := fun i j => G i j ∧ home i=home j
  have idOpen : Feasible H (Equiv.refl I) := fun i => ⟨openId i,rfl⟩
  obtain ⟨M,baseOpt⟩ := optimal_exists H s.baseValue idOpen
  have η0 : 0 ≤ η := ηeq ▸ mul_nonneg (pow_nonneg prec.positive.le _) prec.bank.le
  obtain ⟨pb,pb0,pbSupp,pbCap,_⟩ := supporting_matching H s.baseValue M (Equiv.refl I)
    baseOpt idOpen (by positivity) baseNear
  obtain ⟨_,_,cap,invoice⟩ := L.invoice dsmall afford
  obtain ⟨N,pa,extraOpt,bounds,support⟩ := reassign_paid (leftover X Y c) s.paid
    (fun i => total (s.row i) s.auxiliary) (fun l => d-L.price l) L.ownerPiece rpos η0
    invoice cap auxAcc accuracy
  let aug := fun i j => leftover X Y c i j + s.paid i j
  let raw := fun i j => s.baseValue i (M j) + selected X Y c i j + aug i (N j)
  let credit := fun j => pb (M j) + selectedCredit X Y c j + pa (N j)
  have val (i j) : total (s.row i) (finalStock X Y c s.base s.left s.right s.payment M N j) = raw i j :=
    finalStock_value s.row s.base s.left s.right s.payment X Y c M N i j
  have icap := pow_le_pow_left₀ (Nat.cast_nonneg _) size 2
  have payCap (j) : 0 ≤ pa j ∧ pa j ≤ 3*k^2*η :=
    ⟨(bounds j).1, (bounds j).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left icap (by norm_num : (0:ℝ) ≤ 3)) η0)⟩
  have baseCap (j) : pb j ≤ 2*k^2*η := by
    have := (pbCap j).trans (mul_le_mul_of_nonneg_right icap (by positivity))
    linarith
  have selSupport (i j) : selected X Y c i j + selectedCredit X Y c j ≤
      selected X Y c i i + selectedCredit X Y c i := by
    have m := selected_margin X Y clear i j
    split at m
    · linarith
    · have hp : 0 ≤ h := (mul_nonneg (pow_nonneg prec.positive.le _) η0).trans gap
      linarith
  have sr (i j) : selectedCredit X Y c i - selectedCredit X Y c j ≤ 4*η := by
    linarith [selected_credit_range X Y threshold i j]
  obtain ⟨positive,inside,outside⟩ := outer_guarantees G home s.baseValue (selected X Y c) aug M N
    (selectedCredit X Y c) pa prec τbig size ηeq openId baseOpt baseNear baseMargin
    selSupport sr support payCap (fun i j => s.bankValue i (home j)) bankAcc
  refine ⟨⟨M,N,baseOpt,extraOpt,fun i => (baseOpt.1 i).1,fun i => (baseOpt.1 i).2,positive,?_,?_,?_⟩⟩
  · intro i j e same
    simp only [val]; exact inside i j e same
  · intro i j e diff
    simp only [val]; exact outside i j e diff
  · intro m _ child τchild ht common sep
    simp only [val]
    have count : (Fintype.card (Fin m) : ℝ) ≤ k := (by exact_mod_cast Fintype.card_le_of_embedding child :
      (Fintype.card (Fin m) : ℝ) ≤ Fintype.card I).trans size
    apply child_plan_of_support _ (fun i j => raw (child i) (child j)) _
      (fun i => s.bankValue (child i) (home (child i))) (fun j => credit (child j)) prec
      count (τbig.trans ht) (fun i => ηeq ▸ bankAcc (child i) (child i)) _ (ηeq ▸ gap) sep
    · intro i j e
      have es : H (child i) (M (child j)) := ⟨e,(common i j).trans (baseOpt.1 _).2⟩
      have sm := selected_margin X Y clear (child i) (child j)
      simp only [decide_eq_decide]
      dsimp only [raw,credit,aug]
      linarith [pbSupp _ _ es,support (child i) (N (child j))]
    · intro j l
      have large := mul_le_mul_of_nonneg_right (one_le_pow₀ prec.size (n:=2)) η0
      dsimp only [credit]
      rw [←ηeq]
      linarith [baseCap (M (child j)),pb0 (M (child l)),sr (child j) (child l),
        (payCap (N (child j))).2,(payCap (N (child l))).1]

end
end Cake.SingleLog.PhysicalSplit
