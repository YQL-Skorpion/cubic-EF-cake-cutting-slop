import Cake.NearCubic.Grants
import Cake.NearCubic.StageDiscrepancy
import Cake.NearCubic.ProofRules

/-! The physical grants and the branch decision of Lemma 5. Input prices and
fixed values are in each buyer's bank units. Requests are converted to raw
reference mass before the ordinary Robertson--Webb queries. -/
namespace Cake.NearCubic.Stage
open Physical Dialogue Matching Finset
open scoped BigOperators
open Classical
noncomputable section

variable {n : ℕ} [NeZero n]

def common (p : Fin n → ℝ) (h : ℝ) := (1-h/20-∑ j,p j)/(n:ℝ)

def grantAmounts (V : ℝ) (p : Fin n → ℝ) (h : ℝ) : List ℝ :=
  List.ofFn fun j => V*(p j+common p h)

theorem amount_sum (V : ℝ) (p : Fin n → ℝ) (h : ℝ) :
    (grantAmounts V p h).sum = V*(1-h/20) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [grantAmounts,List.sum_ofFn,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold common
  field_simp
  ring

def payPart (out : Grants n) : Option (Fin n) → Stock n
  | .none => out.2
  | .some j => out.1.getD j.val []

def share (bank : Stock n) (out : Grants n) (i : Fin n) (j : Option (Fin n)) :=
  total i (payPart out j) / total i bank

def grantFailure (r : Fin n) (bank : Stock n) (out : Grants n) (τ h : ℝ)
    (w : Fin n × Option (Fin n)) :=
  τ*(h/20)/10 < |share bank out w.1 w.2 - share bank out r w.2|

def pay (bank : Stock n) (r : Fin n) (p : Fin n → ℝ) (τ h : ℝ) :
    Dialogue (Fin n) (Grants n × Option (Fin n × Option (Fin n))) :=
  (grants r (grantAmounts (total r bank) p h) bank).bind fun out =>
    if w : ∃ z, grantFailure r bank out τ h z then .ret (out,some w.choose)
    else .ret (out,none)

def postFixed (bank : Stock n) (out : Grants n) (fixed : Fin n → Fin n → ℝ) (i j : Fin n) :=
  fixed i j + share bank out i (some j)

def PaySpec (v : Fin n → Valuation) (bank : Stock n) (r : Fin n) (p : Fin n → ℝ)
    (G D : Fin n → Fin n → Prop) (fixed : Fin n → Fin n → ℝ) (M : Equiv.Perm (Fin n)) (τ h : ℝ)
    (result : Grants n × Option (Fin n × Option (Fin n))) : Prop :=
  let out := result.1
  Distributed v r (grantAmounts (total r bank) p h) bank out ∧
  match result.2 with
    | some w => grantFailure r bank out τ h w
    | none =>
      Feasible (fun i j => G i j ∧ ¬D i j) M ∧
      (∀ i, 0 < total i out.2 ∧ 0 < share bank out i none) ∧
      NearFavorite (fun i j => G i j ∧ ¬D i j)
        (fun i j => postFixed bank out fixed i j/share bank out i none) M τ ∧
      ∀ i j, D i j → share bank out i none ≤ postFixed bank out fixed i (M i) - postFixed bank out fixed i j

theorem pay_checked (v : Fin n → Valuation) (bank : Stock n) (s : Sound v bank)
    (positive : ∀ i, 0 < total i bank) (r : Fin n) (p : Fin n → ℝ)
    (G D : Fin n → Fin n → Prop) (fixed : Fin n → Fin n → ℝ) (M : Equiv.Perm (Fin n))
    (feas : Feasible G M) (supports : Supports G fixed M p) {τ h : ℝ}
    (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1) (hp : 0 < h) (h1 : h ≤ 1)
    (p0 : ∀ j, 0 ≤ p j) (bill : ∑ j,p j ≤ 1/4)
    (marked : ∀ i j, D i j → G i j ∧ h ≤ fixed i (M i)+p (M i)-(fixed i j+p j)) :
    Checked v (PaySpec v bank r p G D fixed M τ h) (n*(n+1)) (pay bank r p τ h) := by
  classical
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have cn : 0 ≤ common p h := div_nonneg (by linarith) hn.le
  let req := grantAmounts (total r bank) p h
  have nonneg : ∀ a ∈ req, 0 ≤ a := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact mul_nonneg (positive r).le (add_nonneg (p0 _) cn)
  have fits : req.sum ≤ total r bank := by
    rw [show req.sum = _ from amount_sum (total r bank) p h]
    nlinarith [mul_nonneg (positive r).le hp.le]
  have dist := grants_checked v r req bank s nonneg fits
  have lenReq : req.length=n := by simp [req,grantAmounts]
  rw [lenReq] at dist
  unfold pay
  simpa using dist.bind (fun out => if w : ∃ z, grantFailure r bank out τ h z then
    Dialogue.ret (out,some w.choose) else .ret (out,none)) (n := 0)
    (p' := PaySpec v bank r p G D fixed M τ h) (by
      intro out tracked
      split
      next failure => exact .ret ⟨tracked,failure.choose_spec⟩
      next good =>
        apply Checked.ret
        refine ⟨tracked,?_⟩
        have all (i : Fin n) (j : Option (Fin n)) :
            |share bank out i j - share bank out r j| ≤ τ*(h/20)/10 :=
          le_of_not_gt (fun no => good ⟨(i,j),no⟩)
        have collected := tracked.reference
        have size : out.1.length=n := by simpa [req,grantAmounts] using congrArg List.length collected
        have price (j : Fin n) : share bank out r (some j) = p j + common p h := by
          have ind := congrArg (fun l : List ℝ => l.getD j.val 0) collected
          have valid : j.val < out.1.length := by rw [size]; exact j.isLt
          simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem valid,req,grantAmounts] at ind
          change total r (out.1.getD j.val []) / total r bank = _
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem valid]
          apply (div_eq_iff (positive r).ne').mpr
          simpa [mul_comm] using ind
        have reserve : share bank out r none = h/20 := by
          have sum := tracked.conservation r
          rw [collected,show req.sum = _ from amount_sum _ _ _] at sum
          change total r out.2 / total r bank = _
          apply (div_eq_iff (positive r).ne').mpr
          linarith
        have close i j : |share bank out i (some j) - (p j+common p h)| ≤ τ*(h/20)/10 := by
          simpa only [price] using all i (some j)
        have cb i : |share bank out i none-h/20| ≤ τ*(h/20)/10 := by simpa only [reserve] using all i none
        have payOK i j (hopen : G i j) := checked_payment hp τ0 τ1 (close i (M i)) (close i j)
          (cb i) (supports i j hopen)
        have rem i : 0 < share bank out i none := (payOK i (M i) (feas i)).1
        refine ⟨fun i => ⟨feas i,?_⟩,?_,?_,?_⟩
        · intro m; have gap := (marked i (M i) m).2; linarith
        · intro i
          have bi := rem i
          exact ⟨(div_pos_iff_of_pos_right (positive i)).mp bi,bi⟩
        · intro i j hj
          have near := (payOK i j hj.1).2.1
          change postFixed bank out fixed i j/share bank out i none ≤
            postFixed bank out fixed i (M i)/share bank out i none + τ
          apply (div_le_iff₀ (rem i)).mpr
          rw [add_mul,div_mul_cancel₀ _ (rem i).ne']
          dsimp [postFixed]; linarith
        · intro i j hj
          exact (payOK i j (marked i j hj).1).2.2 (marked i j hj).2)

end
end Cake.NearCubic.Stage
