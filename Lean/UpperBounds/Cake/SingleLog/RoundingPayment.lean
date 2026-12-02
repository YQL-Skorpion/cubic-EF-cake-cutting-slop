import Cake.SingleLog.RoundingRebuild
import Cake.SingleLog.PhysicalPayment

/-! Physical subdivision of the separate bank K in Section 4. Its bank units
remain those of the original bank B throughout this second rounding pass. -/
namespace Cake.SingleLog.Rounding
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Rounding Finset
open Cake.SingleLog.PhysicalSplit
noncomputable section
open Classical
variable {n a : ℕ} [NeZero n]

/-- The second-pass plan is constant on every measured component of K. -/
def onBankPlan (k : ℕ) (b : Fin n → ℝ) (r : ℝ) (hr : 0<r) (nn : ∀ j, 0 ≤ b j)
    (bill : ∑ j, b j ≤ r) : Plan k n where
  rate _ := paymentRate b r
  nonneg _ := (payment_plan b hr nn bill).1
  total _ := (payment_plan b hr nn bill).2

/-- Each returned cell belongs to K. The other colors from the first pass are
untouched, including the pieces responsible for the separation. -/
def paymentPass (K : List (Cell n)) (sig : Signature n)
    (b : Fin n → ℝ) (r : ℝ) (hr : 0 < r) (nn : ∀ j, 0 ≤ b j) (bill : ∑ j, b j ≤ r)
    (w P deg : ℕ) (β : ℝ) : Dialogue (Fin n) (PassResult n n) :=
  if empty : K.length = 0 then .ret (.allocated (fun _ => []) sig [])
  else
    haveI : NeZero K.length := ⟨empty⟩
    atomPass K.get (onBankPlan K.length b r hr nn bill) sig (Fin.elim0 : Fin 0 → Fin n) 0 w P deg β

private theorem sum_get {A X : Type*} [AddCommMonoid A] (L : List X) (f : X → A) :
    (∑ j : Fin L.length, f (L.get j)) = (L.map f).sum := by
  rw [←Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map L f)

omit [NeZero n] in
private theorem cell_counts (x : ℝ) (K : List (Cell n)) :
    (∑ t, (atPoint x).cells [K.get t]) = (atPoint x).cells K := by
  rw [sum_get K (fun z => (atPoint x).cells [z])]
  simp [Content.cells,Content.chart,Function.comp_def]

private theorem payment_grant (K : List (Cell n)) (b : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (nn : ∀ j, 0 ≤ b j) (bill : ∑ j, b j ≤ r) (i j : Fin n) :
    grantTable K.get (onBankPlan K.length b r hr nn bill) i j = total i K * paymentRate b r j := by
  unfold grantTable
  simp only [onBankPlan]
  rw [←Finset.mul_sum,sum_get K (fun z => z.mass i),mul_comm]
  rfl

def PaymentSpec (v : Fin n → Valuation) (D : Fin a → Cell n) (K : List (Cell n)) (sig : Signature n)
    (b : Fin n → ℝ) (r : ℝ) (w : ℕ) (g η : ℝ) : PassResult n n → Prop
  | .overflow e tests => TestHistory v g sig e tests ∧ w < (classes e).card ∧ ValidLogs D tests
  | .allocated grants e tests => TestHistory v g sig e tests ∧ ValidLogs D tests ∧
      (∀ x, (∑ j, (atPoint x).cells (grants j)) = (atPoint x).cells K) ∧
      (∀ j, Sound v (grants j)) ∧
      ∀ i j, |total i (grants j) - total i K * paymentRate b r j| ≤ η

/-- All legal replies give a measured overflow on the original B, or grant
charts tiling exactly K and satisfying the accuracy required by reassign_paid. -/
theorem paymentPass_checked (v : Fin n → Valuation) (D : Fin a → Cell n) (K : List (Cell n))
    (sig : Signature n) (b : Fin n → ℝ) (r : ℝ) (hr : 0 < r) (nn : ∀ j, 0 ≤ b j)
    (bill : ∑ j, b j ≤ r) (w P deg : ℕ) (β : ℝ) (degree : 8 ≤ deg) (large : 150*deg ≤ P)
    (buyers : n ≤ P) (budget : w ≤ P) (beta : stageScale P deg ^ 30 ≤ β)
    (sound : Sound v K) (bankUnit : ∀ i, total i K ≤ 1)
    (subset : ∀ x, (atPoint x).cells K ≤ ∑ j, (atPoint x).cells [D j]) :
    let η := coarseAccuracy P deg β
    let g := stageScale P deg * η/(2*n)
    Dialogue.Checked v (PaymentSpec v D K sig b r w g η) (roundNumber P deg * roundCost n n w 0)
      (paymentPass K sig b r hr nn bill w P deg β) := by
  dsimp only
  unfold paymentPass
  split
  next empty =>
    have en : K=[] := List.length_eq_zero_iff.mp empty
    subst K
    have scale0 : 0 ≤ stageScale P deg := by unfold stageScale; positivity
    have β0 := (pow_nonneg scale0 30).trans beta
    have η0 : 0 ≤ coarseAccuracy P deg β := by unfold coarseAccuracy; positivity
    apply Dialogue.Checked.ret
    exact ⟨.empty _,fun _ mem => by simp at mem,by simp,
      fun _ _ mem => by simp at mem,fun _ _ => by simpa [total] using η0⟩
  next ne =>
    haveI : NeZero K.length := ⟨ne⟩
    have led (t : Fin K.length) : Sound v [K.get t] := by
      intro p hp; have e : p = K.get t := by simpa using hp
      exact e ▸ sound _ (List.get_mem ..)
    have unit (t : Fin K.length) (i : Fin n) : (K.get t).mass i ≤ 1 := by
      have known (j : Fin K.length) : 0 ≤ (K.get j).mass i := by
        rw [sound _ (List.get_mem ..) i]; exact (v i).mass_nonneg _ _
      have small := single_le_sum (f := fun j : Fin K.length => (K.get j).mass i)
        (fun j _ => known j) (mem_univ t)
      have eq : (∑ j, (K.get j).mass i) = total i K := sum_get K (fun z => z.mass i)
      exact small.trans (eq.le.trans (bankUnit i))
    have cert := atomPass_checked v K.get (onBankPlan K.length b r hr nn bill) sig
      (Fin.elim0 : Fin 0 → Fin n) 0 w P deg β degree large buyers buyers budget (by omega) beta led unit
    apply cert.post
    intro res good
    have lift {logs} (h : ValidLogs K.get logs) : ValidLogs D logs :=
      transport_restricted_tests h fun x => (cell_counts x K).le.trans (subset x)
    cases res with
    | overflow e tests => exact ⟨good.1,good.2.1,lift good.2.2⟩
    | allocated grant e tests =>
      obtain ⟨hist,sub,tiles,ok,acc,_⟩ := good
      exact ⟨hist,lift sub,fun x => (tiles x).trans (cell_counts x K),ok,
        fun i j => (payment_grant K b r hr nn bill i j) ▸ acc i j⟩

omit [NeZero n] in
/-- A color of a first-pass allocation satisfies the subset precondition
required by the second pass. -/
theorem color_subset {c : ℕ} (D : Fin a → Cell n) (pieces : Fin c → List (Cell n))
    (tiles : ∀ x, (∑ j, (atPoint x).cells (pieces j)) = ∑ j, (atPoint x).cells [D j]) (j : Fin c) :
    ∀ x, (atPoint x).cells (pieces j) ≤ ∑ t, (atPoint x).cells [D t] := by
  intro x
  rw [←tiles]
  apply single_le_sum (s := univ) (fun _ _ => Nat.zero_le _) (mem_univ j)

omit [NeZero n] in
theorem color_mass {c : ℕ} (v : Fin n → Valuation) (D : Fin a → Cell n)
    (pieces : Fin c → List (Cell n)) (old : ∀ j, Sound v [D j]) (sound : ∀ j, Sound v (pieces j))
    (tiles : ∀ x, (∑ j, (atPoint x).cells (pieces j)) = ∑ j, (atPoint x).cells [D j])
    (i : Fin n) : (∑ j, total i (pieces j)) = ∑ t, (D t).mass i := by
  let before := (List.ofFn (fun j => [D j])).flatten
  let after := (List.ofFn pieces).flatten
  have actual := same_points_value after before
    (fun x => ((atPoint x).cells_collect pieces).trans ((tiles x).trans
      ((atPoint x).cells_collect (fun j => [D j])).symm)) (v i)
  rw [show (byValue (v i)).cells after = _ from (byValue (v i)).cells_collect pieces,
    show (byValue (v i)).cells before = _ from (byValue (v i)).cells_collect (fun j => [D j])] at actual
  simp only [fun j => cells_actual (sound j) i,fun j => cells_actual (old j) i,
    total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at actual
  exact actual

/-- The second pass can be called directly on a bank color of the first
successful pass. Its eligibility and coverage are derived from the returned
allocation. In particular no positive lower bound on the size of K is used. -/
theorem payment_after_allocation {c d : ℕ} (v : Fin n → Valuation) (D : Fin a → Cell n)
    (plan : Plan a c) (oldSig next : Signature n) (rows : Fin d → Fin n)
    (w : ℕ) (firstG firstη firstε : ℝ) (pieces : Fin c → List (Cell n)) (logs : List (PhysicalTest n))
    (first : AtomSpec v D plan oldSig rows w firstG firstη firstε (.allocated pieces next logs))
    (bankColor : Fin c) (b : Fin n → ℝ) (r : ℝ) (hr : 0 < r) (nn : ∀ j, 0 ≤ b j)
    (bill : ∑ j, b j ≤ r) (P deg : ℕ) (β : ℝ) (degree : 8 ≤ deg) (large : 150*deg ≤ P)
    (buyers : n ≤ P) (budget : w ≤ P) (beta : stageScale P deg ^ 30 ≤ β)
    (original : ∀ j, Sound v [D j]) (unit : ∀ i, (∑ j, (D j).mass i) ≤ 1) :
    let η := coarseAccuracy P deg β
    let g := stageScale P deg * η/(2*n)
    Dialogue.Checked v (PaymentSpec v D (pieces bankColor) next b r w g η)
      (roundNumber P deg * roundCost n n w 0)
      (paymentPass (pieces bankColor) next b r hr nn bill w P deg β) := by
  obtain ⟨_,_,tiles,sound,_⟩ := first
  apply paymentPass_checked v D _ next b r hr nn bill w P deg β degree large buyers budget beta
    (sound bankColor) _ (color_subset D pieces tiles bankColor)
  intro i
  have sumEq := color_mass v D pieces original sound tiles i
  exact (single_le_sum (f := fun j => total i (pieces j))
    (fun j _ => total_nonneg v _ (sound j) i) (mem_univ bankColor)).trans (sumEq.le.trans (unit i))

end
end Cake.SingleLog.Rounding
