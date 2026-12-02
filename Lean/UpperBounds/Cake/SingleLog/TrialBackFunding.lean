import Cake.SingleLog.OrdinaryExchangeParking
import Cake.NearCubic.PhysicalMedian

/-! Follow the financier's selected witness into the *opposite* paid trial.
Its matching gives the column names of every numerical table, including the
withdrawal layer. The two possible layouts in the exchange branch have
physical ledgers and preserve the original cake pointwise. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical CrossRead Witness FundedTrial Exchange TwoTrial Stage
open Cake.SingleLog.OrdinaryExchange Finset
open scoped BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {P : Type} [Fintype P] [DecidableEq P]

/-- The same withdrawal has the same total in every naming of its columns. -/
theorem bank_reindex (c : Fin n → ℝ) (s : Result n m) (M : Equiv.Perm (Fin n)) :
    bank c (fun i j => total i (s.crop (M j)).left) = Deposit c s := by
  funext i
  exact congrArg (c i + ·) (Equiv.sum_comp M (fun j => total i (s.crop j).left))

/-- A complete numerical outcome after the actual witness pieces have been
read and isolated, with the full pointwise conservation law in the flat,
all-positive case. -/
def Finish (v : Fin n → Valuation) (table whole cut : Fin n → Fin n → ℝ)
    (c B : Fin n → ℝ) (pivot anchor : Fin n) (G : Fin n → Fin n → Prop)
    (owner : P → Fin n) (src : P → Stock n) (w : Listed P)
    (out : Transfer n P) (N t : ℝ) : Prop :=
  let norm := fun i j => physical table whole cut (.refl _) i j / B i
  let free := fun i a => total i (src a) / B i
  let base := fun i j => norm i j - parked owner free (.refl P) i j
  let u := (t/2)/(16*(n:ℝ)^2)
  (∃ (M : Equiv.Perm (Fin n)) (β : ℝ), 1/N^100 ≤ β ∧ 0<β ∧
    Nonempty (Seed Bool G (effective table whole cut c B pivot anchor M)
      (cellMass c cut B pivot) ((1/N^12)/(2*(n:ℝ))) β) ∧
    ∀ i j, B i=0 → G i j → physical table whole cut M i j ≤ physical table whole cut M i i) ∨
  ((∃ i, B i=0) ∧ (∀ i j, B i=0 → G i j → physical table whole cut (.refl _) i j ≤
      physical table whole cut (.refl _) i i) ∧
    ∀ i j, 0<B i → G i j → norm i j ≤ norm i i+1/N^12) ∨
  ((∀ i, 0<B i) ∧ ∃ p : FundedFinish.ExchangeProgress G base owner free
      (fun i => out.change i/B i) w.left.parent w.right.parent u,
    ∃ grant : Fin n → Stock n, (∀ j, Sound v (grant j)) ∧
      (∀ x, (∑ j, (atPoint x).cells (grant j)) = ∑ a, (atPoint x).cells (src a)) ∧
      ∀ i j, p.actual i j=base i j+total i (grant j)/B i)

/-- All the bounds for the selected pair are taken from the actual financing
race. The same pair, source, cut ledger and retained matching are used
throughout. -/
theorem finish_checked (v : Fin n → Valuation) (W : Fin n → Stock n) (r home : Fin n)
    (c b : Fin n → ℝ) (w : Fin m → Listed P) (z : Fin m → Fin n → ℝ)
    (T : Bool → Fin n → Fin n → ℝ) (M : Bool → Equiv.Perm (Fin n)) (G : Fin n → Fin n → Prop)
    {N t e : ℝ} (s : Result n m) (funded : Financed v W w z c b r home T M G t N e s)
    (hk : 2≤(n:ℝ)) (hn : N=1000*(n:ℝ)) (tp : 0<t) (tm : t≤1/N^1200)
    (ep : 0≤e) (em : e≤t/N^16) (b0 : ∀ i, 0≤b i) (bC : ∀ i, b i≤c i)
    (feasible : ∀ i, G i (M s.retained i))
    (owner : P → Fin n) (onto : Function.Surjective owner) (src : P → Stock n)
    (sound : ∀ a, Sound v (src a)) (observer : Fin n)
    (ga : Good v r observer src (w s.witness).left)
    (gb : Good v r observer src (w s.witness).right)
    (apart : (w s.witness).left.parent ≠ (w s.witness).right.parent)
    (eq : ref (w s.witness).left = ref (w s.witness).right)
    (record : ∀ i, z s.witness i =
      amount (v i) src (w s.witness).left - amount (v i) src (w s.witness).right)
    (width : ∀ i a d, |total i (src a)-total i (src d)|≤e*b i) :
    let O := M s.retained
    Dialogue.Checked v (fun out => Transferred v src r observer (w s.witness).left (w s.witness).right out ∧
      Finish v (fun i j => T s.retained i (O j)) (fun i j => total i (W (O j)))
      (fun i j => total i (s.crop (O j)).left) c (Deposit c s) s.pivot (O.symm home)
      (fun i j => G i (O j)) owner src (w s.witness) out N t)
      (4*n) (exchange src (w s.witness).left (w s.witness).right) := by
  intro O
  apply (exchange_checked v _ _ _ _ _ sound ga gb apart eq).post
  intro out physicalOut
  refine ⟨physicalOut,?_⟩
  let cut := fun i j => total i (s.crop (O j)).left
  have bankEq : bank c cut = Deposit c s := bank_reindex c s O
  have cut0 (i j) : 0 ≤ total i (s.crop j).left :=
    total_nonneg v _ (funded.cuts j).1 i
  have cb (i) : c i≤Deposit c s i := le_add_of_nonneg_right (sum_nonneg (fun j _ => cut0 i j))
  have readback : out.change = z s.witness := funext (fun i => (physicalOut.readings i).trans (record i).symm)
  have result := FundedFinish.complete (fun i j => T s.retained i (O j)) (fun i j => total i (W (O j)))
    cut c (O.symm home) s.pivot r (fun i j => G i (O j)) owner onto
    (fun i a => total i (src a)) (w s.witness).left.parent (w s.witness).right.parent apart
    out.change hk hn tp tm ep em (bankEq ▸ funded.positive) (bankEq ▸ funded.eligible)
    feasible (fun i => bankEq ▸ (b0 i).trans ((bC i).trans (cb i)))
    (readback ▸ funded.refZero) (by rw [bankEq,readback]; exact funded.pivotValue)
    (by rw [bankEq,readback]; exact funded.everyValue)
    (by intro i _ a d; rw [bankEq]; exact (width i a d).trans (mul_le_mul_of_nonneg_left ((bC i).trans (cb i)) ep))
  dsimp only at result
  rw [bankEq] at result
  rcases result with split|nul|⟨positive,⟨progress⟩⟩
  · exact Or.inl split
  · exact Or.inr (Or.inl nul)
  · exact Or.inr (Or.inr ⟨positive,progress,
      funded_placement v owner src r observer _ _ out physicalOut sound _ _ _ progress⟩)

end
end Cake.SingleLog.TrialBack
