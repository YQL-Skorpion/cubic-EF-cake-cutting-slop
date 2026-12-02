import Cake.NearCubic.FundedFinish
import Cake.NearCubic.StageFundedMarket

/-! Pay the supporting prices of the selected physical exchange. A clean
inspection produces an actual successor market and halves the certificate
count. A failed inspection produces a two-group division seed on the grant
responsible for the failure and its complement. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Stage Matching Certificates
open scoped BigOperators
noncomputable section
variable {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]

/-- Restrict the retirement test to open incidences. -/
def marked {k : ℕ} (G : Fin k → Fin k → Prop) (a : Fin k → Fin k → ℝ)
    (M : Equiv.Perm (Fin k)) (price : Fin k → ℝ) (h : ℝ) (i j : Fin k) :=
  G i j ∧ h ≤ slack a M price i j

/-- The certificate count in each physical retirement is for the very same
graph on which the next call will run. -/
theorem pay_funded (s : Market n) [NeZero s.k] (v : Fin n → Valuation)
    (r : Fin s.k) (base : Fin s.k → Fin s.k → ℝ) (owner : P → Fin s.k)
    (parents : Fin s.k → P → ℝ) (change : Fin s.k → ℝ) (a b : P) {u : ℝ}
    (p : FundedFinish.ExchangeProgress s.graph base owner parents change a b u)
    (table : p.actual=s.fixedAmount)
    (fixedSound : ∀ j, Sound (s.localValues v) (s.fixed j))
    (bankSound : Sound (s.localValues v) s.bank)
    (positive : ∀ i, 0 < total i s.bank) (disjoint : ∀ x, s.sheet (atPoint x) ≤ 1)
    (hpos : 0<u/(s.k:ℝ)) (hcap : u/(s.k:ℝ)≤1) :
    let h := u/(s.k:ℝ)
    let τ := tolerance s.k
    let D := marked s.graph s.fixedAmount p.optimum p.prices h
    Dialogue.Checked (s.localValues v) (fun out =>
      PaySpec (s.localValues v) s.bank r p.prices s.graph D s.fixedAmount p.optimum τ h out ∧
      match out.2 with
      | none =>
        let next := s.afterPay out.1 D p.optimum
        Market.Pending v next ∧ 2*next.count ≤ s.count ∧
        ∀ X, Market.Correct v next X → Market.Correct v s X
      | some w =>
        Nonempty (Seed Bool (fun i j => s.graph i (p.optimum j))
          (fun i j => s.fixedAmount i (p.optimum j)) (bitMass (fun i => share s.bank out.1 i w.2))
          τ ((τ*(h/20)/10)/(4*((s.k:ℝ)+1))/(128*(s.k:ℝ)))))
      (s.k*(s.k+1)) (pay s.bank r p.prices τ h) := by
  intro h τ D
  have dim : 1 ≤ (s.k:ℝ) := by exact_mod_cast s.positive
  have posτ : 0 < τ := by dsimp [τ,tolerance]; positivity
  have oneτ : τ≤1 := by
    change 1/(1000*(s.k:ℝ))^12 ≤ 1
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))
  have support : Supports s.graph s.fixedAmount p.optimum p.prices := table ▸ p.supported
  have run := pay_checked (s.localValues v) s.bank bankSound positive r p.prices s.graph D
    s.fixedAmount p.optimum p.common.1 support posτ.le oneτ hpos hcap p.nonnegative
    p.affordable (fun _ _ h => h)
  apply run.post
  rintro ⟨grants,w⟩ paid
  refine ⟨paid,?_⟩
  cases w with
  | none =>
    refine ⟨s.afterPay_pending v fixedSound positive disjoint paid,?_,
      s.afterPay_correct_from_stock v fixedSound positive paid⟩
    have same : (s.afterPay grants D p.optimum).graph =
        (fun i j => s.graph i j ∧ ¬(h ≤ slack p.actual p.optimum p.prices i j)) := by
      funext i j
      simp only [Market.afterPay,D,marked,table]
      apply propext
      tauto
    unfold Market.count
    rw [same]
    exact p.retirement
  | some w =>
    simpa only [Fintype.card_fin] using failed_payment_split (s.localValues v) s.bank r
      p.prices s.graph D s.fixedAmount p.optimum posτ hpos positive p.nonnegative p.affordable support paid

end
end Cake.SingleLog.TrialBack
