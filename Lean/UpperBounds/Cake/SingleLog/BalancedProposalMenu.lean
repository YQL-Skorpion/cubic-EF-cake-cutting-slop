import Cake.SingleLog.BalancedProposalRun
import Cake.SingleLog.PhysicalMenu

/-! The concrete menu used by the second pass must use the same threshold
whose partition is charged to this node. Every menu satisfying the recorded
price and clearance constraints has the required two large physical sides. -/
namespace Cake.SingleLog.Balanced
open NearCubic NearCubic.Physical NearCubic.Rounding Finset Classical
open Cake.SingleLog.PhysicalSplit Cake.SingleLog.Mint
noncomputable section
variable {n a k t u : ℕ} {C : Finset (Fin n)} {log : List (PhysicalTest n)}
variable {v : Fin n → Valuation} {E : Fin a → Cell n}

/-- Pay the parent's heavy pass from the actual two branches induced by
the returned menu. No second choice of threshold, physical pieces, holders,
or valuation witnesses occurs. -/
theorem FamilySuccess.menu_charge [NeZero n] {P exp : ℕ} {β : ℝ} {B : FamilyBudget n a k t}
    (large : 150*exp ≤ P) (degree : 8 ≤ exp) (buyers : n ≤ k) (cap : k ≤ P)
    (βpos : 0 < β) (scale : B.scale = Rounding.stageScale P exp)
    (sig : Signature n) (size : u = (C.image sig).card/2)
    (overflow : 8*(k-C.card+1) < (classes sig).card)
    (pieces : Kind k t n → Stock n) :
    let η := Rounding.coarseAccuracy P exp β
    let ε := Rounding.fineAccuracy P exp β
    let g := Rounding.stageScale P exp * η / (2*(n:ℝ))
    ∀ A : Proposal C log g u, FamilySuccess B E A v pieces η ε →
      ∀ M : Menu pieces η B.scale B.auxiliary,
      let H := (C.filter (chooseFirst M.first M.second M.threshold)).card
      let T := (C.filter (fun i => ¬chooseFirst M.first M.second M.threshold i)).card
      H + T = C.card ∧ 0 < H ∧ 0 < T ∧ u ≤ 2*H ∧ u ≤ 2*T ∧
        k^2*(classes sig).card ≤ 256*((H+T)^3-(H^3+T^3)) := by
  intro η ε g A ok M H T
  have counts := overflow_pairs C sig buyers overflow
  have hn : 0 < n := NeZero.pos _
  have hu : 0 < u := by omega
  have nn : n ≤ P := buyers.trans cap
  have uk : u ≤ P := by
    have h := A.1.designated_le
    omega
  have pp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have sp : 0 < B.scale := by rw [scale]; unfold Rounding.stageScale; positivity
  have ep : 0 < η := by dsimp [η,Rounding.coarseAccuracy,Rounding.stageScale]; positivity
  have gap := signal_at_scale large degree nn uk hn hu ep
  change Rounding.stageScale P exp^3*η+2*ε < Rounding.stageScale P exp*((2*g)/(u:ℝ)^2 / 2)/2 at gap
  rw [←scale] at gap
  obtain ⟨hi,lo⟩ := A.2.utility_sides M.first M.second sp M.bounded gap
    (fun i j => ok.fine_record i j true) (fun i j => ok.fine_record i j false)
  change u ≤ 2*H at hi
  change u ≤ 2*T at lo
  have pop : H+T = C.card := card_filter_add_card_filter_not ..
  have sk : C.card ≤ k := (by simpa using C.card_le_univ : C.card ≤ n).trans buyers
  have cl := (classes_le sig).trans buyers
  have cover := cover_classes C sig
  have charge := prescribed_charge (k:=k) (s:=k-C.card) (w:=(classes sig).card)
    (u:=u) (by omega : k-(k-C.card) = H+T) (Nat.sub_le _ _) cl overflow (by omega)
    (by omega : u/4+1 ≤ H) (by omega : u/4+1 ≤ T)
  exact ⟨pop,by omega,by omega,hi,lo,charge⟩

end
end Cake.SingleLog.Balanced
