import Cake.SingleLog.TrialFrontRun
import Cake.SingleLog.TrialFrontRetained
import Cake.NearCubic.FineMenu

/-! A fine nominal scattering is followed by an actual cyclic payment. Its
ticket chooses the layout, assignment, and prices used for the next physical
shortfall and fee probes. No payment is inferred from nominal utilities. -/
namespace Cake.SingleLog.FinePaid
open NearCubic NearCubic.Physical NearCubic.Trial NearCubic.Invoices NearCubic.TrialAudit NearCubic.Parking
open NearCubic.Matching NearCubic.Pricing NearCubic.Exchange NearCubic.Certificates NearCubic.Dialogue
open TrialFront Classical
noncomputable section
set_option maxRecDepth 5000
variable {n : ℕ} [NeZero n]

abbrev Layout (n : ℕ) := Equiv.Perm (Fin n) → (Fin n → Bool) → ParkingData n
abbrev Table (n : ℕ) := Equiv.Perm (Fin n) → (Fin n → Bool) → InvoicesFor (Address n) n 1

def nominal (tbl : InvoicesFor (Address n) n 1) (i j : Fin n) :=
  -(menu (h:=1) (Equiv.refl (Address n))).cost tbl i j

/-- All branches of this family use the same original template and payment
parents. A permutation changes only the two foreground layers. -/
structure Inputs (v : Fin n → Valuation) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n))
    (r : Fin n) (t : Bool) (F : ℝ) (data : Layout n) (tab : Table n)
    (base L R : Fin n → Fin n → ℝ) (money : Fin n → List (Cell n)) : Prop where
  physical : ∀ π bits, PhysicalReady (data π bits) v
  ready : ∀ π bits, Ready (arrangement (data π bits) t G B r) v G B r F
  moneyEq : ∀ π bits, (arrangement (data π bits) t G B r).money = money
  invoices : ∀ π bits i a, let s := arrangement (data π bits) t G B r
    RealInvoice v i r s.template (requests s F i a) (tab π bits i a)
  ordered : ∀ π bits i j l, let s := arrangement (data π bits) t G B r
    requests s F i j ≤ requests s F i l → (tab π bits i j).price≤(tab π bits i l).price
  agreement : ∀ π bits i a, let s := arrangement (data π bits) t G B r
    |(tab π bits i a).price-requests s F i a|≤F/(1000*(n:ℝ))^11
  table : ∀ π bits, placedTable base L R π bits=nominal (tab π bits)

namespace Inputs
variable {v : Fin n → Valuation} {G : Fin n → Fin n → Prop} {B : Equiv.Perm (Fin n)}
variable {r : Fin n} {t : Bool} {F : ℝ} {data : Layout n} {tab : Table n}
variable {base L R : Fin n → Fin n → ℝ} {money : Fin n → List (Cell n)}
variable (input : Inputs v G B r t F data tab base L R money)

include input in
theorem cheap (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) :
    NearFavorite G (placedTable base L R π bits) B (3*F/(1000*(n:ℝ))^8) := by
  let s := arrangement (data π bits) t G B r
  let N := 1000*(n:ℝ)
  have ok := input.ready π bits
  have k1 : 1≤(n:ℝ) := by exact_mod_cast NeZero.pos n
  have N2 : 2≤N := by dsimp [N]; linarith
  have priced := menu_ready (d:=1000) F N s.slots s.crop (deficit s) B ok.positive (by linarith)
    ok.small ok.withdrawal ok.old
  rw [input.table]
  apply FinePlaced.near_of_menu G B (menu (h:=1) (Equiv.refl (Address n))) (requests s F) (tab π bits)
    N2 ok.positive _ (priced.old _) (priced.small _)
    (fun i a => (input.invoices π bits i a).2.2 ▸ prefix_nonneg ..) (input.agreement π bits)
  intro i j; rw [menu_length]
  dsimp [N]
  exact_mod_cast ok.count

end Inputs

structure Output (n : ℕ) where
  placement : Equiv.Perm (Fin n)
  signs : Fin n → Bool
  report : Paid n (requestCount n)

def run (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) (t : Bool) (F H q : ℝ)
    (data : Layout n) (tab : Table n) (base L R : Fin n → Fin n → ℝ) (money : Fin n → List (Cell n)) :
    Dialogue (Fin n) (Option (Output n)) :=
  let N := 1000*(n:ℝ)
  let u := q*H/N^14
  let floor := q*H/N^20
  let cap := (n:ℝ)^3*(3*F/N^8+u/n)
  (FinePlaced.pay G base L R cap u floor r money).bind fun result =>
    .ret (result.map fun ⟨ticket,cuts⟩ =>
      let π := ticket.placement
      let bits := ticket.signs
      ⟨π,bits,record (arrangement (data π bits) t G B r) F (tab π bits) ticket.assignment ticket.price cuts⟩)

def Outcome (v : Fin n → Valuation) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n))
    (r : Fin n) (t : Bool) (F H q : ℝ) (data : Layout n) (tab : Table n) (out : Output n) : Prop :=
  let p := out.report
  let D := data out.placement out.signs
  let A := nominal (tab out.placement out.signs)
  let N := 1000*(n:ℝ)
  let u := q*H/N^14
  OnePaid (arrangement D t G B r) v G r F p ∧ Retained D v t r p ∧
    A=(fun i j => -p.menu.cost p.posted i j) ∧
    (∀ i j, G i j → LossAtLeast G A p.assignment u i j → q*H/N^20 ≤ slack A p.assignment p.price i j) ∧
    Fintype.card (Certificate G) ≤ 6*(Finset.univ.filter (Broken G A p.assignment u)).card

theorem checked (v : Fin n → Valuation) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n))
    (r : Fin n) (t : Bool) (F H q : ℝ) (data : Layout n) (tab : Table n)
    (base L R : Fin n → Fin n → ℝ) (money : Fin n → List (Cell n))
    (input : Inputs v G B r t F data tab base L R money) (two : 2≤(n:ℝ))
    (H0 : 0<H) (Hcap : H≤F) (q0 : 0<q) (q1 : q≤1)
    (osc : ∀ s, ∃ i j, q*H/(1000*(n:ℝ))^6 ≤ |(L s i-R s i)-(L s j-R s j)|) :
    Dialogue.Checked v (fun out => ∃ o, out=some o ∧ Outcome v G B r t F H q data tab o)
      (n*(n+1)) (run G B r t F H q data tab base L R money) := by
  let N := 1000*(n:ℝ)
  let any := input.ready (.refl _) (fun _ => false)
  have cash := input.moneyEq (.refl _) (fun _ => false)
  apply (FinePlaced.pay_checked v G B base L R r money two rfl any.positive H0 Hcap q0 q1 any.feasible
    input.cheap osc (cash ▸ any.moneySound) (cash ▸ any.moneyFits)).bind (n:=0)
  rintro _ ⟨ticket,cuts,rfl,split,flows⟩
  let π := ticket.placement
  let bits := ticket.signs
  let D := data π bits
  let s := arrangement D t G B r
  let p := record s F (tab π bits) ticket.assignment ticket.price cuts
  have same := input.table π bits
  have real := record_valid s v G B ticket.assignment r F (input.ready π bits) (tab π bits) ticket.price cuts
    (input.invoices π bits) (input.ordered π bits) (input.agreement π bits) (show Optimal G (nominal (tab π bits)) _ by rw [←same]; exact ticket.optimal)
    (show Supports G (nominal (tab π bits)) _ _ by rw [←same]; exact ticket.supported) (by rw [input.moneyEq]; exact split) flows
  have valid : OnePaid s v G r F p := ⟨rfl,real⟩
  apply Dialogue.Checked.ret
  exact ⟨⟨π,bits,p⟩,rfl,valid,retained D v (input.physical π bits) t G B r F p valid,
    rfl,(by change ∀ i j, G i j → LossAtLeast G (nominal (tab π bits)) _ _ i j → _ ≤ slack (nominal (tab π bits)) _ _ i j; rw [←same]; exact ticket.mark),(by change _ ≤ 6*(Finset.univ.filter (Broken G (nominal (tab π bits)) _ _)).card; rw [←same]; exact ticket.hits)⟩

end
end Cake.SingleLog.FinePaid
