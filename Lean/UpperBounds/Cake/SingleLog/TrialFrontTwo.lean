import Cake.SingleLog.TrialFront

/-! Two provisional payments use independent copies of the input ledgers.
A measured prefix discrepancy short-circuits the second payment. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Parking
open Cake.NearCubic.Trial Cake.NearCubic.TrialAudit
open Classical
noncomputable section
variable {n d h : ℕ} {S : Type} [Fintype S] [NeZero n]
local notation "nreq" => Fintype.card (Request S n h)

inductive Verdict (n m : ℕ) (X : Type) where
  | difference (trial : Bool) (buyer : Fin n) (request : Fin m) (position : ℝ)
  | pass (result : X)
  | malformed

def one (s : Setup S n d h) (t : Bool) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) (F : ℝ) :
    Dialogue (Fin n) (Verdict n nreq (Paid n nreq)) :=
  (payTrial G B r s.template s.money (requests s F) (fun tab => menu (s.parking tab)) (1000*n) F).bind fun raw =>
    .ret (match raw with
      | .difference i a pos => .difference t i a pos
      | .paid _ tab O p cuts => .pass (record s F tab O p cuts)
      | .malformed => .malformed)

def OnePaid (s : Setup S n d h) (v : Fin n → Valuation) (G : Fin n → Fin n → Prop)
    (r : Fin n) (F : ℝ) (p : Paid n nreq) : Prop :=
  p=record s F p.posted p.assignment p.price p.cuts ∧
  Valid v G p r (spare r) (1000*n) (F/2) (fun i => s.rowMax i+d*F) (deficit s)

def Difference (s : Setup S n d h) (v : Fin n → Valuation) (r : Fin n) (F : ℝ)
    (i : Fin n) (a : Requests S n h) (pos : ℝ) : Prop :=
  requests s F i a=chartPrefix (v i) s.template pos ∧
    F/(1000*(n:ℝ))^11 < |chartPrefix (v r) s.template pos-chartPrefix (v i) s.template pos|

def trialCost (n m : ℕ) := n*(m*2)+n*(n+1)

theorem one_checked (s : Setup S n d h) (t : Bool) (v : Fin n → Valuation)
    (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) (F : ℝ) (ok : Ready s v G B r F) :
    Dialogue.Checked v (fun out => match out with
      | Verdict.difference b i a pos => b=t ∧ Difference s v r F i a pos
      | .pass p => OnePaid s v G r F p
      | .malformed => False) (trialCost n nreq) (one s t G B r F) := by
  apply (checked s v G B r F ok).bind (n:=0)
  rintro raw hr
  cases raw with
  | difference => exact .ret ⟨rfl,hr⟩
  | paid => exact .ret ⟨rfl,hr.2⟩
  | malformed => exact hr.elim

def both (s : Bool → Setup S n d h) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) (F : ℝ) :
    Dialogue (Fin n) (Verdict n nreq (Bool → Paid n nreq)) :=
  (one (s false) false G B r F).bind fun first =>
    match first with
    | .difference t i a pos => .ret (.difference t i a pos)
    | .malformed => .ret .malformed
    | .pass p =>
      (one (s true) true G B r F).bind fun second =>
        .ret (match second with
          | .difference t i a pos => .difference t i a pos
          | .malformed => .malformed
          | .pass q => .pass (fun t => if t then q else p))

theorem both_checked (s : Bool → Setup S n d h) (v : Fin n → Valuation)
    (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) (F : ℝ)
    (ready : ∀ t, Ready (s t) v G B r F) :
    Dialogue.Checked v (fun out => match out with
      | Verdict.difference t i a pos => Difference (s t) v r F i a pos
      | .pass p => ∀ t, OnePaid (s t) v G r F (p t)
      | .malformed => False) (trialCost n nreq+trialCost n nreq) (both s G B r F) := by
  apply (one_checked (s false) false v G B r F (ready false)).bind
  rintro first hf
  cases first with
  | malformed => exact hf.elim
  | difference t i a pos =>
    obtain ⟨rfl,good⟩ := hf
    exact .ret good
  | pass p =>
    apply (one_checked (s true) true v G B r F (ready true)).bind (n:=0)
    rintro second hs
    cases second with
    | malformed => exact hs.elim
    | difference t i a pos =>
      obtain ⟨rfl,good⟩ := hs
      exact .ret good
    | pass q =>
      exact .ret (fun t => by cases t <;> assumption)

end
end Cake.SingleLog.TrialFront
