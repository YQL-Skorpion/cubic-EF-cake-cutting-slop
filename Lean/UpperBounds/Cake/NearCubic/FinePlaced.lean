import Cake.NearCubic.FineScatter

/-! Choose the scattered layout, an optimum, marks and supporting prices
from the *observed* cost vectors, then issue the actual cyclic payments.
No valuation is a parameter of the strategy. -/
namespace Cake.NearCubic.FinePlaced
open Physical Pricing Trial Matching Exchange Certificates
open Classical
open scoped BigOperators
noncomputable section
variable {n m : ℕ}

structure Ticket (G : Fin n → Fin n → Prop) (base L R : Fin n → Fin n → ℝ) (cap u floor : ℝ) where
  placement : Equiv.Perm (Fin n)
  signs : Fin n → Bool
  assignment : Equiv.Perm (Fin n)
  price : Fin n → ℝ
  optimal : Optimal G (placedTable base L R placement signs) assignment
  nonnegative : ∀ j, 0 ≤ price j
  affordable : ∀ j, price j ≤ cap
  supported : Supports G (placedTable base L R placement signs) assignment price
  mark : ∀ i j, G i j → LossAtLeast G (placedTable base L R placement signs) assignment u i j →
    floor ≤ slack (placedTable base L R placement signs) assignment price i j
  hits : Fintype.card (Certificate G) ≤ 6*(Finset.univ.filter (Broken G (placedTable base L R placement signs) assignment u)).card

def chooseTicket (G : Fin n → Fin n → Prop) (base L R : Fin n → Fin n → ℝ) (cap u floor : ℝ) :
    Option (Ticket G base L R cap u floor) :=
  if h : Nonempty (Ticket G base L R cap u floor) then some (Classical.choice h) else none

def pay (G : Fin n → Fin n → Prop) (base L R : Fin n → Fin n → ℝ) (cap u floor : ℝ)
    (r : Fin n) (money : Fin n → List (Cell n)) :=
  match chooseTicket G base L R cap u floor with
  | none => Dialogue.ret none
  | some ticket => (cyclic r money ticket.price).bind fun cuts => .ret (some (ticket,cuts))

/-- A trial with no small signed pair performs an actual payment that has
both affordable private marginals and the required hit count. -/
theorem pay_checked [NeZero n] (v : Fin n → Valuation) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n))
    (base L R : Fin n → Fin n → ℝ) (r : Fin n) (money : Fin n → List (Cell n))
    {N F H q : ℝ} (hk : 2≤(n:ℝ)) (hn : N=1000*(n:ℝ)) (F0 : 0<F) (H0 : 0<H) (HF : H≤F) (q0 : 0<q) (q1 : q≤1)
    (feas : Feasible G B) (cheap : ∀ π bits, NearFavorite G (placedTable base L R π bits) B (3*F/N^8))
    (osc : ∀ s, ∃ i j, q*H/N^6 ≤ |(L s i-R s i)-(L s j-R s j)|)
    (ledger : ∀ j, Sound v (money j)) (fits : ∀ j, F/2 ≤ total r (money j)) :
    let u := q*H/N^14; let floor := q*H/N^20; let cap := (n:ℝ)^3*(3*F/N^8+u/n)
    Dialogue.Checked v (fun out => ∃ t : Ticket G base L R cap u floor, ∃ cuts : CutTable n,
      out=some (t,cuts) ∧ (∀ j, spec v r (flow t.price (j.val+1)) (money j) (cuts j)) ∧
      ∀ j : Fin n, flow t.price (j.val+1) ≤ F/2) (n*(n+1)) (pay G base L R cap u floor r money) := by
  intro u floor cap
  obtain ⟨π,bits,O,p,opt,p0,support,room,small,marks,hits⟩ :=
    FineScatter.marked_scatter G base L R B hk hn F0 H0 HF q0 q1 feas cheap osc
  have ok : Nonempty (Ticket G base L R cap u floor) := ⟨⟨π,bits,O,p,opt,p0,small,support,marks,hits⟩⟩
  simp only [pay,chooseTicket,dif_pos ok]
  let t := Classical.choice ok
  have positive : 0<n := NeZero.pos n
  apply (cyclic_checked v r money t.price positive ledger t.nonnegative t.affordable (fun j => room.le.trans (fits j))).bind (n:=0)
  intro cuts good
  exact .ret ⟨t,cuts,rfl,good,fun j => (flow_bounds t.price positive t.nonnegative t.affordable _).2.trans room.le⟩

/-- A balanced menu supplied with its physical debit indices has the
required near-favorite matching as soon as the table passes its invoice test. -/
theorem near_of_menu (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (M : Menu n m)
    (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice) {N F : ℝ} (N2 : 2≤N) (F0 : 0<F)
    (len : ∀ i j, ((M.debits i j).length:ℝ) ≤ N) (old : ∀ i, x i (M.offset i (B i)) ≤ F/N^8)
    (small : ∀ i j z, z ∈ M.debits i j → x i z ≤ F/N^10)
    (obs : ∀ i z, 0 ≤ (tab i z).price) (agree : ∀ i z, |(tab i z).price-x i z| ≤ F/N^11) :
    NearFavorite G (fun i j => -M.cost tab i j) B (3*F/N^8) := by
  have cheap := cheap_menu M tab x B N2 F0 len old small agree
  intro i j _
  have positive (l : List (Fin m)) : 0 ≤ listMass (fun z => (tab i z).price) l := by
    induction l with | nil => rfl | cons a l ih => exact add_nonneg (obs i a) ih
  have nn : 0≤M.cost tab i j := add_nonneg (obs i _) (positive _)
  linarith [cheap i]

end
end Cake.NearCubic.FinePlaced
