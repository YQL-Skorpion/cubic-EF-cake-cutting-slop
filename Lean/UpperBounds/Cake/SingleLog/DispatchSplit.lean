import Cake.SingleLog.DispatchSplitSeed

/-! Attach a checked prescribed order to the actual child produced by the
paid division, and account for either outcome of the physical dialogue. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.Recursion NearCubic.Dialogue
open Preparation Finset Classical
noncomputable section
variable {n a b : ℕ} {s : Market n} {B : Type} [DecidableEq B]

private def orders (x : MixedCall s.k a b B) [NeZero (positiveSet x.bank).card] (r : x.Raw) :
    ∀ j, Option (Instruction ((parcels x (x.decode r)).size j)) := by
  cases r with
  | first _ => exact fun _ => none
  | prepared acc =>
    let p := parcels x (x.decode (.prepared acc))
    let g := x.data.largest
    let C := PaidSeed (p.division.child g) b s.k (x.data.prescribedDecrease acc.value)
    exact if h : Nonempty C then Function.update (fun _ => none) g (some (Classical.choice h).plan.instruction)
      else fun _ => none

private def next (x : MixedCall s.k a b B) [NeZero (positiveSet x.bank).card] (r : x.Raw) :
    Step (Node n) (Allocation (Fin n)) :=
  let d := (parcels x (x.decode r)).division
  .split d.t (fun j => ⟨d.child j,orders x r j⟩) d.join

def dispatchSplit (s : Market n) (x : MixedCall s.k a b B) [NeZero a] [NeZero (positiveSet x.bank).card] :
    Dialogue (Fin n) (Step (Node n) (Allocation (Fin n))) :=
  (inspect s x).bind fun o => .ret (o.elim (.done (fun _ => ∅)) (fun y => next x y.source))

theorem dispatchSplit_recorded (s : Market n) (x : MixedCall s.k a b B) [NeZero a] [NeZero (positiveSet x.bank).card]
    (order : Option (Instruction s.k)) (f : Program n) (v : Fin n → Valuation)
    (before : Recorded v s) (stocks : x.fixed = s.fixed) (graph : x.graph = s.graph)
    (bank : List.ofFn x.bank = s.bank) (unit : x.margin ≤ 1) (precision : Schedule.lambda b s.k^30 ≤ x.margin)
    (separates : ∃ i j, groupCode (rowName x.bank) x.old i ≠ groupCode (rowName x.bank) x.old j)
    (incoming : (⟨s,order⟩ : Node n).debt ≤ decrease s.k x.data.size)
    {base fee : ℕ} {ρ : ℝ} (large : 512*DivisionData.factor (b:=b) ≤ fee)
    {out q} (path : Completes v (dispatchSplit s x) out q) :
    Checks b f v ρ base fee ⟨s,order⟩ out q := by
  obtain ⟨o,read,rfl⟩ := Completes.map_iff.mp path
  obtain ⟨r,rfl,bill,eligible,_,points,defends⟩ :=
    inspect_recorded s x v before stocks graph bank unit precision separates read
  let p := parcels x (x.decode r)
  let d := p.division
  have source : (x.decode r).source=r := by cases r <;> rfl
  simp only [Option.elim_some,source]
  have sizes : p.size = x.data.size := funext (parcels_size x _)
  have two : 2 ≤ x.data.groups := by
    obtain ⟨i,j,h⟩ := separates
    by_contra! small
    exact h (Fin.ext (by have := (p.group i).isLt; have := (p.group j).isLt; change (p.group i).val = (p.group j).val; omega))
  apply division_of_recorded b f v ⟨s,order⟩ d (orders x r) two before _ points (p.observer_flow points)
    (fun _ _ _ edge => edge) defends (incoming.trans_eq (congrArg (decrease s.k) sizes.symm))
  all_goals
    clear source
    cases r with
    | first pieces =>
      first
      | exact fun j => ordinary_ready (eligible j)
      | have small : 16*DivisionData.factor (b:=b) ≤ fee := by omega
        have cheap := (show q ≤ 16*DivisionData.factor (b:=b)*logFactor s.k*decrease s.k x.data.size from bill)
        apply cheap.trans
        change _ ≤ base*s.k^2+fee*logFactor s.k*(decrease s.k p.size + _)
        rw [sizes]
        exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ small) (Nat.le_add_right ..)).trans (Nat.le_add_left ..)
    | prepared acc =>
      obtain ⟨_,⟨sig,_,facts,covers,big⟩,cost⟩ := bill
      let g := x.data.largest
      let C := PaidSeed (p.division.child g) b s.k (x.data.prescribedDecrease acc.value)
      have existsSeed : Nonempty C := returns_paid_seed x acc stocks graph covers big (x.data.next_both facts)
      let seed := Classical.choice existsSeed
      have issued : orders x (.prepared acc) =
          Function.update (fun j : Fin x.data.groups => (none : Option (Instruction (p.size j)))) g (some seed.plan.instruction) := by
        unfold orders; exact dif_pos existsSeed
      have valid (j : Fin x.data.groups) : (Node.mk (d.child j) (orders x (.prepared acc) j)).ready b v := by
        by_cases eq : j=g
        · subst j
          rw [issued,Function.update_self]
          exact seed.plan.inherited_ready v (eligible g) seed.bankPositive s.positive seed.half
        · have absent : orders x (.prepared acc) j = none :=
            (congrFun issued j).trans (Function.update_of_ne (β:=fun i : Fin x.data.groups => Option (Instruction (p.size i))) eq _ _)
          rw [absent]
          exact ordinary_ready (eligible j)
      first
      | exact valid
      | have exactDebt : (Node.mk (d.child g) (orders x (.prepared acc) g)).debt = x.data.prescribedDecrease acc.value := by
          rw [issued,Function.update_self]
          exact seed.exactCharge
        have paid := Finset.single_le_sum (f:=fun j => (Node.mk (d.child j) (orders x (.prepared acc) j)).debt)
          (fun _ _ => Nat.zero_le _) (mem_univ g)
        rw [exactDebt] at paid
        exact cost.trans ((Nat.mul_le_mul (Nat.mul_le_mul_right _ large) (paid.trans (Nat.le_add_left ..))).trans (Nat.le_add_left ..))

theorem dispatchSplit_spec (s : Market n) (x : MixedCall s.k a b B) [NeZero a] [NeZero (positiveSet x.bank).card]
    (order : Option (Instruction s.k)) (f : Program n) (v : Fin n → Valuation)
    (before : Eligible v s) (stocks : x.fixed = s.fixed) (graph : x.graph = s.graph)
    (bank : List.ofFn x.bank = s.bank) (unit : x.margin ≤ 1) (precision : Schedule.lambda b s.k^30 ≤ x.margin)
    (separates : ∃ i j, groupCode (rowName x.bank) x.old i ≠ groupCode (rowName x.bank) x.old j)
    (incoming : (⟨s,order⟩ : Node n).debt ≤ decrease s.k x.data.size)
    {base fee : ℕ} {ρ : ℝ} (large : 512*DivisionData.factor (b:=b) ≤ fee)
    {out q} (path : Completes v (dispatchSplit s x) out q) :
    Checks b f v ρ base fee ⟨s,order⟩ out q :=
  dispatchSplit_recorded s x order f v before.recorded stocks graph bank unit precision separates incoming large path

end
end Cake.SingleLog.Markets
