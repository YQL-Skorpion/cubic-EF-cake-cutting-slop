import Cake.SingleLog.MarketPresentation
import Cake.SingleLog.PrescribedDebt

/-! Public division requests on the original bank with a constant rate per
label. This includes the starting graph-component split, a positive/null
split, and a previously prescribed two-sided division. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Rounding
open Preparation Finset Classical
noncomputable section
variable {n b : ℕ} {B : Type} [DecidableEq B]

abbrev bankAtom (s : Market n) := s.bank.get

theorem raw_bankAtom (s : Market n) (i : Fin s.k) : rawBank (bankAtom s) i = total i s.bank :=
  Stage.sum_atom_list s.bank (fun z => z.mass i)

theorem bankAtom_names (s : Market n) (i : Fin s.k) :
    i ∈ positives (rowName (bankAtom s)) ↔ 0 < total i s.bank := by
  rw [names_exact (bankAtom s),positiveSet,mem_filter,and_iff_right (mem_univ _),raw_bankAtom s i]

/-- All the quantitative fields concern the recorded numbers. The valuation
used to justify them on an actual execution is absent from the request. -/
structure WholePlan (s : Market n) (b : ℕ) (B : Type) where
  M : Equiv.Perm (Fin s.k)
  group : Fin s.k → B
  rate : Fin s.k → ℝ
  margin : ℝ
  reserve : ℝ
  margin_pos : 0 < margin
  unit : margin ≤ 1
  fits : margin ≤ reserve
  funded : Rounding.stageScale (Schedule.populationScale b s.k) (Schedule.quarter b) ≤ margin ∨ 3/4 ≤ reserve
  fine : Schedule.lambda b s.k ^ 30 ≤ margin
  nonnegative : ∀ j, 0 ≤ rate j
  sum_rate : (∑ j,rate j) = 1-reserve
  feasible : Matching.Feasible s.graph M
  near : ∀ i, 0 < total i s.bank → ∀ j, s.graph i (M j) → group i = group j →
    s.fixedAmount i (M j) + rate j ≤ s.fixedAmount i (M i) + rate i + Stage.tolerance s.k*margin
  apart : ∀ i, 0 < total i s.bank → ∀ j, s.graph i (M j) → group i ≠ group j →
    s.fixedAmount i (M j) + rate j + 4*margin ≤ s.fixedAmount i (M i) + rate i
  frozen : ∀ i, ¬ 0 < total i s.bank → ∀ j, s.graph i (M j) → total i (s.fixed (M j)) ≤ total i (s.fixed (M i))

namespace WholePlan
variable {s : Market n} (z : WholePlan s b B)

abbrev fixed := fun j => s.fixed (z.M j)
abbrev edge := fun i j => s.graph i (z.M j)

def call : MixedCall s.k s.bank.length b B := by
  let D := bankAtom s
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  have norm (i : Fin (positiveSet D).card) (j : Fin s.k) :
      value (localBank D) (fun _ => z.rate) (fun l => normalizedFixed D (fixedTable z.fixed) (rowName D l)) i j =
        s.fixedAmount (rowName D i) (z.M j) + z.rate j := by
    rw [local_value]
    change (total (rowName D i) (s.fixed (z.M j)) + ∑ a, z.rate j * (D a).mass (rowName D i)) /
      rawBank D (rowName D i) = _
    rw [←Finset.mul_sum,show (∑ a,(D a).mass (rowName D i)) = rawBank D (rowName D i) from rfl,
      raw_bankAtom,add_div,mul_div_cancel_right₀]
    · rfl
    · exact ((bankAtom_names s _).mp (by rw [names_exact]; exact rowName_mem D i)).ne'
  have rows := prepare (rowName D) z.group z.edge (localBank D) (normalizedFixed D (fixedTable z.fixed))
    (fun _ => z.rate) z.reserve z.margin (Schedule.populationScale b s.k) (Schedule.bounds b s.k s.positive).2.2.1
    z.margin_pos z.fits (local_normalized D) (fun _ => z.nonnegative) (fun _ => z.sum_rate) z.feasible
    (fun i j e same => by rw [norm,norm]; exact z.near _ ((raw_bankAtom s _) ▸ (rowUnits D).positive i) j e same)
    (fun i j e diff => by rw [norm,norm]; exact z.apart _ ((raw_bankAtom s _) ▸ (rowUnits D).positive i) j e diff)
    (fun i no j e => by rw [normalizedFixed_null D _ no,normalizedFixed_null D _ no]; exact z.frozen i (fun h => no ((bankAtom_names s i).mpr h)) j e)
  exact ⟨D,z.fixed,z.group,z.edge,z.reserve,z.margin,s.positive,z.margin_pos,z.fits,z.funded,Classical.choice rows⟩

end WholePlan

/-- A call which the ordinary RW stage can run immediately. Its bank consists
of the parent's own recorded cells in their original order. -/
structure WholeTicket (s : Market n) (order : Option (Instruction s.k)) (b : ℕ) (B : Type) [DecidableEq B] where
  plan : WholePlan s b B
  atoms : 0 < s.bank.length
  buyers : 0 < (positiveSet (bankAtom s)).card
  separates : ∃ i j, groupCode (rowName (bankAtom s)) plan.group i ≠ groupCode (rowName (bankAtom s)) plan.group j
  incoming : (⟨s,order⟩ : Node n).debt ≤ decrease s.k plan.call.data.size

theorem bank_active {s : Market n} (existsBuyer : ∃ i, 0 < total i s.bank) :
    0 < s.bank.length ∧ 0 < (positiveSet (bankAtom s)).card := by
  obtain ⟨i,h⟩ := existsBuyer
  constructor
  · apply List.length_pos_iff.mpr
    intro nil; simp [nil,total] at h
  · exact card_pos.mpr ⟨i,by simp [positiveSet,raw_bankAtom,h]⟩

end
end Cake.SingleLog.Markets
