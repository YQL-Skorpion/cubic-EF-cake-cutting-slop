import Cake.SingleLog.PreparedDivision
import Cake.SingleLog.PhysicalChild

/-! The paid outcome supplies an actual next call on its largest daughter.
Hereditary precision, the new initial division, and all input chart facts
are derived from the same paid menu. -/
namespace Cake.SingleLog.Preparation.DivisionData
open NearCubic NearCubic.Physical NearCubic.Rounding NearCubic.Stage Finset Classical
open Cake.SingleLog.PhysicalSplit Cake.SingleLog.Balanced
noncomputable section
variable {n k a b : ℕ} {B : Type*} [DecidableEq B] [NeZero n]
variable (d : Preparation.DivisionData n k a b B)

def primaryNames : Fin d.primary.card ↪ Fin n := (d.primary.orderEmbOfFin rfl).toEmbedding

theorem primary_mem (i : Fin d.primary.card) : d.primaryNames i ∈ d.primary :=
  (d.primary.orderIsoOfFin rfl i).2

theorem primary_covers (i : Fin n) (mem : i ∈ d.primary) : ∃ j, d.primaryNames j = i := by
  let x : d.primary := ⟨i,mem⟩
  exact ⟨(d.primary.orderIsoOfFin rfl).symm x,congrArg Subtype.val ((d.primary.orderIsoOfFin rfl).apply_symm_apply x)⟩

theorem primary_home (i : Fin d.primary.card) : d.home (d.primaryNames i) = d.largest :=
  (d.ready.stays _).trans (mem_filter.mp (d.primary_mem i)).2

def nextSide (result : d.Result) (i : Fin d.primary.card) : Bool :=
  decide (chooseFirst result.menu.first result.menu.second result.menu.threshold (d.primaryNames i))

def nextGraph (result : d.Result) (i j : Fin d.primary.card) : Prop :=
  d.edge (d.primaryNames i) (result.placed.baseMatch (d.primaryNames j))

def nextChart (result : d.Result) : ChildCharts n d.primary.card :=
  result.placed.childCharts d.primaryNames d.largest d.primary_home

theorem next_both {sig : Signature n} {v : Fin n → Valuation} {result : d.Result}
    (facts : PaidFacts v d.working d.bank d.primary sig result) :
    ∃ i j, d.nextSide result i ≠ d.nextSide result j := by
  obtain ⟨_,yes,no,_⟩ := facts.bill
  obtain ⟨i,hi⟩ := card_pos.mp yes
  obtain ⟨j,hj⟩ := card_pos.mp no
  obtain ⟨ii,ri⟩ := d.primary_covers i (mem_filter.mp hi).1
  obtain ⟨jj,rj⟩ := d.primary_covers j (mem_filter.mp hj).1
  refine ⟨ii,jj,?_⟩
  simp only [nextSide,ri,rj,decide_eq_true (mem_filter.mp hi).2,decide_eq_false (mem_filter.mp hj).2]
  decide

private theorem next_funding (b k : ℕ) (hk : 0<k) :
    0 < Schedule.lambda b k^15 ∧ Schedule.lambda b k^15 ≤ 3/4 := by
  have pos := Schedule.positive b k hk
  have one : (1:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (2:ℝ) ≤ 1000*k := by linarith
  have tol : Preparation.tolerance k ≤ 1/2 := by
    unfold Preparation.tolerance
    apply one_div_le_one_div_of_le (by norm_num)
    exact kp.trans (by simpa using pow_le_pow_right₀ (show (1:ℝ)≤1000*k by linarith) (show 1≤12 by decide))
  have small := (Schedule.below_tolerance b k hk).trans tol
  have decay : Schedule.lambda b k ^15 ≤ Schedule.lambda b k ^1 :=
    pow_le_pow_of_le_one pos.le (by linarith) (by decide)
  rw [pow_one] at decay
  exact ⟨pow_pos pos _,by linarith⟩

/-- Construct the new prepared division using only the charts and the two
sides of the previous menu. The guards depend entirely on its returned data. -/
def nextData (result : d.Result) (nonempty : 0<d.primary.card)
    (both : ∃ i j, d.nextSide result i ≠ d.nextSide result j) :
    Preparation.DivisionData d.primary.card d.primary.card (d.nextChart result).localBank.length b Bool := by
  letI : NeZero d.primary.card := ⟨nonempty.ne'⟩
  have mk : d.primary.card ≤ k := by
    have m : d.primary.card ≤ n := by simpa using d.primary.card_le_univ
    exact m.trans (by simpa using Fintype.card_le_of_injective d.name d.name.injective)
  have better : Preparation.tolerance k ≤ Preparation.tolerance d.primary.card :=
    GroupPlan.tolerance_mono (by exact_mod_cast nonempty) (by exact_mod_cast mk)
  let child := d.nextChart result
  let P := Schedule.populationScale b d.primary.card
  let β := Schedule.lambda b k^15
  have funding := next_funding b k d.positive
  have plan := result.placed.prepared_child d.primaryNames d.largest d.primary_home both
    better P (Schedule.bounds b _ nonempty).2.2.1 funding.1 funding.2
  let S := Classical.choose plan
  have valid := Classical.choose_spec plan
  exact ⟨positiveNames _, d.nextSide result, d.nextGraph result, child.atom,
    fun j => child.localStock (child.owned j),child.fixed,S,β,nonempty,funding.1,
    funding.2.trans valid.1,.inr valid.1,Classical.choice valid.2⟩

/-- All semantic and scale inputs to a fresh invocation of `divide_spec`
on the named child. The chart units are that child's actual bank units. -/
structure CallReady {m s : ℕ} {K : Type*} [DecidableEq K]
    (z : Preparation.DivisionData m m s b K) (v : Fin m → Valuation) : Prop where
  margin_unit : z.margin ≤ 1
  precision : Schedule.lambda b m^30 ≤ z.margin
  split : ∃ i j, groupCode z.name z.old i ≠ groupCode z.name z.old j
  sound : ∀ i, Sound v [z.bank i]
  norm : ∀ i, (∑ h, (z.bank h).mass i)=1
  distinct : ∀ x, (∑ i, (atPoint x).cells [z.bank i])≤1
  fixedSound : ∀ j, Sound v (z.stock j)
  table : ∀ i j, z.table (z.name i) j=total i (z.stock j)

theorem nextData_ready {v : Fin n → Valuation} {sig : Signature n} {result : d.Result}
    (facts : PaidFacts v d.working d.bank d.primary sig result) (big : k<2*d.primary.card)
    (distinct : ∀ x, (∑ z, (atPoint x).cells [d.bank z]) ≤ 1) :
    let nonempty : 0<d.primary.card := by omega
    let child := d.nextChart result
    CallReady (d.nextData result nonempty (d.next_both facts)) (child.unit.local child.row v) := by
  intro nonempty child
  letI : NeZero d.primary.card := ⟨nonempty.ne'⟩
  have yes := d.next_both facts
  let data := d.nextData result nonempty yes
  have diff : ∃ i j, groupCode (positiveNames _) (d.nextSide result) i ≠
      groupCode (positiveNames _) (d.nextSide result) j := by
    obtain ⟨i,j,h⟩ := yes
    refine ⟨i,j,fun same => h ?_⟩
    exact ((pos_code (positiveNames _) _ (by simp [positives_all] : i ∈ positives (positiveNames _))).mp same).2
  have unit := next_funding b k d.positive
  refine ⟨unit.2.trans (by norm_num),Schedule.inherited nonempty d.positive big.le,diff,
    child.atom_sound v (facts.sound _),child.normalized,child.atom_distinct ?_,
    fun j => child.stock_sound v _ (facts.final_sound (d.primaryNames j)),fun _ _ => rfl⟩
  intro x
  have le := single_le_sum (f:=fun j => (atPoint x).cells (result.pieces j))
    (fun _ _ => Nat.zero_le _) (mem_univ (Mint.groupColor d.largest))
  exact le.trans ((facts.cover x).le.trans (distinct x))

end
end Cake.SingleLog.Preparation.DivisionData
