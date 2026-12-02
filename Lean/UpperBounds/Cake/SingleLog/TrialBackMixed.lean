import Cake.SingleLog.MarketChart
import Cake.SingleLog.MarketDispatch

/-! A divided reserve may have both genuinely positive and genuinely null
buyers. A fractional plan can use surrogate numerical rows for null buyers.
Only its positive-row comparisons enter the live market. Frozen labels
instead keep their genuine open favorites in the undivided physical units. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Stage Rounding Recursion Dialogue
open Cake.SingleLog.Markets Cake.SingleLog.Preparation Cake.SingleLog
open Classical Finset
noncomputable section
variable {n b : ℕ} {C B : Type} [Fintype C] [Nonempty C] [DecidableEq B] {s : Market n}

structure PiecePlan (s : Market n) (b : ℕ) (part : C → Stock s.k) (B : Type) where
  bankNonnegative : ∀ i, 0≤total i s.bank
  live : ∃ i, 0<total i s.bank
  measured : ∀ i, (∑ c,total i (part c))=total i s.bank
  openId : ∀ i, s.graph i i
  table : Fin s.k → Fin s.k → ℝ
  frac : Fin s.k → C → ℝ
  margin : ℝ
  lower : ((1000*(s.k:ℝ))^b)⁻¹ ≤ margin
  seed : Stage.Seed B s.graph table frac (Stage.tolerance s.k) margin
  trueTable : ∀ i, 0<total i s.bank → ∀ j, table i j=s.fixedAmount i j
  trueFrac : ∀ i, 0<total i s.bank → ∀ c, frac i c=total i (part c)/total i s.bank
  frozen : ∀ i, total i s.bank=0 → ∀ j, s.graph i j → total i (s.fixed j)≤total i (s.fixed i)

namespace PiecePlan
variable {part : C → Stock s.k} (p : PiecePlan s b part B)


include p in
theorem amount (i : Fin s.k) : rawBank (Stage.chartAtom part) i=total i s.bank := by
  have sum := Stage.chartAtom_value part i (fun _ => 1)
  simpa only [rawBank,mul_one,p.measured] using sum

include p in
theorem active (i : Fin s.k) : i ∈ positives (rowName (Stage.chartAtom part)) ↔ 0<total i s.bank := by
  rw [names_exact (Stage.chartAtom part),positiveSet,mem_filter,and_iff_right (mem_univ _),p.amount]

include p in
theorem presentNames : 0<(positiveSet (Stage.chartAtom part)).card := by
  apply Finset.card_pos.mpr
  obtain ⟨i,hi⟩ := p.live
  exact ⟨i,names_exact _ ▸ (p.active i).mpr hi⟩

include p in
theorem presentAtoms : 0<Stage.stockLength part := by
  obtain ⟨i,hi⟩ := p.live
  rw [←p.amount] at hi
  by_contra! empty
  have zero : Stage.stockLength part=0 := by omega
  haveI : IsEmpty (Fin (Stage.stockLength part)) := by rw [zero]; infer_instance
  simpa [rawBank] using hi

theorem separated : ∃ i j, groupCode (rowName (Stage.chartAtom part)) p.seed.group i ≠
    groupCode (rowName (Stage.chartAtom part)) p.seed.group j := by
  by_cases positive : ∀ i, 0<total i s.bank
  · obtain ⟨i,j,ne⟩ := p.seed.separates
    exact ⟨i,j,fun eq => ne ((pos_code _ _ ((p.active i).mpr (positive i))).mp eq).2⟩
  · push_neg at positive
    obtain ⟨j,hj⟩ := positive
    obtain ⟨i,hi⟩ := p.live
    exact ⟨i,j,fun eq => hj.not_gt ((p.active j).mp ((pos_code _ _ ((p.active i).mpr hi)).mp eq).1)⟩

theorem margin_pos : 0<p.margin :=
  (inv_pos.mpr (pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr s.positive)) _)).trans_le p.lower

theorem margin_unit : p.margin≤1 := by
  let c : C := Classical.arbitrary C
  have paid := p.seed.total c
  linarith [sum_nonneg (s:=univ) (fun j _ => p.seed.rate0 j c)]

def call : MixedCall s.k (Stage.stockLength part) b B := by
  let D := Stage.chartAtom part
  let name := rowName D
  let rate := fun a j => p.seed.rate j (Stage.addressOf part a).1
  letI : NeZero s.k := ⟨s.positive.ne'⟩
  have pos (i : Fin (positiveSet D).card) : 0<total (name i) s.bank :=
    (p.amount (name i)) ▸ (rowUnits D).positive i
  have realValue (i : Fin (positiveSet D).card) (j : Fin s.k) :
      value (localBank D) rate (fun l => normalizedFixed D (fixedTable s.fixed) (name l)) i j =
        GroupPlan.expected p.table p.seed.rate p.frac (name i) j := by
    rw [local_value]
    change (total (name i) (s.fixed j) + ∑ z, p.seed.rate j (Stage.addressOf part z).1 *
      (D z).mass (name i)) / rawBank D (name i) = _
    unfold GroupPlan.expected
    rw [p.trueTable _ (pos i),p.amount,add_div]
    congr 1
    have sum := Stage.chartAtom_value part (name i) (p.seed.rate j)
    have eq : (∑ z, p.seed.rate j (Stage.addressOf part z).1 * (D z).mass (name i)) =
        ∑ c, total (name i) (part c)*p.seed.rate j c := by
      conv_lhs => arg 2; intro; rw [mul_comm]
      exact sum
    rw [eq,sum_div]
    apply sum_congr rfl; intro c _
    rw [p.trueFrac _ (pos i)]
    ring
  have ready := prepare name p.seed.group s.graph (localBank D) (normalizedFixed D (fixedTable s.fixed))
    rate p.margin p.margin (Schedule.populationScale b s.k) (Schedule.bounds b s.k s.positive).2.2.1
    p.margin_pos le_rfl (local_normalized D) (fun z j => p.seed.rate0 j _)
    (fun z => eq_sub_of_add_eq (p.seed.total (Stage.addressOf part z).1)) p.openId
    (fun i j edge same => by rw [realValue,realValue]; exact p.seed.internal _ _ edge same)
    (fun i j edge diff => by rw [realValue,realValue]; exact p.seed.apart _ _ edge diff)
    (fun i no j edge => by
      rw [normalizedFixed_null _ _ no,normalizedFixed_null _ _ no]
      exact p.frozen i (le_antisymm (le_of_not_gt (fun h => no ((p.active i).mpr h))) (p.bankNonnegative i)) j edge)
  exact ⟨D,s.fixed,p.seed.group,s.graph,p.margin,p.margin,s.positive,p.margin_pos,le_rfl,
    Or.inl (Schedule.ordinary s.positive p.lower).1,Classical.choice ready⟩

def run (p : PiecePlan s b part B) : StageProgram s := by
  letI : NeZero (Stage.stockLength part) := ⟨p.presentAtoms.ne'⟩
  letI : NeZero (positiveSet p.call.bank).card := ⟨p.presentNames.ne'⟩
  exact dispatchSplit (present s (.refl _) (ChartPlan.stock (part:=part))) p.call

theorem checked (f : Program n) (v : Fin n → Valuation) (old : Recorded v s)
    (measure : ∀ c, Sound (s.localValues v) (part c))
    (cover : ∀ x, (∑ c,(atPoint x).cells (part c))=(atPoint x).cells s.bank)
    {ρ : ℝ} {base fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q}
    (path : Completes v p.run o q) : Checks b f v ρ base fee (ordinary s) o q := by
  letI : NeZero (Stage.stockLength part) := ⟨p.presentAtoms.ne'⟩
  letI : NeZero (positiveSet p.call.bank).card := ⟨p.presentNames.ne'⟩
  have geom (x) := (ChartPlan.tiles (part:=part) (atPoint x)).trans (cover x)
  apply present_checks s (.refl _) (ChartPlan.stock (part:=part)) geom none
  exact dispatchSplit_recorded (present s (.refl _) (ChartPlan.stock (part:=part))) p.call none f v
    ⟨fun j => old.fixedSound _,ChartPlan.sound v measure,
      fun x => (present_sheet s (.refl _) _ (atPoint x) (geom x)).trans_le (old.disjoint x)⟩
    rfl rfl rfl p.margin_unit (Schedule.ordinary s.positive p.lower).2 p.separated (Nat.zero_le _) large path

end PiecePlan

def mixedStage (s : Market n) (b : ℕ) (part : C → Stock s.k) (B : Type) [DecidableEq B] : StageProgram s :=
  if found : Nonempty (PiecePlan s b part B) then (Classical.choice found).run else .ret (.retire (ordinary s))

theorem mixedStage_checked (s : Market n) (b : ℕ) (part : C → Stock s.k) (B : Type) [DecidableEq B]
    (found : Nonempty (PiecePlan s b part B)) (f : Program n) (v : Fin n → Valuation) (old : Recorded v s)
    (measure : ∀ c, Sound (s.localValues v) (part c)) (cover : ∀ x, (∑ c,(atPoint x).cells (part c))=(atPoint x).cells s.bank)
    {ρ : ℝ} {base fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q}
    (path : Completes v (mixedStage s b part B) o q) : Checks b f v ρ base fee (ordinary s) o q := by
  rw [mixedStage,dif_pos found] at path
  exact (Classical.choice found).checked f v old measure cover large path

end
end Cake.SingleLog.TrialBack
