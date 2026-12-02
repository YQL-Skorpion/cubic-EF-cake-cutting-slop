import Cake.SingleLog.MarketRun
import Cake.SingleLog.PrescribedDebt

/-! Recover the physical menu's seed in the actual buyer order of the largest
recursive market. All comparisons and both side counts refer to that market. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Stage NearCubic.Physical NearCubic.Rounding Preparation PhysicalSplit
open Finset Classical
noncomputable section
variable {n a b : ℕ} {s : Market n} {B : Type} [DecidableEq B]

/-- Public data certifying a prescribed continuation on the returned parcels. -/
structure PaidSeed (s : Market n) (b parent charge : ℕ) where
  side : Fin s.k → Bool
  plan : ChildPlan (fun i j => s.graph i (s.incumbent j))
    (fun i j => s.fixedAmount i (s.incumbent j)) side (Stage.tolerance s.k) (Schedule.lambda b parent^15)
  bankPositive : ∀ i, 0 < total i s.bank
  half : parent ≤ 2*s.k
  exactCharge : plan.instruction.charge = charge

private theorem count_comp {m k : ℕ} (e : Fin m ≃ Fin k) (p : Fin k → Prop) [DecidablePred p] :
    (univ.filter (fun i => p (e i))).card = (univ.filter p).card := by
  have h : univ.map e.toEmbedding = univ := by ext i; simp
  exact (show _ = ((univ.map e.toEmbedding).filter p).card by rw [filter_map,card_map]; rfl).trans
    (congrArg (fun S : Finset (Fin k) => (S.filter p).card) h)

theorem returns_paid_seed (x : MixedCall s.k a b B) [NeZero (positiveSet x.bank).card]
    (acc : Attempts.Accepted (positiveSet x.bank).card x.data.Result)
    (stocks : x.fixed = s.fixed) (graph : x.graph = s.graph)
    (covers : x.data.primary.card = x.data.size x.data.largest) (big : s.k < 2*x.data.primary.card)
    (both : ∃ i j, x.data.nextSide acc.value i ≠ x.data.nextSide acc.value j) :
    let p := parcels x (x.decode (.prepared acc))
    Nonempty (PaidSeed (p.division.child x.data.largest) b s.k (x.data.prescribedDecrease acc.value)) := by
  intro p
  let d := x.data
  let r := acc.value
  let g := d.largest
  let m := p.size g
  let c := p.division.child g
  have sz : d.primary.card = m := covers.trans (parcels_size x _ g).symm
  let place (i : Fin d.primary.card) := d.labels (r.placed.baseMatch (d.primaryNames i))
  have inGroup (i) : p.group (place i) = g :=
    (r.placed.groupMatch (d.primaryNames i)).symm.trans (d.primary_home i)
  let idx (i : Fin d.primary.card) : Fin m := Fintype.equivFin (p.Fiber g) ⟨place i,inGroup i⟩
  have lab (i) : p.division.lab g (idx i) = place i := by
    exact congrArg Subtype.val ((Fintype.equivFin (p.Fiber g)).symm_apply_apply _)
  have inj : Function.Injective idx := by
    intro i j eq
    have h := (lab i).symm.trans ((congrArg (p.division.lab g) eq).trans (lab j))
    exact d.primaryNames.injective (r.placed.baseMatch.injective (d.labels.injective h))
  let e : Fin d.primary.card ≃ Fin m := Equiv.ofBijective idx
    ((Fintype.bijective_iff_injective_and_card idx).mpr ⟨inj,by simpa only [Fintype.card_fin] using sz⟩)
  let buyer : Fin m ↪ Fin (positiveSet x.bank).card := e.symm.toEmbedding.trans d.primaryNames
  have labAt (j : Fin m) : p.division.lab g j = d.labels (r.placed.baseMatch (buyer j)) := by
    have h := lab (e.symm j)
    change p.division.lab g (e (e.symm j)) = _ at h
    rw [Equiv.apply_symm_apply] at h
    exact h
  have rowAt (i : Fin m) : p.division.row g i = d.name (buyer i) := by
    apply p.matching.injective
    exact (p.matched g i).trans ((labAt i).trans (x.ready.final_pos _ _).symm)
  have atHome (i : Fin m) : d.home (buyer i) = g := d.primary_home _
  let side := fun i : Fin m => d.nextSide r (e.symm i)
  have split : ∃ i j, side i ≠ side j := by
    obtain ⟨i,j,h⟩ := both
    exact ⟨e i,e j,by simpa only [side,Equiv.symm_apply_apply] using h⟩
  let u := rowUnits x.bank
  let stock := assembleStocks r.pieces d.stock d.labels r.grants
  let full := finalStock r.menu.first r.menu.second r.menu.threshold stock.base stock.left stock.right
    stock.payment r.placed.baseMatch r.placed.extraMatch
  let grant := globalGrants r.menu r.grants d.labels r.placed.baseMatch r.placed.extraMatch
  have original (i : Fin m) (z) : total (d.name (buyer i)) (inOriginal x.bank z) =
      total (buyer i) z * u.amount (buyer i) := restored_positive _ _ _ _
  have bankAt (i : Fin m) : total i c.bank = stock.bankValue (buyer i) (d.home (buyer i)) * u.amount (buyer i) := by
    change total i (Market.restrictStock (p.division.row g) (p.bank g)) = _
    rw [Market.restrict_total,rowAt,atHome]
    exact original i _
  have bankPositive (i : Fin m) : 0 < total i c.bank := by
    rw [bankAt]
    exact mul_pos (r.placed.bankPositive _) (u.positive _)
  have named (i j : Fin m) :
      total (buyer i) (d.stock (p.division.lab g j)) + total (buyer i) (grant (p.division.lab g j)) =
      total (buyer i) (full (buyer j)) := by
    rw [labAt]
    have h := congrArg (total (buyer i)) (positive_bundle r.menu d.stock d.labels r.grants
      r.placed.baseMatch r.placed.extraMatch (buyer j))
    simpa only [grant,full,stock,assembleStocks,total,List.map_append,List.sum_append] using h
  have fixedAt (i j : Fin m) : total i (c.fixed j) = total (buyer i) (full (buyer j))*u.amount (buyer i) := by
    change total i (Market.restrictStock (p.division.row g) (s.fixed (p.division.lab g j) ++ p.grant (p.division.lab g j))) = _
    rw [Market.restrict_total,rowAt,←named,add_mul,←stocks]
    have old : total (d.name (buyer i)) (x.fixed (p.division.lab g j)) =
        total (buyer i) (d.stock (p.division.lab g j)) * u.amount (buyer i) := by
      rw [show total (buyer i) (d.stock (p.division.lab g j)) = _ from local_total x.bank _ _,
        div_mul_cancel₀ _ (u.positive _).ne']
      rfl
    have add := original i (grant (p.division.lab g j))
    change total _ (x.fixed _ ++ inOriginal x.bank (grant _)) = _
    simpa only [total,List.map_append,List.sum_append] using congrArg₂ (· + ·) old add
  have chart (i j : Fin m) : c.fixedAmount i (c.incumbent j) =
      total (buyer i) (full (buyer j)) / stock.bankValue (buyer i) (d.home (buyer i)) := by
    change total i (c.fixed j)/total i c.bank = _
    rw [fixedAt,bankAt,mul_div_mul_right _ _ (u.positive _).ne']
  have edge (i j : Fin m) : c.graph i (c.incumbent j) = d.edge (buyer i) (r.placed.baseMatch (buyer j)) := by
    change s.graph (p.division.row g i) (p.division.lab g j) = _
    rw [rowAt,labAt,←graph]
    rfl
  letI : NeZero m := ⟨(p.division.positive g).ne'⟩
  have mk : m ≤ s.k := by
    have h : d.primary.card ≤ (positiveSet x.bank).card := by simpa using d.primary.card_le_univ
    rw [←sz]; exact h.trans (by simpa using (positiveSet x.bank).card_le_univ)
  have ht : Preparation.tolerance s.k ≤ Stage.tolerance m :=
    GroupPlan.tolerance_mono (by exact_mod_cast p.division.positive g) (by exact_mod_cast mk)
  obtain ⟨seed⟩ := r.placed.childPlan buyer (Stage.tolerance m) ht
    (fun i j => (atHome i).trans (atHome j).symm) split
  have plan : ChildPlan (fun i j => c.graph i (c.incumbent j))
      (fun i j => c.fixedAmount i (c.incumbent j)) side (Stage.tolerance m) (Schedule.lambda b s.k^15) := by
    simp_rw [chart,edge]
    exact seed
  refine ⟨⟨side,plan,bankPositive,by change s.k≤2*m; rw [←sz]; exact big.le,?_⟩⟩
  let chosen := chooseFirst r.menu.first r.menu.second r.menu.threshold
  have count (f : Fin (positiveSet x.bank).card → Prop) [DecidablePred f] :
      (univ.filter (fun i => f (buyer i))).card = (d.primary.filter f).card := by
    rw [show (univ.filter (fun i => f (buyer i))).card =
        (univ.filter (fun j => f (d.primaryNames j))).card from count_comp e.symm (fun j => f (d.primaryNames j))]
    have range : univ.map d.primaryNames = d.primary := by simp [DivisionData.primaryNames]
    calc
      _ = ((univ.map d.primaryNames).filter f).card := by rw [filter_map,card_map]; rfl
      _ = _ := congrArg (fun S : Finset (Fin (positiveSet x.bank).card) => (S.filter f).card) range
  have yes : (univ.filter (fun i => side i=true)).card = (d.primary.filter chosen).card := by
    simpa only [side,DivisionData.nextSide,decide_eq_true_eq,buyer,Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply,chosen] using count chosen
  have no : (univ.filter (fun i => side i=false)).card = (d.primary.filter (fun j => ¬chosen j)).card := by
    simpa only [side,DivisionData.nextSide,decide_eq_false_iff_not,buyer,Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply,chosen] using count (fun j => ¬chosen j)
  change m^3-((univ.filter (fun i => side i=true)).card^3+(univ.filter (fun i => side i=false)).card^3) = _
  rw [yes,no,←sz]
  have part : (d.primary.filter chosen).card + (d.primary.filter (fun j => ¬chosen j)).card = d.primary.card := card_filter_add_card_filter_not ..
  conv_lhs => rw [←part]
  rfl

end
end Cake.SingleLog.Markets
