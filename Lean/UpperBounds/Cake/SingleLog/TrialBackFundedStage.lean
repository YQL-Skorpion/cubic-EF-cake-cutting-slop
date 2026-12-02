import Cake.SingleLog.TrialBackFundSplit
import Cake.SingleLog.TrialBackFundReturn

/-! Single public continuation for all Proposition 10 outcomes, after the
funded physical witness has been isolated. It parks the selected remainder
permutation, or installs the exchange and pays the supported prices. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Witness Stage Withdrawals TwoTrial CrossRead Matching Exchange Dialogue
open Cake.SingleLog Cake.SingleLog.Markets Cake.SingleLog.Preparation Cake.SingleLog.OrdinaryExchange
open Classical Finset
noncomputable section
variable {n b : ℕ} {P : Type} [Fintype P] [DecidableEq P] {s : Market n}

/-- Column names in this data are the holders of the retained matching. -/
structure Venue (s : Market n) (P : Type) where
  C : Stock s.k
  rest : Fin s.k → Stock s.k
  W : Fin s.k → Stock s.k
  crop : Fin s.k → Outcome s.k
  table : Fin s.k → Fin s.k → ℝ
  owner : P → Fin s.k
  src : P → Stock s.k
  pair : Listed P
  out : Transfer s.k P
  pivot : Fin s.k
  anchor : Fin s.k
  reference : Fin s.k
  observer : Fin s.k
  threshold : ℝ

namespace Venue
variable (x : Venue s P)
abbrev whole := fun i j => total i (x.W j)
abbrev cut := fun i j => total i (x.crop j).left
abbrev bankValue := bank (fun i => total i x.C) x.cut
abbrev free := fun i a => total i (x.src a)/x.bankValue i
abbrev baseline := fun i j => physical x.table x.whole x.cut (.refl _) i j / x.bankValue i -
  parked x.owner x.free (.refl P) i j
abbrev u := (x.threshold/2)/(16*(s.k:ℝ)^2)
abbrev Progress := FundedFinish.ExchangeProgress s.graph x.baseline x.owner x.free
  (fun i => x.out.change i/x.bankValue i) x.pair.left.parent x.pair.right.parent x.u

structure PhysicalInput (v : Fin n → Valuation) : Prop where
  original : Recorded v s
  cs : Sound (s.localValues v) x.C
  restSound : ∀ j, Sound (s.localValues v) (x.rest j)
  srcSound : ∀ a, Sound (s.localValues v) (x.src a)
  boundaries : ∀ j, Boundary (s.localValues v) (x.W j) (x.crop j).position ((x.crop j).left,(x.crop j).right)
  cover : ∀ y, let w := atPoint y
    (∑ j,w.cells (x.rest j))+(∑ j,w.cells (x.W j))+(∑ a,w.cells (x.src a))+w.cells x.C=w.cells s.bank
  paid : ∀ i j, x.table i j=total i (s.fixed j)+total i (x.rest j)+total i (x.W j)+
    total i (parkedStock x.owner x.src (.refl _) j)
  swap : Transferred (s.localValues v) x.src x.reference x.observer x.pair.left x.pair.right x.out

abbrev fixedRest := fun j => x.rest j ++ parkedStock x.owner x.src (.refl _) j
abbrev layout (p : x.Progress) := install s x.C x.rest
  (selected x.owner x.src x.out x.baseline x.bankValue x.pair.left.parent x.pair.right.parent s.graph p) x.crop

def stage [NeZero s.k] (b : ℕ) : StageProgram s :=
  if flat : (∀ i,0<x.bankValue i) ∧ Nonempty x.Progress then
    let p := Classical.choice flat.2
    let paid := (x.layout p).market
    letI : NeZero paid.k := ⟨paid.positive.ne'⟩
    if costs : p.actual=paid.fixedAmount then
      let quote := fundedQuote paid x.baseline x.owner x.free (fun i => x.out.change i/x.bankValue i)
        x.pair.left.parent x.pair.right.parent p costs
      settle paid b (fundedMark paid p.optimum p.prices (x.u/(s.k:ℝ))) x.reference quote
    else .ret (.retire (ordinary s))
  else fundedDivision s x.C x.fixedRest x.crop b

theorem stage_checked [NeZero s.k] (v : Fin n → Valuation) (recorded : x.PhysicalInput v)
    (finished : Finish (s.localValues v) x.table x.whole x.cut (fun i => total i x.C) x.bankValue
      x.pivot x.anchor s.graph x.owner x.src x.pair x.out (1000*(s.k:ℝ)) x.threshold)
    (pivot : 0<x.bankValue x.pivot) (openId : ∀ i,s.graph i i) (elem : Certificates.Elementary s.graph)
    {exp : ℕ} (rate : ((1000*(s.k:ℝ))^exp)⁻¹≤x.threshold) (tiny : x.threshold≤1)
    (fine : exp+17≤b) (splitFine : 100≤b) (f : Program n)
    {fee : ℕ} (large : 512*DivisionData.factor (b:=b)≤fee)
    {o q} (path : Completes v (x.stage b) o q) : Checks b f v (1/2) 2 fee (ordinary s) o q := by
  unfold stage at path
  split at path
  next flat =>
    let p := Classical.choice flat.2
    let paid := (x.layout p).market
    letI : NeZero paid.k := ⟨paid.positive.ne'⟩
    obtain ⟨sounds,tiles,actual⟩ := selected_ok (s.localValues v) x.owner x.src recorded.srcSound
      x.reference x.observer x.pair.left x.pair.right x.out recorded.swap x.baseline x.bankValue s.graph p
    obtain ⟨grants,reserve,points,values,costs⟩ := install_checked s v x.C x.rest x.W _ x.crop x.owner x.src x.table
      p.actual recorded.cs recorded.restSound recorded.srcSound sounds recorded.boundaries recorded.cover tiles recorded.paid actual
    dsimp only at path
    rw [dif_pos costs] at path
    have ok : Recorded v paid := ⟨(x.layout p).fixed_sound v recorded.original.fixedSound grants,reserve,
      fun y => ((x.layout p).sheet _ (points y)).le.trans (recorded.original.disjoint y)⟩
    apply lift_market_step s paid f v rfl (GraphPotential.relabel_le (.refl _) (.refl _) (fun _ _ e => e))
      (fun X => (x.layout p).correct v X points values) (by norm_num)
    apply fundedSettle_checked paid x.baseline x.owner x.free (fun i => x.out.change i/x.bankValue i)
      x.pair.left.parent x.pair.right.parent p costs x.reference f v ok _ elem rate tiny fine large path
    intro i
    exact (deposit_total x.C x.crop i).symm ▸ flat.1 i
  next other =>
    have choice : (∃ (M : Equiv.Perm (Fin s.k)) (β : ℝ), 1/(1000*(s.k:ℝ))^100≤β ∧ 0<β ∧
        Nonempty (Seed Bool s.graph (effective x.table x.whole x.cut (fun i => total i x.C) x.bankValue x.pivot x.anchor M)
          (cellMass (fun i => total i x.C) x.cut x.bankValue x.pivot) ((1/(1000*(s.k:ℝ))^12)/(2*(s.k:ℝ))) β) ∧
        ∀ i j, x.bankValue i=0 → s.graph i j → physical x.table x.whole x.cut M i j≤physical x.table x.whole x.cut M i i) ∨
      ((∃ i,x.bankValue i=0) ∧ (∀ i j,x.bankValue i=0 → s.graph i j → physical x.table x.whole x.cut (.refl _) i j≤physical x.table x.whole x.cut (.refl _) i i) ∧
      ∀ i j,0<x.bankValue i → s.graph i j → physical x.table x.whole x.cut (.refl _) i j / x.bankValue i ≤
        physical x.table x.whole x.cut (.refl _) i i / x.bankValue i + 1/(1000*(s.k:ℝ))^12) := by
      rcases finished with nonflat|nul|⟨positive,p,_⟩
      · exact Or.inl nonflat
      · exact Or.inr nul
      · exact (other ⟨positive,⟨p⟩⟩).elim
    apply fundedDivision_checked s v recorded.original x.C x.fixedRest x.W x.crop x.table x.pivot x.anchor recorded.cs _
      recorded.boundaries _ _ openId splitFine f (by norm_num) large pivot choice path
    · intro j c hc
      exact (List.mem_append.mp hc).elim (recorded.restSound j c) (parked_sound _ _ _ _ recorded.srcSound j c)
    · intro y; let w := atPoint y
      change (∑ j,w.cells (x.rest j++parkedStock x.owner x.src (.refl _) j))+(∑ j,w.cells (x.W j))+w.cells x.C = _
      rw [sum_congr rfl (fun j _ => w.cells_append _ _),sum_add_distrib,parked_sum]
      simpa only [add_assoc,add_left_comm,add_comm] using recorded.cover y
    · intro i j
      rw [recorded.paid]
      change _ = total i (s.fixed j)+total i (x.rest j++parkedStock x.owner x.src (.refl _) j) + total i (x.W j)
      simp only [total,List.map_append,List.sum_append]
      ring

end Venue
end
end Cake.SingleLog.TrialBack
