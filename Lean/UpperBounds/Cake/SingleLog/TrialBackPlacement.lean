import Cake.SingleLog.TrialBackFunding
import Cake.NearCubic.StageFundedMarket
import Cake.NearCubic.MeasuredTest

/-! Install the funded exchange in an actual market. The unexchanged part
of each paid label, the withdrawal layer, and the movable private parents
are carried separately, so the new deposit is a physical stock and the
normalizing denominator is its measured mass. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Stage Withdrawals TwoTrial Exchange
open Cake.SingleLog.OrdinaryExchange Classical Finset
noncomputable section
variable {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]

def depositStock {k : ℕ} (C : Stock k) (f : Fin k → Outcome k) : Stock k :=
  C ++ (List.ofFn (fun j => (f j).left)).flatten

private theorem flatten_total {k d : ℕ} (i : Fin k) (xs : Fin d → Stock k) :
    total i (List.ofFn xs).flatten = ∑ j, total i (xs j) := by
  have all (L : List (Stock k)) : total i L.flatten = (L.map (total i)).sum := by
    induction L with
    | nil => rfl
    | cons a l ih => simpa [total] using congrArg (total i a + ·) ih
  rw [all,List.map_ofFn,Fin.sum_ofFn]
  rfl

theorem deposit_total {k : ℕ} (C : Stock k) (f : Fin k → Outcome k) (i : Fin k) :
    total i (depositStock C f) = total i C + ∑ j, total i (f j).left := by
  rw [depositStock,show total i (C++(List.ofFn (fun j => (f j).left)).flatten) =
      total i C+total i (List.ofFn (fun j => (f j).left)).flatten by simp [total],flatten_total]

private theorem flatten_sound {k d : ℕ} {v : Fin k → Valuation} {xs : Fin d → Stock k}
    (sound : ∀ j, Sound v (xs j)) : Sound v (List.ofFn xs).flatten := by
  intro a ha
  obtain ⟨l,hl,h⟩ := List.mem_flatten.mp ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
  exact sound j a h

private theorem joined_sound {k : ℕ} {v : Fin k → Valuation} {A B : Stock k}
    (left : Sound v A) (right : Sound v B) : Sound v (A++B) :=
  fun a ha => (List.mem_append.mp ha).elim (left a) (right a)

/-- Select the layout using only the funded table and the physical reply.
The choice of which permutation to park has no valuation parameter. -/
def selected {k : ℕ} (owner : P → Fin k) (src : P → Stock k) (out : Transfer k P)
    (base : Fin k → Fin k → ℝ) (unit : Fin k → ℝ) (a b : P)
    (G : Fin k → Fin k → Prop) {u : ℝ}
    (p : FundedFinish.ExchangeProgress G base owner (fun i t => total i (src t)/unit i)
      (fun i => out.change i/unit i) a b u) : Fin k → Stock k :=
  if h : p.actual = (fun i j => base i j + parked owner (fun i t => total i (src t)/unit i) (.refl P) i j)
  then parkedStock owner src (.refl P)
  else parkedStock owner out.parent (p.physical.resolve_left h).choose

theorem selected_ok {k : ℕ} (v : Fin k → Valuation) (owner : P → Fin k) (src : P → Stock k)
    (sound : ∀ a, Sound v (src a)) (r obs : Fin k) (a b : Witness.Piece P) (out : Transfer k P)
    (swapped : Transferred v src r obs a b out)
    (base : Fin k → Fin k → ℝ) (unit : Fin k → ℝ) (G : Fin k → Fin k → Prop) {u : ℝ}
    (p : FundedFinish.ExchangeProgress G base owner (fun i t => total i (src t)/unit i)
      (fun i => out.change i/unit i) a.parent b.parent u) :
    let grant := selected owner src out base unit a.parent b.parent G p
    (∀ j, Sound v (grant j)) ∧
    (∀ x, (∑ j, (atPoint x).cells (grant j)) = ∑ t, (atPoint x).cells (src t)) ∧
    ∀ i j, p.actual i j = base i j+total i (grant j)/unit i := by
  dsimp only [selected]
  split
  next init =>
    exact ⟨parked_sound _ _ _ _ sound,fun x => parked_sum (atPoint x) _ _ _,
      fun i j => by rw [init,parked_amount v _ _ _ sound]⟩
  next changed =>
    let exist := p.physical.resolve_left changed
    have norm (i t) : total i (out.parent t)/unit i =
        modified (fun i s => total i (src s)/unit i) (fun i => out.change i/unit i) a.parent b.parent i t := by
      rw [swapped.values]; unfold modified; split_ifs <;> ring
    refine ⟨parked_sound _ _ _ _ swapped.sound,fun x => (parked_sum (atPoint x) _ _ _).trans (swapped.tiles x),?_⟩
    intro i j
    apply (congrArg (fun A : Fin k → Fin k → ℝ => A i j) exist.choose_spec).trans
    rw [parked_amount v _ _ _ swapped.sound]
    simp_rw [norm]

def install (s : Market n) (C : Stock s.k) (rest grant : Fin s.k → Stock s.k)
    (f : Fin s.k → Outcome s.k) : Market.Placement s :=
  ⟨fun j => rest j ++ (f j).right ++ grant j,depositStock C f⟩

/-- Conservation, ledger correctness and the actual funded table follow from
the retained paid decomposition before cropping. In particular this forms
the physical placement needed for a subsequent charged payment. -/
theorem install_checked (s : Market n) (v : Fin n → Valuation)
    (C : Stock s.k) (rest W grant : Fin s.k → Stock s.k) (f : Fin s.k → Outcome s.k)
    (owner : P → Fin s.k) (src : P → Stock s.k) (T actual : Fin s.k → Fin s.k → ℝ)
    (bankSound : Sound (s.localValues v) C) (restSound : ∀ j, Sound (s.localValues v) (rest j))
    (srcSound : ∀ a, Sound (s.localValues v) (src a)) (grantSound : ∀ j, Sound (s.localValues v) (grant j))
    (cuts : ∀ j, Boundary (s.localValues v) (W j) (f j).position ((f j).left,(f j).right))
    (cover : ∀ x, let w := atPoint x
      (∑ j, w.cells (rest j))+(∑ j,w.cells (W j))+(∑ a,w.cells (src a))+w.cells C = w.cells s.bank)
    (conserve : ∀ x, (∑ j,(atPoint x).cells (grant j)) = ∑ a,(atPoint x).cells (src a))
    (paid : ∀ i j, T i j=total i (s.fixed j)+total i (rest j)+total i (W j)+total i (parkedStock owner src (.refl P) j))
    (confirmed : ∀ i j,
      let B := fun i => total i C + ∑ j, total i (f j).left
      let norm := physical T (fun i j => total i (W j)) (fun i j => total i (f j).left) (.refl _) i j/B i
      actual i j = norm-parked owner (fun i a => total i (src a)/B i) (.refl P) i j+total i (grant j)/B i) :
    let placed := install s C rest grant f
    (∀ j, Sound (s.localValues v) (placed.grants j)) ∧ Sound (s.localValues v) placed.reserve ∧
    (∀ x, placed.Flow (atPoint x)) ∧ (∀ w, placed.Flow (byValue w)) ∧
    actual=placed.market.fixedAmount := by
  intro placed
  have geom (x) : placed.Flow (atPoint x) := by
    let w := atPoint x
    have boundary (j) := (cuts j).conserves w
    have layer := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => boundary j)
    simp only [sum_add_distrib] at layer
    change (∑ j,w.cells (rest j ++ (f j).right ++ grant j))+w.cells (depositStock C f)=_
    simp only [Content.cells_append,sum_add_distrib,depositStock,w.cells_collect]
    have grants := conserve x
    change (∑ j,w.cells (grant j)) = _ at grants
    rw [grants]
    have budget := cover x
    change (∑ j, w.cells (rest j))+(∑ j,w.cells (W j))+(∑ a,w.cells (src a))+w.cells C = _ at budget
    dsimp only [w] at *
    omega
  refine ⟨fun j => joined_sound (joined_sound (restSound j) (cuts j).2.1) (grantSound j),
    joined_sound bankSound (flatten_sound (fun j => (cuts j).1)),geom,?_,?_⟩
  · intro w
    let all := (List.ofFn placed.grants).flatten ++ placed.reserve
    have eq (x) : (atPoint x).cells all=(atPoint x).cells s.bank := by
      simpa [all,Content.cells_collect,Market.Placement.Flow] using geom x
    simpa [all,Content.cells_collect,Market.Placement.Flow] using same_points_value all s.bank eq w
  · funext i j
    rw [confirmed i j,←parked_amount (s.localValues v) _ _ _ srcSound]
    simp only [physical,Equiv.refl_apply,paid]
    change _ = total i (s.fixed j++(rest j++(f j).right++grant j))/total i (depositStock C f)
    rw [deposit_total]
    have add (A B : Stock s.k) : total i (A++B) = total i A+total i B := by simp [total]
    have part := ((cuts j).2.2.2 i).2
    rw [←part]
    simp only [add,add_div,sub_div]
    ring

end
end Cake.SingleLog.TrialBack
