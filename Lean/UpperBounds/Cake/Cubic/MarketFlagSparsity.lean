import Cake.Cubic.MarketConstraints
import Cake.Cubic.MarketSparse

/-! The finite reconstruction can retain the basic-flow guarantee.
Positive payments are allowed only on flagged edges, and the flags are
fixed across the feasible linear solve. -/

namespace Cake.Cubic.Market
open scoped BigOperators
open Classical

noncomputable section

variable {I P : Type*} [Fintype I] [Nonempty I] [Fintype P]

def Pattern.buyers (flag : Pattern I P) (p : P) : Finset I :=
  Finset.univ.filter fun i => flag.tight i p = true

def Pattern.shared (flag : Pattern I P) : Finset P :=
  Finset.univ.filter fun p => 1 < (flag.buyers p).card

omit [Nonempty I] in
theorem Pattern.shared_le_positiveShared (flag : Pattern I P)
    (cost : P → ℝ) (f : I → P → ℝ)
    (hc : ∀ p, 0 ≤ cost p) (hf : ∀ i p, 0 ≤ f i p)
    (hflag : ∀ i p, flag.tight i p = true ↔ 0 < f i p * cost p) :
    flag.shared.card ≤ positiveShared cost f := by
  classical
  let Pos := {p : P // 0 < cost p}
  let S : Finset Pos := Finset.univ.filter fun p =>
    1 < (Finset.univ.filter fun i => 0 < f i p.val).card
  have hcost (p : flag.shared) : 0 < cost p.val := by
    have hb := (Finset.mem_filter.mp p.property).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (flag.buyers p.val).card)
    have hfpos := (hflag i p.val).mp (Finset.mem_filter.mp hi).2
    by_contra hneg
    have hz : cost p.val = 0 := le_antisymm (le_of_not_gt hneg) (hc p.val)
    simp [hz] at hfpos
  have buyers_eq (p : Pos) : flag.buyers p.val = Finset.univ.filter (fun i => 0 < f i p.val) := by
    ext i
    simp only [Pattern.buyers, Finset.mem_filter, Finset.mem_univ, true_and, hflag]
    constructor
    · intro hp
      by_contra hn
      have he : f i p.val = 0 := le_antisymm (le_of_not_gt hn) (hf i p.val)
      simp [he] at hp
    · intro hp
      exact mul_pos hp p.property
  let lifted (p : flag.shared) : Pos := ⟨p.val, hcost p⟩
  have hLift (p : flag.shared) : lifted p ∈ S := by
    have hb := (Finset.mem_filter.mp p.property).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← buyers_eq]
    exact hb
  let emb (p : flag.shared) : S := ⟨lifted p, hLift p⟩
  have hinj : Function.Injective emb := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun j => j.val.val) h
  simpa only [Fintype.card_coe, positiveShared, S] using Fintype.card_le_of_injective emb hinj

omit [Nonempty I] in
theorem positiveShared_le_flagShared (flag : Pattern I P) (cost : P → ℝ) (f : I → P → ℝ)
    (hflag : ∀ i p, 0 < cost p → 0 < f i p → flag.tight i p = true) :
    positiveShared cost f ≤ flag.shared.card := by
  classical
  let Pos := {p : P // 0 < cost p}
  let S : Finset Pos := Finset.univ.filter fun p =>
    1 < (Finset.univ.filter fun i => 0 < f i p.val).card
  have hLift (p : S) : p.val.val ∈ flag.shared := by
    have hsub : Finset.univ.filter (fun i => 0 < f i p.val.val) ⊆ flag.buyers p.val.val := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflag _ _ p.val.property (Finset.mem_filter.mp hi).2⟩
    have hpos := (Finset.mem_filter.mp p.property).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.trans_le (Finset.card_le_card hsub)⟩
  let emb (p : S) : flag.shared := ⟨p.val.val, hLift p⟩
  have hinj : Function.Injective emb := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : flag.shared => t.val) h
  simpa only [Fintype.card_coe, positiveShared, S] using Fintype.card_le_of_injective emb hinj

theorem Table.clearingFromFeasible_shared (T : Table I P) {a : ℝ} (ha : 0 ≤ a)
    (flag : Pattern I P) (x : Variable I P → ℝ) (hx : ∀ v, 0 ≤ x v)
    (h : constraintMap T.raw flag x = constraintRhs a flag) :
    let E := T.clearingFromFeasible ha flag x hx h
    positiveShared (fun p => charge a (T.price E.scale p)) E.fraction ≤ flag.shared.card := by
  dsimp only
  apply positiveShared_le_flagShared
  intro i p hp hf
  rw [T.clearingFromFeasible_price] at hp
  have hpay : 0 < x (.payment i p) := by
    change 0 < reconstructedFraction a x i p at hf
    unfold reconstructedFraction at hf
    rw [if_pos hp] at hf
    exact (div_pos_iff_of_pos_right hp).mp hf
  have heq := congr_fun h (.support i p)
  simp only [constraintMap_apply, constraintRhs] at heq
  cases hb : flag.tight i p
  · simp only [hb, Bool.false_eq_true, if_false] at heq
    exact (hpay.ne' heq).elim
  · rfl

end
end Cake.Cubic.Market
