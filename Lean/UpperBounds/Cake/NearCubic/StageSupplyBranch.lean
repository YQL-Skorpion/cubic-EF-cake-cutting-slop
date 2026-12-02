import Cake.NearCubic.ExchangeScale
import Cake.NearCubic.StagePrecheck
import Cake.NearCubic.Witness

/-! The branch leaving the physical slot supply. When an observed reserve
is too large, reset the allocation and feed the observed part directly to
the measured split plan. Otherwise the exact/coarse/fine supplies, with
normalized reserve cap, are available for the private pricing trials. -/
namespace Cake.NearCubic.Stage
open Slots Physical Dialogue Matching Finset
open scoped BigOperators
open Classical
noncomputable section
variable {n m : ℕ} [NeZero n]

/-- Both choices point to intervals of the virtual chart on the original bank. -/
inductive Alarm (n m : ℕ) where
  | slot (a : Fin (m+1))
  | reserve (x : ℝ) (values : Fin n → ℝ)

def inspect (C : List (Cell n)) (N : ℝ) : SupplyDecision n m → Option (Alarm n m)
  | .discrepancy a => some (.slot a.2)
  | .planned (.exact _) => none
  | .planned (.measured x b _) =>
    if ∃ i, 2*quota C m i/N^1000 < b i then some (.reserve x b) else none

def observed (C : List (Cell n)) (out : List (Slice n)) : Alarm n m → Fin n → ℝ
  | .slot j,i => ((sliceAt out j.val).next i - (sliceAt out j.val).prev i)/total i C
  | .reserve _ b,i => b i/total i C

def chartBounds (out : List (Slice n)) : Alarm n m → ℝ × ℝ
  | .slot j => ((sliceAt out j.val).left,(sliceAt out j.val).right)
  | .reserve x _ => (0,x)

theorem reads_slice {value : Fin n → ℝ → ℝ} {F : Fin n → ℝ} {x prev out}
    (run : Minted value F x prev out) (old : ∀ i, prev i = value i x) :
    ∀ s ∈ out, (∀ i, s.prev i = value i s.left ∧ s.next i = value i s.right) ∧ s.left < s.right := by
  induction run with
  | nil => simp
  | cons lt read _ _ _ _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl|h
    · exact ⟨fun i => ⟨old i,read i⟩,lt⟩
    · exact ih read s h

/-- The indicated alarm has physically correct endpoints and normalized values.
The bounds are `N⁻⁵⁰⁰¹` for a slot and `N⁻¹⁰⁰¹` for a reserve. -/
theorem alarm_witness (v : Fin n → Valuation) (C : List (Cell n)) (s : Sound v C)
    (bank : ∀ i, 0 < total i C) {N : ℝ} (hN : 2 ≤ N) (szN : N = (m+1 : ℕ))
    {out : List (Slice n)} {dec : SupplyDecision n m} {alarm : Alarm n m}
    (ready : PrepareSpec v C m (coarseRate N) (fineRate N) (mintTolerance N) n (20*n) (out,dec))
    (trigger : inspect C N dec = some alarm) :
    let z := observed C out alarm
    let xy := chartBounds out alarm
    xy.1 < xy.2 ∧
    (∀ i, z i = (chartPrefix (v i) C xy.2-chartPrefix (v i) C xy.1)/total i C) ∧
    (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ ∃ i j, 1/N^5001 ≤ z j-z i := by
  have N0 : 0 < N := by linarith
  have unit (i : Fin n) : quota C m i ≤ total i C := by
    apply div_le_self (bank i).le; simp
  cases dec with
  | discrepancy a =>
    simp only [inspect,Option.some.injEq] at trigger; subst alarm
    have state := ready
    obtain ⟨sz,trace,_,_,_⟩ := state
    have mem : sliceAt out a.2.val ∈ out := slot_mem (by rw [sz]; exact a.2.isLt)
    have vals := reads_slice trace (fun i => (prefix_zero (v i) C).symm) _ mem
    refine ⟨vals.2,?_,?_,?_⟩
    · intro i; dsimp [chartBounds,observed]; rw [(vals.1 i).1,(vals.1 i).2]
    · intro i
      obtain ⟨lo,hi⟩ := ((trace.costs _ mem).1 i)
      unfold Slice.cost at lo hi
      refine ⟨div_nonneg (by change 0 ≤ (sliceAt out a.2.val).next i - (sliceAt out a.2.val).prev i; linarith) (bank i).le,?_⟩
      apply (div_le_one (bank i)).mpr; linarith [unit i]
    · obtain ⟨h,hh⟩ := observed_mint_discrepancy v C bank ready
      refine ⟨a.1,h,?_⟩
      change 1/N^5001 ≤ _; apply le_trans _ hh.le
      rw [←szN]; unfold mintTolerance; rw [pow_succ]; exact le_of_eq (by ring)
  | planned result =>
    cases result with
    | exact _ => simp [inspect] at trigger
    | measured x b p =>
      simp only [inspect] at trigger
      split at trigger
      next yes =>
        simp only [Option.some.injEq] at trigger; subst alarm
        have state := ready
        obtain ⟨_,_,_,_,lo,_,reads,_⟩ := state
        obtain ⟨_,mis|normal⟩ := measured_reserve_alternative v C bank hN szN ready
        · obtain ⟨i,j,gap⟩ := mis
          refine ⟨lo,?_,?_,i,j,?_⟩
          · intro i; simp [observed,chartBounds,reads,prefix_zero]
          · intro i; dsimp [observed]; rw [reads]
            exact ⟨div_nonneg (prefix_nonneg ..) (bank i).le,(div_le_one (bank i)).mpr
              (Witness.prefix_le_total v i C s x)⟩
          · apply le_trans _ gap.le
            exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
        · obtain ⟨i,hi⟩ := yes; exact (not_lt_of_ge (normal i)) hi |>.elim
      next => contradiction

/-- A selected original-bank alarm always feeds the common split-plan
interface, using the recorded old matching before provisional placements. -/
theorem alarm_split (v : Fin n → Valuation) (C : List (Cell n)) (s : Sound v C)
    (bank : ∀ i, 0 < total i C) {N : ℝ} (hN : 2 ≤ N) (szN : N = (m+1 : ℕ))
    {out : List (Slice n)} {dec : SupplyDecision n m} {alarm : Alarm n m}
    (ready : PrepareSpec v C m (coarseRate N) (fineRate N) (mintTolerance N) n (20*n) (out,dec))
    (trigger : inspect C N dec = some alarm)
    (G : Fin n → Fin n → Prop) (fixed : Fin n → Fin n → ℝ) (M : Equiv.Perm (Fin n))
    (feasible : Feasible G M) (near : NearFavorite G fixed M (tolerance n)) :
    let z := observed C out alarm
    ∃ O : Equiv.Perm (Fin n), Feasible G O ∧ Nonempty (Seed Bool (fun i j => G i (O j))
      (fun i j => fixed i (O j)) (bitMass z) (tolerance n) ((1/N^5001)/(4*((n:ℝ)+1))/(128*n))) := by
  obtain ⟨_,_,bounds,span⟩ := alarm_witness v C s bank hN szN ready trigger
  have N0 : 0 < N := by linarith
  simpa only [Fintype.card_fin] using
    (original_discrepancy G fixed M feasible (by simpa only [Fintype.card_fin] using near)
      (observed C out alarm) (d := 1/N^5001) (by positivity) bounds span)

/-- No alarm leaves an explicitly usable §4 supply, with a private parent at
each of nine independently indexed layers and each buyer label. -/
theorem no_alarm_stock (v : Fin n → Valuation) (C : List (Cell n))
    {N : ℝ} {out : List (Slice n)} {dec : SupplyDecision n m}
    (size : m+1 = 1000*n)
    (ready : PrepareSpec v C m (coarseRate N) (fineRate N) (mintTolerance N) n (20*n) (out,dec))
    (none : inspect C N dec = none) :
    (∃ D, dec = .planned (.exact D) ∧
      (∃ f : (Fin 9 × Fin n) ↪ Fin m, ∀ a, f a ∉ D) ∧
      ∀ s t, s ∉ D → t ∉ D → ∀ i, stockValues C m out i s = stockValues C m out i t) ∨
    (∃ x b p, dec = .planned (.measured x b p) ∧
      (∃ f : (Fin 9 × Fin n) ↪ Fin m, ∀ a, f a ∉ p.cover ∧ f a ∉ occupied p.pairs) ∧
      (∀ i, b i ≤ 2*quota C m i/N^1000) ∧ Works (diffs (stockValues C m out)) b
        (coarseRate N) (fineRate N) n (20*n) p) := by
  have count : Fintype.card (Fin m)+1 = 1000*n := by simpa using size
  cases dec with
  | discrepancy a => simp [inspect] at none
  | planned choice =>
    cases choice with
    | exact D =>
      have valid := ready.2.2.2.2
      exact Or.inl ⟨D,rfl,exact_layers count D valid.1,valid.2⟩
    | measured x b p =>
      have valid := ready.2.2.2.2.2.2.2.1
      have cap : ∀ i, b i ≤ 2*quota C m i/N^1000 := by
        intro i; by_contra! high
        simp [inspect,show ∃ j, 2*quota C m j/N^1000 < b j from ⟨i,high⟩] at none
      exact Or.inr ⟨x,b,p,rfl,Works.layers valid (NeZero.pos n) count,cap,valid⟩

end
end Cake.NearCubic.Stage
