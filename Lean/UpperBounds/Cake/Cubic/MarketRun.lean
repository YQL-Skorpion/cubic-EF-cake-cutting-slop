import Cake.Cubic.MarketCap
import Cake.Cubic.MarketEquilibrium

/-! Count legal market-refinement steps, including refinements whose
observed values depend on the previous splits. -/

namespace Cake.Cubic.Market
open scoped BigOperators

noncomputable section
universe u v

structure State (I : Type u) [Fintype I] [Nonempty I] (a : ℝ) where
  Cell : Type v
  cellFintype : Fintype Cell
  cellDecidableEq : DecidableEq Cell
  table : @Table I Cell cellFintype
  clearing : table.Clearing a

attribute [instance] State.cellFintype State.cellDecidableEq

variable {I : Type u} [Fintype I] [Nonempty I] {a : ℝ}

def State.energy (s : State.{u, v} I a) : ℝ := s.table.potential a s.clearing.scale

def State.Capped (s : State.{u, v} I a) : Prop :=
  ∀ p, s.table.price s.clearing.scale p ≤ 4 * a

def State.split (s : State.{u, v} I a) (p : s.Cell) (left : I → ℝ)
    (h₀ : ∀ i, 0 ≤ left i) (h₁ : ∀ i, left i ≤ s.table.raw i p)
    (clear : (s.table.split p left h₀ h₁).Clearing a) : State.{u, v} I a where
  Cell := Option s.Cell
  cellFintype := inferInstance
  cellDecidableEq := inferInstance
  table := s.table.split p left h₀ h₁
  clearing := clear

/-- A run records each oversized cell, its halving owner, the observed
child values, and the new market clearing. -/
inductive SplitRun : State.{u, v} I a → State.{u, v} I a → ℕ → Prop where
  | nil (s : State.{u, v} I a) : SplitRun s s 0
  | split {s t : State.{u, v} I a} {n : ℕ} (prior : SplitRun s t n)
      (p : t.Cell) (owner : I)
      (htight : t.clearing.scale owner * t.table.raw owner p = t.table.price t.clearing.scale p)
      (hprice : 4 * a < t.table.price t.clearing.scale p)
      (left : I → ℝ) (h₀ : ∀ i, 0 ≤ left i) (h₁ : ∀ i, left i ≤ t.table.raw i p)
      (hhalf : left owner = t.table.raw owner p / 2)
      (clear : (t.table.split p left h₀ h₁).Clearing a) :
      SplitRun s (t.split p left h₀ h₁ clear) (n + 1)

namespace SplitRun
variable {s t : State.{u, v} I a} {n : ℕ} (run : SplitRun s t n)
include run

theorem energy_growth (ha : 0 < a) (hbudget : a ≤ budget I) :
    s.energy + (n : ℝ) * (a / 16) ≤ t.energy := by
  induction run with
  | nil => simp
  | split prior p owner htight hprice left h₀ h₁ hhalf clear ih =>
    have h := _root_.Cake.Cubic.Market.Table.split_clearing_gain _ p left h₀ h₁
      ha hbudget _ clear owner htight hhalf hprice
    simp only [State.energy, State.split, Nat.cast_succ] at *
    linarith only [ih, h]

theorem fixed_scale (scale : I → ℝ) (hscale : ∀ i, 0 ≤ scale i) {v₀ : ℝ}
    (hcap : ∀ p, s.table.price scale p ≤ v₀) :
    (∀ p, t.table.price scale p ≤ v₀) ∧
    (∑ p, t.table.price scale p) ≤ (∑ p, s.table.price scale p) + (n : ℝ) * v₀ := by
  induction run with
  | nil => simpa
  | split prior p _ _ _ left h₀ h₁ _ clear ih =>
    have h := _root_.Cake.Cubic.Market.Table.split_fixed_scale_cap _ p left h₀ h₁
      scale hscale ih.1
    refine ⟨h.1, ?_⟩
    refine (h.2.trans (add_le_add_left ih.2 v₀)).trans_eq ?_
    push_cast
    ring

theorem first_epoch_count (ha : 0 < a) (hbudget : a ≤ budget I) :
    (n : ℝ) ≤ 16 * (2 + Real.log (Fintype.card I : ℝ)) / a := by
  have hg := run.energy_growth ha hbudget
  have hpos := s.clearing.potential_nonneg ha
  have htop := t.clearing.potential_upper_bound t.table ha
  unfold State.energy at hg
  apply (le_div_iff₀ ha).2
  linarith only [hg, hpos, htop]

theorem halving_epoch_count (ha : 0 < a) (hbudget : a ≤ budget I)
    {b v₀ : ℝ} (hb : 0 < b) (hv : 0 < v₀) (hva : v₀ ≤ 8 * a)
    (old : s.table.Clearing b) (hcap : ∀ p, s.table.price old.scale p ≤ v₀) :
    (n : ℝ) ≤ (257 + 256 * Real.log 512) / v₀ := by
  have hs := run.fixed_scale old.scale (fun i => (old.scale_pos i).le) hcap
  have hmass := (old.total_price_bounds hb).2
  have hg := run.energy_growth ha hbudget
  exact s.table.halving_epoch_bound t.table ha hb hv hva old s.clearing t.clearing n hs.1
    (hs.2.trans (add_le_add_left hmass _)) hg

end SplitRun

def State.chooseClearing (s : State.{u, v} I a) (b : ℝ) (hb : 0 < b) :
    State.{u, v} I b where
  Cell := s.Cell
  cellFintype := s.cellFintype
  cellDecidableEq := s.cellDecidableEq
  table := s.table
  clearing := (s.table.nonempty_clearing hb).some

/-- A table-level halving provider. In the query model the provider is
implemented by the cut in the tight owner's coordinate and the readings
of the new boundary. -/
def HalvingProvider (I : Type u) [Fintype I] [Nonempty I] (a : ℝ) : Type (max u (v + 1)) :=
  ∀ (s : State.{u, v} I a) (p : s.Cell) (owner : I),
    {left : I → ℝ // (∀ i, 0 ≤ left i) ∧ (∀ i, left i ≤ s.table.raw i p) ∧
      left owner = s.table.raw owner p / 2}

theorem exists_capped_of_run_bound (ha : 0 < a) (s : State.{u, v} I a)
    (halves : HalvingProvider.{u, v} I a) (C : ℝ)
    (hbound : ∀ n t, SplitRun s t n → (n : ℝ) ≤ C) :
    ∃ n t, SplitRun s t n ∧ t.Capped ∧ (n : ℝ) ≤ C := by
  classical
  have extendible (r : ℕ) :
      (∃ n t, SplitRun s t n ∧ t.Capped) ∨ (∃ t, SplitRun s t r) := by
    induction r with
    | zero => exact Or.inr ⟨s, SplitRun.nil s⟩
    | succ r ih =>
      rcases ih with h | ⟨t, ht⟩
      · exact Or.inl h
      · by_cases h : t.Capped
        · exact Or.inl ⟨r, t, ht, h⟩
        · unfold State.Capped at h
          push Not at h
          obtain ⟨p, hp⟩ := h
          obtain ⟨owner, _, htight⟩ := Finset.exists_mem_eq_sup'
            (s := (Finset.univ : Finset I)) Finset.univ_nonempty
            (fun i => t.clearing.scale i * t.table.raw i p)
          obtain ⟨left, h₀, h₁, hhalf⟩ := halves t p owner
          let next := ((t.table.split p left h₀ h₁).nonempty_clearing ha).some
          exact Or.inr ⟨_, SplitRun.split ht p owner htight.symm hp left h₀ h₁ hhalf next⟩
  obtain ⟨r, hr⟩ := exists_nat_gt C
  rcases extendible r with ⟨n, t, ht, hc⟩ | ⟨t, ht⟩
  · exact ⟨n, t, ht, hc, hbound _ _ ht⟩
  · exact ((not_lt_of_ge (hbound _ _ ht)) hr).elim

end
end Cake.Cubic.Market
