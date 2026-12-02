import Cake.NearCubic.ExchangeMeasuredThreshold
import Cake.NearCubic.ProofRules

/-! Selecting the exact, comparable, or fine private stock from the minted
slot values. All choices are functions of the recorded numbers. -/
namespace Cake.NearCubic.Slots
open Physical Dialogue Finset
open Classical
noncomputable section
variable {n : ℕ} {S : Type} [Fintype S] [DecidableEq S]

structure PrivatePlan (S : Type) where
  fine : Bool
  cover : Finset S
  pairs : Finset (S × S)

def Works (d : Fin n → S → S → ℝ) (b : Fin n → ℝ) (q η : ℝ) (k r : ℕ)
    (plan : PrivatePlan S) : Prop :=
  plan.pairs.card = k ∧
  if plan.fine then
    plan.cover.card ≤ 6*r ∧ Pairing (Weak d b q) plan.pairs ∧
      ∀ i s t, s ∉ plan.cover → t ∉ plan.cover → d i s t ≤ η*b i
  else
    plan.cover.card ≤ 2*r ∧ Pairing (Weak d b η) plan.pairs ∧
      Disjoint (occupied plan.pairs) plan.cover ∧
      ∀ i s t, s ∉ plan.cover → t ∉ plan.cover → d i s t ≤ q*b i

def choosePlan (d : Fin n → S → S → ℝ) (b : Fin n → ℝ) (q η : ℝ) (k r : ℕ) : PrivatePlan S :=
  if h : ∃ w, Works d b q η k r w then h.choose else ⟨false,∅,∅⟩

theorem choosePlan_works (d : Fin n → S → S → ℝ) (b : Fin n → ℝ) {q η : ℝ} {k r : ℕ}
    (q0 : 0 ≤ q) (η0 : 0 ≤ η) (nonneg : ∀ i, 0 ≤ b i) (diag : ∀ i s, d i s s = 0)
    (kr : k ≤ r) (boundary : Border d b q r) : Works d b q η k r (choosePlan d b q η k r) := by
  obtain ⟨P,mp⟩ := maximum_exists (Strict d b q)
  obtain ⟨Q,hQ,big⟩ := boundary.1
  have small : P.card < r := by by_contra! h; exact boundary.2 ⟨P,mp.1,h⟩
  have ok : ∃ w, Works d b q η k r w := by
    rcases comparable_or_fine d b q η (fun i => mul_nonneg q0 (nonneg i))
      (fun i => mul_nonneg η0 (nonneg i)) diag kr mp small hQ big with h|h
    · obtain ⟨D,A,cd,sz,pa,dis,diam⟩ := h
      exact ⟨⟨false,D,A⟩,sz,cd,pa,dis,diam⟩
    · obtain ⟨D,A,cd,sz,pa,diam⟩ := h
      exact ⟨⟨true,D,A⟩,sz,cd,pa,diam⟩
  simpa only [choosePlan,dif_pos ok] using ok.choose_spec

def diffs (w : Fin n → S → ℝ) (i : Fin n) (s t : S) : ℝ := |w i s-w i t|

inductive StockResult (n : ℕ) (S : Type) where
  | exact (cover : Finset S)
  | measured (x : ℝ) (b : Fin n → ℝ) (plan : PrivatePlan S)

def selectStock (C : List (Cell n)) (w : Fin n → S → ℝ) (q η : ℝ) (k r : ℕ) :
    Dialogue (Fin n) (StockResult n S) :=
  if Many (fun s t => ∃ i, 0 < diffs w i s t) r then
    (measuredThreshold C (diffs w) q r).bind fun z =>
      .ret (.measured z.1 z.2 (choosePlan (diffs w) z.2 q η k r))
  else
    .ret (.exact (occupied (maximum_exists (fun s t => ∃ i, w i s ≠ w i t)).choose))

def StockSpec (v : Fin n → Valuation) (C : List (Cell n)) (w : Fin n → S → ℝ)
    (q η w₀ : ℝ) (k r : ℕ) : StockResult n S → Prop
  | .exact D => D.card ≤ 2*r ∧ ∀ s t, s ∉ D → t ∉ D → ∀ i, w i s = w i t
  | .measured x b p => 0 < x ∧ x < w₀ ∧ (∀ i, b i = chartPrefix (v i) C x) ∧
    Works (diffs w) b q η k r p ∧ ∃ s t i, 0 < diffs w i s t ∧ diffs w i s t = q*b i

/-- The selection subroutine chooses the actual cover and foreground
matching as well as the prefix readings, directly in its return value. -/
theorem selectStock_checked (v : Fin n → Valuation) (C : List (Cell n)) (hs : Sound v C)
    (w : Fin n → S → ℝ) {q η w₀ : ℝ} (hq : 0 < q) (hη : 0 ≤ η)
    {k r : ℕ} (hr : 0 < r) (kr : k ≤ r)
    (fits : ∀ i s t, 0 < diffs w i s t → diffs w i s t/q < chartPrefix (v i) C w₀ ∧
      diffs w i s t/q ≤ total i C) :
    Checked v (StockSpec v C w q η w₀ k r)
      (2*n*((((targets (diffs w) q).card)^3).log2+1)) (selectStock C w q η k r) := by
  unfold selectStock
  split
  next many =>
    have done := measuredThreshold_checked v C hs (diffs w) hq hr many fits
    simpa using done.bind (fun z => Dialogue.ret (StockResult.measured z.1 z.2
      (choosePlan (diffs w) z.2 q η k r))) (n := 0) (p' := StockSpec v C w q η w₀ k r) (by
      rintro out ⟨lo,lt,reads,border⟩
      apply Checked.ret
      have plan := choosePlan_works (diffs w) out.2 hq.le hη
        (fun i => by rw [reads]; exact prefix_nonneg ..) (by simp [diffs]) kr border
      obtain ⟨P,mp⟩ := maximum_exists (Strict (diffs w) out.2 q)
      obtain ⟨Q,hQ,qs⟩ := border.1
      have less : P.card < r := by by_contra! h; exact border.2 ⟨P,mp.1,h⟩
      exact ⟨lo,lt,reads,plan,boundary_equality mp hQ (less.trans_le qs)⟩)
  next small =>
    let R := fun s t => ∃ i, w i s ≠ w i t
    let P := (maximum_exists R).choose
    have mx : Maximum R P := (maximum_exists R).choose_spec
    have sz : P.card < r := by
      by_contra! large
      apply small
      refine ⟨P,mx.1.mono ?_,large⟩
      rintro s t ⟨i,ne⟩
      exact ⟨i,abs_pos.mpr (sub_ne_zero.mpr ne)⟩
    exact .ret (exact_stock w mx sz)

theorem Works.layers {w : Fin n → S → ℝ} {b : Fin n → ℝ} {q η : ℝ}
    {p : PrivatePlan S} (h : Works (diffs w) b q η n (20*n) p)
    (hn : 0 < n) (size : Fintype.card S+1 = 1000*n) :
    ∃ f : (Fin 9 × Fin n) ↪ S, ∀ a, f a ∉ p.cover ∧ f a ∉ occupied p.pairs := by
  have cover : p.cover.card ≤ 6*(20*n) := by
    obtain ⟨_,ok⟩ := h; split at ok
    · exact ok.1
    · have bound := ok.1; omega
  exact nine_layers hn size _ _ cover h.1

end
end Cake.NearCubic.Slots
