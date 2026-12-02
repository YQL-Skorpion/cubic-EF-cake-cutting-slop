import Cake.NearCubic.FrozenTests

/-! Feasibility of the concrete numerical request of the restart builder. The
labels retain their actual earlier stock and rates under the new matching.
Every class key has one bank and inactive bank slots have zero planned rate. -/
namespace Cake.NearCubic.Rounding
noncomputable section
open Classical Finset Physical GroupPlan
open scoped BigOperators
variable {n k d : ℕ} [NeZero n] [NeZero k] {B : Type*}

private def revalue {pos : Finset (Fin k)} {group : Fin k → B} {G : Fin k → Fin k → Prop}
    {old new : Fin k → Fin k → ℝ} {E β α : ℝ} (p : GroupPlan.Prepared pos group G old E β α)
    (same : new = old) : GroupPlan.Prepared pos group G new E β α where
  matching := p.matching
  price := p.price
  openMatch := p.openMatch
  groupMatch := p.groupMatch
  posMatch := p.posMatch
  frozen := p.frozen
  price0 := p.price0
  bill := p.bill
  internal := by rw [same]; exact p.internal
  frozenGap := by rw [same]; exact p.frozenGap
  cross := by rw [same]; exact p.cross

/-- All parent inputs are fixed numerical data before the dialogue starts.
Sound reconstructions and a genuine history imply the chosen numerical request
has a feasible point, even if only a subset of the original buyers is positive. -/
theorem split_request_feasible (name : Fin n ↪ Fin k) (group : Fin k → B)
    (G : Fin k → Fin k → Prop) (fixed : Fin k → Fin k → ℝ)
    (D : Fin d → Cell n) (rate : Fin k → Fin d → ℝ) (spare : Fin d → ℝ)
    (v : Fin n → Valuation) (initial sig : Signature n) (log : List (PhysicalTest n)) (b l : ℕ)
    (init : ∀ i j, initial i=initial j ↔ group (name i)=group (name j))
    (hist : TestHistory v (gapSize b l) initial sig log) (physical : ValidLogs D log)
    (sound : ∀ a, Sound v [D a]) (one : ∀ i, (∑ a, (D a).mass i)=1)
    (disjoint : ∀ x, (∑ a, (atPoint x).cells [D a]) ≤ 1)
    {E β α : ℝ} (hβ : 0 < β) (alpha : α = β/(8*(k:ℝ))) (reserve : ∀ a, β ≤ spare a)
    (rate0 : ∀ j a, 0 ≤ rate j a) (balanced : ∀ a, (∑ j, rate j a) + spare a = 1)
    (p : GroupPlan.Prepared (positives name) group G
      (expected fixed rate (liftRow name (fun i a => (D a).mass i))) E β α)
    (read : Fin (testCoordinates log).length → Fin n → ℝ)
    (rec : ∀ a, Sound v [expanded D (testCoordinates log) read a]) :
    ∃ P : Plan (addressCount D (testCoordinates log)) (k+k),
      splitRequest name (fun i j => G (name i) (p.matching j)) (fun i j => fixed (name i) (p.matching j))
        β b l sig log (grantTable (expanded D (testCoordinates log) read) P) := by
  let marks := testCoordinates log
  let atoms := expanded D marks read
  let μ := liftRow name (fun i a => (atoms a).mass i)
  let r := fun j a => rate j (locateAtom D marks a).1
  let rem := fun a => spare (locateAtom D marks a).1
  have unit (i) : ∑ a, (atoms a).mass i = 1 := by
    have h := expanded_sum D marks read v sound rec i (fun _ => 1)
    simpa only [mul_one,one] using h
  have pos1 : 0<(positives name).card :=
    Finset.card_pos.mpr ⟨name 0,Finset.mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  have norm (i) (hi : i∈positives name) : ∑ a, μ i a = 1 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    simpa only [μ,liftRow_name] using unit j
  have same : expected fixed r μ = expected fixed rate (liftRow name (fun i a => (D a).mass i)) := by
    funext i j
    by_cases named : ∃ s, name s=i
    · obtain ⟨s,rfl⟩ := named
      simpa only [expected,μ,liftRow_name,r] using
        congrArg (fixed (name s) j + ·) (expanded_sum D marks read v sound rec s (rate j))
    · simp [expected,μ,liftRow,named]
  let p' := revalue p same
  obtain ⟨tests⟩ := compiled_tests name group D v (gap_positive b l).le initial sig init log hist physical
    read disjoint rec unit
  have size := hist.count
  have nk : n ≤ k := by simpa using Fintype.card_le_of_injective name name.injective
  have size' := (classes_le sig).trans nk
  have testCap : Fintype.card (Fin log.length) ≤ Fintype.card (Fin k) := by
    simpa using (show log.length ≤ k from (Nat.le_add_right log.length _).trans (size.trans (by simpa using size')))
  have g1 : gapSize b l ≤ 1 := by unfold gapSize; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨grant,nonneg,total,scores⟩ := frozen_proposal pos1 tests.data group G fixed r rem μ norm
    (fun j a => rate0 _ _) (fun a => balanced _) hβ (gap_positive b l) g1 (by simpa using alpha)
    (fun a => reserve _) p' (bankSlots name sig).card (Finset.card_le_univ _) testCap tests.high tests.low
  have γ0 : 0 ≤ bankRate β k b l := by
    dsimp [bankRate]; have := (gap_positive b l).le; positivity
  apply request_of_grants atoms name sig _ _ β b l unit γ0 grant nonneg
  · intro a; simpa only [bankRate,Fintype.card_fin] using total a
  · intro i j openJ
    have pi : name i∈positives name := mem_image_of_mem _ (mem_univ _)
    have h := scores (name i) pi j openJ
    rw [tests.classes i j] at h
    simpa only [expected,μ,liftRow_name,bankRate,Fintype.card_fin,p',revalue,ne_eq] using h

end
end Cake.NearCubic.Rounding
