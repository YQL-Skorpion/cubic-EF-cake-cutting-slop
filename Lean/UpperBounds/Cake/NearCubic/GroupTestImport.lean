import Cake.NearCubic.RefineClasses
import Cake.NearCubic.GroupFrozen

/-! Transporting recorded working-class tests to the retained physical cell
partition, with positive rows named by a subset of the original buyers. -/
namespace Cake.NearCubic.Rounding
noncomputable section
open Finset Classical GroupPlan
open scoped BigOperators
variable {n d : ℕ} {value : Fin n → Fin d → ℝ} {gap : ℝ}

/-- Strict class growth guarantees both sides of a retained test actually
occur. Its midpoint can therefore be used as a fraction between zero and one. -/
theorem GapTest.has_both (t : GapTest value gap) (s : Signature n)
    (growth : (classes s).card < (classes (t.extend s)).card) :
    (∃ i, t.center < value i t.cell) ∧ ∃ i, value i t.cell ≤ t.center := by
  have nonconst (b : Bool) (all : ∀ i, decide (t.center < value i t.cell) = b) : False := by
    have img : classes (t.extend s) = (classes s).image (List.cons b) := by
      simp only [classes,Finset.image_image,Function.comp_def]
      congr 1; funext i; simp [GapTest.extend,all]
    have cap := Finset.card_image_le (f := List.cons b) (s := classes s)
    rw [← img] at cap; omega
  constructor
  · by_contra! no
    exact nonconst false (fun i => by simp [not_lt_of_ge (no i)])
  · by_contra! no
    exact nonconst true (fun i => by simp [no i])

/-- Equality of final row signatures is exactly equality of the initial
signature together with equality of every retained test bit. -/
theorem Tested.same_iff {s e : Signature n} {logs : List (GapTest value gap)}
    (run : Tested value gap s e logs) (i j : Fin n) :
    e i = e j ↔ s i = s j ∧
      ∀ t ∈ logs, (t.center < value i t.cell ↔ t.center < value j t.cell) := by
  induction run with
  | nil => simp
  | cons t grows tail ih =>
    rw [ih]
    simp only [GapTest.extend,List.cons.injEq,List.mem_cons,forall_eq_or_imp,decide_eq_decide]
    tauto

/-- Embed positive row names into the complete buyer set. The physical set
tested earlier may be the union of arbitrarily many cells on the winning chart. -/
theorem GapTest.asPhysical {I C : Type*} [DecidableEq I] [Fintype C]
    (t : GapTest value gap) (s : Signature n) (growth : (classes s).card < (classes (t.extend s)).card)
    (name : Fin n ↪ I) (pos : Finset I) (names : pos = Finset.univ.image name)
    (mass : I → C → ℝ) (part : C → Bool) (physical : ∀ i,
      value i t.cell = ∑ c, mass (name i) c * (if part c then 1 else 0))
    (bounded : ∀ i, 0 ≤ value i t.cell ∧ value i t.cell ≤ 1) :
    ∃ w : Test I C pos, w.part = part ∧ w.mid = t.center ∧
      (∀ i, name i ∈ w.high ↔ t.center < value i t.cell) ∧
      (∀ i ∈ w.high, w.mid + gap ≤ ∑ c, mass i c * w.bit c) ∧
      ∀ i ∈ pos, i ∉ w.high → (∑ c, mass i c * w.bit c) ≤ w.mid-gap := by
  obtain ⟨⟨hi,hhi⟩,⟨lo,hlo⟩⟩ := t.has_both s growth
  let high := (Finset.univ.filter fun i => t.center < value i t.cell).image name
  have sub : high ⊆ pos := by
    rw [names]; exact Finset.image_mono _ (Finset.filter_subset ..)
  let w : Test I C pos := ⟨high,sub,part,t.center,(bounded lo).1.trans hlo,hhi.le.trans (bounded hi).2⟩
  have highI (i : Fin n) : name i ∈ w.high ↔ t.center < value i t.cell := by
    change name i ∈ (Finset.univ.filter _).image name ↔ _
    simp [Finset.mem_image,name.injective.eq_iff]
  refine ⟨w,rfl,rfl,highI,?_,?_⟩
  · intro k h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show k ∈ Finset.univ.image name by rw [←names]; exact sub h)
    change t.center + gap ≤ ∑ c, mass (name i) c * (if part c then 1 else 0)
    rw [←physical]
    have dist := t.separates i
    rw [abs_of_nonneg (sub_nonneg.mpr ((highI i).1 h).le)] at dist; linarith
  · intro k pk h
    rw [names] at pk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp pk
    change (∑ c, mass (name i) c * (if part c then 1 else 0)) ≤ t.center-gap
    rw [←physical]
    have dist := t.separates i
    have side : value i t.cell ≤ t.center := le_of_not_gt (fun hh => h ((highI i).2 hh))
    rw [abs_of_nonpos (sub_nonpos.mpr side)] at dist; linarith

end
end Cake.NearCubic.Rounding
