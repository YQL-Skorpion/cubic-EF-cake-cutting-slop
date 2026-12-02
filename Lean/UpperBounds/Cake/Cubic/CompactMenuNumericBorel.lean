import Cake.Cubic.CompactMenuNumeric
import Cake.Cubic.DrainEntryMeasurable
import Batteries.Tactic.OpenPrivate

/-! The compact menu's numeric formulas are measurable, including after
an earlier menu selects a surviving finite set. -/

namespace Cake.Cubic.CompactMenuNumeric

open Credits MeasureTheory Set
open scoped Classical
noncomputable section

open private measurable_learnedThreshold from Cake.Cubic.DrainTrialSnapshot

variable {I G F X : Type*} [Fintype I] [Fintype G] [Fintype F] [MeasurableSpace X]

local instance discreteFinset (A : Type*) : MeasurableSpace (Finset A) := ⊤
local instance finiteSetSingleton (A : Type*) : MeasurableSingletonClass (Finset A) := ⟨fun _ => trivial⟩
local instance discreteList (A : Type*) : MeasurableSpace (List A) := ⊤
local instance listSingleton (A : Type*) : MeasurableSingletonClass (List A) := ⟨fun _ => trivial⟩
local instance discreteOption (A : Type*) : MeasurableSpace (Option A) := ⊤

private theorem dispatch {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {B : Type*} [MeasurableSpace B] {choose : X → A} (meas : Measurable choose)
    {value : A → X → B} (cases : ∀ a, Measurable (value a)) : Measurable (fun x => value (choose x) x) :=
  (measurable_from_prod_countable_right (f := fun p : A × X => value p.1 p.2) cases).comp
    (meas.prodMk measurable_id)

variable (offer : G → Finset F) (center : I) (bound : ℝ)

omit [Fintype F] in
theorem measurable_ordinaryCredit (rounds : ℕ) (live : Finset G) (i : I) :
    Measurable (fun v : MenuTable I F => ordinaryCredit offer center bound v rounds live i) := by
  induction rounds generalizing live with
  | zero => exact measurable_const
  | succ k ih =>
    exact (DrainMenuSnapshot.measurable_credit offer center live bound i).add
      (dispatch (DrainMenuSnapshot.measurable_remaining offer center live) ih)

theorem measurable_ordinaryAwards (rounds : ℕ) (live : Finset G) (i : I) :
    Measurable (fun v : MenuTable I F => ordinaryAwards offer center v rounds live i) := by
  induction rounds generalizing live with
  | zero => exact measurable_const
  | succ k ih =>
    let join (p : Option (G × F) × List (G × F)) := p.1.toList ++ p.2
    exact (measurable_of_countable join).comp
      ((DrainMenuSnapshot.measurable_award offer center live i).prodMk
        (dispatch (DrainMenuSnapshot.measurable_remaining offer center live) ih))

omit [Fintype G] [Fintype F] in
theorem measurable_finalUtility (live : Finset G) : Measurable (fun v : MenuTable I F => finalUtility offer center bound v live) :=
  measurable_pi_lambda _ (fun i => measurable_selectedMenuUtility _ center bound i)

omit [Fintype G] [Fintype F] in
theorem measurable_finalHeight (live : Finset G) : Measurable (fun v : MenuTable I F => finalHeight offer center bound v live) :=
  (measurable_maximumUtility center).comp (measurable_finalUtility offer center bound live)

omit [Fintype G] [Fintype F] in
theorem measurable_finalCut (live : Finset G) : Measurable (fun v : MenuTable I F => finalCut offer center bound v live) :=
  measurable_selectedThreshold.comp ((measurable_finalHeight offer center bound live).prodMk
    (measurable_finalUtility offer center bound live))

omit [Fintype G] [Fintype F] in
theorem measurableSet_finalKeep (live : Finset G) (i : I) :
    MeasurableSet {v : MenuTable I F | finalKeep offer center bound v live i} :=
  measurableSet_lt (measurable_finalCut offer center bound live)
    ((measurable_pi_apply _).comp (measurable_finalUtility offer center bound live))

omit [Fintype G] [Fintype F] in
theorem measurable_finalCredit (live : Finset G) (i : I) :
    Measurable (fun v : MenuTable I F => finalCredit offer center bound v live i) := by
  have raw := DrainMenuSnapshot.measurable_credit offer center live bound i
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_finalHeight offer center bound live))
    (Measurable.ite (measurableSet_finalKeep offer center bound live i)
      (raw.sub (measurable_finalCut offer center bound live)) measurable_const) raw

theorem measurable_finalAward (live : Finset G) (i : I) :
    Measurable (fun v : MenuTable I F => finalAward offer center bound v live i) := by
  have raw := DrainMenuSnapshot.measurable_award offer center live i
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_finalHeight offer center bound live))
    (Measurable.ite (measurableSet_finalKeep offer center bound live i) raw measurable_const) raw

omit [Fintype G] [Fintype F] in
theorem measurable_finalHigh (live : Finset G) :
    Measurable (fun v : MenuTable I F => finalHigh offer center bound v live) := by
  apply measurable_to_countable'
  intro out
  let test (i : I) := {v : MenuTable I F | 0 < finalHeight offer center bound v live ∧ finalKeep offer center bound v live i}
  have eq : (fun v : MenuTable I F => finalHigh offer center bound v live) ⁻¹' {out} =
      ⋂ i, if i ∈ out then test i else (test i)ᶜ := by
    ext v
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Finset.ext_iff,finalHigh,Finset.mem_filter,
      Finset.mem_univ,true_and,Set.mem_iInter]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ out <;> simp [hi,test]
  rw [eq]
  apply MeasurableSet.iInter
  intro i
  have measured : MeasurableSet (test i) := (measurableSet_lt measurable_const
    (measurable_finalHeight offer center bound live)).inter (measurableSet_finalKeep offer center bound live i)
  split
  · exact measured
  · exact measured.compl

theorem measurable_menuThreshold (rounds : ℕ) (live : Finset G) (i : I) :
    Measurable (fun v : MenuTable I F => learnedThreshold v offer center
      (DrainMenuSnapshot.iterateRemaining offer center v (rounds+1) live) i) :=
  dispatch (DrainMenuSnapshot.measurable_iterateRemaining (measurable_const (a := offer)) measurable_id
    center (rounds+1) (measurable_const (a := live))) (fun stock => measurable_learnedThreshold offer center stock i)

end
end Cake.Cubic.CompactMenuNumeric
