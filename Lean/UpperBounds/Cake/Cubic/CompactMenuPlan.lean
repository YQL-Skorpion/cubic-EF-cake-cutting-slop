import Cake.Cubic.CompactMenuNumericBorel

/-! Numeric itinerary and aggregate fields for all compact training centers.
No conjectured valuation or menu validity witness is needed to compute it. -/

namespace Cake.Cubic.CompactMenuNumeric

open Credits MeasureTheory
open scoped Classical
noncomputable section

variable {I G F : Type*} [Fintype I]

abbrev Plan (I G F : Type*) := Finset G × ((I → List (G × F)) × ((I → ℝ) × ((I → I → ℝ) × (ℝ × Finset I))))

def plan (offers : I → G → Finset F) (b : ℝ) (v : MenuTable I F) (rounds : ℕ) :
    List I → Finset G → Plan I G F
  | [], live => (live, (fun _ => [], (fun _ => 0, (fun _ _ => 0, (0, ∅)))))
  | h::cs, live =>
    let offer := offers h
    let middle := DrainMenuSnapshot.iterateRemaining offer h v rounds live
    let after := DrainMenuSnapshot.remaining offer h middle v
    let tail := plan offers b v rounds cs after
    let credits i := ordinaryCredit offer h b v rounds live i + finalCredit offer h b v middle i
    let awards i := ordinaryAwards offer h v rounds live i ++ (finalAward offer h b v middle i).toList
    let utility := finalHeight offer h b v middle
    (tail.1, (fun i => awards i ++ tail.2.1 i,
      (fun i => credits i + tail.2.2.1 i,
        (fun i j => if h = i then learnedThreshold v offer h after j else tail.2.2.2.1 i j,
          (max utility tail.2.2.2.2.1,
            if tail.2.2.2.2.1 ≤ utility then finalHigh offer h b v middle else tail.2.2.2.2.2)))))

private theorem compactTraining_eq (offer : G → Finset F) (h : I) (b : ℝ) (v : MenuTable I F)
    (rounds : ℕ) (live : Finset G) (positive : 0 ≤ b)
    (valid : ∀ i g f, f ∈ offer g → 0 ≤ v i f ∧ v i f ≤ b) :
    let R := CompactTraining.choose v offer h b rounds live positive valid
    let middle := DrainMenuSnapshot.iterateRemaining offer h v rounds live
    let after := DrainMenuSnapshot.remaining offer h middle v
    R.remaining = after ∧
      R.awards = (fun i => ordinaryAwards offer h v rounds live i ++ (finalAward offer h b v middle i).toList) ∧
      R.credits = (fun i => ordinaryCredit offer h b v rounds live i + finalCredit offer h b v middle i) ∧
      R.output.high = finalHigh offer h b v middle ∧ R.final.height = finalHeight offer h b v middle := by
  let K := TrainingRun.choose v offer h b positive valid rounds live
  let middle := DrainMenuSnapshot.iterateRemaining offer h v rounds live
  have mk : K.remaining = middle := DrainMenuSnapshot.iterateRemaining_eq offer h v b positive valid rounds live
  have first := ordinary_eq offer h b v positive valid rounds live
  have last := final_eq offer h b v positive valid K.remaining
  have after := DrainMenuSnapshot.remaining_eq offer h b K.remaining v positive valid
  change (CenterRound.chooseRound v offer h b K.remaining positive valid).remaining = _ ∧ _
  refine ⟨after.trans (congrArg (fun g => DrainMenuSnapshot.remaining offer h g v) mk), ?_, ?_, ?_, ?_⟩
  · funext i
    change K.awards i ++ ((CenterRound.chooseRound v offer h b K.remaining positive valid).chooseFinal.award i).toList = _
    rw [first.2, last.2.2.1]
    exact congrArg (fun stock => ordinaryAwards offer h v rounds live i ++ (finalAward offer h b v stock i).toList) mk
  · funext i
    change K.credits i + (CenterRound.chooseRound v offer h b K.remaining positive valid).chooseFinal.credits i = _
    rw [first.1,last.2.1]
    exact congrArg (fun stock => ordinaryCredit offer h b v rounds live i + finalCredit offer h b v stock i) mk
  · exact last.2.2.2.trans (congrArg (finalHigh offer h b v) mk)
  · exact last.1.trans (congrArg (finalHeight offer h b v) mk)

theorem plan_eq (offers : I → G → Finset F) (b : ℝ) (v : MenuTable I F) (rounds : ℕ)
    (positive : 0 ≤ b) (valid : ∀ h i g f, f ∈ offers h g → 0 ≤ v i f ∧ v i f ≤ b)
    (centers : List I) (live : Finset G) :
    let R := CompactCenters.choose v offers b rounds positive valid centers live
    let data := plan offers b v rounds centers live
    R.remaining = data.1 ∧ R.awards = data.2.1 ∧ R.credits = data.2.2.1 ∧
      (∀ i j, ((R.snapshots.find? fun s => decide (s.center = i)).map (fun s => s.training.threshold j)).getD 0
        = data.2.2.2.1 i j) ∧ R.maxHeight = data.2.2.2.2.1 ∧ R.high = data.2.2.2.2.2 := by
  induction centers generalizing live with
  | nil => exact ⟨rfl,rfl,rfl,fun _ _ => rfl,rfl,rfl⟩
  | cons h cs ih =>
    let C := CompactTraining.choose v (offers h) h b rounds live positive (valid h)
    have head := compactTraining_eq (offers h) h b v rounds live positive (valid h)
    have tail := ih C.remaining
    dsimp only at tail head
    dsimp only [plan,CompactCenters.choose,CompactCenters.remaining,CompactCenters.awards,CompactCenters.credits,
      CompactCenters.snapshots,CompactCenters.maxHeight,CompactCenters.high]
    rw [tail.1,tail.2.1,tail.2.2.1,tail.2.2.2.2.1,tail.2.2.2.2.2]
    rw [head.2.1,head.2.2.1,head.2.2.2.1,head.2.2.2.2,head.1]
    refine ⟨rfl,rfl,rfl,?_,rfl,rfl⟩
    intro i j
    by_cases eq : h = i
    · subst i
      simp only [List.find?_cons, decide_true, if_true, Option.map_some, Option.getD_some]
      change learnedThreshold _ _ _ C.remaining _ = _
      rw [head.1]
    · simp only [List.find?_cons, eq, decide_false, if_false]
      have learned := tail.2.2.2.1 i j
      rw [show C.remaining = _ from head.1] at learned
      exact learned

section Borel

variable [Fintype G] [Fintype F]

local instance planFinsetSpace (A : Type*) : MeasurableSpace (Finset A) := ⊤
local instance planFinsetSingleton (A : Type*) : MeasurableSingletonClass (Finset A) := ⟨fun _ => trivial⟩
local instance planListSpace (A : Type*) : MeasurableSpace (List A) := ⊤
local instance planListSingleton (A : Type*) : MeasurableSingletonClass (List A) := ⟨fun _ => trivial⟩
local instance planOptionSpace (A : Type*) : MeasurableSpace (Option A) := ⊤

omit [Fintype I] [Fintype F] in
private theorem withStock {Y : Type*} [MeasurableSpace Y]
    {live : MenuTable I F → Finset G} (seen : Measurable live)
    {f : Finset G → MenuTable I F → Y} (each : ∀ s, Measurable (f s)) :
    Measurable (fun v => f (live v) v) :=
  (measurable_from_prod_countable_right (f := fun p : Finset G × MenuTable I F => f p.1 p.2) each).comp
    (seen.prodMk measurable_id)

set_option maxHeartbeats 2400000 in
theorem measurable_plan (offers : I → G → Finset F) (b : ℝ) (rounds : ℕ)
    (centers : List I) (live : Finset G) : Measurable (fun v : MenuTable I F => plan offers b v rounds centers live) := by
  induction centers generalizing live with
  | nil => exact measurable_const
  | cons h cs ih =>
    let offer := offers h
    let middle (v : MenuTable I F) := DrainMenuSnapshot.iterateRemaining offer h v rounds live
    let after (v : MenuTable I F) := DrainMenuSnapshot.remaining offer h (middle v) v
    let tail (v : MenuTable I F) := plan offers b v rounds cs (after v)
    have middleM : Measurable middle := DrainMenuSnapshot.measurable_iterateRemaining
      (measurable_const (a := offer)) measurable_id h rounds (measurable_const (a := live))
    have afterM : Measurable after := withStock middleM (DrainMenuSnapshot.measurable_remaining offer h)
    have tailM : Measurable tail := withStock afterM ih
    have credit (i : I) : Measurable (fun v : MenuTable I F => ordinaryCredit offer h b v rounds live i +
        finalCredit offer h b v (middle v) i + (tail v).2.2.1 i) :=
      ((measurable_ordinaryCredit offer h b rounds live i).add
        (withStock middleM (fun s => measurable_finalCredit offer h b s i))).add
          ((measurable_pi_apply i).comp tailM.snd.snd.fst)
    have award (i : I) : Measurable (fun v : MenuTable I F => (ordinaryAwards offer h v rounds live i ++
        (finalAward offer h b v (middle v) i).toList) ++ (tail v).2.1 i) := by
      let append (p : List (G × F) × (Option (G × F) × List (G × F))) := (p.1 ++ p.2.1.toList) ++ p.2.2
      exact (measurable_of_countable append).comp ((measurable_ordinaryAwards offer h rounds live i).prodMk
        ((withStock middleM (fun s => measurable_finalAward offer h b s i)).prodMk
          ((measurable_pi_apply i).comp tailM.snd.fst)))
    have th (i j : I) : Measurable (fun v : MenuTable I F =>
        if h = i then learnedThreshold v offer h (after v) j else (tail v).2.2.2.1 i j) := by
      by_cases e : h = i
      · simpa only [e,if_true, ← show (fun v => DrainMenuSnapshot.iterateRemaining offer h v (rounds+1) live) = after by
          funext v
          rw [DrainMenuSnapshot.iterateRemaining_append]
          rfl] using measurable_menuThreshold offer h rounds live j
      · simpa only [if_neg e,Function.comp_def] using (measurable_pi_apply j).comp ((measurable_pi_apply i).comp tailM.snd.snd.snd.fst)
    have height : Measurable (fun v : MenuTable I F => finalHeight offer h b v (middle v)) :=
      withStock middleM (measurable_finalHeight offer h b)
    have high : Measurable (fun v : MenuTable I F => if (tail v).2.2.2.2.1 ≤ finalHeight offer h b v (middle v)
        then finalHigh offer h b v (middle v) else (tail v).2.2.2.2.2) :=
      Measurable.ite (measurableSet_le tailM.snd.snd.snd.snd.fst height)
        (withStock middleM (measurable_finalHigh offer h b)) tailM.snd.snd.snd.snd.snd
    exact tailM.fst.prodMk ((measurable_pi_lambda _ award).prodMk ((measurable_pi_lambda _ credit).prodMk
      ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ (th i)).prodMk
        ((height.max tailM.snd.snd.snd.snd.fst).prodMk high))))

end Borel

end
end Cake.Cubic.CompactMenuNumeric
