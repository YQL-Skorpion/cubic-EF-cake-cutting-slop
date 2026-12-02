import Cake.Cubic.CompactEqualizer
import Cake.Cubic.DrainCouponContinuation

/-! Borel replay of actual reference buffer and transfer proposals. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {I X : Type*} [MeasurableSpace X] {n : ℕ}

instance : MeasurableSpace (BufferSplit n) :=
  MeasurableSpace.comap (fun b : BufferSplit n => (b.buffer,b.kept)) inferInstance

theorem measurable_bufferSplit_buffer : Measurable (BufferSplit.buffer : BufferSplit n → List (Cell n)) :=
  measurable_fst.comp (comap_measurable _)

theorem measurable_bufferSplit_kept : Measurable (BufferSplit.kept : BufferSplit n → List (Cell n)) :=
  measurable_snd.comp (comap_measurable _)

theorem measurable_bufferSplit_mk {A : Type*} [MeasurableSpace A]
    {buffer kept : A → List (Cell n)} (first : Measurable buffer) (second : Measurable kept) :
    Measurable (fun x => BufferSplit.mk (buffer x) (kept x)) :=
  measurable_comap_iff.mpr (first.prodMk second)

theorem borel_bufferProposals (ref : Fin n) {chart : X → List (Cell n)} (hc : Measurable chart)
    {amount : X → ℝ} (ha : Measurable amount) {test : X → ArcPieces n → Bool}
    (ht : Measurable (fun z : X × ArcPieces n => test z.1 z.2)) {m : ℕ}
    {seed : X → Fin m → UnitPoint} (hs : ∀ j, Measurable (fun x => seed x j)) :
    BorelFamily (fun x => bufferProposals ref (chart x) (amount x) (test x) (List.ofFn (seed x))) := by
  induction m with
  | zero =>
    exact BorelFamily.ret (measurable_const (a := (none : Option (BufferSplit n))))
  | succ m ih =>
    have arc : BorelFamily (fun x => circularChartCut ref ((seed x 0).val * total ref (chart x))
        (amount x) (chart x)) :=
      (borel_seededCircularChartCut ref).comp (hc.prodMk ((hs 0).prodMk ha))
    have done : BorelFamily (fun p : X × ArcPieces n =>
        Dialogue.ret (ι := Fin n) (some (BufferSplit.mk p.2.arc p.2.rest))) :=
      BorelFamily.ret (measurable_option_some.comp
        (measurable_bufferSplit_mk (measurable_arc_chart.comp measurable_snd)
          (measurable_arc_rest.comp measurable_snd)))
    have rest := (ih (fun j => hs j.succ)).comp (measurable_fst : Measurable (Prod.fst : X × ArcPieces n → X))
    let passing : Set (X × ArcPieces n) := {z | test z.1 z.2 = true}
    letI : DecidablePred (· ∈ passing) := fun z => instDecidableEqBool (test z.1 z.2) true
    have decide := BorelFamily.ite (S := passing) (ht (measurableSet_singleton true)) done rest
    simpa only [List.ofFn_succ, bufferProposals] using arc.bind decide

theorem borel_optionalBuffer (ref : Fin n) {chart : X → List (Cell n)} (hc : Measurable chart)
    {amount : X → ℝ} (ha : Measurable amount) {test : X → ArcPieces n → Bool}
    (ht : Measurable (fun z : X × ArcPieces n => test z.1 z.2)) {m : ℕ}
    {seed : X → Fin m → UnitPoint} (hs : ∀ j, Measurable (fun x => seed x j)) :
    BorelFamily (fun x => optionalBuffer ref (chart x) (amount x) (test x) (List.ofFn (seed x))) :=
  BorelFamily.ite (measurableSet_eq_fun ha measurable_const)
    (BorelFamily.ret (measurable_option_some.comp (measurable_bufferSplit_mk measurable_const hc)))
    (borel_bufferProposals ref hc ha ht hs)

theorem measurable_referenceAmount [MeasurableSpace I] (ref : Fin n) (d r : I)
    {target : X → I → ℝ} {bins : X → ReferenceBins I n}
    (ht : Measurable target) (hb : Measurable bins) :
    Measurable (fun x => referenceAmount ref (target x) (bins x) d r) := by
  have mass (i : I) : Measurable (fun x => total ref (bins x i)) :=
    (measurable_chart_total ref).comp ((measurable_pi_apply i).comp hb)
  exact ((mass d).sub ((measurable_pi_apply d).comp ht)).min
    (((measurable_pi_apply r).comp ht).sub (mass r))

theorem borel_referenceProposals [MeasurableSpace I] (ref : Fin n) (d r : I)
    {target : X → I → ℝ} (targetMeas : Measurable target)
    {bins : X → ReferenceBins I n} (binsMeas : Measurable bins)
    {test : X → ArcPieces n → Bool}
    (testMeas : Measurable (fun z : X × ArcPieces n => test z.1 z.2)) {m : ℕ}
    {seed : X → Fin m → UnitPoint} (hs : ∀ j, Measurable (fun x => seed x j)) :
    BorelFamily (fun x => referenceProposals ref (target x) (bins x) d r (test x) (List.ofFn (seed x))) := by
  induction m with
  | zero =>
    exact BorelFamily.ret (measurable_const (a := (none : Option (UnitPoint × ArcPieces n))))
  | succ m ih =>
    have here : BorelFamily (fun x => referenceArc ref (target x) (bins x) d r (seed x 0)) :=
      (borel_seededCircularChartCut ref).comp (((measurable_pi_apply d).comp binsMeas).prodMk
        ((hs 0).prodMk (measurable_referenceAmount ref d r targetMeas binsMeas)))
    have done : BorelFamily (fun p : X × ArcPieces n =>
        Dialogue.ret (ι := Fin n) (some (seed p.1 0,p.2))) :=
      BorelFamily.ret (measurable_option_some.comp (((hs 0).comp measurable_fst).prodMk measurable_snd))
    have rest := (ih (fun j => hs j.succ)).comp (measurable_fst : Measurable (Prod.fst : X × ArcPieces n → X))
    let passing : Set (X × ArcPieces n) := {z | test z.1 z.2 = true}
    letI : DecidablePred (· ∈ passing) := fun z => instDecidableEqBool (test z.1 z.2) true
    have choose := BorelFamily.ite (S := passing) (testMeas (measurableSet_singleton true)) done rest
    simpa only [List.ofFn_succ, referenceProposals] using here.bind choose

end
end Cake.Cubic
