import Cake.Cubic.DrainTrialPure
import Cake.Cubic.ChartMeasurable

/-! The ordered prefix scans for training stock and for whole-group payments
are jointly Borel in the cached group charts and numerical parameters. -/

namespace Cake.Cubic

open MeasureTheory NearCubic NearCubic.Physical Set
open scoped Classical

noncomputable section

private theorem measurable_prefixLedger {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
    (price : P → X → ℝ) (stop : P → ℝ → X → Prop)
    (ph : Measurable (fun p : P × X => price p.1 p.2))
    (sh : MeasurableSet {p : P × ℝ × X | stop p.1 p.2.1 p.2.2})
    (F : P → ℝ → List X → List X × List X)
    (nil : ∀ p rem, F p rem [] = ([], []))
    (cons : ∀ p rem x xs, F p rem (x :: xs) =
      if stop p rem x then ([], x :: xs) else
        let tail := F p (rem - price p x) xs
        (x :: tail.1, tail.2)) :
    Measurable (fun p : List X × (P × ℝ) => F p.2.1 p.2.2 p.1) := by
  apply measurable_from_list_prod
  intro k
  induction k with
  | zero => simp [List.ofFn_zero, nil]
  | succ k ih =>
    let In := (Fin (k+1) → X) × (P × ℝ)
    let head (p : In) := p.1 0
    let tail (p : In) (i : Fin k) := p.1 i.succ
    have hm : Measurable head := (measurable_pi_apply _).comp measurable_fst
    have tm : Measurable tail := measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_fst
    have pm : Measurable (fun p : In => p.2.1) := measurable_snd.fst
    have rem : Measurable (fun p : In => p.2.2) := measurable_snd.snd
    have next : Measurable (fun p : In => F p.2.1 (p.2.2 - price p.2.1 (head p)) (List.ofFn (tail p))) :=
      ih.comp (tm.prodMk (pm.prodMk (rem.sub (ph.comp (pm.prodMk hm)))))
    have finished : Measurable (fun p : In => (([], List.ofFn p.1) : List X × List X)) :=
      measurable_const.prodMk ((measurable_list_ofFn (k + 1)).comp measurable_fst)
    have cont : Measurable (fun p : In =>
        (head p :: (F p.2.1 (p.2.2 - price p.2.1 (head p)) (List.ofFn (tail p))).1,
          (F p.2.1 (p.2.2 - price p.2.1 (head p)) (List.ofFn (tail p))).2)) :=
      (measurable_list_cons.comp (hm.prodMk next.fst)).prodMk next.snd
    have gate : MeasurableSet {p : In | stop p.2.1 p.2.2 (head p)} :=
      ((pm.prodMk (rem.prodMk hm)) sh)
    convert finished.ite gate cont using 1
    funext p
    rw [List.ofFn_succ, cons]

theorem measurable_reserveWholeGroups {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
    (price : P → X → ℝ) (hp : Measurable (fun p : P × X => price p.1 p.2)) :
    Measurable (fun p : List X × (P × ℝ) => reserveWholeGroups (price p.2.1) p.2.2 p.1) :=
  measurable_prefixLedger price (fun _ rem _ => rem ≤ 0) hp
    (measurableSet_le measurable_snd.fst measurable_const)
    (fun p => reserveWholeGroups (price p)) (fun _ _ => rfl) (fun _ _ _ _ => rfl)

theorem measurable_payWholeGroups {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
    (price : P → X → ℝ) (hp : Measurable (fun p : P × X => price p.1 p.2)) :
    Measurable (fun p : List X × (P × ℝ) => payWholeGroups (price p.2.1) p.2.2 p.1) :=
  measurable_prefixLedger price (fun p rem x => rem < price p x) hp
    (measurableSet_lt measurable_snd.fst (hp.comp (measurable_fst.prodMk measurable_snd.snd)))
    (fun p => payWholeGroups (price p)) (fun _ _ => rfl) (fun p rem x xs => by
      by_cases h : price p x ≤ rem <;> simp [payWholeGroups, h])

theorem measurable_pricedRowValue {n : ℕ} (i : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × PricedGroup n => pricedRowValue p.1 i p.2) :=
  ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_chart_total i).comp measurable_snd)

end

end Cake.Cubic
