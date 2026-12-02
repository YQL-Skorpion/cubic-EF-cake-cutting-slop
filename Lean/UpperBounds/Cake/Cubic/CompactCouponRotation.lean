import Cake.Cubic.CompactCouponStageMeasurable

/-! The weighted rotating-parent selection and actual two-cut proposal are
Borel functions of the recorded current stock and fresh supplied seed. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set DrainReserve
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ}

private theorem measurable_weightedTag_uncurry {m : ℕ} (default : Fin m) :
    Measurable (fun p : (Fin m → ℝ) × UnitPoint => weightedTag p.1 default p.2) := by
  let X := (Fin m → ℝ) × UnitPoint
  have through (ls : List (Fin m)) : Measurable (fun p : X =>
      selectFirst (fun j u => u ∈ tagInterval p.1 j) (fun j _ => j) (fun _ => default) ls p.2) := by
    induction ls with
    | nil => exact measurable_const
    | cons j ls ih =>
      have lo : Measurable (fun p : X => tagLower p.1 j) :=
        Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).comp measurable_fst)
      have hi : Measurable (fun p : X => tagUpper p.1 j) :=
        Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).comp measurable_fst)
      have uMeas : Measurable (fun p : X => p.2.val) := measurable_subtype_coe.comp measurable_snd
      have tag : MeasurableSet {p : X | p.2 ∈ tagInterval p.1 j} :=
        (measurableSet_lt lo uMeas).inter (measurableSet_le uMeas hi)
      exact Measurable.ite tag measurable_const ih
  exact through Finset.univ.toList

private theorem weightedTag_congr_fin {a b : ℕ} (e : a = b) (left : Fin a → ℝ) (right : Fin b → ℝ)
    (d₁ : Fin a) (d₂ : Fin b) (same : ∀ j, left j = right (Fin.cast e j))
    (default : d₁.val = d₂.val) (point : UnitPoint) :
    (weightedTag left d₁ point).val = (weightedTag right d₂ point).val := by
  subst b
  have eq : left = right := funext same
  rw [eq,Fin.ext default]

def compactRotatedGroups (owner : Fin n) (groups : List (PricedGroup n)) (u : UnitPoint) : List (PricedGroup n) :=
  if positive : 0 < groups.length then
    groups.rotate (weightedTag (compactCycleWeights owner groups) ⟨0,positive⟩ u).val
  else []

set_option maxHeartbeats 1800000 in
theorem measurable_compactRotatedGroups (owner : Fin n) :
    Measurable (fun p : List (PricedGroup n) × UnitPoint => compactRotatedGroups owner p.1 p.2) := by
  apply measurable_from_list_prod
  intro k
  cases k with
  | zero => simpa only [List.ofFn_zero, compactRotatedGroups, List.length_nil, Nat.lt_irrefl, dite_false] using measurable_const
  | succ k =>
    let X := (Fin (k+1) → PricedGroup n) × UnitPoint
    let weight (p : X) (j : Fin (k+1)) := total owner (p.1 j) / total owner (List.ofFn p.1).flatten
    have full : Measurable (fun p : X => total owner (List.ofFn p.1).flatten) :=
      (measurable_chart_total owner).comp (measurable_list_flatten.comp ((measurable_list_ofFn (k+1)).comp measurable_fst))
    have measured : Measurable weight := measurable_pi_lambda _ fun j =>
      ((measurable_chart_total owner).comp ((measurable_pi_apply j).comp measurable_fst)).div full
    let pick (p : X) := weightedTag (weight p) 0 p.2
    have pickMeas : Measurable pick := (measurable_weightedTag_uncurry (0 : Fin (k+1))).comp (measured.prodMk measurable_snd)
    have rotate (j : Fin (k+1)) : Measurable (fun p : X => (List.ofFn p.1).rotate j.val) := by
      have eq (p : X) : (List.ofFn p.1).rotate j.val = List.ofFn (fun i : Fin (k+1) =>
          p.1 ⟨(i.val+j.val) % (k+1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
        apply List.ext_getElem (by simp)
        intro l hl hl'
        simp only [List.getElem_rotate, List.getElem_ofFn, List.length_ofFn]
      simp_rw [eq]
      exact (measurable_list_ofFn (k+1)).comp (measurable_pi_lambda _ fun i =>
        (measurable_pi_apply (⟨(i.val+j.val) % (k+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k+1))).comp measurable_fst)
    have ordered : Measurable (fun p : X => (List.ofFn p.1).rotate (pick p).val) :=
      (measurable_from_prod_countable_right (f := fun z : Fin (k+1) × X => (List.ofFn z.2.1).rotate z.1.val) rotate).comp (pickMeas.prodMk measurable_id)
    convert ordered using 1
    funext p
    unfold compactRotatedGroups
    rw [dif_pos (by simp)]
    congr 1
    change (weightedTag (compactCycleWeights owner (List.ofFn p.1)) _ p.2).val = _
    apply weightedTag_congr_fin (List.length_ofFn (f := p.1))
    · intro j
      simp only [compactCycleWeights, List.get_eq_getElem, List.getElem_ofFn, weight]
      exact congrArg (fun j : Fin (k+1) => total owner (p.1 j) / total owner (List.ofFn p.1).flatten)
        (Fin.ext rfl)
    · rfl

private def compactSelectedCoordinates (out : CompactSelectedCoupon n) :
    (PricedGroup n × PricedGroup n) × SegmentedCoupon n := ((out.firstParent,out.lastParent),out.segment)

instance : MeasurableSpace (CompactSelectedCoupon n) := MeasurableSpace.comap compactSelectedCoordinates inferInstance

theorem measurable_compactSelected_first : Measurable (CompactSelectedCoupon.firstParent : CompactSelectedCoupon n → _) :=
  measurable_fst.fst.comp (comap_measurable compactSelectedCoordinates)

theorem measurable_compactSelected_last : Measurable (CompactSelectedCoupon.lastParent : CompactSelectedCoupon n → _) :=
  measurable_fst.snd.comp (comap_measurable compactSelectedCoordinates)

theorem measurable_compactSelected_segment : Measurable (CompactSelectedCoupon.segment : CompactSelectedCoupon n → _) :=
  measurable_snd.comp (comap_measurable compactSelectedCoordinates)

theorem measurable_compactSelected_mk {X : Type*} [MeasurableSpace X]
    {first last : X → PricedGroup n} {segment : X → SegmentedCoupon n}
    (mf : Measurable first) (ml : Measurable last) (ms : Measurable segment) :
    Measurable (fun x => CompactSelectedCoupon.mk (first x) (last x) (segment x)) :=
  measurable_comap_iff.mpr ((mf.prodMk ml).prodMk ms)

abbrev CompactCycleParams (n : ℕ) := List (PricedGroup n) × (CompactProposalTable n × ((UnitPoint × UnitPoint) × ℝ))

theorem borel_compactCycleProposal (owner : Fin n) (B : ℕ) :
    BorelFamily (fun p : CompactCycleParams n =>
      compactCycleProposal p.2.1.1 owner p.2.1.2 B p.1 p.2.2.1 p.2.2.2) := by
  let P := CompactCycleParams n
  let ring (p : P) := compactRotatedGroups owner p.1 p.2.2.1.1
  have mr : Measurable ring := (measurable_compactRotatedGroups owner).comp
    (measurable_fst.prodMk measurable_snd.snd.fst.fst)
  let first (p : P) := (ring p).headD []
  let rest (p : P) := (ring p).tail
  have mf : Measurable first := (measurable_list_headD []).comp mr
  have ms : Measurable rest := measurable_list_tail.comp mr
  have sweep : BorelFamily (fun p : P =>
      compactCouponProposal p.2.1.1 owner p.2.1.2 B (first p) (rest p) p.2.2.1.2 p.2.2.2) :=
    (borel_compactCouponProposal owner B).comp ((mf.prodMk ms).prodMk
      (measurable_snd.fst.prodMk (measurable_snd.snd.fst.snd.prodMk measurable_snd.snd.snd)))
  let finish (p : P × SegmentedCoupon n) := CompactSelectedCoupon.mk (first p.1)
    ((rest p.1)[p.2.whole.length]?.getD []) p.2
  have last : Measurable (fun p : List (PricedGroup n) × ℕ => p.1[p.2]?.getD []) :=
    measurable_from_prod_countable_left (fun i => measurable_list_getD_fixed [] i)
  have finishMeas : Measurable finish := measurable_compactSelected_mk (mf.comp measurable_fst)
    (last.comp ((ms.comp measurable_fst).prodMk
      (measurable_list_length.comp (measurable_coupon_whole.comp measurable_snd)))) measurable_snd
  let ret := sweep.bind (f := fun p res => Dialogue.ret (res.map fun x => finish (p,x)))
    (BorelFamily.ret (measurable_option_map_with finishMeas))
  let nonempty : Set P := {p | 0 < (ring p).length}
  have gate : MeasurableSet nonempty := (measurable_list_length.comp mr) (measurableSet_Ioi (a := 0))
  have result := BorelFamily.ite (S := nonempty) gate ret (BorelFamily.ret (measurable_const (a := (none : Option (CompactSelectedCoupon n)))))
  convert result using 1
  funext p
  unfold compactCycleProposal
  by_cases pos : 0 < p.1.length
  · rw [dif_pos pos]
    have rr : ring p = p.1.rotate (weightedTag (compactCycleWeights owner p.1) ⟨0,pos⟩ p.2.2.1.1).val := by
      dsimp only [ring,compactRotatedGroups]
      rw [dif_pos pos]
    have live : p ∈ nonempty := by
      change 0 < (ring p).length
      rwa [rr,List.length_rotate]
    rw [if_pos live]
    dsimp only
    rw [← rr]
    cases ringEq : ring p with
    | nil =>
      change 0 < (ring p).length at live
      simp only [ringEq,List.length_nil,Nat.lt_irrefl] at live
    | cons head tail =>
      dsimp only [first,rest,finish]
      rw [ringEq]
      rfl
  · rw [dif_neg pos]
    have dead : p ∉ nonempty := by
      change ¬ 0 < (ring p).length
      dsimp only [ring,compactRotatedGroups]
      rw [dif_neg pos]
      simp
    rw [if_neg dead]

end
end Cake.Cubic
