import Cake.Cubic.CompactSegmentedBadCover
import Cake.Cubic.CompactRotationCoordinate
import Cake.Cubic.CompactCouponEndpointOnly
import Cake.Cubic.CompactCouponCaps
import Batteries.Tactic.OpenPrivate

/-! Both exact marks of the parent-rotating segmented coupon lie on the
same owner-value circle, including when the physical chart is disconnected. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private uniformUnit_nullPoint from Cake.Cubic.CompactTrialTaggedBadSeeds

variable {n : ℕ} {v : Fin n → Valuation} {h : Fin n}

private theorem parent_position_value (parent : PricedGroup n) (sound : Sound v parent)
    (x : ℝ) (fit : x ∈ Icc (0 : ℝ) (2*(parent.length : ℝ))) :
    chartPrefix (v h) parent x ∈ Icc 0 (total h parent) := by
  let A := virtualChartLayout parent
  rw [chartPrefix_joined]
  have full : (A.joined (v h)).mass 0 A.length = total h parent :=
    (A.joined_total _).trans (virtualChartLayout_total v h parent sound)
  exact ⟨(A.joined (v h)).mass_nonneg .., (mass_monotone (A.joined (v h)) 0 fit.2).trans_eq full⟩

set_option maxHeartbeats 1500000 in
private theorem compactParentGood_of_circle (scale threshold : Fin n → ℝ) (stock : List (PricedGroup n))
    (sound : ∀ g ∈ stock, Sound v g) (positive : ∀ g ∈ stock, 0 < total h g)
    (totalPositive : 0 < total h stock.flatten) {before after : List (PricedGroup n)}
    {parent : PricedGroup n} (order : stock = before ++ parent :: after) {x : ℝ}
    (fit : x ∈ Icc (0 : ℝ) (2*(parent.length : ℝ))) {point : UnitPoint}
    (value : point.val * total h stock.flatten = signedTotal (total h) before + chartPrefix (v h) parent x)
    (good : point ∉ fixedCompactBadSeeds v scale threshold h stock) :
    ∀ i, trueEndpointFeature v parent scale h i true x ≤ threshold i := by
  let i : Fin stock.length := ⟨before.length,by rw [order]; simp⟩
  have pre : stock.take i.val = before := by
    change stock.take before.length = before
    rw [order,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
  have pay : stock.get i = parent := by
    apply Option.some.inj
    simp only [List.get_eq_getElem]
    rw [← List.getElem?_eq_getElem i.isLt]
    change stock[before.length]? = some parent
    rw [order,List.getElem?_append_right (by rfl),Nat.sub_self]
    rfl
  have mem : parent ∈ stock := pay ▸ List.get_mem _ _
  have p := positive parent mem
  let u : UnitPoint := ⟨chartPrefix (v h) parent x / total h parent,
    div_nonneg (parent_position_value parent (sound parent mem) x fit).1 p.le,
    (div_le_one p).mpr (parent_position_value parent (sound parent mem) x fit).2⟩
  have mark : u.val * total h parent = chartPrefix (v h) parent x := div_mul_cancel₀ _ p.ne'
  have pos : point.val = affineDraw (tagLower (compactCycleWeights h stock) i) (compactCycleWeights h stock i) u := by
    apply (mul_right_cancel₀ totalPositive.ne')
    rw [value,affineDraw,add_mul,compactCycle_tagLower_eq h stock i totalPositive,pre]
    unfold compactCycleWeights
    rw [pay]
    have eq : (total h parent / total h stock.flatten) * u.val * total h stock.flatten =
        u.val * total h parent := by field_simp
    rw [eq,mark]
  intro observer
  by_contra! high
  apply good
  refine Set.mem_iUnion.mpr ⟨_,⟨u,?_,pos.symm⟩⟩
  rw [pay]
  refine ⟨x,fit,?_,?_⟩
  · rw [← chartPrefix_joined, (virtualChartLayout parent).joined_total (v h),
      virtualChartLayout_total v h parent (sound parent mem),mark]
  · exact ⟨observer,high⟩

set_option maxHeartbeats 3300000 in
theorem compactCycleProposal_rejection_cover (v : Fin n → Valuation)
    (scale threshold : Fin n → ℝ) (owner : Fin n) (B : ℕ) (stock : List (PricedGroup n)) (target : ℝ)
    (sound : ∀ g ∈ stock, Sound v g) (positive : ∀ g ∈ stock, 0 < total owner g)
    (totalPositive : 0 < total owner stock.flatten) (scalePositive : 0 < scale owner)
    (thresholdNonnegative : ∀ i, 0 ≤ threshold i)
    (fits : ∀ g ∈ stock, total owner g < target / scale owner ∧
      total owner g + target / scale owner ≤ total owner stock.flatten)
    (wholePass : ∀ g ∈ stock, ∀ i, pricedRowValue scale i g - pricedRowValue scale owner g ≤ threshold i)
    {ℓ : ℝ} (ℓPositive : 0 < ℓ) (ℓLower : ∀ g ∈ stock, ℓ ≤ total owner g)
    (enough : target / scale owner + 2*ℓ ≤ B*ℓ) :
    ∃ bad : Set (UnitPoint × UnitPoint), MeasurableSet bad ∧
      (uniformUnit.prod uniformUnit) bad ≤
        2 * (ENNReal.ofReal (total owner stock.flatten))⁻¹ *
          (stock.map fun g => (originalBadContent v scale threshold owner).total (tagWholeParent g)).sum ∧
      ∀ seed, Dialogue.Checked v (fun result => result = none → seed ∈ bad) (2*(n+1))
        (compactCycleProposal scale owner threshold B stock seed target) := by
  let mass := total owner stock.flatten
  let amount := target / scale owner
  have nonempty : 0 < stock.length := by
    cases stock with
    | nil => simp [total] at totalPositive
    | cons g gs => simp
  let fallback : Fin stock.length := ⟨0,nonempty⟩
  let w := compactCycleWeights owner stock
  have nonneg (j : Fin stock.length) : 0 ≤ w j := (div_pos (positive _ (List.get_mem ..)) totalPositive).le
  have normalized : ∑ j, w j = 1 := compactCycleWeights_sum owner stock totalPositive
  let start := weightedUnitStart w fallback nonneg normalized
  have aPos : 0 < amount := (positive _ (List.get_mem stock fallback)).trans (fits _ (List.get_mem stock fallback)).1
  have aFits : amount ≤ mass := by
    have all := (fits _ (List.get_mem stock fallback)).2
    linarith only [all,(positive _ (List.get_mem stock fallback)).le]
  let step : UnitPoint := ⟨amount / mass, div_nonneg aPos.le totalPositive.le, (div_le_one totalPositive).mpr aFits⟩
  let seam : UnitPoint := ⟨1-step.val, sub_nonneg.mpr step.property.2, sub_le_self 1 step.property.1⟩
  let bad₀ := fixedCompactBadSeeds v scale threshold owner stock
  let bad := start ⁻¹' ((bad₀ ∪ circularValueShift step ⁻¹' bad₀) ∪ {seam})
  have law := weightedUnitStart_preserving w fallback nonneg normalized
  obtain ⟨meas,small⟩ := fixedCompactBadSeeds_le v scale threshold owner stock sound positive totalPositive
  have events := (meas.union ((circularValueShift_preserving step).measurable meas)).union (measurableSet_singleton seam)
  refine ⟨bad,law.measurable events,?_,?_⟩
  · change (uniformUnit.prod uniformUnit) (start ⁻¹' ((bad₀ ∪ circularValueShift step ⁻¹' bad₀) ∪ {seam})) ≤ _
    rw [← Measure.map_apply law.measurable events, law.map_eq]
    have ends := (measure_union_le (bad₀ ∪ circularValueShift step ⁻¹' bad₀) {seam}).trans
      (add_le_add (circular_bad_endpoints step meas) le_rfl)
    rw [uniformUnit_nullPoint,add_zero] at ends
    refine ends.trans ?_
    rw [mul_assoc]
    exact mul_le_mul' le_rfl small
  · intro seed
    by_cases failure : seed ∈ bad
    · apply Market.checked_imp (compactCycleProposal_checked v scale owner threshold thresholdNonnegative B stock sound seed target)
      intro _ _ _
      exact failure
    have beginGood : start seed ∉ bad₀ := fun badNow => failure (Or.inl (Or.inl badNow))
    have endGood : circularValueShift step (start seed) ∉ bad₀ := fun badNow => failure (Or.inl (Or.inr badNow))
    have away : (start seed).val * mass + amount ≠ mass := by
      intro eq
      apply failure
      apply Or.inr
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      change (start seed).val = 1 - amount/mass
      calc
        _ = (mass-amount)/mass := (eq_div_iff totalPositive.ne').mpr (by linarith only [eq])
        _ = _ := by rw [sub_div,div_self totalPositive.ne']
    let i := weightedTag w fallback seed.1
    let P := stock.take i.val
    let Q := stock.drop i.val
    have ring : stock.rotate i.val = Q ++ P := List.rotate_eq_drop_append_take i.isLt.le
    have first : Q = stock.get i :: stock.drop (i.val+1) := List.drop_eq_getElem_cons i.isLt
    have firstMem : stock.get i ∈ stock := List.get_mem ..
    have order : stock = P ++ stock.get i :: stock.drop (i.val+1) := by
      calc
        _ = P ++ Q := (List.take_append_drop ..).symm
        _ = _ := congrArg (P ++ ·) first
    let rest := stock.drop (i.val+1) ++ P
    have layout : stock.rotate i.val = stock.get i :: rest := by
      rw [ring,first]
      rfl
    have restMem (g : PricedGroup n) (hg : g ∈ rest) : g ∈ stock :=
      List.mem_rotate.mp (layout.symm ▸ List.mem_cons_of_mem _ hg)
    have totals : total owner ((stock.get i) ++ rest.flatten) = mass := by
      change _ = total owner stock.flatten
      rw [← List.flatten_cons, ← layout,total_flatten_signed,total_flatten_signed]
      exact (((stock.rotate_perm i.val).map (total owner)).sum_eq)
    have startValue : (start seed).val * mass = signedTotal (total owner) P + seed.2.val * total owner (stock.get i) := by
      change (tagLower w i + w i * seed.2.val) * mass = _
      rw [add_mul,compactCycle_tagLower_eq owner stock i totalPositive]
      change _ = _ + seed.2.val * total owner (stock.get i)
      unfold w compactCycleWeights mass
      congr 1
      field_simp
    have resting : signedTotal (total owner) stock = signedTotal (total owner) P + signedTotal (total owner) Q := by
      calc
        _ = signedTotal (total owner) (P++Q) := congrArg (signedTotal (total owner)) (List.take_append_drop ..).symm
        _ = _ := signedTotal_append _ _ _
    have avoidWrap : ∀ z, z = seed.2.val * total owner (stock.get i) + amount → z ≠ signedTotal (total owner) Q := by
      intro z hz hit
      apply away
      rw [startValue]
      change _ = total owner stock.flatten
      rw [total_flatten_signed]
      linarith only [hz,hit,resting]
    have cert := compactCouponProposal_accepts (h := owner) scale threshold (stock.get i) rest seed.2 target
      scalePositive (fits _ firstMem).1 ((fits _ firstMem).2.trans_eq totals.symm) (sound _ firstMem)
      (fun g hg => sound g (restMem g hg)) (fun g hg => wholePass g (restMem g hg)) ℓPositive
      (fun g hg => ℓLower g (restMem g hg)) enough (by
        intro parent x value pos fx route
        rcases route with ⟨rfl,amountHere⟩ | ⟨middle,tail,ordered,bought⟩
        · apply compactParentGood_of_circle scale threshold stock sound positive totalPositive order pos _ beginGood
          rw [fx,amountHere]
          exact startValue
        · have rotated : stock.rotate i.val = (stock.get i :: middle) ++ parent :: tail := by rw [layout,← ordered]; rfl
          have validParent : parent ∈ stock := restMem parent (ordered ▸ List.mem_append_right _ (by simp))
          have read := parent_position_value (h := owner) parent (sound parent validParent) x pos
          have endpoint := rotatedParent_coordinate (total owner) stock (fun g hg => (positive g hg).le) i
            (stock.get i :: middle) tail parent rotated value (fx ▸ read.1) (fx ▸ read.2)
            (avoidWrap _ (by simpa [signedTotal,add_assoc] using bought))
          obtain ⟨oldBefore,oldAfter,whereNow,stored⟩ := endpoint
          apply compactParentGood_of_circle scale threshold stock sound positive totalPositive whereNow pos _ endGood
          rw [fx]
          have eValue : signedTotal (total owner) (stock.get i :: middle) + value =
              seed.2.val * total owner (stock.get i) + amount := by
            simpa only [signedTotal,List.map_cons,List.sum_cons,add_assoc] using bought
          have eAbs : signedTotal (total owner) P +
              (signedTotal (total owner) (stock.get i :: middle) + value) = (start seed).val * mass + amount := by
            rw [eValue,startValue]
            ring
          change signedTotal (total owner) oldBefore + value =
            (if signedTotal (total owner) P + (signedTotal (total owner) (stock.get i :: middle) + value) <
              signedTotal (total owner) stock then _ else _) at stored
          rw [eAbs,← total_flatten_signed owner stock] at stored
          exact (circularValueShift_value (start seed) totalPositive aPos.le aFits).trans stored.symm)
    unfold compactCycleProposal
    rw [dif_pos nonempty]
    change Dialogue.Checked v _ _ (match stock.rotate i.val with
      | [] => .ret none
      | first :: rest => (compactCouponProposal scale owner threshold B first rest seed.2 target).bind
        fun out => .ret (out.map fun a => CompactSelectedCoupon.mk first (rest[a.whole.length]?.getD []) a))
    rw [layout]
    rw [← Nat.add_zero (2*(n+1))]
    apply cert.bind
    intro result pred
    apply Dialogue.Checked.ret
    intro badResult
    cases result with
    | none => simp only [Option.isSome_none, Bool.false_eq_true] at pred
    | some x => simp only [Option.map_some, Option.some_ne_none] at badResult

theorem compactCycleOwner_reject_le {cap : ℕ} (π : ReplyPolicy v) (scale threshold : Fin n → ℝ)
    (owner : Fin n) (B : ℕ) (stock : List (PricedGroup n)) (target : ℝ)
    (sound : ∀ g ∈ stock, Sound v g) (positive : ∀ g ∈ stock, 0 < total owner g)
    (totalPositive : 0 < total owner stock.flatten) (scalePositive : 0 < scale owner)
    (thresholdNonnegative : ∀ i, 0 ≤ threshold i)
    (fits : ∀ g ∈ stock, total owner g < target / scale owner ∧
      total owner g + target / scale owner ≤ total owner stock.flatten)
    (wholePass : ∀ g ∈ stock, ∀ i, pricedRowValue scale i g - pricedRowValue scale owner g ≤ threshold i)
    {ℓ : ℝ} (ℓPositive : 0 < ℓ) (ℓLower : ∀ g ∈ stock, ℓ ≤ total owner g)
    (enough : target / scale owner + 2*ℓ ≤ B*ℓ) :
    tapeLaw {tape | compactCouponOwnerOutput (cap := cap) owner B (stock,((scale,threshold),target)) π tape = none} ≤
      (2 * (ENNReal.ofReal (total owner stock.flatten))⁻¹ *
          (stock.map fun g => (originalBadContent v scale threshold owner).total (tagWholeParent g)).sum)^cap := by
  obtain ⟨bad,meas,upper,cover⟩ := compactCycleProposal_rejection_cover v scale threshold owner B stock target
    sound positive totalPositive scalePositive thresholdNonnegative fits wholePass ℓPositive ℓLower enough
  exact (compactCouponOwner_failure_le π owner B (stock,((scale,threshold),target)) bad meas cover).trans
    (pow_le_pow_left' upper cap)

end
end Cake.Cubic
