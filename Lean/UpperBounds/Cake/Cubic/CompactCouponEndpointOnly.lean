import Cake.Cubic.CompactCouponSupply
import Cake.Cubic.CompactCouponStageMeasurable
import Cake.Cubic.DrainTrialEndpointBridge

/-! Once compact preparation supplies its stock and prices, the guarded
segmented coupon can reject only for the two learned endpoint tests. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market Set
open scoped Classical
noncomputable section

variable {n : ℕ} {v : Fin n → Valuation} {h : Fin n}

theorem compactBoundaryTest_of_good (scale threshold : Fin n → ℝ) {C left right : PricedGroup n}
    {x : ℝ} (sound : Sound v C) (boundary : Boundary v C x (left,right))
    (good : ∀ i, trueEndpointFeature v C scale h i true x ≤ threshold i) :
    compactBoundaryTest scale h threshold left right := by
  intro i
  have whole (j : Fin n) : (byValue (v j)).cells C = total j left + total j right :=
    (cells_actual sound j).trans (boundary.2.2.2 j).2.symm
  have recorded (j : Fin n) : chartPrefix (v j) C x = total j left := (boundary.2.2.2 j).1.symm
  simpa only [trueEndpointFeature,whole,recorded] using good i

theorem CompactCouponPass.of_good_boundaries (scale threshold : Fin n → ℝ)
    {first : PricedGroup n} {rest : List (PricedGroup n)} {seed : UnitPoint} {target : ℝ}
    {out : SegmentedCoupon n} (cert : out.Correct v h first rest seed target)
    (sound : Sound v first) (known : ∀ g ∈ rest, Sound v g)
    (whole : ∀ g ∈ rest, ∀ i,
      pricedRowValue scale i g - pricedRowValue scale h g ≤ threshold i)
    {ℓ : ℝ} (ℓPositive : 0 < ℓ) (ℓLower : ∀ g ∈ rest, ℓ ≤ total h g)
    {B : ℕ} (enough : target + 2*ℓ ≤ B*ℓ)
    (goodEndpoints : ∀ (P : PricedGroup n) (x value : ℝ),
      x ∈ Icc 0 (2 * (P.length : ℝ)) → chartPrefix (v h) P x = value →
      ((P = first ∧ value = seed.val * total h first) ∨
        ∃ groups : List (PricedGroup n), groups ++ P :: out.trailing = rest ∧
          total h first + signedTotal (total h) groups + value = seed.val * total h first + target) →
      ∀ i, trueEndpointFeature v P scale h i true x ≤ threshold i) :
    CompactCouponPass scale h threshold B out := by
  obtain ⟨last,a,b,order,ha,hb,start,ending,aPrice,bPrice⟩ := cert.endpoints
  have lastMem : last ∈ rest := order ▸ List.mem_append_right _ (by simp)
  have middleMem (g : PricedGroup n) (hg : g ∈ out.whole) : g ∈ rest :=
    order ▸ List.mem_append_left _ hg
  refine ⟨compactBoundaryTest_of_good scale threshold sound start
    (goodEndpoints first a _ ha aPrice (Or.inl ⟨rfl,rfl⟩)),
    compactBoundaryTest_of_good scale threshold (known last lastMem) ending
      (goodEndpoints last b _ hb rfl (Or.inr ⟨out.whole,order,bPrice⟩)),
    fun i g hg => whole g (middleMem g hg) i,?_⟩
  have sumLower (items : List (PricedGroup n)) (sub : ∀ g ∈ items, g ∈ rest) :
      (items.length : ℝ)*ℓ ≤ total h items.flatten := by
    induction items with
    | nil => simp [total]
    | cons g gs ih =>
      have head := ℓLower g (sub g (by simp))
      have tail := ih (fun g' hg => sub g' (List.mem_cons_of_mem _ hg))
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,List.flatten_cons,total_append]
      linarith only [head,tail]
  have leftNonnegative := total_nonneg v out.startSuffix cert.1.2.1 h
  have endNonnegative := total_nonneg v out.lastPrefix ending.1 h
  have price := cert.faceValue
  simp only [SegmentedCoupon.taken,total_append] at price
  have length : (out.whole.length : ℝ) + 2 ≤ (B : ℝ) :=
    (le_of_mul_le_mul_right (by linarith only [sumLower out.whole middleMem,leftNonnegative,endNonnegative,price,enough]) ℓPositive)
  exact_mod_cast length

set_option maxHeartbeats 1400000 in
theorem compactCouponProposal_accepts (scale threshold : Fin n → ℝ)
    (first : PricedGroup n) (rest : List (PricedGroup n)) (seed : UnitPoint) (target : ℝ)
    (scalePositive : 0 < scale h) (firstBound : total h first < target / scale h)
    (room : total h first + target / scale h ≤ total h (first ++ rest.flatten))
    (sound : Sound v first) (known : ∀ g ∈ rest, Sound v g)
    (whole : ∀ g ∈ rest, ∀ i,
      pricedRowValue scale i g - pricedRowValue scale h g ≤ threshold i)
    {ℓ : ℝ} (ℓPositive : 0 < ℓ) (ℓLower : ∀ g ∈ rest, ℓ ≤ total h g)
    {B : ℕ} (enough : target / scale h + 2*ℓ ≤ B*ℓ)
    (goodEndpoints : ∀ (P : PricedGroup n) (x value : ℝ),
      x ∈ Icc 0 (2 * (P.length : ℝ)) → chartPrefix (v h) P x = value →
      ((P = first ∧ value = seed.val * total h first) ∨
        ∃ groups last : List (PricedGroup n), groups ++ P :: last = rest ∧
          total h first + signedTotal (total h) groups + value = seed.val * total h first + target / scale h) →
      ∀ i, trueEndpointFeature v P scale h i true x ≤ threshold i) :
    Dialogue.Checked v (fun result => result.isSome)
      (2*(n+1)) (compactCouponProposal scale h threshold B first rest seed target) := by
  unfold compactCouponProposal
  dsimp only
  rw [if_pos ⟨scalePositive,firstBound,room⟩]
  have pre := segmentedCoupon_checked v h first rest seed (target / scale h) sound known firstBound room
  rw [← Nat.add_zero (2*(n+1))]
  apply pre.bind
  intro result checked
  obtain ⟨out,rfl,hout⟩ := checked
  have pass := CompactCouponPass.of_good_boundaries scale threshold hout sound known whole ℓPositive ℓLower enough
    (fun P x value valid y z => goodEndpoints P x value valid y
      (z.imp id (fun ⟨groups,eq,raw⟩ => ⟨groups,out.trailing,eq,raw⟩)))
  change Dialogue.Checked v _ _ (.ret (if CompactCouponPass scale h threshold B out then some out else none))
  rw [if_pos pass]
  exact .ret rfl

theorem compactPooled_whole_pass [NeZero n] {q m : ℕ} (H : ChartTable n (Fin q)) (scale : Fin n → ℝ)
    (observed : CompactSamples n q m) (initial : Finset (Fin q)) (u : ℝ) (rounds : ℕ)
    (R : (compactTrainingTable H observed).CompactRun scale compactCenterSamples u rounds (List.finRange n) initial)
    {c : CenterSnapshot ((compactTrainingTable H observed).featureValue scale)
      ((compactTrainingTable H observed).compactOffers compactCenterSamples initial) u rounds}
    (present : c ∈ R.snapshots) {g : Fin q} (live : g ∈ R.remaining) (i : Fin n) :
    pricedRowValue scale i (H.cells g) - pricedRowValue scale c.center (H.cells g) ≤ c.training.threshold i := by
  let T := compactTrainingTable H observed
  have eligible := R.remaining_subset live
  have hp : (Sum.inl g : TrainingFeature (Fin n × Fin m) (Fin q)) ∈
      T.compactOffers compactCenterSamples initial c.center g := by
    rw [TrainingFeatureTable.compactOffers, if_pos eligible]
    exact trainingOffers_whole _ _ _ _ _ (by rfl)
  exact c.training.threshold_pass i ((R.snapshot_subsets present).2 live) hp

end
end Cake.Cubic
