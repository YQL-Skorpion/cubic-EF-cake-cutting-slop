import Cake.Cubic.FarDrainPrepare
import Cake.Cubic.IndependentDrainController
import Cake.Cubic.CompactRepairController
import Cake.Cubic.StageOpening

/-! State the physical forcing result in the same chart contract as the
compact stage. Every cross comparison is protected by the recorded
positive forcing margin. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market Market.RecordedMarket
open MeasureTheory Set Finset
open scoped Classical BigOperators ENNReal
noncomputable section

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P]
  {v : Fin n → Valuation} {H : ChartTable n P} {row ref : Fin n} {β : ℝ} {data : FarDrainData n}

local instance farCertificateTags : MeasurableSpace (Finset (Fin n)) := ⊤

abbrev farPolynomial (β : ℝ) := 32 * farCellConstant farConstant / β

namespace FarReady

theorem valid (ready : FarReady v H row ref β data) (population : 2 ≤ n) : data.1.1.Valid v := by
  obtain ⟨out,post,encoded⟩ := ready.first
  obtain ⟨award,someAward,properties⟩ := post.award
  unfold farPacketOfOutput at encoded
  rw [someAward, Option.map_some, Option.some.injEq] at encoded
  subst data
  have priceCap : 4*(farCap n farConstant/4) ≤ 1/(1024*(n : ℝ)^2) := by
    rw [show 4*(farCap n farConstant/4) = farCap n farConstant by ring, farCap_eq_priceUnit]
    exact DrainParameters.priceUnit_small (Nat.zero_lt_of_lt population)
  apply out.market.forcingDrainInput_valid post.prepared.sound
    (div_pos (farCap_pos farConstant_pos) (by norm_num)) population priceCap post.prepared.capped post.prepared.basic
  · intro _
    simp [Sound]
  · intro i j
    have pn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt population)
    simp only [total, sub_self, zero_div]
    positivity
  · simpa only [show 4*(farCap n farConstant/4) = farCap n farConstant by ring] using properties

theorem norm_nonnegative (ready : FarReady v H row ref β data) (i : Fin n) : 0 ≤ data.1.2 i := by
  obtain ⟨out,post,encoded⟩ := ready.first
  obtain ⟨award,someAward,_⟩ := post.award
  unfold farPacketOfOutput at encoded
  rw [someAward, Option.map_some, Option.some.injEq] at encoded
  subst data
  exact out.market.normalize_nonnegative i

theorem entryContent (ready : FarReady v H row ref β data) {A : Type} [AddCommMonoid A]
    (w : Content A) : data.1.1.entryContent w = ∑ p, w.cells (H.cells p) := by
  obtain ⟨out,post,encoded⟩ := ready.first
  obtain ⟨award,someAward,properties⟩ := post.award
  unfold farPacketOfOutput at encoded
  rw [someAward, Option.map_some, Option.some.injEq] at encoded
  subst data
  change (out.market.forcingDrainInput (fun _ => []) _ _ _ _ _).entryContent w = _
  rw [out.market.forcingDrainInput_content w _ _ _ _ _ _ (v := v) (by
    simpa only [show 4*(farCap n farConstant/4) = farCap n farConstant by ring] using properties)]
  simpa using post.prepared.total A w

theorem marginFacts (ready : FarReady v H row ref β data) (hβ : 0 < β) :
    data.2.1.Nonempty ∧ (Finset.univ \ data.2.1).Nonempty ∧ 0 < data.2.2 ∧
      (1 : ℝ) ≤ farPolynomial β * (n : ℝ)^6 * data.2.2 ∧
      ∀ i j : Fin n, data.1.1.baseMargin i j = if (i ∈ data.2.1 ↔ j ∈ data.2.1) then 0 else data.2.2 := by
  obtain ⟨out,post,encoded⟩ := ready.first
  obtain ⟨award,someAward,properties⟩ := post.award
  unfold farPacketOfOutput at encoded
  rw [someAward, Option.map_some, Option.some.injEq] at encoded
  subst data
  let S := out.market
  have eq : forcingGap S.rawScale (S.disagreementOwner row ref) (S.disagreementCenter row ref)
      (S.chart.cells (S.disagreementCell row ref)) / (2 * (n : ℝ)) =
        S.disagreementHeight row ref / (8*(n : ℝ)^2) := by
    rw [S.forcingStepScaled]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have polynomial := post.margin
  change 1 ≤ farPolynomial β * (n : ℝ)^6 * (S.disagreementHeight row ref / (8*(n : ℝ)^2)) at polynomial
  have scalePos : 0 < farPolynomial β * (n : ℝ)^6 := by
    have pn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have pc := farConstant_pos
    unfold farPolynomial farCellConstant
    positivity
  have marginPos : 0 < S.disagreementHeight row ref / (8*(n : ℝ)^2) :=
    pos_of_mul_pos_right (zero_lt_one.trans_le polynomial) scalePos.le
  refine ⟨properties.high_nonempty, ⟨S.disagreementCenter row ref,?_⟩, ?_,?_,fun i j => rfl⟩
  · exact Finset.mem_sdiff.mpr ⟨mem_univ _,properties.center_low⟩
  · change 0 < forcingGap S.rawScale _ _ _ / (2*(n : ℝ))
    rwa [eq]
  · change 1 ≤ farPolynomial β * (n : ℝ)^6 * (forcingGap S.rawScale _ _ _ / (2*(n : ℝ)))
    rwa [eq]

theorem scaledBank_bound (ready : FarReady v H row ref β data) (cached : ∀ p, Sound v (H.cells p)) (i : Fin n) :
    data.1.1.scale i * H.rowTotal i ≤ 1 := by
  obtain ⟨out,post,encoded⟩ := ready.first
  obtain ⟨award,someAward,properties⟩ := post.award
  unfold farPacketOfOutput at encoded
  rw [someAward, Option.map_some, Option.some.injEq] at encoded
  subst data
  have marketSum := post.prepared.total ℝ (byValue (v i))
  unfold RecordedMarket.content at marketSum
  simp_rw [show ∀ p, (byValue (v i)).cells (out.market.chart.cells p) = total i (out.market.chart.cells p) from
    fun p => cells_actual (post.prepared.sound p) i] at marketSum
  change out.market.chart.rowTotal i =
      ∑ p, (byValue (v i)).cells (H.cells p) at marketSum
  -- The comparison row of the histogram is read by the actual oracle.
  have positiveMarket := out.market.chart.row_pos i
  suffices same : out.market.chart.rowTotal i = H.rowTotal i by
    change out.market.rawScale i * H.rowTotal i ≤ 1
    have nz : out.market.chart.rowTotal i ≠ 0 := positiveMarket.ne'
    rw [← same, rawScale, div_mul_cancel₀ _ nz]
    exact (out.market.clearing.scale_bounds (div_pos (farCap_pos farConstant_pos) (by norm_num)) i).2
  simp_rw [show ∀ p, (byValue (v i)).cells (H.cells p) = total i (H.cells p) from
    fun p => cells_actual (cached p) i] at marketSum
  exact marketSum

theorem passing {C : ℕ} [NeZero (DrainParameters.blockCount n)]
    (ready : FarReady v H row ref β data) (population : 2 ≤ n) (rate : MarketDrainsPass C) :
    IndependentReady.Passes C data.1 (ready.valid population) := by
  obtain ⟨out,post,encoded⟩ := ready.first
  obtain ⟨award,someAward,properties⟩ := post.award
  unfold farPacketOfOutput at encoded
  rw [someAward, Option.map_some, Option.some.injEq] at encoded
  subst data
  let s := out.market
  let i := s.disagreementOwner row ref
  let h := s.disagreementCenter row ref
  let cell := s.disagreementCell row ref
  have capEq : 4*(farCap n farConstant/4) = DrainParameters.priceUnit n := by
    rw [show 4*(farCap n farConstant/4) = farCap n farConstant by ring, farCap_eq_priceUnit]
  exact rate n _ s v post.prepared.sound (div_pos (farCap_pos farConstant_pos) (by norm_num)) capEq (some cell)
    (fun j => repairOldAwards s.rawScale (fun _ => []) j ++ award.allocated out.pieces j)
    (fun j => repairOldCredit s.rawScale (fun _ => []) j + award.credits j)
    (s.forcingDrainMargin i h cell award) [award.leftover out.pieces] (ready.valid population)

theorem certified_opening {bank : List (Cell n)} (ready : FarReady v H row ref β data)
    (hβ : 0 < β) (population : 2 ≤ n) (cash : Sound v bank)
    (cached : ∀ p, Sound v (H.cells p))
    (hist : ∀ (A : Type) [AddCommMonoid A] (w : Content A), ∑ p, w.cells (H.cells p) = w.cells bank)
    (out : DrainOutput n) (paid : DrainTrialInput.DrainOutputCertified (D := data.1.1) (v := v) out) :
    OpeningCertified (farPolynomial β) (v := v) (bank := bank)
      (out.1,some (data.2.1,out.2,data.1.1.scale,data.2.2)) := by
  have rowfacts := ready.marginFacts hβ
  have weights := ready.valid population
  have balanced (i j : Fin n) :
      data.1.1.baseMargin i j ≤ data.1.1.scale i *
        ((byValue (v i)).cells (out.1 i) - (byValue (v i)).cells (out.1 j)) := by
    have h := paid.margin i j
    change 0 - 0 + _ ≤ _ at h
    simp only [zero_sub, neg_zero, zero_add, pricedRowValue] at h
    rw [cells_actual (paid.awardsSound i), cells_actual (paid.awardsSound j), mul_sub]
    exact h
  have marginNN (i j : Fin n) : 0 ≤ data.1.1.baseMargin i j := by
    rw [rowfacts.2.2.2.2 i j]
    split
    · exact le_rfl
    · exact rowfacts.2.2.1.le
  let increment : PartialBankAllocation v bank :=
    ⟨out.1,out.2,fun x => (paid.conserve (atPoint x)).trans
      ((ready.entryContent (atPoint x)).trans (hist ℕ (atPoint x))),
      fun i j => by
        have comparisons := (marginNN i j).trans (balanced i j)
        rw [mul_sub] at comparisons
        exact le_of_mul_le_mul_left (by linarith only [comparisons]) (weights.scalePositive i),
      paid.residueSound,paid.residuePositive⟩
  let B : BilateralSplit v bank :=
    ⟨increment,data.2.1,rowfacts.1,rowfacts.2.1,data.1.1.scale,data.2.2,
      weights.scalePositive,rowfacts.2.2.1,fun i j different => by
        have h := balanced i j
        rw [rowfacts.2.2.2.2 i j, if_neg] at h
        · exact h
        · intro same
          exact (Classical.em (i ∈ data.2.1)).elim (fun yes => different.mp yes (same.mp yes))
            (fun no => no (different.mpr (fun y => no (same.mpr y))))⟩
  apply OpeningCertified.split B
  intro i
  have content := (paid.conserve (byValue (v i))).trans ((ready.entryContent (byValue (v i))).trans
    (hist ℝ (byValue (v i))))
  simp_rw [cells_actual paid.residueSound i,cells_actual cash i,
    show ∀ j, (byValue (v i)).cells (out.1 j) = total i (out.1 j) from fun j => cells_actual (paid.awardsSound j) i] at content
  have awardsNN : (0 : ℝ) ≤ ∑ j, total i (out.1 j) :=
    Finset.sum_nonneg fun j _ => total_nonneg v _ (paid.awardsSound j) i
  have ofHist := hist ℝ (byValue (v i))
  simp_rw [cells_actual cash i, show ∀ j, (byValue (v i)).cells (H.cells j) = total i (H.cells j)
    from fun j => cells_actual (cached j) i] at ofHist
  have row : H.rowTotal i = total i bank := ofHist
  change data.1.1.scale i * total i out.2 ≤ _
  calc
    _ ≤ data.1.1.scale i * total i bank :=
      mul_le_mul_of_nonneg_left (by linarith only [content,awardsNN]) (weights.scalePositive i).le
    _ ≤ 1 := row ▸ ready.scaledBank_bound cached i
    _ ≤ _ := rowfacts.2.2.2.1

end FarReady
end
end Cake.Cubic
