import Cake.Cubic.CompactFreshBinProbability

/-! On the joint good-bin event, every planned donor retains at most
its initial bad mass. Its reference mass stays a fixed fraction of the
mean bin load whenever the controller asks it to donate. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}

def CompactProgress.BufferLoad (width : ℝ) (ref : Fin k) (p : CompactProgress k) : Prop :=
  p.1.1 = none → (3 / 4) * (width / (k : ℝ)) ≤ total ref (taggedCells (p.1.2 0))

theorem compactFreshRound_probabilityInvariant (ref : Fin k) (scale threshold : Fin k → ℝ)
    (width γ : ℝ) (positive : 0 < width) (γLow : 0 ≤ γ) (γHigh : γ ≤ 1) (cap : ℕ)
    (checkpoint : CompactCheckpoint k)
    (good : ∀ p ∈ checkpoint, p.Ready v ref (γ * width) ∧
      p.DonorBound ref (compactFreshTargets width γ) (originalBadContent v scale threshold ref)
        (fun _ => ENNReal.ofReal (width / (100 * (k : ℝ)))) ∧ p.BufferLoad width ref)
    (seed : UnitPoint) :
    Checked v (fun result => ∀ p ∈ result, p.Ready v ref (γ * width) ∧
      p.DonorBound ref (compactFreshTargets width γ) (originalBadContent v scale threshold ref)
        (fun _ => ENNReal.ofReal (width / (100 * (k : ℝ)))) ∧ p.BufferLoad width ref)
      (2*(k+1)) (compactFreshRound ref scale threshold (compactFreshTargets width γ) (γ*width) cap (checkpoint,seed)) := by
  let targets := compactFreshTargets (k := k) width γ
  have targetPos (a : Fin k) : 0 ≤ targets a := mul_nonneg (div_nonneg (sub_nonneg.mpr γHigh) (by positivity)) positive.le
  let w := originalBadContent v scale threshold ref
  let maxBad (_ : Fin k) := ENNReal.ofReal (width / (100 * (k : ℝ)))
  apply compactFreshRound_checked_invariant ref scale threshold targets _ targetPos (mul_nonneg γLow positive.le) cap
    (fun p => p.DonorBound ref targets w maxBad ∧ p.BufferLoad width ref) _ _ checkpoint good seed
  · intro p hyp plan chosen u out valid _
    refine ⟨commitCompactRound_donorBound ref targets _ cap w maxBad hyp.1 chosen u out valid, ?_⟩
    rcases plan with _ | ⟨d,r⟩
    · simp [CompactProgress.BufferLoad, commitCompactRound]
    · exact fun h => ((chooseCompactRound_transfer chosen).1 h).elim
  · intro p hyp a ha
    unfold missCompactRound at ha
    split at ha
    · simp at ha
    · obtain rfl : (p.1,(p.2.1,p.2.2-1)) = a := by simpa using ha
      exact hyp

theorem compactFresh_initial_probabilityInvariant {out : CompactCouponBatch k} (ref : Fin k)
    (scale threshold : Fin k → ℝ) (γ : ℝ) (cap : ℕ) (seeds : Fin out.parentFragments.length → UnitPoint)
    (clean : ∀ a : Fin k, ((originalBadContent v scale threshold ref).total (out.taggedSeedBins k seeds a)).toReal /
      total ref out.residue ≤ 1 / (100 * (k : ℝ))) :
    let width := total ref out.residue
    ∀ p ∈ compactFreshInitial out ref γ cap seeds,
      p.DonorBound ref (compactFreshTargets width γ) (originalBadContent v scale threshold ref)
        (fun _ => ENNReal.ofReal (width / (100 * (k : ℝ)))) ∧ p.BufferLoad width ref := by
  let w := originalBadContent v scale threshold ref
  let width := total ref out.residue
  let bins := out.taggedSeedBins k seeds
  unfold compactFreshInitial
  dsimp only
  split
  next feasible =>
    intro p hp
    simp only [Option.mem_def, Option.some.injEq] at hp
    subst p
    constructor
    · intro a _
      have bound : (w.total (bins a)).toReal ≤ width / (100 * (k : ℝ)) := by
        simpa only [one_div, inv_mul_eq_div] using (div_le_iff₀ feasible.1).mp (clean a)
      have finite : w.total (bins a) ≠ ∞ :=
        ((originalBadContent_le_value v scale threshold ref _).trans_lt ENNReal.ofReal_lt_top).ne
      rw [← ENNReal.ofReal_toReal finite]
      exact ENNReal.ofReal_le_ofReal bound
    · intro _
      have lower := (le_div_iff₀ feasible.1).mp (feasible.2.2.2 0).1
      have row : (3 / 4 : ℝ) / k ≤ (1 - 1 / 32) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      change (3 / 4) * (width / (k : ℝ)) ≤ total ref (taggedCells (bins 0))
      rw [show (3 / 4 : ℝ) * (width / (k : ℝ)) = (3 / 4 / (k : ℝ)) * width by ring]
      exact (mul_le_mul_of_nonneg_right row feasible.1.le).trans lower
  next _ => simp

theorem compactFresh_round_uniform_rejection (ref : Fin k) (scale threshold : Fin k → ℝ)
    (width γ : ℝ) (positive : 0 < width) (γLow : 0 ≤ γ) (γHigh : γ < 1 / (8 * (k : ℝ)))
    {p : CompactProgress k} (ready : p.Ready v ref (γ * width))
    (badMass : p.DonorBound ref (compactFreshTargets width γ) (originalBadContent v scale threshold ref)
      (fun _ => ENNReal.ofReal (width / (100 * (k : ℝ)))))
    (bufferLoad : p.BufferLoad width ref) {plan : CompactArcPlan k}
    (planned : chooseCompactRound ref (compactFreshTargets width γ) p = some plan) :
    let data := compactRoundChart ref (compactFreshTargets width γ) (γ * width) p plan
    ∃ bad : Set UnitPoint, MeasurableSet bad ∧ uniformUnit bad ≤ ENNReal.ofReal (1 / 20) ∧
      ∀ u out, TaggedArcPost v ref (u.val * total ref (taggedCells data.1)) data.2 data.1 out →
        out.passes scale ref threshold = false → u ∈ bad := by
  let data := compactRoundChart ref (compactFreshTargets width γ) (γ * width) p plan
  let M := total ref (taggedCells data.1)
  let w := originalBadContent v scale threshold ref
  have kPos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have kOne : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne k))
  have γSmall : γ ≤ 1 / 8 := γHigh.le.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [kOne]))
  have targets (a : Fin k) : 0 ≤ compactFreshTargets (k := k) width γ a :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (by linarith only [γSmall])) kPos.le) positive.le
  obtain ⟨correct, nonnegative, fits⟩ := compactRoundChart_ready ref (compactFreshTargets width γ) _
    targets (mul_nonneg γLow positive.le) ready planned
  have minimum : (3 / 4) * (width / (k : ℝ)) ≤ M ∧
      w.total data.1 ≤ ENNReal.ofReal (width / (100 * (k : ℝ))) := by
    rcases plan with _ | ⟨d,r⟩
    · have missing := chooseCompactRound_buffer planned
      exact ⟨bufferLoad missing, badMass 0 (Or.inl missing)⟩
    · have surplus := (chooseCompactRound_transfer planned).2.2.1
      have enough : (3 / 4) * (width / (k : ℝ)) ≤ compactFreshTargets (k := k) width γ d := by
        unfold compactFreshTargets
        have sizes : (3 / 4 : ℝ) ≤ 1 - γ := by linarith only [γSmall]
        rw [show (3 / 4 : ℝ) * (width / (k : ℝ)) = (3 / 4 / (k : ℝ)) * width by ring]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right sizes kPos.le) positive.le
      exact ⟨enough.trans surplus.le, badMass d (Or.inr surplus)⟩
  have Mpos : 0 < M := (by positivity : (0 : ℝ) < (3 / 4) * (width / (k : ℝ))).trans_le minimum.1
  obtain ⟨bad, measurable, estimate, covers⟩ := taggedCircular_rejection_cover correct scale threshold Mpos nonnegative fits
  refine ⟨bad, measurable, estimate.trans ?_, covers⟩
  rw [taggedChartBad_mass]
  refine (mul_le_mul_right (a := _) minimum.2).trans ?_
  change 2 * (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal (width / (100 * (k : ℝ))) ≤ _
  rw [mul_assoc, ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos Mpos,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc, div_le_iff₀ Mpos, div_mul_eq_mul_div]
  have weaker := mul_le_mul_of_nonneg_left minimum.1 (by norm_num : (0 : ℝ) ≤ 1 / 20)
  have positiveMean : 0 ≤ width / (k : ℝ) := by positivity
  rw [show width / (100 * (k : ℝ)) = (width / (k : ℝ)) / 100 by ring]
  linarith only [weaker, positiveMean]

end
end Cake.Cubic
