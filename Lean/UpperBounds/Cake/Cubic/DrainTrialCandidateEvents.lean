import Cake.Cubic.DrainTrialBatchProbability
import Cake.Cubic.DrainTrialReserveProbability

/-! Probability statements for the actual full array of candidate starts,
including the marginal law seen by any fixed owner. -/

namespace Cake.Cubic

open MeasureTheory ProbabilityTheory NearCubic Set Finset
open scoped ENNReal BigOperators Classical

noncomputable section

theorem candidateStartLaw_row {I : Type*} [Fintype I] (m : I → ℕ) [∀ h, NeZero (m h)]
    (r : ℕ) (h : I) :
    (candidateStartLaw m r).map (fun s : BlockStarts m r => fun j => s (h,j)) =
      binAssignmentLaw (Fin r) (m h) := by
  let get (s : BlockStarts m r) (j : Fin r) := s (h,j)
  have meas : Measurable get := measurable_pi_lambda _ fun j => measurable_pi_apply (h,j)
  let e : Fin r ↪ I × Fin r := ⟨fun j => (h,j), fun i j eq => congrArg Prod.snd eq⟩
  let row : Finset (I × Fin r) := Finset.univ.map e
  change (candidateStartLaw m r).map get = Measure.pi _
  symm
  apply Measure.pi_eq
  intro t ht
  let lift (p : I × Fin r) : Set (Fin (m p.1)) := if hp : p.1 = h then hp.symm ▸ t p.2 else univ
  have pre : get ⁻¹' (univ.pi t) = (row : Set (I × Fin r)).pi lift := by
    ext s
    constructor
    · intro hs p hm
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hm
      simpa [lift, e] using hs j (Set.mem_univ j)
    · intro hs j _
      have hm : e j ∈ row := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
      simpa [lift, e, get] using hs (e j) hm
  rw [Measure.map_apply meas (MeasurableSet.pi Set.countable_univ (fun j _ => ht j)), pre,
    candidateStartLaw, Measure.pi_pi_finset]
  simp [row, lift, e, Finset.prod_map]

namespace DrainTrialInput

variable {n r : ℕ} [NeZero r] {A : Fin n → Type*} {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))

omit [NeZero r] in
theorem candidates_bad_fraction_all (ε δ : ℝ) (εnonnegative : 0 ≤ ε) (δpositive : 0 < δ)
    (parameters : 128 * ε ≤ δ / 100)
    (training : ∀ h, (∑ g ∈ survivors V S sv h, scaledBad V S sv h g) ≤ ε / (8 * (n : ℝ))) :
    (candidateStartLaw (survivorCount V S sv) r).real
      {σ | ∃ h, (goodTags V S sv (fun k j => σ (k,j)) h δ).card < (3 / 4 : ℝ) * r} ≤
      (n : ℝ) * Real.exp (-(r : ℝ) / 8) := by
  let m := survivorCount V S sv
  let Event (h : Fin n) : Set (Fin r → Fin (m h)) :=
    {starts | (r : ℝ) / 4 ≤ ((Finset.univ.filter
      (fun j : Fin r => δ * D.u < cyclicBlockMass 16 (orderedBad V S sv h) (starts j))).card : ℝ)}
  let pick (h : Fin n) (σ : BlockStarts m r) (j : Fin r) := σ (h,j)
  have sub : {σ | ∃ h, (goodTags V S sv (fun k j => σ (k,j)) h δ).card < (3 / 4 : ℝ) * r} ⊆
      ⋃ h, pick h ⁻¹' Event h := by
    rintro σ ⟨h, bad⟩
    apply Set.mem_iUnion.mpr
    refine ⟨h, ?_⟩
    have g : ¬ (3 / 4 : ℝ) * Fintype.card (Fin r) ≤
        (Finset.univ.filter (fun j => cyclicBlockMass 16 (orderedBad V S sv h) (σ (h,j)) ≤ δ * D.u)).card := by
      simpa only [Fintype.card_fin, goodTags] using (not_le.mpr bad)
    have cn := not_lt.mp (mt (good_fraction_of_bad_lt
      (fun j => cyclicBlockMass 16 (orderedBad V S sv h) (σ (h,j)) ≤ δ * D.u)) g)
    simpa only [Fintype.card_fin, not_le, Event, pick, Set.mem_preimage, Set.mem_setOf_eq] using cn
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  calc
    _ ≤ ∑ _ : Fin n, Real.exp (-(r : ℝ) / 8) := by
      apply Finset.sum_le_sum
      intro h _
      have mp : Measurable (pick h) := measurable_pi_lambda _ fun j => measurable_pi_apply (h,j)
      have me : MeasurableSet (Event h) := (Event h).toFinite.measurableSet
      rw [measureReal_def, ← Measure.map_apply mp me, candidateStartLaw_row, ← measureReal_def]
      exact bad_candidate_fraction V S sv h εnonnegative δpositive parameters (training h)
    _ = _ := by simp

end DrainTrialInput

end

end Cake.Cubic
