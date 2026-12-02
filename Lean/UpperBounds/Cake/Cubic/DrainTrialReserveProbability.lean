import Cake.Cubic.DrainTrialReserveMass
import Cake.Cubic.DrainTrialGoodBlocks

/-! The candidate-start law controls failure of the actual reserved-bank cap.
The concentration estimate is applied to the sum of all draws before taking
the finite union of their original group IDs. -/

namespace Cake.Cubic

open MeasureTheory NearCubic NearCubic.Physical Finset
open scoped BigOperators Classical

noncomputable section

namespace DrainTrialInput

variable {n r : ℕ} {A : Fin n → Type*} {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))

abbrev survivorCount (h : Fin n) := (DrainReserve.order (survivors V S sv) h).length

instance : ∀ h, NeZero (survivorCount V S sv h) := fun h => blockStartNeZero V S sv h

def orderedMass (normalize : Fin n → ℝ) (i h : Fin n) (g : BlockStart V S sv h) : ℝ :=
  pricedRowValue normalize i ((S.table h).stock ((DrainReserve.order (survivors V S sv) h).get g))

theorem reserve_bank_le_candidate_sum (normalize : Fin n → ℝ) (i : Fin n)
    (nonnegative : ∀ j, 0 ≤ normalize j) (σ : BlockStarts (survivorCount V S sv) r) :
    normalize i * total i (reserveBank V S sv (fun h j => σ (h, j))) ≤
      ∑ j, blockContribution (survivorCount V S sv) r 16 (orderedMass V S sv normalize i) j σ := by
  let start (h : Fin n) (j : Fin r) := σ (h, j)
  let f (h : Fin n) := reserveChart V S sv start h
  have rs (h : Fin n) : Sound v (f h) := reserveChart_sound V S sv start h
  have all : Sound v (reserveBank V S sv start) := by
    intro c hc j
    obtain ⟨g, hg, hm⟩ := List.mem_flatten.mp hc
    obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hg
    exact rs h c hm j
  have chart : normalize i * total i (reserveBank V S sv start) =
      ∑ h, pricedRowValue normalize i (f h) := by
    rw [← cells_actual all, reserveBank, Content.cells_collect, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    change normalize i * (byValue (v i)).cells (f h) = _
    rw [cells_actual (rs h)]
    rfl
  change normalize i * total i (reserveBank V S sv start) ≤ _
  rw [chart, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun h _ => ?_
  refine (DrainReserve.reserved_mass_le (survivors V S sv) (fun h => (S.table h).stock)
    start normalize (fun h g _ => (sv.priced h).1 g) nonnegative
      (fun h => (survivor_count_and_value V S sv h).2.2.2) i h).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  exact DrainReserve.candidate_mass (survivors V S sv) (fun h => (S.table h).stock)
    start normalize (fun h g _ => (sv.priced h).1 g) i h j

/-- Use normalized portfolio mass at most one, which follows from disjoint
stock charts inside a unit-mass row. The ratio bound is the market's
multiplier lower bound written in the same raw units as the charts. -/
theorem reserve_row_failure_le (normalize : Fin n → ℝ) (i : Fin n)
    (nonnegative : ∀ j, 0 ≤ normalize j)
    (ratio : normalize i ≤ 2 * (n : ℝ) * D.scale i)
    (budget : (∑ h, ∑ g, orderedMass V S sv normalize i h g) ≤ 1) :
    (candidateStartLaw (survivorCount V S sv) r).real
      {σ | 4096 * (n : ℝ) * D.u * r <
        normalize i * total i (reserveBank V S sv (fun h j => σ (h, j)))} ≤
      Real.exp (-32 * (r : ℝ)) := by
  let m := survivorCount V S sv
  let b : ℝ := 64 * (n : ℝ) * D.u
  let cut : ℝ := 4096 * (n : ℝ) * D.u * r
  let mass := orderedMass V S sv normalize i
  have npos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := V.population; omega)
  have hu := V.unitPositive
  have Mpos : 0 < 1 / (64 * (n : ℝ) * D.u) := by positivity
  have mlo (h : Fin n) : 1 / (64 * (n : ℝ) * D.u) ≤ (m h : ℝ) := by
    simpa [m, survivorCount, DrainReserve.order] using (survivor_count_and_value V S sv h).2.2.1
  have massBounds (h : Fin n) (g : BlockStart V S sv h) : mass h g ∈ Set.Icc 0 (4 * (n : ℝ) * D.u) := by
    let p := (DrainReserve.order (survivors V S sv) h).get g
    have nonneg := total_nonneg v _ ((sv.priced h).1 p) i
    have cap := stockBound V S sv h i p
    refine ⟨mul_nonneg (nonnegative i) nonneg, ?_⟩
    change normalize i * total i ((S.table h).stock p) ≤ _
    have first := mul_le_mul_of_nonneg_right ratio nonneg
    have second := mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 2 * (n : ℝ))
    dsimp only [pricedRowValue] at second
    linarith only [first, second]
  have means := blockContribution_mean_le m r 16 mass (fun h g => (massBounds h g).1)
    Mpos mlo budget
  rw [blockContribution_total_mean] at means
  simp only [Nat.cast_ofNat] at means
  have meanBound : 4 * ((r : ℝ) * ∑ h, (16 / (m h : ℝ)) * ∑ g, mass h g) ≤ cut := by
    have eq : (r : ℝ) * (16 / (1 / (64 * (n : ℝ) * D.u))) * 1 = cut / 4 := by
      unfold cut
      field_simp
      ring
    rw [eq] at means
    linarith only [means]
  have tail := reserve_mass_failure_le m r 16 mass (b := b) (by dsimp [b]; positivity)
    (fun h g => by
      have bound := cyclicBlockMass_bounds 16 (mass h) (massBounds h) g
      simpa only [b, Nat.cast_ofNat,
        show (16 : ℝ) * (4 * (n : ℝ) * D.u) = 64 * (n : ℝ) * D.u by ring] using bound)
    cut meanBound
  have exponent : -cut / (2 * b) = -32 * (r : ℝ) := by
    unfold cut b
    field_simp
    ring
  rw [exponent] at tail
  exact (measureReal_mono (μ := candidateStartLaw m r) (show
    {σ | cut < normalize i * total i (reserveBank V S sv (fun h j => σ (h, j)))} ⊆
      {σ | cut ≤ ∑ j, blockContribution m r 16 mass j σ} from
    fun σ hs => (show cut < normalize i * total i (reserveBank V S sv (fun h j => σ (h, j))) from hs).le.trans
      (reserve_bank_le_candidate_sum V S sv normalize i nonnegative σ))).trans tail

theorem reserve_failure_le (normalize : Fin n → ℝ) (nonnegative : ∀ j, 0 ≤ normalize j)
    (ratio : ∀ i, normalize i ≤ 2 * (n : ℝ) * D.scale i)
    (budget : ∀ i, (∑ h, ∑ g, orderedMass V S sv normalize i h g) ≤ 1) :
    (candidateStartLaw (survivorCount V S sv) r).real
      {σ | ¬ reserveAccept V S sv (fun h j => σ (h, j)) normalize (4096 * (n : ℝ) * D.u * r)} ≤
      (n : ℝ) * Real.exp (-32 * (r : ℝ)) := by
  let E (i : Fin n) : Set (BlockStarts (survivorCount V S sv) r) :=
    {σ | 4096 * (n : ℝ) * D.u * r < normalize i * total i (reserveBank V S sv (fun h j => σ (h, j)))}
  have events : {σ | ¬ reserveAccept V S sv (fun h j => σ (h, j)) normalize (4096 * (n : ℝ) * D.u * r)} =
      ⋃ i, E i := by
    ext σ
    simp [reserveAccept, E, not_le]
  rw [events]
  refine (measureReal_iUnion_fintype_le E).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, Real.exp (-32 * (r : ℝ)) :=
      Finset.sum_le_sum fun i _ => reserve_row_failure_le V S sv normalize i nonnegative (ratio i) (budget i)
    _ = _ := by simp

end DrainTrialInput

end

end Cake.Cubic
