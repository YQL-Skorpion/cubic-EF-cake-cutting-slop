import Cake.NearCubic.CertificateBound
import Cake.NearCubic.ExchangeProgress

/-! # Common forcing loss and certificate retirement after simultaneous exchanges

The placed weights from Lemma 6 come from an explicit buyer–label table. The
same supported optimum exposes a marked incidence in each certificate with
sufficient spread, so the retirement applies to all those certificates at once. -/
namespace Cake.NearCubic.Exchange
open Finset Certificates Matching
open scoped BigOperators
noncomputable section
open Classical

variable {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]

private def leftGain (P Q : L → L → ℝ) (b : L → Bool) (s i : L) : ℝ :=
  if b s then Q s i else P s i
private def rightGain (P Q : L → L → ℝ) (b : L → Bool) (s i : L) : ℝ :=
  if b s then P s i else Q s i

/-- Buyer i receives the first contribution of pair j and the second contribution
of pair π⁻¹(j) when assigned label j. This also covers fixed points of π. -/
def placedTable (a P Q : L → L → ℝ) (π : Equiv.Perm L) (b : L → Bool) (i j : L) : ℝ :=
  a i j + leftGain P Q b j i + rightGain P Q b (π.symm j) i

omit [DecidableEq L] [Nonempty L] in
theorem placed_table_weight (a P Q : L → L → ℝ) (π M : Equiv.Perm L) (b : L → Bool) :
    holderWeight (placedTable a P Q π b) M = placedWeight a P Q π b M := by
  have pair (s : L) : pairGain P Q π M s (b s) =
      leftGain P Q b s (M s) + rightGain P Q b s (M (π s)) := by
    cases h : b s <;> simp [pairGain,leftGain,rightGain,h]
  have reindex := Equiv.sum_comp π (fun j => rightGain P Q b (π.symm j) (M j))
  simp only [Equiv.symm_apply_apply] at reindex
  simp only [holderWeight,placedTable,placedWeight,pair,Finset.sum_add_distrib]
  rw [← reindex]; ring

/-- A spread δ inside an individual certificate exposes an incidence with
forcing loss δ/k relative to a common optimum and its supporting prices. -/
theorem broken_of_spread (G : L → L → Prop) (a P Q : L → L → ℝ)
    (π : Equiv.Perm L) (b : L → Bool) (O : Equiv.Perm L) (p : L → ℝ)
    (opt : Optimal G (placedTable a P Q π b) O) (sup : Supports G (placedTable a P Q π b) O p)
    (c : Certificate G) {δ : ℝ} (spread : Good a P Q π b (admissible c) δ) :
    Broken G (placedTable a P Q π b) O (δ / Fintype.card L) c := by
  let A := placedTable a P Q π b
  have bound (M : Equiv.Perm L) (hm : M ∈ admissible c) : holderWeight A M ≤ welfare A O := by
    rw [holder_welfare]; exact opt.2 _ (admissible_open c hm)
  have expose (M : Equiv.Perm L) (hm : M ∈ admissible c) (h : δ ≤ welfare A O - holderWeight A M) :
      Broken G A O (δ / Fintype.card L) c := by
    rw [holder_welfare] at h
    obtain ⟨i,hi⟩ := loss_exposes_edge G A O M.symm p sup h
    refine ⟨M,hm,M.symm i,?_⟩
    simpa only [Equiv.apply_symm_apply] using hi
  obtain ⟨D,hD,E,hE,he⟩ := spread
  rw [← placed_table_weight, ← placed_table_weight] at he
  change δ ≤ |holderWeight A D - holderWeight A E| at he
  rcases le_abs.mp he with he|he
  · exact expose E hE (by linarith [bound D hD])
  · exact expose D hD (by linarith [bound E hE])

/-- The placement is common to every supported optimum even when the comparison
matching, its shortfall bound and the supporting credits are chosen afterwards. -/
theorem scatter_common_threshold (G : L → L → Prop) (a P Q : L → L → ℝ)
    {g : ℝ} (hg : 0 < g) (osc : ∀ s, ∃ i j, g ≤ |(P s i-Q s i) - (P s j-Q s j)|) :
    ∃ (π : Equiv.Perm L) (b : L → Bool), ∀ (O : Equiv.Perm L) (p : L → ℝ),
      let A := placedTable a P Q π b
      Optimal G A O → Supports G A O p →
      Fintype.card (Certificate G) ≤
        6*(univ.filter (Broken G A O (g / (4*Fintype.card L) / Fintype.card L))).card := by
  obtain ⟨π,b,count⟩ := scatter_certificates G a P Q hg osc
  refine ⟨π,b,?_⟩
  intro O p A opt sup
  apply count.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _, broken_of_spread G a P Q π b O p opt sup c (mem_filter.mp hc).2⟩

/-- The sixth of all certificates produced by the scatter construction have a
common positive forcing threshold. Simultaneous supported credits have the
bill and margins of Lemma 7, in the units of the concrete placed table. -/
theorem scatter_forcing (G : L → L → Prop) (a P Q : L → L → ℝ) (B : Equiv.Perm L)
    (feas : Feasible G B) {t g : ℝ} (ht : 0 ≤ t) (hg : 0 < g)
    (near : ∀ π b, NearFavorite G (placedTable a P Q π b) B t)
    (osc : ∀ s, ∃ i j, g ≤ |(P s i - Q s i) - (P s j - Q s j)|) :
    ∃ (π : Equiv.Perm L) (b : L → Bool) (O : Equiv.Perm L) (p : L → ℝ),
      let A := placedTable a P Q π b
      let k : ℝ := Fintype.card L
      let u := g / (4*k) / k
      Optimal G A O ∧ (∀ j, 0 ≤ p j) ∧ Supports G A O p ∧
      (∑ j, p j) ≤ k^3*(t + u/k) ∧
      (∀ i j, G i j → LossAtLeast G A O u i j → u/k ≤ slack A O p i j) ∧
      Fintype.card (Certificate G) ≤ 6*(univ.filter (Broken G A O u)).card := by
  obtain ⟨π,b,count⟩ := scatter_common_threshold G a P Q hg osc
  let A := placedTable a P Q π b
  let k : ℝ := Fintype.card L
  have hk : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos (α := L)
  let u := g/(4*k)/k
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨O,opt⟩ := optimal_exists G A feas
  obtain ⟨p,p0,sup,bill,margin⟩ := simultaneous_credits G A O B opt feas ht hu (near π b)
  exact ⟨π,b,O,p,opt,p0,sup,bill,margin,count O p opt sup⟩

omit [Nonempty L] in
/-- Erasing all marked buyer–label incidences kills every marked certificate.
The matchings of a surviving certificate use only edges in the smaller graph. -/
theorem counts_after_forcing {G H : L → L → Prop} (sub : ∀ i j, H i j → G i j)
    (a : L → L → ℝ) (O : Equiv.Perm L) {u : ℝ}
    (removed : ∀ i j, H i j → ¬ LossAtLeast G a O u i j) :
    Fintype.card (Certificate H) + (univ.filter (Broken G a O u)).card ≤
      Fintype.card (Certificate G) := by
  apply retirement_count sub
  intro c h
  obtain ⟨M,hM,j,loss⟩ := (mem_filter.mp h).2
  have clean := admissible_open c (show M ∈ admissible c from hM) (M j)
  rw [Equiv.symm_apply_apply] at clean
  exact removed _ _ clean loss

end
end Cake.NearCubic.Exchange
