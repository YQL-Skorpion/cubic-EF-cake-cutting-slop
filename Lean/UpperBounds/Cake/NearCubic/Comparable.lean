import Cake.NearCubic.ExchangeRetirement
import Cake.NearCubic.ExchangeScale

/-! Section 4.3. Once witness discrepancies are small, the two foreground
parents on each label can be rearranged without losing affordability. -/
namespace Cake.NearCubic.Stage
open Matching Exchange Certificates Finset
open Classical
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]

/-- Both slot caps have a witness. This turns an absolute difference into
oscillation even when its largest magnitude occurs at a negative entry. -/
theorem pair_oscillation (z : I → ℝ) {η : ℝ}
    (far : ∃ i, η≤|z i|) (signs : (∃ i, 0≤z i) ∧ ∃ j, z j≤0) :
    ∃ i j, η≤|z i-z j| := by
  obtain ⟨i,hi⟩ := far
  obtain ⟨a,ha⟩ := signs.1
  obtain ⟨b,hb⟩ := signs.2
  by_cases nonneg : 0≤z i
  · refine ⟨i,b,?_⟩; rw [abs_of_nonneg nonneg] at hi
    exact hi.trans ((by linarith : z i ≤ z i-z b).trans (le_abs_self _))
  · refine ⟨a,i,?_⟩; rw [abs_of_neg (lt_of_not_ge nonneg)] at hi
    exact hi.trans ((by linarith : -z i ≤ z a-z i).trans (le_abs_self _))

/-- The initial paid placement and any alternative placement each give two
foreground parents to each label. All parents lie in one measured row band. -/
theorem repark_shortfall (G : I → I → Prop) (fixed P Q : I → I → ℝ) (old : I → I → ℝ)
    (M : Equiv.Perm I) {e q : ℝ} (low : I → ℝ)
    (initial : NearFavorite G (fun i j => fixed i j+old i j) M e)
    (oldBand : ∀ i j, 2*low i ≤ old i j ∧ old i j ≤ 2*(low i+q))
    (Pband : ∀ s i, low i ≤ P s i ∧ P s i ≤ low i+q)
    (Qband : ∀ s i, low i ≤ Q s i ∧ Q s i ≤ low i+q) :
    ∀ π b, NearFavorite G (placedTable fixed P Q π b) M (e+4*q) := by
  intro π b i j edge
  have bounds (a) : fixed i a + 2*low i ≤ placedTable fixed P Q π b i a ∧
      placedTable fixed P Q π b i a ≤ fixed i a + 2*(low i+q) := by
    let A := if b a then Q a i else P a i
    let B := if b (π.symm a) then P (π.symm a) i else Q (π.symm a) i
    have aBand : low i ≤ A ∧ A ≤ low i+q := by
      unfold A; split
      · exact Qband _ _
      · exact Pband _ _
    have bBand : low i ≤ B ∧ B ≤ low i+q := by
      unfold B; split
      · exact Pband _ _
      · exact Qband _ _
    change _ ≤ fixed i a + A + B ∧ fixed i a + A + B ≤ _
    constructor <;> linarith [aBand.1,aBand.2,bBand.1,bBand.2]
  have prev := initial i j edge
  dsimp only at prev
  linarith [(bounds j).2,(bounds (M i)).1,(oldBand i j).1,(oldBand i (M i)).2]

/-- Use only the recorded small-signal bounds of the retained trial. A
single placement, matching and price vector simultaneously pay the common
threshold and affect at least a sixth of the graph's actual certificates. -/
theorem comparable_progress (G : I → I → Prop) (fixed P Q old : I → I → ℝ)
    (M : Equiv.Perm I) (feas : Feasible G M) {q η E : ℝ} (q0 : 0≤q) (eta : 0<η) (E0 : 0≤E)
    (low : I → ℝ) (initial : NearFavorite G (fun i j => fixed i j+old i j) M E)
    (oldBand : ∀ i j, 2*low i ≤ old i j ∧ old i j ≤ 2*(low i+q))
    (Pband : ∀ s i, low i ≤ P s i ∧ P s i ≤ low i+q)
    (Qband : ∀ s i, low i ≤ Q s i ∧ Q s i ≤ low i+q)
    (far : ∀ s, ∃ i, η≤|P s i-Q s i|)
    (sign : ∀ s, (∃ i, 0≤P s i-Q s i) ∧ ∃ j, P s j-Q s j≤0)
    (affordable : let k : ℝ := Fintype.card I; k^3*(E+4*q+η/(4*k)/k/k) ≤ 1/4) :
    ∃ (π : Equiv.Perm I) (b : I → Bool) (O : Equiv.Perm I) (p : I → ℝ),
      let A := placedTable fixed P Q π b
      let k : ℝ := Fintype.card I
      let u := η/(4*k)/k
      Optimal G A O ∧ (∀ j, 0≤p j) ∧ Supports G A O p ∧ (∑ j,p j)≤1/4 ∧
      (∀ i j, G i j → LossAtLeast G A O u i j → u/k ≤ slack A O p i j) ∧
      Fintype.card (Certificate G) ≤ 6*(univ.filter (Broken G A O u)).card := by
  obtain ⟨π,b,O,p,opt,nn,sup,bill,margin,affected⟩ := scatter_forcing G fixed P Q M feas
    (by linarith : 0≤E+4*q) eta (repark_shortfall G fixed P Q old M low initial oldBand Pband Qband)
    (fun s => pair_oscillation _ (far s) (sign s))
  exact ⟨π,b,O,p,opt,nn,sup,bill.trans affordable,margin,affected⟩

end
end Cake.NearCubic.Stage
