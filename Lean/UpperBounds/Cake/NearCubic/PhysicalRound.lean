import Cake.NearCubic.SparseRates
import Cake.NearCubic.PhysicalMedian
import Cake.NearCubic.ProofRules
import Mathlib.Data.Fintype.EquivFin

/-! One physical rounding round of Appendix A. A sparse plan is chosen from
the finite recorded table. Integral cells stay intact and only the exceptional
cells incur scalar queries. -/
namespace Cake.NearCubic.Rounding
open Physical Finset
noncomputable section
open Classical
variable {n d c r : ℕ}

structure Plan (d c : ℕ) where
  rate : Fin d → Fin c → ℝ
  nonneg : ∀ a j, 0 ≤ rate a j
  total : ∀ a, ∑ j, rate a j = 1

structure PivotData (p : Plan d c) (val : Fin r → Fin d → ℝ) extends Plan d c where
  free : Finset (Fin d)
  preserved : ∀ i j, ∑ a, rate a j * val i a = ∑ a, p.rate a j * val i a
  few : free.card ≤ r*c+1
  frozen : ∀ a ∉ free, ∃ j, ∀ t, rate a t = if t=j then 1 else 0

def getPivot [NeZero d] (p : Plan d c) (val : Fin r → Fin d → ℝ) : PivotData p val :=
  Classical.choice (by
    obtain ⟨g,free,nn,rs,pr,size,fr⟩ := sparse_rates val p.rate p.nonneg p.total
    exact ⟨⟨⟨g,nn,rs⟩,free,pr,by simpa using size,fr⟩⟩)

private theorem Plan.le_one (p : Plan d c) (a : Fin d) (j : Fin c) : p.rate a j ≤ 1 :=
  (single_le_sum (fun t _ => p.nonneg a t) (mem_univ j)).trans_eq (p.total a)

def PivotData.freeIndex {p : Plan d c} {val : Fin r → Fin d → ℝ}
    (u : PivotData p val) : Fin u.free.card ≃ {a // a ∈ u.free} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

def rowTotal (C : Fin d → List (Cell n)) (p : Plan d c) (i : Fin n) (j : Fin c) :=
  ∑ a, p.rate a j * total i (C a)

theorem pivot_error (C : Fin d → List (Cell n)) (p : Plan d c) (rep : Fin r → Fin n)
    (u : PivotData p (fun i a => total (rep i) (C a))) (i : Fin n) (j : Fin c) (represent : Fin r) {ξ : ℝ}
    (close : ∀ a, |total i (C a) - total (rep represent) (C a)| ≤ ξ) :
    |rowTotal C u.toPlan i j - rowTotal C p i j| ≤ d * ξ := by
  let delta a := u.rate a j - p.rate a j
  have bound a : |delta a| ≤ 1 := abs_le.mpr ⟨by
    dsimp [delta]; linarith [p.le_one a j,u.nonneg a j],by dsimp [delta]; linarith [u.toPlan.le_one a j,p.nonneg a j]⟩
  have eq := u.preserved represent j
  have repOK : ∑ a, total (rep represent) (C a) * delta a = 0 := by
    simpa only [delta,mul_sub,Finset.sum_sub_distrib,mul_comm,sub_eq_zero] using eq
  have h := represented_error _ _ delta close bound repOK
  simpa only [rowTotal,delta,mul_sub,Finset.sum_sub_distrib,mul_comm,Fintype.card_fin] using h

/-- The split output is indexed only by free cells. The whole frozen cells have
a single owner designated by the numerical plan. -/
def physicalRound [NeZero n] (C : Fin d → List (Cell n)) (p : Plan d c)
    (rep : Fin r → Fin n) (u : PivotData p (fun i a => total (rep i) (C a))) :=
  Dialogue.gather u.free.card (fun a => bisect (C (u.freeIndex a).val))

theorem physicalRound_checked [NeZero n] (v : Fin n → Valuation) (C : Fin d → List (Cell n))
    (sound : ∀ a, Sound v (C a)) (p : Plan d c) (rep : Fin r → Fin n)
    (u : PivotData p (fun i a => total (rep i) (C a))) :
    Dialogue.Checked v (fun halves => ∀ a, Bisection v (C (u.freeIndex a).val) (halves a))
      ((r*c+1)*(2*n)) (physicalRound C p rep u) := by
  apply (Dialogue.gather_checked v u.free.card (2*n) _ _
    (fun a => bisect_checked v _ (sound (u.freeIndex a).val))).larger
  exact Nat.mul_le_mul_right _ u.few

end
end Cake.NearCubic.Rounding
