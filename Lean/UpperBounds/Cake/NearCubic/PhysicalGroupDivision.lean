import Cake.NearCubic.GroupDivision
import Cake.NearCubic.GroupEncoding

/-! The positive buyers issue the measured group-division dialogue with the
actual prepared matching. The physical bank can be disconnected. -/
namespace Cake.NearCubic.Rounding
noncomputable section
open Classical Finset Physical GroupPlan
open scoped BigOperators
variable {n k d : ℕ} [NeZero n] [NeZero k] [NeZero d] {B : Type*}

/-- The dialogue depends on the parent’s recorded data and prepared matching.
State, tests and winning color charts are returned to the parent. -/
def groupRun (D : Fin d → Cell n) (name : Fin n ↪ Fin k) (group : Fin k → B)
    (G : Fin k → Fin k → Prop) (fixed : Fin k → Fin k → ℝ)
    (M : Equiv.Perm (Fin k)) (β : ℝ) (b : ℕ) : Dialogue (Fin n) (Option (Division n (k+k))) :=
  let initial := startingClasses (fun i => group (name i))
  let request := splitRequest name (fun i j => G (name i) (M j)) (fun i j => fixed (name i) (M j)) β b
  divisions (groupBuilder D request) 0 b (b+1) 0 initial []

/-- Every completed legal run attains the frozen favorite inequalities, tiles
the original bank pointwise, approximates every output color in every positive
row, and charges its actual query count to the number of returning groups. -/
theorem physical_group_division (name : Fin n ↪ Fin k) (group : Fin k → B)
    (G : Fin k → Fin k → Prop) (fixed : Fin k → Fin k → ℝ)
    (D : Fin d → Cell n) (rate : Fin k → Fin d → ℝ) (spare : Fin d → ℝ)
    (v : Fin n → Valuation) (b : ℕ) (bpos : 1 ≤ b) (enough : 2*(2*n*(k+k)+1) ≤ 2^b)
    (sound : ∀ a, Sound v [D a]) (one : ∀ i, (∑ a, (D a).mass i)=1)
    (disjoint : ∀ x, (∑ a, (atPoint x).cells [D a]) ≤ 1)
    {E β α : ℝ} (hβ : 0 < β) (alpha : α = β/(8*(k:ℝ))) (reserve : ∀ a, β ≤ spare a)
    (rate0 : ∀ j a, 0 ≤ rate j a) (balanced : ∀ a, (∑ j, rate j a) + spare a = 1)
    (p : GroupPlan.Prepared (positives name) group G
      (expected fixed rate (liftRow name (fun i a => (D a).mass i))) E β α)
    {out q} (done : Dialogue.Completes v (groupRun D name group G fixed p.matching β b) out q) :
    ∃ z, out=some z ∧
      TestHistory v (gapSize b z.phaseNo) (startingClasses (fun i => group (name i))) z.frozen z.tests ∧
      splitRequest name (fun i j => G (name i) (p.matching j)) (fun i j => fixed (name i) (p.matching j))
        β b z.phaseNo z.frozen z.tests z.proposed.value ∧
      (∀ j, Sound v (z.pieces j)) ∧
      (∀ i j, |total i (z.pieces j) - z.proposed.value i j| ≤ accuracy b z.phaseNo) ∧
      (∀ x, (∑ j, (atPoint x).cells (z.pieces j)) = ∑ a, (atPoint x).cells [D a]) ∧
      q ≤ 2*phasePrice n (k+k) b (2*n*n)*(bankSlots name z.frozen).card := by
  have nk : 1 ≤ k := NeZero.pos k
  have buyers : n ≤ 2^b := by
    apply LE.le.trans _ enough; nlinarith [Nat.mul_le_mul_left n nk]
  obtain ⟨z,eq,hist,req,ok,margin,cover,cost⟩ :=
    division_with_request D v _ 0 b _ bpos enough buyers sound (counted_disjoint D disjoint)
      (normalized_cap D v sound one)
      (fun l sig logs h valid read rec => split_request_feasible name group G fixed D rate spare v _ sig logs b l
        (startingClasses_equal _) h valid sound one disjoint hβ alpha reserve rate0 balanced p read rec) done
  refine ⟨z,eq,hist,req,ok,margin,cover,?_⟩
  exact (Nat.le_add_right q _).trans (cost.trans (Nat.mul_le_mul_left _ (classes_le_banks name z.frozen)))

/-- A single binary cutoff handles all restart depths, including the cumulative
error of at most k rounded colors that are decoded to the same physical bank. -/
theorem physical_precision {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (b l : ℕ)
    (enough : 20480*(k:ℝ)^2*((k:ℝ)+1) ≤ (2:ℝ)^b*(τ*β)) :
    20*((k:ℝ)*accuracy b l) ≤ τ*bankRate β k b l := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hP : 0 < (2:ℝ)^b := by positivity
  have g := gap_positive b l
  unfold accuracy bankRate
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right enough g.le]

end
end Cake.NearCubic.Rounding
