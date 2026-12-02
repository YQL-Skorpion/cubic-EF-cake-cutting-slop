import Cake.SingleLog.BalancedPairs

/-! Read a disconnected test on a rebuilt bank subdivision. Each old component
endpoint remains a boundary of the subdivision. Its indicator is constant on
each new half-open atom, so the cached test reading is exactly a sum of that
buyer's new atom readings. -/
namespace Cake.SingleLog.Balanced
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Rounding Finset
noncomputable section
open Classical
variable {n d u : ℕ}

private theorem same_membership (a t : Component) {x : ℝ}
    (inside : a.left.val ≤ x ∧ x < a.right.val)
    (left : ¬interior a t.left) (right : ¬interior a t.right) :
    (t.left.val ≤ a.left.val ∧ a.left.val < t.right.val) ↔
      (t.left.val ≤ x ∧ x < t.right.val) := by
  constructor
  · rintro ⟨l,r⟩
    exact ⟨l.trans inside.1,lt_of_not_ge (fun h => right ⟨r,h.trans_lt inside.2⟩)⟩
  · rintro ⟨l,r⟩
    exact ⟨le_of_not_gt (fun h => left ⟨h,l.trans_lt inside.2⟩),inside.1.trans_lt r⟩

private theorem constant_on_atom (a : Component) (test : List (Cell n)) {x : ℝ}
    (inside : a.left.val ≤ x ∧ x < a.right.val)
    (aligned : ∀ z∈test, ¬interior a z.interval.left ∧ ¬interior a z.interval.right) :
    (atPoint a.left.val).cells test = (atPoint x).cells test := by
  induction test with
  | nil => rfl
  | cons z tail ih =>
    have h := aligned z (by simp)
    have eq := same_membership a z.interval inside h.1 h.2
    have rest := ih (fun z hz => aligned z (List.mem_cons_of_mem _ hz))
    change (if _ then 1 else 0) + (atPoint _).cells tail =
      (if _ then 1 else 0) + (atPoint _).cells tail
    rw [if_congr eq rfl rfl, rest]

theorem recovered_test (E : Fin d → Cell n) (test : List (Cell n))
    (aligned : ∀ a z, z∈test →
      ¬interior (E a).interval z.interval.left ∧ ¬interior (E a).interval z.interval.right)
    (subset : ∀ x, (atPoint x).cells test ≤ ∑ a, (atPoint x).cells [E a])
    (disjoint : ∀ x, (∑ a, (atPoint x).cells [E a]) ≤ 1) (x : ℝ) :
    (atPoint x).cells (selected E test) = (atPoint x).cells test := by
  rw [selected_cells]
  have term (a : Fin d) :
      (if mask test (E a) then (atPoint x).cells [E a] else 0) =
      (if 0 < (atPoint x).cells test then (atPoint x).cells [E a] else 0) := by
    by_cases here : (E a).interval.left.val ≤ x ∧ x < (E a).interval.right.val
    · simp [mask,constant_on_atom (E a).interval test here (aligned a)]
    · have zero : (atPoint x).cells [E a] = 0 := by
        simp [Content.cells,Content.chart,atPoint,here]
      simp [zero]
  simp_rw [term]
  by_cases h : 0 < (atPoint x).cells test
  · simp only [if_pos h]
    have := subset x
    have := disjoint x
    omega
  · simp [Nat.eq_zero_of_not_pos h]

theorem readings_on_atoms (E : Fin d → Cell n) (test : List (Cell n))
    (aligned : ∀ a z, z∈test →
      ¬interior (E a).interval z.interval.left ∧ ¬interior (E a).interval z.interval.right)
    (subset : ∀ x, (atPoint x).cells test ≤ ∑ a, (atPoint x).cells [E a])
    (disjoint : ∀ x, (∑ a, (atPoint x).cells [E a]) ≤ 1)
    (v : Fin n → Valuation) (sound : ∀ a, Sound v [E a]) (old : Sound v test) (i : Fin n) :
    (∑ a, if mask test (E a) then (E a).mass i else 0) = total i test := by
  have same := same_points_value (selected E test) test (recovered_test E test aligned subset disjoint) (v i)
  rw [selected_cells,cells_actual old i] at same
  refine Eq.trans ?_ same
  apply sum_congr rfl
  intro a _
  have actual := cells_actual (sound a) i
  cases mask test (E a) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  simpa [total] using actual.symm

/-- Rebuilding at the retained endpoints supplies the no-crossing property
for each component of every earlier test. -/
theorem expanded_aligned (D : Fin d → Cell n) (marks : List UnitPoint)
    (read : Fin marks.length → Fin n → ℝ) (test : List (Cell n))
    (marked : ∀ z∈test, z.interval.left∈marks ∧ z.interval.right∈marks)
    (a : Fin (addressCount D marks)) (z : Cell n) (hz : z ∈ test) :
    ¬interior (expanded D marks read a).interval z.interval.left ∧
    ¬interior (expanded D marks read a).interval z.interval.right := by
  have mem := fragments_inside marks (D (locateAtom D marks a).1).interval
    (getPiece D marks (locateAtom D marks a)) (List.get_mem ..)
  exact ⟨mem.2.2.2.2 _ (marked z hz).1,mem.2.2.2.2 _ (marked z hz).2⟩

variable {C : Finset (Fin n)} {logs : List (PhysicalTest n)} {g : ℝ}

def PairStatistic.physicalRate {P : RecordedPairs C logs g u} (S : PairStatistic P)
    (E : Fin d → Cell n) (a : Fin d) : ℝ :=
  atomStatistic S.coeff (fun j b => mask (logs.get (P.test j)).chart (E b)) a

theorem PairStatistic.physicalRate_bound {P : RecordedPairs C logs g u} (S : PairStatistic P)
    (E : Fin d → Cell n) (a : Fin d) : |S.physicalRate E a| ≤ 1 :=
  atomStatistic_bound S.coeff _ S.budget a

theorem PairStatistic.integral {P : RecordedPairs C logs g u} (S : PairStatistic P)
    (E : Fin d → Cell n) (i : Fin n)
    (readings : ∀ t : Fin logs.length,
      (∑ a, if mask (logs.get t).chart (E a) then (E a).mass i else 0) = total i (logs.get t).chart) :
    ∑ a, (E a).mass i * S.physicalRate E a =
      score S.coeff (fun j => total i (logs.get (P.test j)).chart) := by
  change (∑ a, (E a).mass i * atomStatistic _ _ a) = _
  rw [atomStatistic_value]; simp_rw [readings]

/-- Full extraction from a physical overflow. The inputs are the original
group and an aligned, normalized, measured partition of its parent bank.
The two large sets refer only to the designated buyers; the common statistic
is evaluated on actual bank atoms and is pointwise bounded by one. -/
theorem physical_statistic [NeZero n] {v : Fin n → Valuation}
    {start finish : Signature n} (history : TestHistory v g start finish logs)
    (oneGroup : ∀ i∈C, ∀ j∈C, start i = start j) (positive : 0 < g)
    (enough : 0 < (C.image finish).card / 2) (E : Fin d → Cell n)
    (aligned : ∀ t ∈ logs, ∀ a z, z∈t.chart →
      ¬interior (E a).interval z.interval.left ∧ ¬interior (E a).interval z.interval.right)
    (subset : ∀ t ∈ logs, ∀ x, (atPoint x).cells t.chart ≤ ∑ a, (atPoint x).cells [E a])
    (disjoint : ∀ x, (∑ a, (atPoint x).cells [E a]) ≤ 1)
    (sound : ∀ a, Sound v [E a]) (normalized : ∀ i, (∑ a, (E a).mass i) = 1) :
    let count := (C.image finish).card / 2
    ∃ (P : RecordedPairs C logs g count) (S : PairStatistic P),
      (∀ a, |S.physicalRate E a| ≤ 1) ∧
      count ≤ 2*(univ.filter (fun x => (∑ a, (E a).mass (P.buyer x) * S.physicalRate E a)
        ≤ S.threshold - (2*g)/(count:ℝ)^2 / 2)).card ∧
      count ≤ 2*(univ.filter (fun x => S.threshold + (2*g)/(count:ℝ)^2 / 2 ≤
        ∑ a, (E a).mass (P.buyer x) * S.physicalRate E a)).card := by
  classical
  dsimp only
  obtain ⟨P⟩ := recorded_pairs history C oneGroup
  have read (t : Fin logs.length) (i : Fin n) := readings_on_atoms E (logs.get t).chart
    (aligned _ (List.get_mem ..)) (subset _ (List.get_mem ..)) disjoint v sound
    (history.members _ (List.get_mem ..)).1 i
  have nn a i : 0 ≤ (E a).mass i := by
    rw [(sound a) (E a) (by simp) i]
    exact (v i).mass_nonneg _ _
  have bound (t : Fin logs.length) (i : Fin n) : |total i (logs.get t).chart| ≤ 1 := by
    rw [←read t i]
    have nonneg : 0 ≤ ∑ a, if mask (logs.get t).chart (E a) then (E a).mass i else 0 := by
      apply sum_nonneg; intro a _; split <;> simp [nn]
    rw [abs_of_nonneg nonneg,←normalized i]
    apply sum_le_sum; intro a _; split <;> simp [nn]
  obtain ⟨S⟩ := P.statistic enough positive bound
  refine ⟨P,S,S.physicalRate_bound E,?_,?_⟩
  · simpa only [S.integral E _ (fun t => read t _)] using S.lower
  · simpa only [S.integral E _ (fun t => read t _)] using S.upper

end
end Cake.SingleLog.Balanced
