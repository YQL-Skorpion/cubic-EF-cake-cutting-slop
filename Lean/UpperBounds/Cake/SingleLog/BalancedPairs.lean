import Cake.SingleLog.Balanced
import Cake.NearCubic.GroupRequest
import Mathlib.Data.Fintype.EquivFin

/-! Extract the pairs and their physical separating tests after a rounding
restart. All witnesses refer to the cached chart readings and the original
child. Only the justification of their existence uses the valuation oracle's
soundness invariant. -/
namespace Cake.SingleLog.Balanced
open Finset
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Rounding
noncomputable section
open Classical
variable {n u : ℕ}

/-- Cells queried on one physical chart cannot create a new class inside an
initial group without two buyers disagreeing by at least twice the gap radius. -/
theorem separating_test [NeZero n] {v : Fin n → Valuation} {g : ℝ}
    {start finish : Signature n} {logs : List (PhysicalTest n)}
    (history : TestHistory v g start finish logs) {i j : Fin n}
    (same : start i = start j) (different : finish i ≠ finish j) :
    ∃ a : Fin logs.length,
      2*g ≤ |total i (logs.get a).chart - total j (logs.get a).chart| := by
  classical
  have witness : ∃ t∈logs, ¬ (t.center < total i t.chart ↔ t.center < total j t.chart) := by
    by_contra! none
    exact different ((history.same_iff i j).mpr ⟨same, none⟩)
  obtain ⟨t,mem,split⟩ := witness
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp mem
  refine ⟨a, ?_⟩
  rw [ha]
  have gi := (history.members t mem).2.1 i
  have gj := (history.members t mem).2.1 j
  by_cases hi : t.center < total i t.chart
  · have hj : total j t.chart ≤ t.center := by
      by_contra! above
      exact split ⟨fun _ => above,fun _ => hi⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hi.le)] at gi
    rw [abs_of_nonpos (sub_nonpos.mpr hj)] at gj
    rw [abs_of_nonneg (sub_nonneg.mpr (hj.trans hi.le))]
    linarith
  · have hj : t.center < total j t.chart := by
      by_contra absent
      exact split ⟨fun h => (hi h).elim,fun h => (absent h).elim⟩
    have left := le_of_not_gt hi
    rw [abs_of_nonpos (sub_nonpos.mpr left)] at gi
    rw [abs_of_nonneg (sub_nonneg.mpr hj.le)] at gj
    rw [abs_of_nonpos (sub_nonpos.mpr (left.trans hj.le))]
    linarith

/-- Observable witness data for selecting all fine-accuracy buyers. Pair
members belong to the same original child C, while each selected test comes
from the work already recorded on the bank. -/
structure RecordedPairs (C : Finset (Fin n)) (logs : List (PhysicalTest n)) (g : ℝ) (u : ℕ) where
  buyer : (Fin u × Bool) ↪ Fin n
  inside : ∀ x, buyer x ∈ C
  test : Fin u → Fin logs.length
  separates : ∀ i, 2*g ≤
    |total (buyer (i,false)) (logs.get (test i)).chart -
      total (buyer (i,true)) (logs.get (test i)).chart|

/-- The rounding dialog takes a flat vector of designated buyers. Flattening
the two entries of each pair preserves all identities and costs exactly 2u
designated slots. -/
def pairIndex (u : ℕ) : (Fin u × Bool) ≃ Fin (2*u) :=
  Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])

def RecordedPairs.designated {C : Finset (Fin n)} {logs : List (PhysicalTest n)} {g : ℝ}
    (P : RecordedPairs C logs g u) : Fin (2*u) ↪ Fin n :=
  (pairIndex u).symm.toEmbedding.trans P.buyer

@[simp] theorem RecordedPairs.designated_index {C : Finset (Fin n)}
    {logs : List (PhysicalTest n)} {g : ℝ} (P : RecordedPairs C logs g u)
    (x : Fin u × Bool) : P.designated (pairIndex u x) = P.buyer x := by
  simp [RecordedPairs.designated]

theorem RecordedPairs.designated_le {C : Finset (Fin n)} {logs : List (PhysicalTest n)}
    {g : ℝ} (P : RecordedPairs C logs g u) : 2*u ≤ n := by
  simpa using Fintype.card_le_of_embedding P.designated

/-- Every two distinct final class names represented in C yield one actual
separating chart. Pair off representatives of all these classes, leaving at
most one unmatched, without asking further questions. -/
theorem recorded_pairs [NeZero n] {v : Fin n → Valuation} {g : ℝ}
    {start finish : Signature n} {logs : List (PhysicalTest n)}
    (history : TestHistory v g start finish logs) (C : Finset (Fin n))
    (oneGroup : ∀ i∈C, ∀ j∈C, start i = start j) :
    Nonempty (RecordedPairs C logs g ((C.image finish).card/2)) := by
  classical
  let keys := C.image finish
  let count := keys.card/2
  have room : Fintype.card (Fin count × Bool) ≤ Fintype.card {l // l∈keys} := by
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe,count]
    omega
  obtain ⟨distinct⟩ := Function.Embedding.nonempty_of_card_le room
  have chooseRep (key : {l // l∈keys}) : ∃ i∈C, finish i = key.val :=
    mem_image.mp key.property
  choose rep repMem repKey using chooseRep
  have inject : Function.Injective rep := by
    intro a b h
    apply Subtype.ext
    exact (repKey a).symm.trans ((congrArg finish h).trans (repKey b))
  let buyer : (Fin count × Bool) ↪ Fin n := distinct.trans ⟨rep,inject⟩
  have inside x : buyer x ∈ C := repMem _
  have key x : finish (buyer x) = (distinct x).val := repKey _
  have different (i : Fin count) : finish (buyer (i,false)) ≠ finish (buyer (i,true)) := by
    rw [key,key]
    intro eq
    have pairEq := distinct.injective (Subtype.ext eq)
    exact Bool.false_ne_true (congrArg Prod.snd pairEq)
  choose test separation using fun i : Fin count =>
    separating_test history (oneGroup _ (inside (i,false)) _ (inside (i,true))) (different i)
  exact ⟨⟨buyer,inside,test,separation⟩⟩

/-- At most one additional class name per buyer outside C. -/
theorem cover_classes (C : Finset (Fin n)) (finish : Signature n) :
    (classes finish).card ≤ (C.image finish).card + (n-C.card) := by
  classical
  have cover : classes finish = (C.image finish) ∪ ((univ \ C).image finish) := by
    rw [←image_union]; unfold classes; congr 1; ext x; simp
  rw [cover]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (univ \ C).card := card_image_le
    _ = n - C.card := by simp [card_sdiff_of_subset (subset_univ C)]

/-- The number w of final classes controls the number u of pairs in the
expensive branch. In particular, w ≤ 3u and C is a strict majority. -/
theorem overflow_pairs (C : Finset (Fin n)) (finish : Signature n) {k : ℕ} (positiveRows : n ≤ k)
    (overflow : 8*(k-C.card+1) < (classes finish).card) :
    (classes finish).card ≤ 3*((C.image finish).card/2) ∧ k < 2*C.card ∧
      0 < (C.image finish).card/2 := by
  have cover := cover_classes C finish
  have total := classes_le finish
  have within : C.card ≤ n := by simpa using C.card_le_univ
  omega

/-- Weights on tests determine ordinary piecewise-constant rates on the
reconstructed physical atoms. Evaluating their table commutes with summation
over those atoms, including for disconnected test sets. -/
def atomStatistic {d : ℕ} (c : Fin u → ℝ) (mask : Fin u → Fin d → Bool) (a : Fin d) :=
  score c fun j => if mask j a then 1 else 0

theorem atomStatistic_bound {d : ℕ} (c : Fin u → ℝ) (mask : Fin u → Fin d → Bool)
    (budget : (∑ j, |c j|) ≤ 1) (a : Fin d) : |atomStatistic c mask a| ≤ 1 := by
  apply score_bound _ _ budget
  intro j
  cases mask j a <;> norm_num

theorem atomStatistic_value {d : ℕ} (c : Fin u → ℝ) (mask : Fin u → Fin d → Bool)
    (mass : Fin d → ℝ) :
    ∑ a, mass a * atomStatistic c mask a =
      score c (fun j => ∑ a, if mask j a then mass a else 0) := by
  simp only [atomStatistic, score, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro a _
  cases mask j a <;> simp [mul_comm]

structure PairStatistic {C : Finset (Fin n)} {logs : List (PhysicalTest n)} {g : ℝ}
    (pairs : RecordedPairs C logs g u) where
  coeff : Fin u → ℝ
  threshold : ℝ
  budget : (∑ j, |coeff j|) ≤ 1
  threshold_bound : |threshold| ≤ 1
  lower : u ≤ 2*(univ.filter (fun x =>
    score coeff (fun j => total (pairs.buyer x) (logs.get (pairs.test j)).chart)
      ≤ threshold - (2*g)/(u:ℝ)^2 / 2)).card
  upper : u ≤ 2*(univ.filter (fun x =>
    threshold + (2*g)/(u:ℝ)^2 / 2 ≤
      score coeff (fun j => total (pairs.buyer x) (logs.get (pairs.test j)).chart))).card

/-- Obtain the common statistic using only the paired buyers' cached
readings. The side counts in this interface are precisely over the designated
buyers, a subset of C without repetition. -/
theorem RecordedPairs.statistic {C : Finset (Fin n)} {logs : List (PhysicalTest n)} {g : ℝ}
    (pairs : RecordedPairs C logs g u) (hu : 0 < u) (pos : 0 < g)
    (bound : ∀ a : Fin logs.length, ∀ i, |total i (logs.get a).chart| ≤ 1) :
    Nonempty (PairStatistic pairs) := by
  let values x j := total (pairs.buyer x) (logs.get (pairs.test j)).chart
  obtain ⟨c,m,budget,ab,lo,hi⟩ := balanced_statistic hu values
    (fun x j => bound (pairs.test j) (pairs.buyer x)) (by linarith : 0 < 2*g) pairs.separates
  exact ⟨⟨c,m,budget,ab,lo,hi⟩⟩

/-- Numerical preparation used after a failed pass. Its inputs are the
already observed tests and class count. It makes no oracle call and has no
valuation argument, so identical histories give identical selected tests,
designated buyers, coefficients, and threshold. -/
def prepareFromReadings (C : Finset (Fin n)) (logs : List (PhysicalTest n)) (g : ℝ)
    (u : ℕ) : Option (Σ P : RecordedPairs C logs g u, PairStatistic P) :=
  if h : Nonempty (Σ P : RecordedPairs C logs g u, PairStatistic P) then
    some (Classical.choice h) else none

theorem prepareFromReadings_returns [NeZero n] {v : Fin n → Valuation} {g : ℝ}
    {start finish : Signature n} {logs : List (PhysicalTest n)}
    (history : TestHistory v g start finish logs) (C : Finset (Fin n))
    (oneGroup : ∀ i∈C, ∀ j∈C, start i = start j) (pos : 0 < g)
    (enough : 0 < (C.image finish).card / 2)
    (bound : ∀ a : Fin logs.length, ∀ i, |total i (logs.get a).chart| ≤ 1) :
    ∃ result, prepareFromReadings C logs g ((C.image finish).card/2) = some result := by
  classical
  obtain ⟨P⟩ := recorded_pairs history C oneGroup
  obtain ⟨S⟩ := P.statistic enough pos bound
  have ok : Nonempty (Σ A : RecordedPairs C logs g ((C.image finish).card/2), PairStatistic A) :=
    ⟨⟨P,S⟩⟩
  exact ⟨Classical.choice ok, dif_pos ok⟩

end
end Cake.SingleLog.Balanced
