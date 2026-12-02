import Cake.Cubic.CompactTrialReservePay
import Cake.Cubic.CompactTrialIrregularMeasurable
import Cake.Cubic.DrainTrialGroupBorel

/-! The compact market, private reserves, and shared parents as measured
arithmetic on the recorded histogram. Fixing its finite regular subset
gives the very same selected Fisher market and the same reserve order. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory Set
open scoped Classical BigOperators
noncomputable section

variable {n q : ℕ} [NeZero n]


abbrev CompactRecordedStock (n q : ℕ) := ((Fin n → ℝ) × Finset (Fin q)) ×
  ((Fin n → List (PricedGroup n)) × List (PricedGroup n))

private theorem measurable_finset_of_mem {X A : Type*} [MeasurableSpace X] [Fintype A]
    {f : X → Finset A} (hm : ∀ a, MeasurableSet {x | a ∈ f x}) : Measurable f := by
  apply measurable_to_countable'
  intro goal
  have equation : {x : X | f x = goal} = ⋂ a : A, {x | a ∈ f x ↔ a ∈ goal} := by
    ext x
    simp only [mem_setOf_eq,mem_iInter,Finset.ext_iff]
  change MeasurableSet {x : X | f x = goal}
  rw [equation]
  apply MeasurableSet.iInter
  intro a
  by_cases member : a ∈ goal
  · simpa only [member,iff_true] using hm a
  · simp only [member,iff_false]
    exact (hm a).compl

omit [NeZero n] in
private theorem measurable_recordedRegular : Measurable (compactRegular (k := n) (q := q)) := by
  apply measurable_finset_of_mem
  intro a
  have equation : {x : ChartTable n (Fin q) | a ∈ compactRegular x} = {x : ChartTable n (Fin q) | a ∈ compactIrregular x}ᶜ := by
    ext x
    simp [compactRegular,compactIrregular]
  rw [equation]
  exact (measurableSet_compactIrregular_mem a).compl

private abbrev RH (q : ℕ) := Finset (Fin q)
private abbrev Hist (n q : ℕ) := ChartTable n (Fin q)

private def stockRaw (s : RH q) (H : Hist n q) (i : Fin n) (p : ↥s) := H.numeric.raw i p.val

private def stockRegularScale (s : RH q) (H : Hist n q) (i : Fin n) :=
  selectedVector (normalizedRows (stockRaw s H)) 0 (.scale i)

private def stockPhysicalScale (s : RH q) (H : Hist n q) (i : Fin n) :=
  (stockRegularScale s H i / ∑ p : ↥s, stockRaw s H i p) / H.rowTotal i

private def stockPrice (s : RH q) (H : Hist n q) (p : ↥s) :=
  Finset.univ.sup' Finset.univ_nonempty fun i => stockRegularScale s H i * normalizedRows (stockRaw s H) i p

private def stockFraction (s : RH q) (H : Hist n q) :=
  reconstructedFraction 0 (selectedVector (normalizedRows (stockRaw s H)) 0)

omit [NeZero n] in
private theorem stockRaw_measured (s : RH q) (i : Fin n) (p : ↥s) :
    Measurable (fun H : Hist n q => stockRaw s H i p) := measurable_chartTable_raw i p.val

private theorem stockRegularScale_measured (s : RH q) (i : Fin n) :
    Measurable (fun H : Hist n q => stockRegularScale s H i) :=
  measurable_selectedVector (fun H : Hist n q => normalizedRows (stockRaw s H)) (fun _ => 0)
    (measurable_normalizedRows (stockRaw s) (stockRaw_measured s)) measurable_const (.scale i)

private theorem stockPhysicalScale_measured (s : RH q) (i : Fin n) :
    Measurable (fun H : Hist n q => stockPhysicalScale s H i) :=
  ((stockRegularScale_measured s i).div (Finset.measurable_sum _ fun p _ => stockRaw_measured s i p)).div
    (measurable_chartTable_total i)

private theorem stockPrice_measured (s : RH q) (p : ↥s) : Measurable (fun H : Hist n q => stockPrice s H p) := by
  have sup := Finset.measurable_sup' (f := fun i (H : Hist n q) => stockRegularScale s H i * normalizedRows (stockRaw s H) i p)
    Finset.univ_nonempty (fun i _ => (stockRegularScale_measured s i).mul
      (measurable_normalizedRows (stockRaw s) (stockRaw_measured s) i p))
  convert sup using 1
  funext H
  rw [Finset.sup'_apply]
  rfl

private theorem stockFraction_measured (s : RH q) (i : Fin n) (p : ↥s) :
    Measurable (fun H : Hist n q => stockFraction s H i p) :=
  measurable_selectedFraction (fun H : Hist n q => normalizedRows (stockRaw s H)) (fun _ => 0)
    (measurable_normalizedRows (stockRaw s) (stockRaw_measured s)) measurable_const i p

private def stockReserve (s : RH q) (H : Hist n q) (i : Fin n) : List ↥s :=
  (reserveWholeGroups (stockPrice s H) (1/(128*(n : ℝ))) (usablePrivateCells (stockFraction s H) i none).toList).1

private theorem stockPrivate_measured (s : RH q) (i : Fin n) :
    Measurable (fun H : Hist n q => usablePrivateCells (stockFraction s H) i none) := by
  apply measurable_finset_of_mem
  intro p
  have absent : (none : Option ↥s) ≠ some p := by simp
  have same : {H : Hist n q | p ∈ usablePrivateCells (stockFraction s H) i none} =
      {H | stockFraction s H i p = 1} := by
    ext H
    exact (usablePrivateCells_mem (stockFraction s H) i none p).trans (and_iff_left absent)
  rw [same]
  exact measurableSet_eq_fun (stockFraction_measured s i p) (measurable_const (a := 1))

private theorem stockOrdered_measured (s : RH q) (i : Fin n) :
    Measurable (fun H : Hist n q => (usablePrivateCells (stockFraction s H) i none).toList) :=
  (measurable_of_finite (Finset.toList : Finset ↥s → List ↥s)).comp (stockPrivate_measured s i)

private theorem stockJointPrice_measured (s : RH q) : Measurable (fun p : Hist n q × ↥s => stockPrice s p.1 p.2) :=
  measurable_from_prod_countable_left (fun p => stockPrice_measured s p)

private theorem stockReserve_measured (s : RH q) (i : Fin n) : Measurable (fun H : Hist n q => stockReserve s H i) := by
  let reserveData (H : Hist n q) : List ↥s × (Hist n q × ℝ) :=
    ((usablePrivateCells (stockFraction s H) i none).toList,(H,1/(128*(n : ℝ))))
  have input : Measurable reserveData := (stockOrdered_measured s i).prodMk (measurable_id.prodMk measurable_const)
  have paid := measurable_reserveWholeGroups (stockPrice (n := n) s) (stockJointPrice_measured (n := n) s)
  exact (paid.comp input).fst

private def stockShared (s : RH q) (H : Hist n q) : Finset ↥s :=
  Finset.univ.filter fun p => 0 < stockPrice s H p ∧ 1 < (Finset.univ.filter fun i => 0 < stockFraction s H i p).card

private theorem stockShared_measured (s : RH q) : Measurable (stockShared (n := n) s) := by
  apply measurable_finset_of_mem
  intro p
  have buyers : Measurable (fun H : Hist n q => Finset.univ.filter (fun i => 0 < stockFraction s H i p)) := by
    apply measurable_finset_of_mem
    intro i
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
      (measurableSet_lt measurable_const (stockFraction_measured s i p))
  have equation : {x : Hist n q | p ∈ stockShared s x} =
      {x | 0 < stockPrice s x p} ∩ {x | 1 < (Finset.univ.filter fun i => 0 < stockFraction s x i p).card} := by
    ext x
    simp [stockShared]
  rw [equation]
  exact (measurableSet_lt measurable_const (stockPrice_measured s p)).inter
    (buyers (MeasurableSet.of_discrete (s := {bs : Finset (Fin n) | 1 < bs.card})))

private def stockKept (s : RH q) (H : Hist n q) : Finset (Fin q) :=
  ((Finset.univ : Finset ↥s) \ (stockShared s H ∪ Finset.univ.biUnion (fun i => (stockReserve s H i).toFinset))).map
    ⟨Subtype.val,Subtype.val_injective⟩

private theorem measurable_listToFinset {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] : Measurable (List.toFinset : List A → Finset A) := by
  apply measurable_from_list
  intro n
  exact measurable_of_finite _

private theorem stockKept_measured (s : RH q) : Measurable (stockKept (n := n) s) := by
  have reserved : Measurable (fun H : Hist n q => Finset.univ.biUnion (fun i => (stockReserve s H i).toFinset)) :=
    (measurable_of_finite (fun R : Fin n → Finset ↥s => Finset.univ.biUnion R)).comp
      (measurable_pi_lambda _ (fun i => measurable_listToFinset.comp (stockReserve_measured s i)))
  exact (measurable_of_finite (fun p : Finset ↥s × Finset ↥s =>
    ((Finset.univ : Finset ↥s) \ (p.1 ∪ p.2)).map ⟨Subtype.val,Subtype.val_injective⟩)).comp
      ((stockShared_measured s).prodMk reserved)

omit [NeZero n] in
private theorem measurable_stockCharts (s : RH q) (parents : Hist n q → List ↥s) (parentMeas : Measurable parents) :
    Measurable (fun H : Hist n q => (parents H).map fun p => H.cells p.val) := by
  have charts : Measurable (fun x : List ↥s × Hist n q => x.1.map fun p => x.2.cells p.val) := by
    apply measurable_from_list_prod
    intro count
    simp only [List.map_ofFn]
    have lookup : Measurable (fun p : ↥s × Hist n q => p.2.cells p.1.val) :=
      measurable_from_prod_countable_right (fun p => measurable_chartTable_cells p.val)
    have array : Measurable (fun x : (Fin count → ↥s) × Hist n q => fun i : Fin count => x.2.cells (x.1 i).val) :=
      measurable_pi_lambda _ fun i => by
        have get : Measurable (fun x : (Fin count → ↥s) × Hist n q => (x.1 i,x.2)) :=
          ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
        exact lookup.comp get
    exact (measurable_list_ofFn count).comp array
  exact charts.comp (parentMeas.prodMk measurable_id)

def compactRecordedStockOn (s : RH q) (H : Hist n q) : CompactRecordedStock n q :=
  ((stockPhysicalScale s H,stockKept s H),
    (fun i => (stockReserve s H i).map (fun p => H.cells p.val),(stockShared s H).toList.map fun p => H.cells p.val))

theorem measurable_compactRecordedStockOn (s : RH q) : Measurable (compactRecordedStockOn (n := n) s) :=
  ((measurable_pi_lambda _ (stockPhysicalScale_measured s)).prodMk (stockKept_measured s)).prodMk
    ((measurable_pi_lambda _ (fun i => measurable_stockCharts s _ (stockReserve_measured s i))).prodMk
      (measurable_stockCharts s _ ((measurable_of_finite (Finset.toList : Finset ↥s → List ↥s)).comp
        (stockShared_measured s))))

def compactRecordedStock (H : Hist n q) : CompactRecordedStock n q := compactRecordedStockOn (compactRegular H) H

set_option maxHeartbeats 900000 in
theorem measurable_compactRecordedStock : Measurable (compactRecordedStock (n := n) (q := q)) := by
  have parts : Measurable (fun p : RH q × Hist n q => compactRecordedStockOn p.1 p.2) :=
    measurable_from_prod_countable_right measurable_compactRecordedStockOn
  have map : Measurable (fun H : Hist n q => (compactRegular H,H)) := measurable_recordedRegular.prodMk measurable_id
  exact parts.comp map

set_option maxHeartbeats 1200000 in
theorem compactRecordedStock_exact (H : Hist n q) {β : ℝ} (small : β ≤ 1/80) (hn : 2 ≤ n) (hq : 0 < q)
    (passed : ∀ i, (∑ p, |H.numeric.raw i p - 1 / (q : ℝ)|) / 2 ≤ β / (n : ℝ)) :
    let S := CompactStock.ofPassing H small hn hq passed
    compactRecordedStock H = ((S.physicalScale,S.eligibleParents),
      (S.reserveGroups,S.shared.toList.map fun p => H.cells p.val)) := by
  let S := CompactStock.ofPassing H small hn hq passed
  let s := compactRegular H
  have scale : stockPhysicalScale s H = S.physicalScale := rfl
  have price : stockPrice s H = S.market.price := rfl
  have fraction : stockFraction s H = S.market.fraction := rfl
  have reserves : stockReserve s H = S.reserve := by
    funext i
    unfold stockReserve CompactStock.reserve CompactStock.privateParents
    rw [price,fraction]
  have shared : stockShared s H = S.shared := by
    ext p
    unfold stockShared CompactStock.shared
    rw [price,fraction]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨positive,many⟩
      exact ⟨⟨p,positive⟩,many,rfl⟩
    · rintro ⟨z,many,rfl⟩
      exact ⟨z.property,many⟩
  have keep : stockKept s H = S.eligibleParents := by
    unfold stockKept CompactStock.eligibleParents CompactStock.eligible CompactStock.reserved CompactStock.reserveSet
    rw [reserves,shared]
  change compactRecordedStockOn s H = _
  unfold compactRecordedStockOn CompactStock.reserveGroups
  rw [scale,keep,reserves,shared]

end
end Cake.Cubic
