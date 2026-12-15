import LeanAlmostCubic.ProgM
import LeanAlmostCubic.Section2.BisectionAndSignFlip
import LeanAlmostCubic.Section4.CommonStockMath

/-!
# Sorting registers, order statistics and weighted medians in `ProgM`

The protocol sorts recorded values in two places. It takes order statistics (the median score of
Section 2.2 and the row medians `medianCost` of Section 4.2), and it bisects at a weighted median
(Section 2.1). This module writes these computations as `ProgM` fragments and proves that they
compute exactly the quantities of the mathematical sections. None of them asks a query.

* `insertSortedByM` and `sortRegsByM`: insertion sort of a list of tagged registers by register
  value, with at most `L ^ 2` comparisons for `L` items. It writes no register, and it returns
  exactly `List.insertionSort` (`sortRegsByM_eq`). In particular, its output is a permutation of
  the input whose values are nondecreasing (`sortRegsByM_spec`).
* `orderStatRegM`: the sorted order of `m` registers within `m ^ 2` comparisons. The register of
  rank `rank` holds the order statistic `x (Tuple.sort x rank)`, which is also
  `Section4.Stock.orderStat x rank` (`orderStatRegM_spec`). At the median rank of Section 4.2, it
  holds `Section4.Stock.medianCost` (`orderStatRegM_medianCost`).
* `weightedMedianM`: sort the marks, add up the weights, halve the total, and scan the sorted
  indices for the first one at which the running total reaches half, within `p ^ 2 + 3 p + 3`
  operations. It returns exactly `Section2.weightedMedian` (`weightedMedianM_eq`), so the two
  half-sum inequalities `Section2.weightedMedian_left` and `Section2.weightedMedian_right` hold
  for it (`weightedMedianM_spec`).

The order statistic `Section2.sorted x rank` of `Section2.MedianSecondDiv` is by definition
`x (Tuple.sort x rank)`. We do not import `Section2.MedianSecondDiv`, because it declares
`Section2.qScore` as `Section2.BisectionAndSignFlip` does, so the two cannot be imported together.
-/

open Finset

namespace LeanAlmostCubic

variable {n : ℕ}

/-! ### Insertion sort by register value -/

/-- Comparing two tagged registers by the values they hold in `regs`. -/
def RegLe {α : Type} (regs : List ℝ) (x y : α × Reg) : Prop :=
  evalReg regs x.2 ≤ evalReg regs y.2

noncomputable instance {α : Type} (regs : List ℝ) : DecidableRel (RegLe (α := α) regs) :=
  fun x y => inferInstanceAs (Decidable (evalReg regs x.2 ≤ evalReg regs y.2))

/-- Insert `x` in front of the first item of `l` whose register holds at least the value of
`x`'s register. It compares `x` with each item that it passes, and with the item in front of
which it stops. -/
def insertSortedByM {α : Type} (x : α × Reg) : List (α × Reg) → ProgM n (List (α × Reg))
  | [] => pure [x]
  | y :: ys => do
    let b ← emitLe x.2 y.2
    if b then pure (x :: y :: ys)
    else do
      let rest ← insertSortedByM x ys
      pure (y :: rest)

/-- Insertion sort by register value: sort the tail, then insert the head. -/
def sortRegsByM {α : Type} : List (α × Reg) → ProgM n (List (α × Reg))
  | [] => pure []
  | x :: xs => do
    let s ← sortRegsByM xs
    insertSortedByM x s

section Sorting

variable {V : Fin n → CakeValuation} {regs : List ℝ}

/-- Inserting into a list of length `L` takes at most `L` comparisons and writes no register,
and it inserts exactly as `List.orderedInsert` does. -/
theorem insertSortedByM_spec {α : Type} (x : α × Reg) (l : List (α × Reg))
    (hx : x.2 < regs.length) (hl : ∀ y ∈ l, y.2 < regs.length) :
    ProgSpec (insertSortedByM (n := n) x l) V regs 0 l.length fun out regs' =>
      regs' = regs ∧ out = l.orderedInsert (RegLe regs) x := by
  induction l with
  | nil => exact ProgSpec.pure_le ⟨rfl, rfl⟩
  | cons y ys ih =>
    have hy : y.2 < regs.length := hl y (by simp)
    have hys : ∀ z ∈ ys, z.2 < regs.length := fun z hz => hl z (by simp [hz])
    rw [insertSortedByM]
    refine ProgSpec.bind_le (emitLe_spec hx hy) (fun b regs₁ _ ⟨hregs₁, hle, hgt⟩ => ?_)
      (q₂ := 0) (op₂ := ys.length) le_rfl (by simp only [List.length_cons]; omega)
    subst hregs₁
    refine ProgSpec.ite' (fun hb => ProgSpec.pure_le ⟨rfl, ?_⟩) (fun hb => ?_)
    · rw [List.orderedInsert_cons_of_le (RegLe _) ys (hle.mp hb)]
    · have hb' : b = false := by simpa using hb
      refine ProgSpec.bind_le (ih hys) (fun rest regs₂ _ ⟨hregs₂, hrest⟩ =>
        ProgSpec.pure ⟨hregs₂, ?_⟩) (q₂ := 0) (op₂ := 0) le_rfl le_rfl
      rw [hrest, List.orderedInsert_of_not_le (RegLe _) ys (not_le.mpr (hgt.mp hb'))]

/-- Sorting `L` items takes at most `L ^ 2` comparisons and writes no register, and it sorts
exactly as `List.insertionSort` does. -/
theorem sortRegsByM_eq {α : Type} (items : List (α × Reg))
    (h : ∀ x ∈ items, x.2 < regs.length) :
    ProgSpec (sortRegsByM (n := n) items) V regs 0 (items.length ^ 2) fun out regs' =>
      regs' = regs ∧ out = items.insertionSort (RegLe regs) := by
  induction items with
  | nil => exact ProgSpec.pure_le ⟨rfl, rfl⟩
  | cons x xs ih =>
    have hx : x.2 < regs.length := h x (by simp)
    have hxs : ∀ z ∈ xs, z.2 < regs.length := fun z hz => h z (by simp [hz])
    rw [sortRegsByM]
    refine ProgSpec.bind_le (ih hxs) (fun s regs₁ _ ⟨hregs₁, hs⟩ => ?_)
      (q₂ := 0) (op₂ := xs.length) le_rfl (by simp only [List.length_cons]; nlinarith)
    subst regs₁ hs
    have hsorted : ∀ z ∈ xs.insertionSort (RegLe regs), z.2 < regs.length :=
      fun z hz => hxs z ((List.mem_insertionSort _).mp hz)
    refine (insertSortedByM_spec x _ hx hsorted).mono le_rfl (by simp) fun _ _ _ ⟨h₁, h₂⟩ =>
      ⟨h₁, by rw [h₂, List.insertionSort_cons]⟩

/-- The values of an insertion-sorted list are nondecreasing. -/
theorem pairwise_map_insertionSort_regLe {α : Type} (regs : List ℝ) (l : List (α × Reg)) :
    ((l.insertionSort (RegLe regs)).map fun x => evalReg regs x.2).Pairwise (· ≤ ·) := by
  rw [List.map_insertionSort (RegLe regs) (· ≤ ·) _ l fun _ _ _ _ => Iff.rfl]
  exact List.pairwise_insertionSort _ _

/-- **Sorting registers.** Sorting `L` items takes no query and at most `L ^ 2` comparisons. It
writes no register, and it returns a permutation of the items whose values are
nondecreasing. -/
theorem sortRegsByM_spec {α : Type} (items : List (α × Reg))
    (h : ∀ x ∈ items, x.2 < regs.length) :
    ProgSpec (sortRegsByM (n := n) items) V regs 0 (items.length ^ 2) fun out regs' =>
      regs' = regs ∧ out.Perm items ∧
        (out.map fun x => evalReg regs x.2).Pairwise (· ≤ ·) :=
  (sortRegsByM_eq items h).weaken fun _ _ _ ⟨h₁, h₂⟩ =>
    ⟨h₁, h₂ ▸ List.perm_insertionSort _ _,
      h₂ ▸ pairwise_map_insertionSort_regLe regs items⟩

end Sorting

/-! ### Sorting indexed registers -/

/-- The indices `Fin m` in the order in which `sortRegsByM` sorts the items `(i, v i)`. -/
noncomputable def sortIdx {m : ℕ} (regs : List ℝ) (v : Fin m → Reg) : List (Fin m) :=
  ((List.ofFn fun i : Fin m => (i, v i)).insertionSort (RegLe regs)).map Prod.fst

section SortIdx

variable {m : ℕ} (regs : List ℝ) (v : Fin m → Reg)

/-- Every sorted item is an index tagged with its register. -/
theorem insertionSort_ofFn_eq :
    (List.ofFn fun i : Fin m => (i, v i)).insertionSort (RegLe regs) =
      (sortIdx regs v).map fun i => (i, v i) := by
  rw [sortIdx, List.map_map]
  conv_lhs => rw [← List.map_id ((List.ofFn _).insertionSort _)]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ((List.mem_insertionSort _).mp hx)
  rfl

theorem sortIdx_perm : (sortIdx regs v).Perm (List.finRange m) := by
  have h : ((List.ofFn fun i : Fin m => (i, v i)).map Prod.fst) = List.finRange m := by
    apply List.ext_getElem <;> simp
  rw [sortIdx, ← h]
  exact (List.perm_insertionSort _ _).map _

theorem sortIdx_length : (sortIdx regs v).length = m := by
  rw [(sortIdx_perm regs v).length_eq, List.length_finRange]

theorem sortIdx_nodup : (sortIdx regs v).Nodup :=
  (sortIdx_perm regs v).nodup_iff.mpr (List.nodup_finRange m)

theorem sortIdx_pairwise :
    (sortIdx regs v).Pairwise fun i j => evalReg regs (v i) ≤ evalReg regs (v j) := by
  have h := pairwise_map_insertionSort_regLe regs (List.ofFn fun i : Fin m => (i, v i))
  rw [insertionSort_ofFn_eq, List.map_map] at h
  exact List.pairwise_map.mp h

end SortIdx

/-! ### Order statistics -/

/-- The sorted order of the registers `v`. It returns `(perm, sortedReg, outReg)`, where
`perm r` is the index of rank `r`, `sortedReg r = v (perm r)` is its register, and
`outReg = sortedReg rank`. No register is written. -/
def orderStatRegM {m : ℕ} (v : Fin m → Reg) (rank : Fin m) :
    ProgM n ((Fin m → Fin m) × (Fin m → Reg) × Reg) := do
  let out ← sortRegsByM (List.ofFn fun i : Fin m => (i, v i))
  let perm : Fin m → Fin m := fun r => (out.getD r (r, v r)).1
  pure (perm, fun r => v (perm r), v (perm rank))

section OrderStat

variable {V : Fin n → CakeValuation} {regs : List ℝ}

/-- The sorted list of values is the sorted list of `Section4.Stock.orderStat`. -/
theorem multiset_sort_eq {m : ℕ} (v : Fin m → Reg) :
    (Finset.univ.val.map fun i => evalReg regs (v i)).sort (· ≤ ·) =
      (sortIdx regs v).map fun i => evalReg regs (v i) := by
  have hpw : ((sortIdx regs v).map fun i => evalReg regs (v i)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (sortIdx_pairwise regs v)
  have hperm : (((sortIdx regs v).map fun i => evalReg regs (v i) : List ℝ) : Multiset ℝ) =
      Finset.univ.val.map fun i => evalReg regs (v i) := by
    rw [Fin.univ_val_map, Multiset.coe_eq_coe, List.ofFn_eq_map]
    exact (sortIdx_perm regs v).map _
  refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpw ?_
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hperm]

/-- **Order statistics.** Sorting `m` registers takes no query and at most `m ^ 2`
comparisons, and it writes no register. It returns a bijection `perm` of the indices such that
the values of `sortedReg = v ∘ perm` are nondecreasing. Hence the register `outReg` of rank
`rank` holds the order statistic of rank `rank`, both as `x (Tuple.sort x rank)`, which is
`Section2.sorted x rank` of Section 2.2 by definition, and as `Section4.Stock.orderStat x rank`
of Section 4.2. -/
theorem orderStatRegM_spec {m : ℕ} (v : Fin m → Reg) (rank : Fin m)
    (hv : ∀ i, v i < regs.length) :
    ProgSpec (orderStatRegM (n := n) v rank) V regs 0 (m ^ 2) fun res regs' =>
      regs' = regs ∧ Function.Bijective res.1 ∧ (∀ r, res.2.1 r = v (res.1 r)) ∧
      res.2.2 = res.2.1 rank ∧ Monotone (fun r => evalReg regs' (res.2.1 r)) ∧
      evalReg regs' res.2.2 = evalReg regs (v (Tuple.sort (fun i => evalReg regs (v i)) rank)) ∧
      evalReg regs' res.2.2 = Section4.Stock.orderStat (fun i => evalReg regs (v i)) rank := by
  have hitems : ∀ x ∈ List.ofFn (fun i : Fin m => (i, v i)), x.2 < regs.length := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hv i
  unfold orderStatRegM
  refine ProgSpec.bind_le (sortRegsByM_eq _ hitems) (fun out regs₁ _ ⟨hregs₁, hout⟩ =>
    ProgSpec.pure ?_) (q₂ := 0) (op₂ := 0) le_rfl (by simp)
  subst regs₁
  rw [insertionSort_ofFn_eq] at hout
  subst hout
  have hlen := sortIdx_length regs v
  -- The index of rank `r` is the `r`-th sorted index.
  have hperm : ∀ r : Fin m, (((sortIdx regs v).map fun i => (i, v i)).getD r (r, v r)).1 =
      (sortIdx regs v)[r.val]'(by rw [hlen]; exact r.isLt) := by
    intro r
    rw [← List.getElem_eq_getD (h := by simp [hlen])]
    simp
  set perm : Fin m → Fin m :=
    fun r => (((sortIdx regs v).map fun i => (i, v i)).getD r (r, v r)).1 with hperm_def
  have hinj : Function.Injective perm := by
    intro r s hrs
    simp only [hperm_def, hperm] at hrs
    exact Fin.ext ((sortIdx_nodup regs v).getElem_inj_iff.mp hrs)
  have hbij : Function.Bijective perm := Finite.injective_iff_bijective.mp hinj
  have hmono : Monotone fun r => evalReg regs (v (perm r)) := by
    intro r s hrs
    rcases hrs.lt_or_eq with hrs | rfl
    · simp only [hperm_def, hperm]
      exact List.pairwise_iff_getElem.mp (sortIdx_pairwise regs v) r s
        (by rw [hlen]; exact r.isLt) (by rw [hlen]; exact s.isLt) hrs
    · exact le_rfl
  set x : Fin m → ℝ := fun i => evalReg regs (v i) with hx_def
  have hsorted : x (perm rank) = x (Tuple.sort x rank) :=
    congrFun ((Tuple.comp_sort_eq_comp_iff_monotone (f := x)
      (σ := Equiv.ofBijective perm hbij)).mpr hmono) rank
  refine ⟨rfl, hbij, fun _ => rfl, rfl, hmono, hsorted, ?_⟩
  obtain ⟨h, hstat⟩ := Section4.Stock.orderStat_eq x (j := rank) (by simp)
  rw [hstat]
  simp only [hx_def, multiset_sort_eq, List.getElem_map, hperm_def, hperm]

/-- **Row medians.** At the median rank `500k - 1` (counting from `0`) of the `1000k - 1` other
slots, `orderStatRegM` returns a register that holds `Section4.Stock.medianCost`. -/
theorem orderStatRegM_medianCost {k : ℕ} (hk : 1 ≤ k)
    (c : Fin k → Section4.Stock.OtherSlot k → ℝ) (i : Fin k)
    (v : Section4.Stock.OtherSlot k → Reg) (hv : ∀ s, v s < regs.length)
    (hc : ∀ s, evalReg regs (v s) = c i s) :
    ProgSpec (orderStatRegM (n := n) v
        ⟨500 * k - 1, by simpa using Section4.Stock.median_idx_lt hk⟩)
      V regs 0 ((Section4.Stock.N_slots k - 1) ^ 2) fun res regs' =>
        evalReg regs' res.2.2 = Section4.Stock.medianCost c i :=
  (orderStatRegM_spec v _ hv).weaken fun res regs' _ h => by
    rw [h.2.2.2.2.2.2, Section4.Stock.medianCost]
    congr 1
    exact funext hc

end OrderStat

/-! ### Weighted medians -/

/-- Scan the indices `L` in order, adding their weights to the running total, which starts in
`accReg`, and return the first index at which the running total reaches the value in `halfReg`.
This is `Section2.firstReach` with two operations per index scanned. -/
def firstReachM {p : ℕ} (wReg : Fin p → Reg) (halfReg : Reg) :
    List (Fin p) → Reg → ProgM n (Option (Fin p))
  | [], _ => pure none
  | i :: L, accReg => do
    let acc ← emitAdd accReg (wReg i)
    let b ← emitLe halfReg acc
    if b then pure (some i) else firstReachM wReg halfReg L acc

/-- A weighted median of the marks in `markReg` with the weights in `wReg`. We sort the indices
by mark, add up the weights, halve the total, and return the first sorted index at which the
cumulative weight reaches half the total. The fallback `0` is never used when the total weight
is positive. -/
def weightedMedianM {p : ℕ} [NeZero p] (markReg wReg : Fin p → Reg) : ProgM n (Fin p) := do
  let out ← sortRegsByM (List.ofFn fun i : Fin p => (i, markReg i))
  let zr ← emitConst 0
  let total ← (List.ofFn wReg).foldlM emitAdd zr
  let two ← emitConst 2
  let half ← emitDiv total two
  let res ← firstReachM wReg half (out.map Prod.fst) zr
  pure (res.getD 0)

section WeightedMedian

variable {V : Fin n → CakeValuation} {regs : List ℝ}

/-- Adding up the registers `rs` onto `start` takes `|rs|` additions. -/
theorem foldlM_emitAdd_spec (rs : List Reg) (start : Reg) (hs : start < regs.length)
    (hrs : ∀ r ∈ rs, r < regs.length) :
    ProgSpec (rs.foldlM (emitAdd (n := n)) start) V regs 0 rs.length fun out regs' =>
      out < regs'.length ∧
        evalReg regs' out = evalReg regs start + (rs.map (evalReg regs)).sum := by
  induction rs generalizing regs start with
  | nil => exact ProgSpec.pure_le ⟨hs, by simp⟩
  | cons r rs ih =>
    have hr : r < regs.length := hrs r (by simp)
    rw [List.foldlM_cons]
    refine ProgSpec.bind_le (emitAdd_spec hs hr) (fun a regs₁ hp₁ ⟨ha, hav⟩ => ?_)
      (q₂ := 0) (op₂ := rs.length) le_rfl (by simp only [List.length_cons]; omega)
    have hrs' : ∀ r' ∈ rs, r' < regs.length := fun r' hr' => hrs r' (by simp [hr'])
    refine (ih a ha fun r' hr' => lt_length_of_isPrefix hp₁ (hrs' r' hr')).weaken
      fun out regs₂ _ ⟨ho, hov⟩ => ⟨ho, ?_⟩
    rw [hov, hav, List.map_congr_left fun r' hr' => evalReg_of_isPrefix hp₁ (hrs' r' hr')]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- The scan `firstReachM` computes `Section2.firstReach` within two operations per index. -/
theorem firstReachM_spec {p : ℕ} (wReg : Fin p → Reg) (halfReg : Reg) (L : List (Fin p))
    (accReg : Reg) (hw : ∀ i, wReg i < regs.length) (hh : halfReg < regs.length)
    (ha : accReg < regs.length) :
    ProgSpec (firstReachM (n := n) wReg halfReg L accReg) V regs 0 (2 * L.length)
      fun res _ => res = Section2.firstReach (fun i => evalReg regs (wReg i))
        (evalReg regs halfReg) L (evalReg regs accReg) := by
  induction L generalizing regs accReg with
  | nil => exact ProgSpec.pure_le rfl
  | cons i L ih =>
    rw [firstReachM]
    refine ProgSpec.bind_le (emitAdd_spec ha (hw i)) (fun acc regs₁ hp₁ ⟨hacc, haccv⟩ => ?_)
      (q₂ := 0) (op₂ := 1 + 2 * L.length) le_rfl (by simp only [List.length_cons]; omega)
    have hh₁ := lt_length_of_isPrefix hp₁ hh
    refine ProgSpec.bind_le (emitLe_spec hh₁ hacc)
      (fun b regs₂ _ ⟨hregs₂, hle, hgt⟩ => ?_) (q₂ := 0) (op₂ := 2 * L.length) le_rfl
      (by omega)
    subst hregs₂
    have hw₁ : (fun j => evalReg regs₂ (wReg j)) = fun j => evalReg regs (wReg j) :=
      funext fun j => evalReg_of_isPrefix hp₁ (hw j)
    have hhv : evalReg regs₂ halfReg = evalReg regs halfReg := evalReg_of_isPrefix hp₁ hh
    refine ProgSpec.ite' (fun hb => ProgSpec.pure_le ?_) (fun hb => ?_)
    · have h := hle.mp hb
      rw [hhv, haccv] at h
      simp [Section2.firstReach, h]
    · have h := hgt.mp (by simpa using hb)
      rw [hhv, haccv] at h
      refine (ih acc (fun j => lt_length_of_isPrefix hp₁ (hw j)) hh₁ hacc).weaken
        fun res _ _ hres => ?_
      rw [hres, hw₁, hhv, haccv]
      simp [Section2.firstReach, not_le.mpr h]

/-- Two different items of a list without duplicates cannot appear in it in both orders. -/
theorem pair_sublist_asymm {β : Type} {L : List β} (hL : L.Nodup) {a b : β}
    (hab : List.Sublist [a, b] L) (hba : List.Sublist [b, a] L) : False := by
  induction L with
  | nil => simp at hab
  | cons x L ih =>
    obtain ⟨hx, hL'⟩ := List.nodup_cons.mp hL
    rw [List.sublist_cons_iff] at hab hba
    rcases hab with hab | ⟨r, hr, hab⟩ <;> rcases hba with hba | ⟨r', hr', hba⟩
    · exact ih hL' hab hba
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hr'
      exact hx (hab.subset (by simp))
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hr
      exact hx (hba.subset (by simp))
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hr
      obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp hr'
      exact hx (hab.subset (by simp))

/-- Insertion sort orders the indices by mark exactly as `Section2.sortByMark` (merge sort)
does. Both sorts are stable, so both keep tied indices in increasing order, and the order by
mark with ties broken by index leaves no choice. -/
theorem insertionSort_finRange_eq_sortByMark {p : ℕ} (mark : Fin p → ℝ) :
    (List.finRange p).insertionSort (fun i j => mark i ≤ mark j) = Section2.sortByMark mark := by
  have : Std.Total fun i j : Fin p => mark i ≤ mark j :=
    ⟨fun i j => le_total (mark i) (mark j)⟩
  have : IsTrans (Fin p) fun i j => mark i ≤ mark j := ⟨fun _ _ _ => le_trans⟩
  -- Two indices in increasing order with the same mark appear in this order in both sorts.
  have hfin : ∀ a b : Fin p, b < a → List.Sublist [b, a] (List.finRange p) := fun a b hba =>
    List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
      ((by simp [hba.ne] : [b, a].Nodup).subperm (by simp)) (by simp [hba.le])
      (List.pairwise_le_finRange p)
  -- A stable sort lists the indices by mark, with ties broken by index.
  have hkey : ∀ L : List (Fin p), L.Nodup → L.Pairwise (fun i j => mark i ≤ mark j) →
      (∀ a b : Fin p, b < a → mark b ≤ mark a → List.Sublist [b, a] L) →
      L.Pairwise fun i j => mark i < mark j ∨ (mark i = mark j ∧ i ≤ j) := by
    intro L hnd hs hstab
    refine List.pairwise_iff_forall_sublist.mpr fun {a b} hab => ?_
    rcases (List.pairwise_iff_forall_sublist.mp hs hab).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, le_of_not_gt fun hba => ?_⟩
      exact pair_sublist_asymm hnd hab (hstab a b hba heq.ge)
  have hmtrans : ∀ a b c : Fin p, decide (mark a ≤ mark b) = true →
      decide (mark b ≤ mark c) = true → decide (mark a ≤ mark c) = true := by
    simp only [decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have hmtotal :
      ∀ a b : Fin p, (decide (mark a ≤ mark b) || decide (mark b ≤ mark a)) = true := by
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using fun a b => le_total (mark a) (mark b)
  have h₁ := hkey _ ((List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_finRange p))
    (List.pairwise_insertionSort _ _) fun a b hba hm =>
      List.pair_sublist_insertionSort hm (hfin a b hba)
  have h₂ := hkey _ (Section2.sortByMark_nodup mark) (Section2.sortByMark_pairwise mark)
    fun a b hba hm =>
      List.pair_sublist_mergeSort hmtrans hmtotal (decide_eq_true hm) (hfin a b hba)
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => ?_) h₁ h₂
    ((List.perm_insertionSort _ _).trans (Section2.sortByMark_perm mark).symm)
  rcases hab with hab | ⟨hab, hab'⟩ <;> rcases hba with hba | ⟨hba, hba'⟩
  · exact absurd (hab.trans hba) (lt_irrefl _)
  · exact absurd hba hab.ne'
  · exact absurd hab hba.ne'
  · exact le_antisymm hab' hba'

/-- `sortRegsByM` orders the indices by mark exactly as `Section2.sortByMark` does. -/
theorem sortIdx_eq_sortByMark {p : ℕ} (regs : List ℝ) (markReg : Fin p → Reg) :
    sortIdx regs markReg = Section2.sortByMark fun i => evalReg regs (markReg i) := by
  have hfst : (List.ofFn fun i : Fin p => (i, markReg i)).map Prod.fst = List.finRange p := by
    apply List.ext_getElem <;> simp
  rw [sortIdx, List.map_insertionSort (RegLe regs) (fun i j : Fin p =>
      evalReg regs (markReg i) ≤ evalReg regs (markReg j)) Prod.fst _ ?_, hfst,
    insertionSort_finRange_eq_sortByMark]
  intro a ha b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
  exact Iff.rfl

/-- **Weighted medians.** `weightedMedianM` uses no query and at most `p ^ 2 + 3 p + 3`
operations, namely `p ^ 2` comparisons to sort, `p + 3` operations for the total weight and its
half, and `2 p` for the scan. It returns exactly `Section2.weightedMedian` of the marks and
weights recorded in `regs`. -/
theorem weightedMedianM_eq {p : ℕ} [NeZero p] (markReg wReg : Fin p → Reg)
    (hm : ∀ i, markReg i < regs.length) (hw : ∀ i, wReg i < regs.length) :
    ProgSpec (weightedMedianM (n := n) markReg wReg) V regs 0 (p ^ 2 + 3 * p + 3)
      fun idx _ => idx = Section2.weightedMedian (fun i => evalReg regs (markReg i))
        (fun i => evalReg regs (wReg i)) := by
  have hitems : ∀ x ∈ List.ofFn (fun i : Fin p => (i, markReg i)), x.2 < regs.length := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hm i
  unfold weightedMedianM
  refine ProgSpec.bind_le (sortRegsByM_eq _ hitems) (fun out regs₁ _ ⟨hregs₁, hout⟩ => ?_)
    (q₂ := 0) (op₂ := 3 * p + 3) le_rfl (by rw [List.length_ofFn]; omega)
  subst regs₁
  rw [insertionSort_ofFn_eq] at hout
  subst hout
  have hL : ((sortIdx regs markReg).map fun i => (i, markReg i)).map Prod.fst =
      sortIdx regs markReg := by
    rw [List.map_map]
    exact List.map_id _
  rw [hL]
  refine ProgSpec.bind_le (emitConst_spec 0) (fun zr regs₂ hp₂ ⟨hz, hzv⟩ => ?_)
    (q₂ := 0) (op₂ := 3 * p + 2) le_rfl (by omega)
  have hw₂ : ∀ i, wReg i < regs₂.length := fun i => lt_length_of_isPrefix hp₂ (hw i)
  refine ProgSpec.bind_le (foldlM_emitAdd_spec (List.ofFn wReg) zr hz ?_)
    (fun total regs₃ hp₃ ⟨ht, htv⟩ => ?_) (q₂ := 0) (op₂ := 2 * p + 2) le_rfl
    (by rw [List.length_ofFn]; omega)
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact hw₂ i
  refine ProgSpec.bind_le (emitConst_spec 2) (fun two regs₄ hp₄ ⟨htwo, htwov⟩ => ?_)
    (q₂ := 0) (op₂ := 2 * p + 1) le_rfl (by omega)
  have ht₄ := lt_length_of_isPrefix hp₄ ht
  refine ProgSpec.bind_le (emitDiv_spec ht₄ htwo (by rw [htwov]; norm_num))
    (fun half regs₅ hp₅ ⟨hhalf, hhalfv⟩ => ?_) (q₂ := 0) (op₂ := 2 * p) le_rfl
    (by omega)
  have hp₂₅ : regs₂.IsPrefix regs₅ := hp₃.trans (hp₄.trans hp₅)
  have hp₀₅ : regs.IsPrefix regs₅ := hp₂.trans hp₂₅
  refine ProgSpec.bind_le (firstReachM_spec wReg half _ zr
      (fun i => lt_length_of_isPrefix hp₀₅ (hw i)) hhalf (lt_length_of_isPrefix hp₂₅ hz))
    (fun res regs₆ _ hres => ProgSpec.pure ?_) (q₂ := 0) (op₂ := 0) le_rfl
    (by rw [sortIdx_length]; omega)
  have hwv : (fun i => evalReg regs₅ (wReg i)) = fun i => evalReg regs (wReg i) :=
    funext fun i => evalReg_of_isPrefix hp₀₅ (hw i)
  have hw₂v : ∀ i, evalReg regs₂ (wReg i) = evalReg regs (wReg i) :=
    fun i => evalReg_of_isPrefix hp₂ (hw i)
  have hhalf' : evalReg regs₅ half = (∑ i, evalReg regs (wReg i)) / 2 := by
    rw [hhalfv, evalReg_of_isPrefix hp₄ ht, htv, htwov, hzv, List.map_ofFn, List.sum_ofFn]
    simp [hw₂v]
  have hzero : evalReg regs₅ zr = 0 := by
    rw [evalReg_of_isPrefix hp₂₅ hz, hzv]
    simp
  rw [hres, hwv, hhalf', hzero, sortIdx_eq_sortByMark]
  rfl

/-- **Weighted medians, the two half-sum inequalities.** For nonnegative weights with a positive
total `W`, the index `idx` that `weightedMedianM` returns (within `p ^ 2 + 4 p + 10` operations
and no query) is `Section2.weightedMedian`. Hence the marks at most `idx`'s mark carry weight at
least `W / 2`, and so do the marks at least `idx`'s mark (`Section2.weightedMedian_left` and
`Section2.weightedMedian_right`). -/
theorem weightedMedianM_spec {p : ℕ} [NeZero p] (markReg wReg : Fin p → Reg)
    (hm : ∀ i, markReg i < regs.length) (hw : ∀ i, wReg i < regs.length)
    (hw0 : ∀ i, 0 ≤ evalReg regs (wReg i)) (hW : 0 < ∑ i, evalReg regs (wReg i)) :
    ProgSpec (weightedMedianM (n := n) markReg wReg) V regs 0 (p ^ 2 + 4 * p + 10)
      fun idx _ =>
        idx = Section2.weightedMedian (fun i => evalReg regs (markReg i))
          (fun i => evalReg regs (wReg i)) ∧
        (∑ i, evalReg regs (wReg i)) / 2 ≤ ∑ i ∈ univ.filter (fun i =>
          evalReg regs (markReg i) ≤ evalReg regs (markReg idx)), evalReg regs (wReg i) ∧
        (∑ i, evalReg regs (wReg i)) / 2 ≤ ∑ i ∈ univ.filter (fun i =>
          evalReg regs (markReg idx) ≤ evalReg regs (markReg i)), evalReg regs (wReg i) :=
  (weightedMedianM_eq markReg wReg hm hw).mono le_rfl (by omega) fun idx _ _ hidx => by
    subst hidx
    exact ⟨rfl, Section2.weightedMedian_left _ _ hw0 hW,
      Section2.weightedMedian_right _ _ hw0 hW⟩

end WeightedMedian

end LeanAlmostCubic
