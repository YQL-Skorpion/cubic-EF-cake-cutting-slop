import Cake.Cubic.CompactTrialTaggedEqualizerCharge
import Cake.Cubic.CompactTrialTaggedBins
import Cake.Cubic.CompactTrialResidue

/-! Each initial bin is assembled from contiguous logical parent
fragments. Only the two outer parent readings of a fragment contribute
to its cross-row potential. -/

namespace Cake.NearCubic.Physical

theorem Split.prefix_before_last {O L R : List Component} (cut : Split O L R)
    {j : ℕ} (later : j + 1 < L.length) : L[j]? = O[j]? := by
  induction cut generalizing j with
  | start => simp at later
  | @head c O L R cut ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.length_cons] at later
      simpa only [List.getElem?_cons_succ] using ih (show j + 1 < L.length by omega)
  | inside c x lo hi cs => simp at later

theorem Split.suffix_after_first {O L R : List Component} (cut : Split O L R) {j : ℕ}
    (later : 0 < j) : R[j]? = O[O.length - R.length + j]? := by
  induction cut with
  | start => simp
  | @head c O L R cut ih =>
    have fit := cut.right_length_le
    have slot : (c :: O).length - R.length + j = (O.length - R.length + j) + 1 := by
      simp only [List.length_cons]
      omega
    rw [slot, List.getElem?_cons_succ, ih]
  | inside => cases j <;> simp_all

end Cake.NearCubic.Physical

namespace Cake.Cubic

open NearCubic NearCubic.Physical
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ}

def rowGap (scale : Fin k → ℝ) (i j : Fin k) (C : PricedGroup k) : ℝ :=
  scale i * total i C - scale j * total j C

theorem rowGap_cons (scale : Fin k → ℝ) (i j : Fin k) (c : Cell k) (cs : PricedGroup k) :
    rowGap scale i j (c :: cs) = scale i * c.mass i - scale j * c.mass j + rowGap scale i j cs := by
  unfold rowGap
  change scale i * (c.mass i + total i cs) - scale j * (c.mass j + total j cs) = _
  ring

theorem taggedTrace_sameParent (scale : Fin k → ℝ) (i j : Fin k) (z : ℝ)
    (c : TaggedParentCell k) (cs : TaggedParentChart k)
    (seams : (c :: cs).IsChain (fun a b => a.rightEndpoint.readings = b.leftEndpoint.readings)) :
    taggedTrace scale i j z (c :: cs) = |z - c.leftEndpoint.rowDifference scale i j| +
      |c.leftEndpoint.rowDifference scale i j + rowGap scale i j (taggedCells (c :: cs))| := by
  induction cs generalizing c z with
  | nil =>
    simp only [taggedTrace, taggedCells, List.map_cons, List.map_nil, rowGap_cons]
    have h : c.rightEndpoint.rowDifference scale i j =
        c.leftEndpoint.rowDifference scale i j + (scale i * c.cell.mass i - scale j * c.cell.mass j)
        + rowGap scale i j [] := by
      unfold ParentEndpoint.rowDifference TaggedParentCell.leftEndpoint TaggedParentCell.rightEndpoint rowGap
      dsimp [total]
      ring
    rw [h, add_assoc]
  | cons d ds ih =>
    obtain ⟨seam, tail⟩ := List.isChain_cons_cons.mp seams
    have agree : c.rightEndpoint.rowDifference scale i j = d.leftEndpoint.rowDifference scale i j := by
      unfold ParentEndpoint.rowDifference
      rw [seam]
    have content : c.rightEndpoint.rowDifference scale i j =
        c.leftEndpoint.rowDifference scale i j + (scale i * c.cell.mass i - scale j * c.cell.mass j) := by
      unfold ParentEndpoint.rowDifference TaggedParentCell.leftEndpoint TaggedParentCell.rightEndpoint
      dsimp only
      ring
    rw [taggedTrace, ih _ d tail, agree]
    simp only [sub_self, abs_zero, zero_add]
    rw [← agree, content]
    change _ = |z - c.leftEndpoint.rowDifference scale i j| +
      |c.leftEndpoint.rowDifference scale i j + rowGap scale i j (c.cell :: taggedCells (d :: ds))|
    rw [rowGap_cons, add_assoc]

theorem taggedEndpoint_sameParent (scale : Fin k → ℝ) (i j : Fin k)
    (c : TaggedParentCell k) (cs : TaggedParentChart k)
    (seams : (c :: cs).IsChain (fun a b => a.rightEndpoint.readings = b.leftEndpoint.readings)) :
    ((c :: cs).getLast (by simp)).rightEndpoint.rowDifference scale i j =
      c.leftEndpoint.rowDifference scale i j + rowGap scale i j (taggedCells (c :: cs)) := by
  induction cs generalizing c with
  | nil =>
    rw [List.getLast_singleton]
    unfold ParentEndpoint.rowDifference TaggedParentCell.leftEndpoint TaggedParentCell.rightEndpoint rowGap
    dsimp [taggedCells, total]
    ring
  | cons d ds ih =>
    obtain ⟨seam, tail⟩ := List.isChain_cons_cons.mp seams
    have agree : c.rightEndpoint.rowDifference scale i j = d.leftEndpoint.rowDifference scale i j := by
      unfold ParentEndpoint.rowDifference
      rw [seam]
    have content : c.rightEndpoint.rowDifference scale i j =
        c.leftEndpoint.rowDifference scale i j + (scale i * c.cell.mass i - scale j * c.cell.mass j) := by
      unfold ParentEndpoint.rowDifference TaggedParentCell.leftEndpoint TaggedParentCell.rightEndpoint
      dsimp only
      ring
    rw [List.getLast_cons (by simp), ih d tail, ← agree, content]
    change _ = c.leftEndpoint.rowDifference scale i j + rowGap scale i j (c.cell :: taggedCells (d :: ds))
    rw [rowGap_cons, add_assoc]

theorem CompactCouponBatchPost.fragment_origins {v : Fin k → Valuation}
    {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    {f : CompactParentFragment k} (hf : f ∈ out.parentFragments) :
    f.original ∈ stock ∧ (match f.portion with
      | .whole => f.piece = f.original
      | .prefix => ∃ R, Split (f.original.map Cell.interval) (f.piece.map Cell.interval) R
      | .suffix => ∃ L, Split (f.original.map Cell.interval) L (f.piece.map Cell.interval)) := by
  rw [CompactCouponBatch.parentFragments, List.mem_append] at hf
  rcases hf with ends | whole
  · obtain ⟨pair, belongs, selects⟩ := List.mem_flatMap.mp ends
    obtain ⟨head, tail, _, first, last, _, _⟩ := cert.provenance pair belongs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at selects
    rcases selects with same | same
    · subst f
      exact ⟨head, ⟨_, first⟩⟩
    · subst f
      exact ⟨tail, ⟨_, last⟩⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp whole
    exact ⟨cert.remaining g hg, rfl⟩

theorem CompactCouponBatchPost.tagged_fragment_entry {v : Fin k → Valuation}
    {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    {f : CompactParentFragment k} (hf : f ∈ out.parentFragments) (j : ℕ) (hj : j < f.piece.length) :
    ∃ old : Cell k, ∃ bound : j < f.tagged.length, f.original[f.originalSlot j]? = some old ∧
      f.tagged[j]'bound =
        let c := f.piece[j]
        let src : TaggedParentCell k := ⟨old, f.original, f.originalSlot j,
          fun i => total i (f.original.take (f.originalSlot j))⟩
        match f.portion with
        | .whole | .prefix => src.leftChild c
        | .suffix => src.rightChild c := by
  have hc : (f.piece.map Cell.interval)[j]? = some f.piece[j].interval := by
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some]
  obtain ⟨_, p, hp, _, _⟩ := cert.fragment_ancestor hf hc
  rw [List.getElem?_map] at hp
  cases h : f.original[f.originalSlot j]? with
  | none => rw [h] at hp; simp at hp
  | some old =>
    refine ⟨old, by simpa [CompactParentFragment.tagged] using hj, rfl, ?_⟩
    simp only [CompactParentFragment.tagged, List.getElem_mapIdx, tagWholeParent_getElem? f.original h,
      Option.getD_some]
    rfl

private theorem take_row_succ (i : Fin k) (C : PricedGroup k) {j : ℕ} {c : Cell k}
    (atIndex : C[j]? = some c) : total i (C.take (j + 1)) = total i (C.take j) + c.mass i := by
  rcases List.getElem?_eq_some_iff.mp atIndex with ⟨inRange, eq⟩
  rw [List.take_succ_eq_append_getElem inRange, total_append, eq]
  simp [total]

private theorem mass_eq_of_component_eq {v : Fin k → Valuation}
    {c old : Cell k} (sound : ∀ i, c.mass i = c.interval.value (v i))
    (known : ∀ i, old.mass i = old.interval.value (v i)) (eq : c.interval = old.interval) :
    c.mass = old.mass := funext fun i => by rw [sound, known, eq]

theorem CompactCouponBatchPost.tagged_fragment_seams {v : Fin k → Valuation}
    {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    (ledger : ∀ C ∈ stock, Sound v C) {f : CompactParentFragment k} (hf : f ∈ out.parentFragments) :
    f.tagged.IsChain (fun a b => a.rightEndpoint.readings = b.leftEndpoint.readings) := by
  rw [List.isChain_iff_getElem]
  intro j hj
  have size : f.tagged.length = f.piece.length := by simp [CompactParentFragment.tagged]
  have hnext : j + 1 < f.piece.length := size ▸ hj
  have hj' : j < f.piece.length := by omega
  obtain ⟨a, _, oa, left⟩ := cert.tagged_fragment_entry hf j hj'
  obtain ⟨b, _, ob, right⟩ := cert.tagged_fragment_entry hf (j + 1) hnext
  obtain ⟨parent, cut⟩ := cert.fragment_origins hf
  have ca (j : ℕ) (fit : j < f.piece.length) : ∀ i, f.piece[j].mass i = f.piece[j].interval.value (v i) := by
    apply cert.residue_sound
    rw [← out.parentFragments_eq]
    exact List.mem_flatten.mpr ⟨f.piece, List.mem_map.mpr ⟨f, hf, rfl⟩, List.getElem_mem fit⟩
  have cb (c : Cell k) {j : ℕ} (eq : f.original[j]? = some c) : ∀ i, c.mass i = c.interval.value (v i) :=
    ledger f.original parent c (List.mem_of_getElem? eq)
  have step : f.originalSlot (j + 1) = f.originalSlot j + 1 := by
    cases mode : f.portion <;> simp only [CompactParentFragment.originalSlot, mode, Nat.add_assoc]
  have adjoining (i : Fin k) : total i (f.original.take (f.originalSlot (j + 1))) =
      total i (f.original.take (f.originalSlot j)) + a.mass i := by rw [step, take_row_succ i _ oa]
  rw [left, right]
  funext i
  cases mode : f.portion with
  | whole =>
    simp only [mode] at cut
    have first : f.piece[j].mass = a.mass := by
      simpa only [mode, CompactParentFragment.originalSlot, ← cut, List.getElem?_eq_getElem hj',
        Option.map_some, Option.some.injEq] using congrArg (fun entry => (entry.map Cell.mass)) oa
    simpa only [mode, TaggedParentCell.leftChild, TaggedParentCell.rightEndpoint, TaggedParentCell.leftEndpoint,
      ← first] using (adjoining i).symm
  | «prefix» =>
    simp only [mode] at cut
    obtain ⟨_, split⟩ := cut
    have interval := split.prefix_before_last (j := j) (by simpa using hnext)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some] at interval
    have oa' : f.original[j]? = some a := by simpa only [CompactParentFragment.originalSlot, mode] using oa
    rw [oa', Option.map_some, Option.some.injEq] at interval
    have first := mass_eq_of_component_eq (ca j hj') (cb a oa') interval
    simpa only [mode, TaggedParentCell.leftChild, TaggedParentCell.rightEndpoint, TaggedParentCell.leftEndpoint,
      ← first] using (adjoining i).symm
  | suffix =>
    simp only [mode] at cut
    obtain ⟨_, split⟩ := cut
    have interval := split.suffix_after_first (j := j + 1) (Nat.zero_lt_succ j)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hnext, Option.map_some, List.length_map] at interval
    have ob' : f.original[f.original.length - f.piece.length + (j + 1)]? = some b := by
      simpa only [CompactParentFragment.originalSlot, mode] using ob
    rw [ob', Option.map_some, Option.some.injEq] at interval
    have second := mass_eq_of_component_eq (ca (j + 1) hnext) (cb b ob') interval
    simp only [TaggedParentCell.rightChild, TaggedParentCell.rightEndpoint, TaggedParentCell.leftEndpoint,
      second, sub_self, add_zero]
    rw [adjoining i]
    ring

theorem CompactCouponBatchPost.tagged_fragment_parents {v : Fin k → Valuation}
    {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    {f : CompactParentFragment k} (hf : f ∈ out.parentFragments) {P : PricedGroup k → Prop}
    (whole : ∀ C ∈ stock, P C) : f.tagged.parentsSatisfy P := by
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  have jFit : j < f.piece.length := by simpa [CompactParentFragment.tagged] using hj
  obtain ⟨old, _, read, entry⟩ := cert.tagged_fragment_entry hf j jFit
  rw [entry]
  have h := whole _ (cert.fragment_origins hf).1
  cases mode : f.portion <;> simpa only [mode, TaggedParentCell.leftChild, TaggedParentCell.rightChild] using h

theorem CompactCouponBatchPost.tagged_fragment_charge {v : Fin k → Valuation}
    {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    (ledger : ∀ C ∈ stock, Sound v C) {f : CompactParentFragment k} (hf : f ∈ out.parentFragments)
    (i j : Fin k) (H : ℝ) (hH : 0 ≤ H)
    (parentBound : |rowGap scale i j f.original| ≤ H) (pieceBound : |rowGap scale i j f.piece| ≤ 3 * H) :
    taggedCharge scale i j f.tagged ≤ 5 * H := by
  have seams := cert.tagged_fragment_seams ledger hf
  have totalCells := f.tagged_cells
  have size : f.tagged.length = f.piece.length := by simp [CompactParentFragment.tagged]
  cases chosen : f.tagged with
  | nil => simpa [taggedCharge, taggedTrace] using (show 0 ≤ 5 * H by positivity)
  | cons c cs =>
    rw [chosen] at seams totalCells
    unfold taggedCharge
    rw [taggedTrace_sameParent scale i j 0 c cs seams, totalCells, zero_sub, abs_neg]
    have first : 0 < f.piece.length := by rw [← size, chosen]; simp
    have start (nonSuffix : f.portion ≠ .suffix) : c.leftEndpoint.rowDifference scale i j = 0 := by
      obtain ⟨old, bound, _, entry⟩ := cert.tagged_fragment_entry hf 0 first
      have eq : f.tagged[0]'bound = c := by simp [chosen]
      rw [← eq, entry]
      cases mode : f.portion with
      | whole | «prefix» =>
        simp [mode, CompactParentFragment.originalSlot, TaggedParentCell.leftChild,
          TaggedParentCell.leftEndpoint, ParentEndpoint.rowDifference, total]
      | suffix => exact False.elim (nonSuffix mode)
    by_cases suffix : f.portion = .suffix
    · let last := f.piece.length - 1
      have valid : last < f.piece.length := by omega
      obtain ⟨old, bound, found, entry⟩ := cert.tagged_fragment_entry hf last valid
      have origin := (cert.fragment_origins hf).2
      rw [suffix] at origin
      obtain ⟨_, geometry⟩ := origin
      have lengthLe : f.piece.length ≤ f.original.length := by simpa using geometry.right_length_le
      have slot : f.originalSlot last + 1 = f.original.length := by
        simp only [CompactParentFragment.originalSlot, suffix, last]
        omega
      have rows (a : Fin k) : total a (f.original.take (f.originalSlot last)) + old.mass a = total a f.original := by
        rw [← take_row_succ a _ found, slot, List.take_length]
      have endMatch : ((c :: cs).getLast (by simp)).rightEndpoint.rowDifference scale i j =
          rowGap scale i j f.original := by
        have atLast : (c :: cs).getLast (by simp) = f.tagged[last]'bound := by
          rw [List.getLast_eq_getElem]
          have eq : (c :: cs).length - 1 = last := by rw [← chosen, size]
          simp only [eq]
          have fitLast : last < (c :: cs).length := by rw [← chosen, size]; exact valid
          have compat : f.tagged[last]? = some ((c :: cs)[last]'fitLast) := by
            rw [chosen, List.getElem?_eq_getElem fitLast]
          exact (List.getElem?_eq_some_iff.mp compat).2.symm
        rw [atLast, entry]
        simp only [suffix, TaggedParentCell.rightChild, TaggedParentCell.rightEndpoint,
          ParentEndpoint.rowDifference, rowGap]
        have one (a : Fin k) : total a (f.original.take (f.originalSlot last)) + (old.mass a - f.piece[last].mass a)
              + f.piece[last].mass a = total a f.original := by linarith only [rows a]
        rw [one, one]
      have endSum := taggedEndpoint_sameParent scale i j c cs seams
      rw [endMatch, totalCells] at endSum
      have leftBound : |c.leftEndpoint.rowDifference scale i j| ≤ 4 * H := by
        calc
          _ = |rowGap scale i j f.original - rowGap scale i j f.piece| := by
            congr 1
            linarith only [endSum]
          _ ≤ |rowGap scale i j f.original| + |rowGap scale i j f.piece| := by
            simpa only [sub_zero, zero_sub, abs_neg] using
              (abs_sub_le (rowGap scale i j f.original) 0 (rowGap scale i j f.piece))
          _ ≤ _ := by linarith only [parentBound, pieceBound]
      rw [← endSum]
      linarith only [leftBound, parentBound]
    · rw [start suffix, abs_zero, zero_add, zero_add]
      linarith only [pieceBound, hH]

theorem taggedCharge_flatten (scale : Fin k → ℝ) (i j : Fin k) (pieces : List (TaggedParentChart k)) :
    taggedCharge scale i j pieces.flatten ≤ (pieces.map (taggedCharge scale i j)).sum := by
  induction pieces with
  | nil => simp [taggedCharge, taggedTrace]
  | cons C cs ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons]
    exact (taggedCharge_append scale i j C cs.flatten).trans (add_le_add_right ih _)

theorem taggedPhysicalBins_charge {m b : ℕ} (fragment : Fin m → TaggedParentChart k) (label : Fin m → Fin b)
    (scale : Fin k → ℝ) (i j : Fin k) :
    taggedBinCharge scale i j (taggedPhysicalBins fragment label) ≤ ∑ p, taggedCharge scale i j (fragment p) := by
  unfold taggedBinCharge
  have one (bin : Fin b) : taggedCharge scale i j (taggedPhysicalBins fragment label bin) ≤
      ∑ p, if label p = bin then taggedCharge scale i j (fragment p) else 0 := by
    have h := taggedCharge_flatten scale i j (List.ofFn fun p => if label p = bin then fragment p else [])
    rw [List.map_ofFn, Fin.sum_ofFn] at h
    refine h.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
    split <;> simp_all [taggedCharge, taggedTrace]
  calc
    _ ≤ ∑ bin, ∑ p, if label p = bin then taggedCharge scale i j (fragment p) else 0 :=
      Finset.sum_le_sum fun bin _ => one bin
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [show (fun bin => if label p = bin then taggedCharge scale i j (fragment p) else 0) =
        (fun bin => if bin = label p then taggedCharge scale i j (fragment p) else 0) from
        funext fun bin => by
          by_cases eq : bin = label p
          · simp [eq]
          · simp [eq, Ne.symm eq]]
      simp

theorem CompactCouponBatchPost.taggedSeedBins_charge {v : Fin k → Valuation}
    {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    (ledger : ∀ C ∈ stock, Sound v C) (i j : Fin k) (H : ℝ) (hH : 0 ≤ H)
    (parentBound : ∀ C ∈ stock, |rowGap scale i j C| ≤ H)
    (fragmentBound : ∀ f ∈ out.parentFragments, |rowGap scale i j f.piece| ≤ 3 * H)
    (count : ℕ) [NeZero count] (seeds : Fin out.parentFragments.length → UnitPoint) :
    taggedBinCharge scale i j (out.taggedSeedBins count seeds) ≤ (out.parentFragments.length : ℝ) * (5 * H) := by
  refine (taggedPhysicalBins_charge (fun f => (out.parentFragments.get f).tagged)
    (fun f => uniformTag count (seeds f)) scale i j).trans ?_
  calc
    _ ≤ ∑ _ : Fin out.parentFragments.length, 5 * H := by
      refine Finset.sum_le_sum fun f _ => ?_
      exact cert.tagged_fragment_charge ledger (List.get_mem ..) i j H hH
        (parentBound _ (cert.fragment_origins (List.get_mem ..)).1) (fragmentBound _ (List.get_mem ..))
    _ = _ := by simp

theorem CompactCouponBatchPost.taggedSeedBins_parentBounds {v : Fin k → Valuation}
    {scale : Fin k → ℝ} {threshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)} {out : CompactCouponBatch k}
    (cert : CompactCouponBatchPost v scale threshold B target recipients stock out)
    (H : ℝ) (parents : ∀ C ∈ stock, ParentRowBound scale H C)
    (count : ℕ) [NeZero count] (seeds : Fin out.parentFragments.length → UnitPoint) (bin : Fin count) :
    (out.taggedSeedBins count seeds bin).parentsSatisfy (ParentRowBound scale H) := by
  intro c hc
  obtain ⟨part, selects, present⟩ := List.mem_flatten.mp hc
  obtain ⟨f, rfl⟩ := List.mem_ofFn.mp selects
  by_cases eq : uniformTag count (seeds f) = bin
  · exact cert.tagged_fragment_parents (List.get_mem ..) parents c (by simpa [eq] using present)
  · simp [eq] at present

end
end Cake.Cubic
