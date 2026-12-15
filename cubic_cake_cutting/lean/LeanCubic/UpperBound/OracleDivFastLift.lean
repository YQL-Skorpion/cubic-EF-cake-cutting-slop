import LeanCubic.UpperBound.ProtocolDriver
import LeanCubic.UpperBound.DivisionToolkitV2
import LeanCubic.UpperBound.OracleDivAtoms
import LeanCubic.UpperBound.OracleDivSetup
import LeanCubic.UpperBound.OracleDivOutcomes
import LeanCubic.UpperBound.OracleDivK16Setup

/-!
# Appendix B oracle: lifting a coalesced division at two queries per new end

`OracleDivAtoms.readSubchartVals_spec` charges `2` queries per segment of a child bank. A child
bank of a `k ≥ 16` division on the coalesced bank may keep many segments of the coalesced bank,
whose number is bounded only by `(1000 (k + 2))^{10}`, so this charge can exceed the Section B.5
budget. This module removes the charge.

1. **Ends of charts** (`chartEnds`, `newEnds`, `EndsIn`). An end of a valid chart `B` lies strictly
   inside no segment of `B` (`hitsOpenSeg_chartEnds`), and the ends of the coalesced chart are ends
   of `B` (`atomChart_ends`).
2. **The fast reader** (`readSubchartValsFast`, `readSubchartValsFast_spec`). A segment of a child
   bank is read on `B` with one query per end strictly inside a segment of `B`, and with none if it
   is degenerate. In a valid chart, the proper segments have distinct left ends and distinct right
   ends. So a child bank whose ends outside the coalesced chart lie in `N` costs at most `2 |N|`
   queries per buyer, whatever the number of segments of `B`, of the coalesced chart or of the bank.
3. **The fast lift** (`liftDivisionTreeFast`, `liftDivisionTreeFast_spec`, `valid_liftFast`). A
   division computed on the coalesced bank lifts to `B` with `3 m + 2 ∑ c, k_sub c · |newEnds c|`
   queries. The lifted division is valid with the constant `3 C + 2 C'` when the coalesced one meets
   the bound `C` with `m` queries and the bound `C'` with its weighted new ends.
4. **New ends along the controller** (`LeavesN`, `Grow`, `divLoop_grow`). Every new end of a
   recorded chart is read in all `k` rows and adds a piece. So along a run of the Section B.4
   controller with `m` queries, the final or restored chart has at most `m / k` ends that are not
   ends of the initial chart.
5. **The `k ≥ 16` attempt** (`K16EndsPost`, `k16FirstAttempt_newEnds_le`, `k16_endsCost_costOK`).
   A first-attempt success has at most `W` new ends, and `k` times their number is at most its query
   count. A measured split adds the new ends of the Section B.3 call, which the call's budget pays
   for. In both cases the weighted new ends meet the bound `2 C_div_k16 (k² (1 + s) + k e₊)`.
-/

namespace LeanCubic.UpperBound.OracleDivFastLift

open LeanCubic.UpperBound OracleDivAtoms OracleDivK16Setup
open Set MeasureTheory
open scoped BigOperators Classical

/-! ## Section 1: Endpoints of charts -/

section Ends

/-- The endpoints of the segments of a chart. -/
noncomputable def chartEnds (C : Chart) : Finset ℝ := DivisionToolkitV2.segListEnds C.segs

lemma mem_chartEnds {C : Chart} {x : ℝ} : x ∈ chartEnds C ↔ ∃ s ∈ C.segs, x = s.a ∨ x = s.b := by
  unfold chartEnds DivisionToolkitV2.segListEnds
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨s, hs, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr rfl⟩
  · rintro ⟨s, hs, rfl | rfl⟩
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩

lemma a_mem_chartEnds {C : Chart} {s : ChartSeg} (hs : s ∈ C.segs) : s.a ∈ chartEnds C :=
  mem_chartEnds.mpr ⟨s, hs, Or.inl rfl⟩

lemma b_mem_chartEnds {C : Chart} {s : ChartSeg} (hs : s ∈ C.segs) : s.b ∈ chartEnds C :=
  mem_chartEnds.mpr ⟨s, hs, Or.inr rfl⟩

/-- The endpoints of `S` that are not endpoints of `A`: the ends that a reading of `S` on a chart
refining `A` may have to pay for. -/
noncomputable def newEnds (A S : Chart) : Finset ℝ := chartEnds S \ chartEnds A

/-- Every endpoint of a segment of `S` is an endpoint of `A` or lies in `N`. -/
def EndsIn (A : Chart) (N : Finset ℝ) (S : Chart) : Prop :=
  ∀ s ∈ S.segs, (s.a ∈ chartEnds A ∨ s.a ∈ N) ∧ (s.b ∈ chartEnds A ∨ s.b ∈ N)

lemma endsIn_newEnds (A S : Chart) : EndsIn A (newEnds A S) S := by
  intro s hs
  unfold newEnds
  refine ⟨?_, ?_⟩
  · by_cases h : s.a ∈ chartEnds A
    · exact Or.inl h
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨a_mem_chartEnds hs, h⟩)
  · by_cases h : s.b ∈ chartEnds A
    · exact Or.inl h
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨b_mem_chartEnds hs, h⟩)

lemma newEnds_subset {A S : Chart} {N : Finset ℝ} (h : EndsIn A N S) : newEnds A S ⊆ N := by
  intro x hx
  obtain ⟨hxS, hxA⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨s, hs, rfl | rfl⟩ := mem_chartEnds.mp hxS
  · exact (h s hs).1.resolve_left hxA
  · exact (h s hs).2.resolve_left hxA

/-- **No endpoint of a valid chart lies strictly inside one of its segments**, so reading a segment
with both ends among the endpoints of `B` costs no query. -/
lemma hitsOpenSeg_chartEnds {B : Chart} (hB : B.Valid) {x : ℝ} (hx : x ∈ chartEnds B) :
    hitsOpenSeg x B.segs = 0 := by
  refine K16.hitsOpenSeg_eq_zero_of fun s hs ⟨h1, h2⟩ => ?_
  obtain ⟨t, ht, hxt⟩ := mem_chartEnds.mp hx
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hs
  obtain ⟨q, rfl⟩ := List.mem_iff_get.mp ht
  have hvq := (hB.1 _ (List.get_mem B.segs q)).2.1
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have := (seg_precedes hB hpq).b_le_a
    rcases hxt with rfl | rfl <;> linarith
  · rcases hxt with rfl | rfl
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
  · have := (seg_precedes hB hqp).b_le_a
    rcases hxt with rfl | rfl <;> linarith

/-- The ends of a coalesced chart are ends of the segments of `B`. -/
lemma atomChart_ends {B : Chart} {K : ℕ} (F : Fin K → StepFn B) :
    chartEnds (atomChart F) ⊆ chartEnds B := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_chartEnds.mp hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
  rcases hxs with rfl | rfl
  · exact a_mem_chartEnds (s := B.segs.get (runFst F j)) (List.get_mem _ _)
  · exact b_mem_chartEnds (s := B.segs.get (runLst F j)) (List.get_mem _ _)

lemma atomBank_ends {k : ℕ} {B : Chart} (acct : UnspentAccount k B) (plan : RawDivisionPlan k B) :
    chartEnds (atomBank acct plan) ⊆ chartEnds B :=
  atomChart_ends _

end Ends

/-! ## Section 2: Reading a subchart at two queries per new end -/

section Reader

/-- Read buyer `j`'s values of the segments of `B.restrict s`. A degenerate segment (`s.b ≤ s.a`)
meets `B` in at most one point, so all its values are `0`. -/
noncomputable def readSegFast {n : ℕ} (B : Chart) (j : Fin n) (wvals : List ℝ) (s : ChartSeg) :
    RWTree n (List ℝ) :=
  if s.a < s.b then (evalChartIntervalWithSegs B s j wvals).map Prod.snd
  else .pure ((B.restrict s).segs.map fun _ => 0)

/-- **The fast subchart reader**: buyer `j`'s values of the segments of `physSubchart B ⟨segs⟩`.
Unclipped segments of `B` are looked up in `wvals`, and only ends strictly inside a segment of `B`
are evaluated. -/
noncomputable def readSubchartValsFast {n : ℕ} (B : Chart) (j : Fin n) (wvals : List ℝ) :
    List ChartSeg → RWTree n (List ℝ)
  | [] => .pure []
  | s :: ss => (readSegFast B j wvals s).bind fun r =>
      (readSubchartValsFast B j wvals ss).map fun rest => r ++ rest

/-- The queries charged to one segment: one for each end strictly inside a segment of `B`, and
none for a degenerate segment. -/
noncomputable def segCost (B : Chart) (s : ChartSeg) : ℕ :=
  if s.a < s.b then hitsOpenSeg s.a B.segs + hitsOpenSeg s.b B.segs else 0

lemma readSegFast_spec {n : ℕ} (V : Fin n → CakeValuation) {B : Chart} (hB : B.Valid)
    (j : Fin n) {wvals : List ℝ}
    (hw : wvals = B.segs.map (fun s => (V j).val (Set.Icc s.a s.b))) (s : ChartSeg) :
    RWTree.Spec V
      (fun L => L = (B.restrict s).segs.map (fun u => (V j).val (Set.Icc u.a u.b)))
      (segCost B s) (readSegFast B j wvals s) := by
  have hrv := B.restrict_valid hB s
  unfold readSegFast segCost
  split_ifs with hab
  · have hw' : wvals = B.segs.map (fun s => (V j).val s.toSet) := by
      rw [hw]
      exact List.map_congr_left fun u hu => (u.val_toSet (V j) (hB.1 u hu).2.1).symm
    have h0 := evalRestrictSegs_spec V j s B.segs wvals hB hw'
    unfold evalChartIntervalWithSegs
    refine spec_map' (spec_map' h0 (Q := fun x : ℝ × List ℝ =>
      x.2 = (B.restrict s).segs.map (fun u => (V j).val (Set.Icc u.a u.b)))
      fun L hL => ?_) fun _ hx => hx
    show L = _
    rw [hL]
    exact List.map_congr_left fun u hu => u.val_toSet (V j) (hrv.1 u hu).2.1
  · refine .pure (List.map_congr_left fun u hu => ?_)
    obtain ⟨t, _, ht⟩ := List.mem_filterMap.mp hu
    have hbd := interOpt_box_bounds ht
    have hle : u.b ≤ u.a := by have := not_lt.mp hab; linarith [hbd.1, hbd.2.1]
    have hsub : Set.Icc u.a u.b ⊆ {u.a} := fun y hy => by
      rw [Set.mem_singleton_iff]; exact le_antisymm (hy.2.trans hle) hy.1
    have h1 := (V j).val_mono hsub
    rw [(V j).val_singleton] at h1
    exact (le_antisymm h1 ((V j).val_nonneg _)).symm

/-- The values and the query count of the fast reader, segment by segment. -/
theorem readSubchartValsFast_spec_sum {n : ℕ} (V : Fin n → CakeValuation) {B : Chart}
    (hB : B.Valid) (j : Fin n) {wvals : List ℝ}
    (hw : wvals = B.segs.map (fun s => (V j).val (Set.Icc s.a s.b))) :
    ∀ segs : List ChartSeg,
      RWTree.Spec V
        (fun L => L = (physSubchart B ⟨segs⟩).segs.map (fun u => (V j).val (Set.Icc u.a u.b)))
        (segs.map (segCost B)).sum (readSubchartValsFast B j wvals segs)
  | [] => .pure rfl
  | s :: ss => by
      have h1 := readSegFast_spec V hB j hw s
      have h2 := readSubchartValsFast_spec_sum V hB j hw ss
      refine (h1.bind (fun r hr => spec_map' h2 (Q := fun L =>
        L = (physSubchart B ⟨s :: ss⟩).segs.map (fun u => (V j).val (Set.Icc u.a u.b)))
        fun rest hrest => ?_)).mono_budget (by simp)
      rw [hr, hrest]
      simp only [physSubchart, List.flatMap_cons, List.map_append]

/-- A sum of `0`/`1` counts over distinct points, vanishing off `S`, is at most `|S|`. -/
lemma sum_map_le_card_of_nodup {xs : List ℝ} (hnd : xs.Nodup) {S : Finset ℝ} {f : ℝ → ℕ}
    (hf0 : ∀ x ∈ xs, x ∉ S → f x = 0) (hf1 : ∀ x ∈ xs, f x ≤ 1) :
    (xs.map f).sum ≤ S.card := by
  have hsplit : (xs.map f).sum = ((xs.filter (fun x => decide (x ∈ S))).map f).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
        obtain ⟨_, hnd_tail⟩ := List.nodup_cons.mp hnd
        have ih' := ih hnd_tail
          (fun y hy => hf0 y (List.mem_cons_of_mem x hy))
          (fun y hy => hf1 y (List.mem_cons_of_mem x hy))
        by_cases hx : x ∈ S
        · simp only [List.filter_cons, decide_eq_true hx, ↓reduceIte, List.map_cons,
            List.sum_cons, ih']
        · simp only [List.filter_cons, decide_eq_false hx, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons, hf0 x List.mem_cons_self hx, zero_add, ih']
  rw [hsplit]
  set ys := xs.filter (fun x => decide (x ∈ S))
  have hnd_ys : ys.Nodup := hnd.filter _
  have hle_len : (ys.map f).sum ≤ ys.length := by
    have := List.sum_le_length_nsmul (ys.map f) 1 fun v hv => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      exact hf1 y (List.mem_of_mem_filter hy)
    simpa using this
  have hsub : ys.toFinset ⊆ S := by
    intro y hy
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hy)).2
  calc (ys.map f).sum
      ≤ ys.length := hle_len
    _ = ys.toFinset.card := (List.toFinset_card_of_nodup hnd_ys).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- **The counting step.** In a valid chart, the proper segments have distinct left ends and
distinct right ends. So if every end of a segment is free (`Z`) or new (`N`), the segments cost at
most two queries per new end in total. -/
lemma segCost_sum_le {B : Chart} (hB : B.Valid) {segs : List ChartSeg}
    (hS : (⟨segs⟩ : Chart).Valid) {Z N : Finset ℝ}
    (hZ : ∀ x ∈ Z, hitsOpenSeg x B.segs = 0)
    (hN : ∀ s ∈ segs, (s.a ∈ Z ∨ s.a ∈ N) ∧ (s.b ∈ Z ∨ s.b ∈ N)) :
    (segs.map (segCost B)).sum ≤ 2 * N.card := by
  set P := segs.filter (fun s => decide (s.a < s.b)) with hP
  have hsum : ∀ L : List ChartSeg, (L.map (segCost B)).sum =
      ((L.filter (fun s => decide (s.a < s.b))).map (fun s => hitsOpenSeg s.a B.segs)).sum +
      ((L.filter (fun s => decide (s.a < s.b))).map (fun s => hitsOpenSeg s.b B.segs)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons s L ih =>
        by_cases h : s.a < s.b
        · rw [List.filter_cons_of_pos (p := fun s : ChartSeg => decide (s.a < s.b)) (by simpa using h)]
          simp only [List.map_cons, List.sum_cons, ih, segCost, h, ↓reduceIte]
          omega
        · rw [List.filter_cons_of_neg (p := fun s : ChartSeg => decide (s.a < s.b)) (by simpa using h)]
          simp only [List.map_cons, List.sum_cons, ih, segCost, h, ↓reduceIte, zero_add]
  have hPmem : ∀ s ∈ P, s ∈ segs ∧ s.a < s.b := fun s hs => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hs
    exact ⟨h1, of_decide_eq_true h2⟩
  have hPpw : P.Pairwise ChartSeg.Precedes := hS.2.filter _
  have hhits1 : ∀ x : ℝ, hitsOpenSeg x B.segs ≤ 1 := fun _ => hitsOpenSeg_le_one hB.1 hB.2
  have hlt_a : (P.map ChartSeg.a).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hPpw.imp_of_mem fun {s₁ _} h₁ _ hp => (hPmem s₁ h₁).2.trans_le hp.b_le_a
  have hlt_b : (P.map ChartSeg.b).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hPpw.imp_of_mem fun {_ s₂} _ h₂ hp => hp.b_le_a.trans_lt (hPmem s₂ h₂).2
  have ha : (P.map (fun s => hitsOpenSeg s.a B.segs)).sum ≤ N.card := by
    have : P.map (fun s => hitsOpenSeg s.a B.segs) =
        (P.map ChartSeg.a).map (fun x => hitsOpenSeg x B.segs) := by
      rw [List.map_map]; rfl
    rw [this]
    refine sum_map_le_card_of_nodup hlt_a.nodup (fun x hx hxN => ?_) (fun x _ => hhits1 x)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact hZ _ (((hN s (hPmem s hs).1).1).resolve_right hxN)
  have hb : (P.map (fun s => hitsOpenSeg s.b B.segs)).sum ≤ N.card := by
    have : P.map (fun s => hitsOpenSeg s.b B.segs) =
        (P.map ChartSeg.b).map (fun x => hitsOpenSeg x B.segs) := by
      rw [List.map_map]; rfl
    rw [this]
    refine sum_map_le_card_of_nodup hlt_b.nodup (fun x hx hxN => ?_) (fun x _ => hhits1 x)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact hZ _ (((hN s (hPmem s hs).1).2).resolve_right hxN)
  rw [hsum segs, ← hP]
  omega

/-- **The fast reader on a subchart whose ends are old or new** (sharp form): if every end of the
valid chart `S` is an end of `A`, whose ends are ends of `B`, or lies in `N`, then the reader
returns the exact values of `physSubchart B S` with at most `2 |N|` queries. -/
theorem readSubchartValsFast_spec_two {n : ℕ} (V : Fin n → CakeValuation) {B : Chart}
    (hB : B.Valid) (j : Fin n) {wvals : List ℝ}
    (hw : wvals = B.segs.map (fun s => (V j).val (Set.Icc s.a s.b)))
    {A S : Chart} (hA : chartEnds A ⊆ chartEnds B) (hS : S.Valid) {N : Finset ℝ}
    (hN : EndsIn A N S) :
    RWTree.Spec V
      (fun L => L = (physSubchart B S).segs.map (fun u => (V j).val (Set.Icc u.a u.b)))
      (2 * N.card) (readSubchartValsFast B j wvals S.segs) :=
  (readSubchartValsFast_spec_sum V hB j hw S.segs).mono_budget
    (segCost_sum_le hB hS (Z := chartEnds A)
      (fun _ hx => hitsOpenSeg_chartEnds hB (hA hx)) hN)

/-- **The fast reader on a subchart of the coalesced chart** (`readSubchartValsFast_spec`): if
every end of the valid chart `S` that is not an end of the coalesced chart `atomChart F` lies in
`NewEnds`, the reader returns the exact values of `physSubchart B S` with at most
`4 |NewEnds|` queries (in fact `2 |NewEnds|`, see `readSubchartValsFast_spec_two`), however many
segments `B`, `atomChart F` and `S` have. -/
theorem readSubchartValsFast_spec {n : ℕ} (V : Fin n → CakeValuation) {B : Chart}
    (hB : B.Valid) (j : Fin n) {wvals : List ℝ}
    (hw : wvals = B.segs.map (fun s => (V j).val (Set.Icc s.a s.b)))
    {K : ℕ} (F : Fin K → StepFn B) {S : Chart} (hS : S.Valid) {NewEnds : Finset ℝ}
    (hN : ∀ s ∈ S.segs, (s.a ∈ chartEnds (atomChart F) ∨ s.a ∈ NewEnds) ∧
      (s.b ∈ chartEnds (atomChart F) ∨ s.b ∈ NewEnds)) :
    RWTree.Spec V
      (fun L => L = (physSubchart B S).segs.map (fun u => (V j).val (Set.Icc u.a u.b)))
      (4 * NewEnds.card) (readSubchartValsFast B j wvals S.segs) :=
  (readSubchartValsFast_spec_two V hB j hw (atomChart_ends F) hS hN).mono_budget (by omega)

/-- The same for the coalesced bank `atomBank acct plan`. -/
theorem readSubchartValsFast_spec_atomBank {n k : ℕ} (V : Fin n → CakeValuation) {B : Chart}
    (hB : B.Valid) (j : Fin n) {wvals : List ℝ}
    (hw : wvals = B.segs.map (fun s => (V j).val (Set.Icc s.a s.b)))
    (acct : UnspentAccount k B) (plan : RawDivisionPlan k B) {S : Chart} (hS : S.Valid)
    {NewEnds : Finset ℝ} (hN : EndsIn (atomBank acct plan) NewEnds S) :
    RWTree.Spec V
      (fun L => L = (physSubchart B S).segs.map (fun u => (V j).val (Set.Icc u.a u.b)))
      (4 * NewEnds.card) (readSubchartValsFast B j wvals S.segs) :=
  readSubchartValsFast_spec V hB j hw (acctPlanFns acct plan) hS hN

end Reader

/-! ## Section 3: Lifting a coalesced division at two queries per new end and buyer -/

section Lift

/-- Read every child buyer's values of the segments of her physical child bank with the fast
reader. -/
noncomputable def readBankValsFast {n k : ℕ} (B : Chart) (buyers : Fin k ↪ Fin n)
    (bvals : Fin k → List ℝ) (res : PhysicalDivisionResult k) :
    RWTree n (∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ) :=
  seqFinDep fun c => seqFinDep fun a' =>
    readSubchartValsFast B (buyers ((res.child c).buyers a')) (bvals ((res.child c).buyers a'))
      (res.child c).bank.segs

/-- Lift a result computed on a coalesced bank to the physical bank `B`, reading the child banks
with the fast reader. -/
noncomputable def liftResultTreeFast {n k : ℕ} (B : Chart) (buyers : Fin k ↪ Fin n)
    (bvals : Fin k → List ℝ) (res : PhysicalDivisionResult k) :
    RWTree n (PhysicalDivisionResult k) :=
  (readBankValsFast B buyers bvals res).map (liftResultWith B res)

/-- **The fast lift of a division computed on a coalesced bank**: run the tree `t` on the
valuations restricted to `B` (`3` physical queries per simulated query), then read every child
bank with the fast reader. -/
noncomputable def liftDivisionTreeFast {n k : ℕ} (B : Chart) (buyers : Fin k ↪ Fin n)
    (bvals : Fin k → List ℝ) (t : RWTree k (PhysicalDivisionResult k)) :
    RWTree n (PhysicalDivisionResult k) :=
  (DivisionToolkit.simulateTreeOnChart B buyers bvals t).bind (liftResultTreeFast B buyers bvals)

/-- The new ends of every child bank, relative to `A`, weighted by the number of its buyers. -/
noncomputable def endsCost {k : ℕ} (A : Chart) (res : PhysicalDivisionResult k) : ℕ :=
  ∑ c : Fin res.numChildren, (res.child c).k_sub * (newEnds A (res.child c).bank).card

lemma endsCost_le {k : ℕ} {A : Chart} {res : PhysicalDivisionResult k}
    {NewEnds : Fin res.numChildren → Finset ℝ}
    (h : ∀ c, EndsIn A (NewEnds c) (res.child c).bank) :
    endsCost A res ≤ ∑ c : Fin res.numChildren, (res.child c).k_sub * (NewEnds c).card :=
  Finset.sum_le_sum fun c _ =>
    Nat.mul_le_mul_left _ (Finset.card_le_card (newEnds_subset (h c)))

theorem readBankValsFast_spec {n k : ℕ} (V : Fin n → CakeValuation) {B : Chart} (hB : B.Valid)
    (buyers : Fin k ↪ Fin n) {bvals : Fin k → List ℝ}
    (hbvals : ∀ a, bvals a = B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    {A : Chart} (hA : chartEnds A ⊆ chartEnds B) (res : PhysicalDivisionResult k)
    (hbanks : ∀ c : Fin res.numChildren, (res.child c).bank.Valid) :
    SpecDep V
      (fun vals q =>
        (∀ (c : Fin res.numChildren) (a' : Fin (res.child c).k_sub),
          vals c a' = (physSubchart B (res.child c).bank).segs.map
            (fun s => (V (buyers ((res.child c).buyers a'))).val (Set.Icc s.a s.b))) ∧
        q ≤ 2 * endsCost A res)
      (readBankValsFast B buyers bvals res) := by
  have hinner : ∀ c : Fin res.numChildren, SpecDep V
      (fun xs q => (∀ a' : Fin (res.child c).k_sub,
          xs a' = (physSubchart B (res.child c).bank).segs.map
            (fun s => (V (buyers ((res.child c).buyers a'))).val (Set.Icc s.a s.b))) ∧
        q ≤ 2 * ((res.child c).k_sub * (newEnds A (res.child c).bank).card))
      (seqFinDep fun a' => readSubchartValsFast B (buyers ((res.child c).buyers a'))
        (bvals ((res.child c).buyers a')) (res.child c).bank.segs) := by
    intro c
    refine (seqFinDep_specDep fun a' => SpecDep.of_spec
      (readSubchartValsFast_spec_two V hB (buyers ((res.child c).buyers a'))
        (hbvals ((res.child c).buyers a')) hA (hbanks c)
        (endsIn_newEnds A (res.child c).bank))).mono ?_
    rintro xs q ⟨qs, rfl, hqs⟩
    refine ⟨fun a' => (hqs a').1, ?_⟩
    calc ∑ a', qs a' ≤ ∑ _a' : Fin (res.child c).k_sub,
          2 * (newEnds A (res.child c).bank).card :=
          Finset.sum_le_sum fun a' _ => (hqs a').2
      _ = 2 * ((res.child c).k_sub * (newEnds A (res.child c).bank).card) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  refine (seqFinDep_specDep hinner).mono ?_
  rintro vals q ⟨qs, rfl, hqs⟩
  refine ⟨fun c => (hqs c).1, ?_⟩
  unfold endsCost
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => (hqs c).2

variable {n k : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {B B_atom : Chart}
  {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}

/-- **The fast lift, sharp form**: the lifted division is semantically valid on `B`, and it costs
`3` queries per simulated query plus `2` queries per new end of each child bank and buyer of the
child. -/
theorem liftDivisionTreeFast_spec_endsCost (hB : B.Valid) (hsub : B.toSet ⊆ B_atom.toSet)
    (hA : chartEnds B_atom ⊆ chartEnds B) {bvals : Fin k → List ℝ}
    (hbvals : ∀ a, bvals a = B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    {P : PhysicalDivisionResult k → ℕ → Prop} {t : RWTree k (PhysicalDivisionResult k)}
    (ht : SpecDep (fun a => restrictToChart (V (buyers a)) B)
      (fun res m => SemValid (fun a => restrictToChart (V (buyers a)) B)
        (Function.Embedding.refl (Fin k)) B_atom G_div preScores res ∧ P res m) t) :
    SpecDep V
      (fun res' m' => ∃ (res : PhysicalDivisionResult k) (m : ℕ)
          (vals : ∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ),
        P res m ∧ res' = liftResultWith B res vals ∧
        SemValid V buyers B G_div preScores res' ∧ m' ≤ 3 * m + 2 * endsCost B_atom res)
      (liftDivisionTreeFast B buyers bvals t) := by
  have hsim := specDep_of_specN (DivisionToolkit.simulateTreeOnChart_specN V B hB buyers bvals
    hbvals (specN_of_specDep ht))
  refine hsim.bind fun res m₁ ⟨m₀, ⟨hsem, hP⟩, hm₁⟩ => ?_
  unfold liftResultTreeFast
  refine (readBankValsFast_spec V hB buyers hbvals hA res hsem.banks_valid).map
    fun vals q ⟨hvals, hq⟩ =>
      ⟨res, m₀, vals, hP, rfl, semValid_lift hB hsub hsem hvals, by omega⟩

/-- **The fast lift** (`liftDivisionTreeFast_spec`): if every division that `t` returns on the
coalesced bank `B_atom` has child banks whose ends outside the ends of `B_atom` lie in sets
`NewEnds c` with `∑ c, k_sub c · |NewEnds c| ≤ Q_ends`, then the lifted tree on `B` returns a
semantically valid division of `B` within `3 m + 4 Q_ends` queries, where `m` is the query count of
`t`. The bound does not depend on the number of segments of `B`, of `B_atom` or of the banks. -/
theorem liftDivisionTreeFast_spec (hB : B.Valid) (hsub : B.toSet ⊆ B_atom.toSet)
    (hA : chartEnds B_atom ⊆ chartEnds B) {bvals : Fin k → List ℝ}
    (hbvals : ∀ a, bvals a = B.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    {P : PhysicalDivisionResult k → ℕ → Prop} {t : RWTree k (PhysicalDivisionResult k)}
    {Q_ends : ℕ}
    (ht : SpecDep (fun a => restrictToChart (V (buyers a)) B)
      (fun res m => SemValid (fun a => restrictToChart (V (buyers a)) B)
        (Function.Embedding.refl (Fin k)) B_atom G_div preScores res ∧ P res m ∧
        ∃ NewEnds : Fin res.numChildren → Finset ℝ,
          (∀ c, EndsIn B_atom (NewEnds c) (res.child c).bank) ∧
          ∑ c : Fin res.numChildren, (res.child c).k_sub * (NewEnds c).card ≤ Q_ends) t) :
    SpecDep V
      (fun res' m' => ∃ (res : PhysicalDivisionResult k) (m : ℕ)
          (vals : ∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ),
        P res m ∧ res' = liftResultWith B res vals ∧
        SemValid V buyers B G_div preScores res' ∧ m' ≤ 3 * m + 4 * Q_ends)
      (liftDivisionTreeFast B buyers bvals t) := by
  refine (liftDivisionTreeFast_spec_endsCost (P := fun res m => P res m ∧
    ∃ NewEnds : Fin res.numChildren → Finset ℝ,
      (∀ c, EndsIn B_atom (NewEnds c) (res.child c).bank) ∧
      ∑ c : Fin res.numChildren, (res.child c).k_sub * (NewEnds c).card ≤ Q_ends)
    hB hsub hA hbvals ht).mono ?_
  rintro res' m' ⟨res, m, vals, ⟨hP, NE, hNE, hQ⟩, rfl, hsem, hm⟩
  have := endsCost_le hNE
  exact ⟨res, m, vals, hP, rfl, hsem, by omega⟩

/-- **The query bound of a fast lift is a Section B.5 bound**: if the coalesced division meets the
bound `C` with `m` queries and the bound `C'` with `Q` queries, then the lifted division meets the
bound `3 C + 2 C'` with `3 m + 2 Q` queries (or fewer). The closed edges and the largest child are
those of the coalesced division. -/
theorem costOK_lift {C C' m Q m' : ℕ} {res : PhysicalDivisionResult k}
    (vals : ∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ)
    (h₁ : CostOK C G_div res m) (h₂ : CostOK C' G_div res Q) (hm : m' ≤ 3 * m + 2 * Q) :
    CostOK (3 * C + 2 * C') G_div (liftResultWith B res vals) m' := by
  obtain ⟨e₁, he₁, hm₁⟩ := h₁
  obtain ⟨e₂, he₂, hm₂⟩ := h₂
  refine ⟨max e₁ e₂, ?_, ?_⟩
  · rw [liftResultWith_sum_numEdges]
    rcases max_cases e₁ e₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
  · rw [liftResultWith_sup]
    set s := Finset.univ.sup (fun c : Fin res.numChildren => (res.child c).k_sub)
    have h1 : k * e₁ ≤ k * max e₁ e₂ := Nat.mul_le_mul_left _ (le_max_left _ _)
    have h2 : k * e₂ ≤ k * max e₁ e₂ := Nat.mul_le_mul_left _ (le_max_right _ _)
    have h3 : m ≤ C * (k ^ 2 * (1 + (k - s)) + k * max e₁ e₂) :=
      hm₁.trans (Nat.mul_le_mul_left _ (by omega))
    have h4 : Q ≤ C' * (k ^ 2 * (1 + (k - s)) + k * max e₁ e₂) :=
      hm₂.trans (Nat.mul_le_mul_left _ (by omega))
    calc m' ≤ 3 * m + 2 * Q := hm
      _ ≤ 3 * (C * (k ^ 2 * (1 + (k - s)) + k * max e₁ e₂)) +
          2 * (C' * (k ^ 2 * (1 + (k - s)) + k * max e₁ e₂)) := by omega
      _ = (3 * C + 2 * C') * (k ^ 2 * (1 + (k - s)) + k * max e₁ e₂) := by ring

/-- **A fast-lifted division is valid**: semantic validity from the lift, and the Section B.5
bound from `costOK_lift`. -/
theorem valid_liftFast {C C' m Q m' : ℕ} {res : PhysicalDivisionResult k}
    {vals : ∀ c : Fin res.numChildren, Fin (res.child c).k_sub → List ℝ}
    (hsem : SemValid V buyers B G_div preScores (liftResultWith B res vals))
    (h₁ : CostOK C G_div res m) (h₂ : CostOK C' G_div res Q) (hm : m' ≤ 3 * m + 2 * Q) :
    PhysicalDivisionResult.Valid (3 * C + 2 * C') V buyers B G_div preScores
      (liftResultWith B res vals) m' :=
  valid_iff.mpr ⟨hsem, costOK_lift vals h₁ h₂ hm⟩

end Lift

/-! ## Section 4: New piece ends along the Section B.4 controller

Each new end of a recorded chart is read in all `k` rows, and splits one piece into two. So along
any run of the controller, the ends of the final chart are the ends of the initial chart and at
most `m / k` new ends, where `m` is the number of queries on the run, and each new end adds a
piece. -/

section Leaves

/-- Every leaf of a query tree satisfies `P` together with the number of queries on its path,
whatever the answers. -/
def LeavesN {n : ℕ} {α : Type} (P : α → ℕ → Prop) : RWTree n α → Prop
  | .pure x => P x 0
  | .eval _ _ _ next => ∀ r, LeavesN (fun x m => P x (m + 1)) (next r)
  | .cut _ _ _ next => ∀ b, LeavesN (fun x m => P x (m + 1)) (next b)

lemma LeavesN.mono {n : ℕ} {α : Type} {P Q : α → ℕ → Prop}
    {t : RWTree n α} (ht : LeavesN P t) (himp : ∀ x m, P x m → Q x m) :
    LeavesN Q t := by
  induction t generalizing P Q with
  | pure x => exact himp x 0 ht
  | eval _ _ _ _ ih => intro r; exact ih r (ht r) fun x m h => himp x (m + 1) h
  | cut _ _ _ _ ih => intro b; exact ih b (ht b) fun x m h => himp x (m + 1) h

lemma LeavesN.any {n : ℕ} {α : Type} (t : RWTree n α) :
    LeavesN (fun _ _ => True) t := by
  induction t with
  | pure _ => trivial
  | eval _ _ _ _ ih => intro r; exact LeavesN.mono (ih r) fun _ _ _ => trivial
  | cut _ _ _ _ ih => intro b; exact LeavesN.mono (ih b) fun _ _ _ => trivial

lemma LeavesN.bind {n : ℕ} {α β : Type}
    {P₁ : α → ℕ → Prop} {P₂ : β → ℕ → Prop}
    {t₁ : RWTree n α} {t₂ : α → RWTree n β}
    (h₁ : LeavesN P₁ t₁)
    (h₂ : ∀ x m₁, P₁ x m₁ → LeavesN (fun y m₂ => P₂ y (m₁ + m₂)) (t₂ x)) :
    LeavesN P₂ (t₁.bind t₂) := by
  induction t₁ generalizing P₁ P₂ with
  | pure x =>
      exact LeavesN.mono (h₂ x 0 h₁) fun y m₂ h => by simpa using h
  | eval _ _ _ _ ih =>
      intro r
      refine ih r (h₁ r) fun x m₁ hx => ?_
      exact LeavesN.mono (h₂ x (m₁ + 1) hx) fun y m₂ h => by
        rwa [show m₁ + 1 + m₂ = m₁ + m₂ + 1 by omega] at h
  | cut _ _ _ _ ih =>
      intro b
      refine ih b (h₁ b) fun x m₁ hx => ?_
      exact LeavesN.mono (h₂ x (m₁ + 1) hx) fun y m₂ h => by
        rwa [show m₁ + 1 + m₂ = m₁ + m₂ + 1 by omega] at h

lemma specN_and_leavesN {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {post P : α → ℕ → Prop} {t : RWTree n α}
    (hs : PhysicalDivision.SpecN V post t) (hp : LeavesN P t) :
    PhysicalDivision.SpecN V (fun x m => post x m ∧ P x m) t := by
  induction hs generalizing P with
  | pure h0 => exact .pure ⟨h0, hp⟩
  | eval ha hab hb _ ih => exact .eval ha hab hb (ih (hp _))
  | cut ha ha1 ht ht1 _ ih => exact .cut ha ha1 ht ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (hp b)

/-- Two specifications of the same query tree hold together: legal answers follow one path. -/
lemma specN_and {n : ℕ} {V : Fin n → CakeValuation} {α : Type}
    {P Q : α → ℕ → Prop} {t : RWTree n α}
    (hP : PhysicalDivision.SpecN V P t) (hQ : PhysicalDivision.SpecN V Q t) :
    PhysicalDivision.SpecN V (fun x m => P x m ∧ Q x m) t := by
  induction hP generalizing Q with
  | pure hp =>
      cases hQ with
      | pure hq => exact .pure ⟨hp, hq⟩
  | eval ha hab hb _ ih =>
      cases hQ with
      | eval _ _ _ hq => exact .eval ha hab hb (ih hq)
  | cut ha ha1 ht ht1 _ ih =>
      cases hQ with
      | cut _ _ _ _ hq => exact .cut ha ha1 ht ht1 fun b h1 h2 h3 => ih b h1 h2 h3 (hq b h1 h2 h3)

end Leaves

section Grow

variable {k : ℕ} {Color : Type}

open DivisionToolkitV2 in
lemma pieceListEnds_nil' :
    pieceListEnds ([] : List (PhysicalDivision.Piece Color)) = ∅ := by
  simp [pieceListEnds]

open DivisionToolkitV2 in
lemma pieceListEnds_cons' (p : PhysicalDivision.Piece Color)
    (L : List (PhysicalDivision.Piece Color)) :
    pieceListEnds (p :: L) = {p.lo, p.hi} ∪ pieceListEnds L := by
  ext x
  simp only [pieceListEnds, List.map_cons, List.toFinset_cons, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

open DivisionToolkitV2 in
lemma pieceListEnds_append' (L₁ L₂ : List (PhysicalDivision.Piece Color)) :
    pieceListEnds (L₁ ++ L₂) = pieceListEnds L₁ ∪ pieceListEnds L₂ := by
  ext x
  simp only [pieceListEnds, List.map_append, List.toFinset_append, Finset.mem_union]
  tauto

open DivisionToolkitV2 in
lemma pieceListEnds_grantRec' (c : Color) (pick : ℝ → Bool)
    (L : List (PhysicalDivision.RPiece k Color)) :
    pieceListEnds (PhysicalDivision.geo (PhysicalDivision.grantRec c pick L)) =
      pieceListEnds (PhysicalDivision.geo L) := by
  ext x
  simp [pieceListEnds, PhysicalDivision.geo, PhysicalDivision.grantRec, PhysicalDivision.grantPiece]

open DivisionToolkitV2 in
lemma pieceListEnds_resetChart' (L : List (PhysicalDivision.RPiece k Color)) :
    pieceListEnds (PhysicalDivision.geo (PhysicalDivision.resetChart L)) =
      pieceListEnds (PhysicalDivision.geo L) := by
  rw [PhysicalDivision.geo_resetChart]
  ext x; simp [pieceListEnds]

/-- **`A` refines `L` with `m` queries**: the ends of `A` are the ends of `L` and a set `nb` of
new ends, each of which adds a piece and was read in all `k` rows. -/
def Grow (L A : List (PhysicalDivision.RPiece k Color)) (m : ℕ) : Prop :=
  ∃ nb : Finset ℝ,
    DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo A) ⊆
      DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo L) ∪ nb ∧
    nb.card + L.length ≤ A.length ∧ k * nb.card ≤ m

lemma Grow.refl (L : List (PhysicalDivision.RPiece k Color)) : Grow L L 0 :=
  ⟨∅, by simp, by simp, by simp⟩

lemma Grow.of_eq {L A : List (PhysicalDivision.RPiece k Color)}
    (he : DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo A) =
      DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo L))
    (hl : A.length = L.length) (m : ℕ) : Grow L A m :=
  ⟨∅, by rw [he]; simp, by simp [hl], by simp⟩

lemma Grow.mono {L A : List (PhysicalDivision.RPiece k Color)} {m m' : ℕ} (h : Grow L A m)
    (hm : m ≤ m') : Grow L A m' := by
  obtain ⟨nb, h1, h2, h3⟩ := h
  exact ⟨nb, h1, h2, h3.trans hm⟩

lemma card_union_mul_le (k : ℕ) (s t : Finset ℝ) :
    k * (s ∪ t).card ≤ k * s.card + k * t.card := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left k (Finset.card_union_le _ _)

lemma Grow.trans {L A C : List (PhysicalDivision.RPiece k Color)} {m₁ m₂ : ℕ}
    (h₁ : Grow L A m₁) (h₂ : Grow A C m₂) : Grow L C (m₁ + m₂) := by
  obtain ⟨nb₁, h11, h12, h13⟩ := h₁
  obtain ⟨nb₂, h21, h22, h23⟩ := h₂
  refine ⟨nb₁ ∪ nb₂, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp (h21 hz) with h0 | h2
    · rcases Finset.mem_union.mp (h11 h0) with h00 | h1
      · exact Finset.mem_union_left _ h00
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
  · have := Finset.card_union_le nb₁ nb₂
    omega
  · have := card_union_mul_le k nb₁ nb₂
    omega

lemma Grow.append {L₁ L₂ A₁ A₂ : List (PhysicalDivision.RPiece k Color)} {m₁ m₂ : ℕ}
    (h₁ : Grow L₁ A₁ m₁) (h₂ : Grow L₂ A₂ m₂) : Grow (L₁ ++ L₂) (A₁ ++ A₂) (m₁ + m₂) := by
  obtain ⟨nb₁, h11, h12, h13⟩ := h₁
  obtain ⟨nb₂, h21, h22, h23⟩ := h₂
  refine ⟨nb₁ ∪ nb₂, ?_, ?_, ?_⟩
  · simp only [PhysicalDivision.geo_append, pieceListEnds_append']
    intro z hz
    rcases Finset.mem_union.mp hz with hzA | hzB
    · rcases Finset.mem_union.mp (h11 hzA) with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
    · rcases Finset.mem_union.mp (h21 hzB) with h0 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h0)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
  · have := Finset.card_union_le nb₁ nb₂
    simp only [List.length_append]
    omega
  · have := card_union_mul_le k nb₁ nb₂
    omega

lemma readList_leavesN (a b : ℝ) :
    ∀ (is : List (Fin k)),
      LeavesN (fun _ m => m = is.length) (PhysicalDivision.readList a b is)
  | [] => rfl
  | i :: is => by
      dsimp only [PhysicalDivision.readList]
      intro r
      refine LeavesN.bind (readList_leavesN a b is) fun f m₁ hm₁ => ?_
      dsimp only [LeavesN, List.length_cons]
      omega

lemma splitRec_grow (x : ℝ) (s : PhysicalDivision.RPiece k Color) :
    LeavesN (fun A m => Grow [s] A m) (PhysicalDivision.splitRec x s) := by
  unfold PhysicalDivision.splitRec
  split_ifs with h
  · refine LeavesN.bind (readList_leavesN s.1.lo x (List.finRange k)) fun r m₁ hm₁ => ?_
    dsimp only [LeavesN]
    refine ⟨{x}, ?_, by simp, ?_⟩
    · intro z hz
      simp only [PhysicalDivision.geo, List.map_cons, List.map_nil, pieceListEnds_cons',
        pieceListEnds_nil', Finset.union_empty, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hz ⊢
      tauto
    · rw [Finset.card_singleton, mul_one, hm₁, List.length_finRange]
      omega
  · exact Grow.refl _

lemma cutRec_grow (x : ℝ) :
    ∀ (L : List (PhysicalDivision.RPiece k Color)),
      LeavesN (fun A m => Grow L A m) (PhysicalDivision.cutRec x L)
  | [] => Grow.refl []
  | s :: L => by
      dsimp only [PhysicalDivision.cutRec]
      refine LeavesN.bind (splitRec_grow x s) fun A m₁ h₁ => ?_
      refine LeavesN.bind (cutRec_grow x L) fun B m₂ h₂ => ?_
      dsimp only [LeavesN]
      exact (Grow.append h₁ h₂).mono (by omega)

lemma refineRec_grow :
    ∀ (L : List (PhysicalDivision.RPiece k Color)) (cuts : List ℝ),
      LeavesN (fun A m => Grow L A m) (PhysicalDivision.refineRec L cuts)
  | L, [] => Grow.refl L
  | L, x :: xs => by
      dsimp only [PhysicalDivision.refineRec]
      refine LeavesN.bind (cutRec_grow x L) fun L' m₁ h₁ => ?_
      exact LeavesN.mono (refineRec_grow L' xs) fun A m₂ h₂ => Grow.trans h₁ h₂

/-- The chart at the end of an attempt. -/
def b1ResultChart : PhysicalDivision.B1Result k Color → List (PhysicalDivision.RPiece k Color)
  | .done st => st.chart
  | .stopThr st => st.chart
  | .stopBud st => st.chart
  | .fuelOut st => st.chart

lemma failStep_chart (P : PhysicalDivision.B1Params k Color) (bs : List (ℝ → ℝ)) (p : ℝ → ℝ)
    (pick : ℝ → Bool) (L : List (PhysicalDivision.RPiece k Color))
    (st : PhysicalDivision.B1State k Color) :
    (PhysicalDivision.failStep P bs p pick L st).chart = L := by
  unfold PhysicalDivision.failStep
  split_ifs <;> rfl

lemma grant_grow (c : Color) (pick : ℝ → Bool) (L : List (PhysicalDivision.RPiece k Color)) :
    Grow L (PhysicalDivision.grantRec c pick L) 0 :=
  Grow.of_eq (pieceListEnds_grantRec' c pick L) (List.length_map _) 0

lemma reset_grow (L : List (PhysicalDivision.RPiece k Color)) :
    Grow L (PhysicalDivision.resetChart L) 0 :=
  Grow.of_eq (pieceListEnds_resetChart' L) (List.length_map _) 0

/-- **The chart of an attempt grows by read new ends.** -/
lemma b1Loop_grow (P : PhysicalDivision.B1Params k Color)
    (oracle : PhysicalDivision.RoundIn k Color → RWTree k PhysicalDivision.RoundOut)
    (sel : List Color → List (PhysicalDivision.Piece Color) → List (ℝ → ℝ)) :
    ∀ (fuel : ℕ) (st : PhysicalDivision.B1State k Color),
      LeavesN (fun res m => Grow st.chart (b1ResultChart res) m)
        (PhysicalDivision.b1Loop P oracle sel fuel st)
  | 0, st => Grow.refl st.chart
  | fuel + 1, st => by
      dsimp only [PhysicalDivision.b1Loop]
      cases hw : st.waiting with
      | nil =>
          dsimp only [PhysicalDivision.b1Body, LeavesN]
          exact Grow.refl _
      | cons c tail =>
          cases tail with
          | nil =>
              dsimp only [PhysicalDivision.b1Body, LeavesN, b1ResultChart]
              exact grant_grow _ _ _
          | cons c' rest =>
              dsimp only [PhysicalDivision.b1Body]
              split_ifs with h1 h2
              · exact Grow.refl _
              · exact Grow.refl _
              · refine LeavesN.bind (LeavesN.any _) fun out m₀ _ => ?_
                refine LeavesN.bind (refineRec_grow st.chart out.cuts) fun L m₁ h₁ => ?_
                split_ifs with hpass
                · refine LeavesN.mono
                    (b1Loop_grow P oracle sel fuel
                      { st with chart := PhysicalDivision.grantRec c out.pick L,
                                waiting := c' :: rest })
                    fun res m₂ h₂ => ?_
                  dsimp only at h₂
                  exact (Grow.trans h₁ (Grow.trans (grant_grow _ _ _) h₂)).mono (by omega)
                · refine LeavesN.mono
                    (b1Loop_grow P oracle sel fuel
                      (PhysicalDivision.failStep P
                        (sel (c :: c' :: rest) (PhysicalDivision.geo st.chart))
                        (P.target (c :: c' :: rest) c) out.pick L st))
                    fun res m₂ h₂ => ?_
                  rw [failStep_chart] at h₂
                  exact (Grow.trans h₁ h₂).mono (by omega)

/-- The chart of a controller outcome refines `L`: the final chart of a rounded outcome, and the
restored chart of a measured split. -/
def GrowOut {Out : Type} (L : List (PhysicalDivision.RPiece k Color)) :
    PhysicalDivision.DivOutcome k Color Out → ℕ → Prop
  | .rounded _ s1, m => Grow L s1.chart m
  | .measured _ _ inp _, m => Grow L inp.chart m
  | .fuelOut, _ => True

/-- **The chart of the controller grows by read new ends**, across restarts and up to the
restored chart of a measured split. -/
lemma divLoop_grow {Base Out : Type} [DecidableEq Base]
    (D : PhysicalDivision.DivData k Base)
    (oracle : PhysicalDivision.RoundIn k (PhysicalDivision.DColor Base D.p) →
      RWTree k PhysicalDivision.RoundOut)
    (sel : (PhysicalDivision.DColor Base D.p → ℝ → ℝ) →
      List (PhysicalDivision.DColor Base D.p) →
      List (PhysicalDivision.Piece (PhysicalDivision.DColor Base D.p)) → List (ℝ → ℝ))
    (b3 : PhysicalDivision.B3In k (PhysicalDivision.DColor Base D.p) → RWTree k Out) :
    ∀ (fuel : ℕ) (st : PhysicalDivision.DivState k (PhysicalDivision.DColor Base D.p)),
      LeavesN (GrowOut st.chart) (PhysicalDivision.divLoop D oracle sel b3 fuel st)
  | 0, _ => trivial
  | fuel + 1, st => by
      dsimp only [PhysicalDivision.divLoop]
      refine LeavesN.bind
        (b1Loop_grow (D.attP st) oracle (sel (D.rates st.opt))
          (PhysicalDivision.pot (D.attP st) (D.attSt st) + 1) (D.attSt st))
        fun res m₁ h₁ => ?_
      have hst_chart : (D.attSt st).chart = st.chart := rfl
      rw [hst_chart] at h₁
      cases res with
      | done s1 =>
          dsimp only [LeavesN, b1ResultChart] at h₁ ⊢
          exact h₁.mono (by omega)
      | stopBud s1 =>
          dsimp only [b1ResultChart] at h₁
          refine LeavesN.mono (divLoop_grow D oracle sel b3 fuel (D.restart st s1))
            fun out m₂ hout => ?_
          have hr : Grow s1.chart (D.restart st s1).chart 0 := reset_grow s1.chart
          cases out with
          | rounded _ s1' => exact (Grow.trans h₁ (Grow.trans hr hout)).mono (by omega)
          | measured _ _ inp' _ => exact (Grow.trans h₁ (Grow.trans hr hout)).mono (by omega)
          | fuelOut => trivial
      | stopThr s1 =>
          dsimp only [b1ResultChart] at h₁
          refine LeavesN.bind (LeavesN.any _) fun out m₂ _ => ?_
          dsimp only [LeavesN]
          exact (Grow.trans h₁ (reset_grow s1.chart)).mono (by omega)
      | fuelOut _ => trivial

end Grow

/-! ## Section 5: The new ends of a finished `k ≥ 16` attempt -/

section ResEnds

/-- The ends of all child banks of `res` that are not ends of `A`. -/
noncomputable def resNewEnds {k : ℕ} (A : Chart) (res : PhysicalDivisionResult k) : Finset ℝ :=
  Finset.univ.biUnion fun c : Fin res.numChildren => newEnds A (res.child c).bank

lemma resNewEnds_subset {k : ℕ} {A : Chart} {res : PhysicalDivisionResult k} {N : Finset ℝ}
    (h : ∀ c, EndsIn A N (res.child c).bank) : resNewEnds A res ⊆ N :=
  Finset.biUnion_subset.mpr fun c _ => newEnds_subset (h c)

lemma newEnds_subset_resNewEnds {k : ℕ} (A : Chart) (res : PhysicalDivisionResult k)
    (c : Fin res.numChildren) : newEnds A (res.child c).bank ⊆ resNewEnds A res :=
  Finset.subset_biUnion_of_mem (fun c => newEnds A (res.child c).bank) (Finset.mem_univ c)

/-- The children of a division have disjoint sets of buyers, so they have at most `k` buyers in
all. -/
lemma sum_ksub_le {k : ℕ} {res : PhysicalDivisionResult k}
    (hdisj : Pairwise fun c₁ c₂ : Fin res.numChildren =>
      Disjoint (Set.range (res.child c₁).buyers) (Set.range (res.child c₂).buyers)) :
    ∑ c : Fin res.numChildren, (res.child c).k_sub ≤ k := by
  set T : Fin res.numChildren → Finset (Fin k) := fun c => Finset.univ.map (res.child c).buyers
  have hT : ∀ c, (T c).card = (res.child c).k_sub := fun c => by simp [T]
  have hpd : ((Finset.univ : Finset (Fin res.numChildren)) : Set (Fin res.numChildren)).PairwiseDisjoint T := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    simp only [T, Finset.mem_map, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨a₁, rfl⟩ := hx₁
    exact Set.disjoint_left.mp (hdisj hne) ⟨a₁, rfl⟩ hx₂
  calc ∑ c : Fin res.numChildren, (res.child c).k_sub = ∑ c : Fin res.numChildren, (T c).card :=
        Finset.sum_congr rfl fun c _ => (hT c).symm
    _ = (Finset.univ.biUnion T).card := (Finset.card_biUnion hpd).symm
    _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
    _ = k := Fintype.card_fin k

lemma endsCost_le_resNewEnds {k : ℕ} {A : Chart} {res : PhysicalDivisionResult k}
    (hdisj : Pairwise fun c₁ c₂ : Fin res.numChildren =>
      Disjoint (Set.range (res.child c₁).buyers) (Set.range (res.child c₂).buyers)) :
    endsCost A res ≤ k * (resNewEnds A res).card := by
  calc endsCost A res ≤ ∑ c : Fin res.numChildren, (res.child c).k_sub * (resNewEnds A res).card :=
        Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left _
          (Finset.card_le_card (newEnds_subset_resNewEnds A res c))
    _ = (∑ c : Fin res.numChildren, (res.child c).k_sub) * (resNewEnds A res).card :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ k * (resNewEnds A res).card := Nat.mul_le_mul_right _ (sum_ksub_le hdisj)

/-- A chart whose ends lie in `X` has its ends in `E` or `N` when `X` does. -/
lemma endsIn_of_ends {E S : Chart} {N X : Finset ℝ} (hX : X ⊆ chartEnds E ∪ N)
    (hS : ∀ s ∈ S.segs, s.a ∈ X ∧ s.b ∈ X) : EndsIn E N S := fun s hs =>
  ⟨Finset.mem_union.mp (hX (hS s hs).1), Finset.mem_union.mp (hX (hS s hs).2)⟩

end ResEnds

section PieceEnds

variable {k : ℕ} {Color : Type}

lemma lo_mem_pieceListEnds {L : List (PhysicalDivision.Piece Color)} {p : PhysicalDivision.Piece Color}
    (hp : p ∈ L) : p.lo ∈ DivisionToolkitV2.pieceListEnds L := by
  simp only [DivisionToolkitV2.pieceListEnds, Finset.mem_union, List.mem_toFinset, List.mem_map]
  exact Or.inl ⟨p, hp, rfl⟩

lemma hi_mem_pieceListEnds {L : List (PhysicalDivision.Piece Color)} {p : PhysicalDivision.Piece Color}
    (hp : p ∈ L) : p.hi ∈ DivisionToolkitV2.pieceListEnds L := by
  simp only [DivisionToolkitV2.pieceListEnds, Finset.mem_union, List.mem_toFinset, List.mem_map]
  exact Or.inr ⟨p, hp, rfl⟩

lemma mem_segListEnds_a {L : List ChartSeg} {t : ChartSeg} (ht : t ∈ L) :
    t.a ∈ DivisionToolkitV2.segListEnds L := by
  simp only [DivisionToolkitV2.segListEnds, Finset.mem_union, List.mem_toFinset, List.mem_map]
  exact Or.inl ⟨t, ht, rfl⟩

lemma mem_segListEnds_b {L : List ChartSeg} {t : ChartSeg} (ht : t ∈ L) :
    t.b ∈ DivisionToolkitV2.segListEnds L := by
  simp only [DivisionToolkitV2.segListEnds, Finset.mem_union, List.mem_toFinset, List.mem_map]
  exact Or.inr ⟨t, ht, rfl⟩

/-- The ends of a color chart are ends of the pieces of the recorded chart. -/
lemma colorChart_ends [DecidableEq Color] {L : List (PhysicalDivision.RPiece k Color)} {c : Color}
    {s : ChartSeg} (hs : s ∈ (OracleDivSetup.colorChart L c).segs) :
    s.a ∈ DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo L) ∧
      s.b ∈ DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo L) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  have hgeo : p.1 ∈ PhysicalDivision.geo L :=
    List.mem_map_of_mem (OracleDivSetup.mem_ownedSorted.mp hp).1
  exact ⟨lo_mem_pieceListEnds hgeo, hi_mem_pieceListEnds hgeo⟩

/-- The ends of a child bank cut from the recorded pieces are ends of the pieces or of the raw
segments of the bank. -/
lemma childBankOfRaw_ends {L : List (PhysicalDivision.RPiece k Color)} {raw : List ChartSeg}
    {s : ChartSeg}
    (hs : s ∈ (DivisionToolkitV2.childBankOfRaw (K16.pieceChart L) raw).segs) :
    s.a ∈ DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo L) ∪
        DivisionToolkitV2.segListEnds raw ∧
      s.b ∈ DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo L) ∪
        DivisionToolkitV2.segListEnds raw := by
  unfold DivisionToolkitV2.childBankOfRaw at hs
  obtain ⟨t, ht, hst⟩ := List.mem_flatMap.mp hs
  obtain ⟨u, hu, hopt⟩ := List.mem_filterMap.mp hst
  obtain ⟨_, rfl⟩ := ChartSeg.interOpt_some_iff.mp hopt
  obtain ⟨p, hp, rfl⟩ := K16.mem_pieceChart_segs hu
  have hperm := List.perm_insertionSort (fun s₁ s₂ : ChartSeg => s₁.a ≤ s₂.a)
    (raw.filter DivisionToolkit.segNonempty)
  have htraw : t ∈ raw := (List.mem_filter.mp (hperm.subset ht)).1
  have hgeo : p.1 ∈ PhysicalDivision.geo L := List.mem_map_of_mem hp
  dsimp only
  refine ⟨?_, ?_⟩
  · rcases max_choice (DivisionToolkit.pieceToCISeg p.1).a t.a with h | h <;> rw [h]
    · exact Finset.mem_union_left _ (lo_mem_pieceListEnds hgeo)
    · exact Finset.mem_union_right _ (mem_segListEnds_a htraw)
  · rcases min_choice (DivisionToolkit.pieceToCISeg p.1).b t.b with h | h <;> rw [h]
    · exact Finset.mem_union_left _ (hi_mem_pieceListEnds hgeo)
    · exact Finset.mem_union_right _ (mem_segListEnds_b htraw)

end PieceEnds

section K16Ends

open OracleDivSetup OracleDivOutcomes K16

variable {k : ℕ} {I : DivIn k} {exc : Finset (Fin k)}

/-- The ends of the initial chart are ends of `E`. -/
lemma initK_ends :
    DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo (initK I exc)) ⊆ chartEnds I.E := by
  intro x hx
  simp only [DivisionToolkitV2.pieceListEnds, Finset.mem_union, List.mem_toFinset,
    List.mem_map] at hx
  unfold initK DivisionToolkit.stepModeInitChart PhysicalDivision.geo at hx
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    exact a_mem_chartEnds (List.get_mem _ _)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    exact b_mem_chartEnds (List.get_mem _ _)

lemma pieceListEnds_projL (L : List (PhysicalDivision.RPiece k (KCol I exc))) :
    DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo (projL I exc L)) =
      DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo L) := by
  rw [geo_projL]
  ext x
  simp [DivisionToolkitV2.pieceListEnds]

/-- **The final chart of a first-attempt success** has at most `W` pieces more than the initial
chart. -/
lemma first_chart_length_le' {v : Fin k → CakeValuation}
    {s1 : PhysicalDivision.B1State k (KCol I exc)}
    (hpost : PhysicalDivision.DivPost v (mkD I exc) (mkEnv I exc) (post3K I exc v)
      (.rounded (st0 I exc) s1)) :
    s1.chart.length ≤ (initK I exc).length + WK I exc := by
  obtain ⟨hI, -⟩ := hpost
  have hlen := hI.len
  have hgeo : (PhysicalDivision.geo s1.chart).length = s1.chart.length := List.length_map _
  have hgeo0 : (PhysicalDivision.geo (initK I exc)).length = (initK I exc).length :=
    List.length_map _
  have hW := pot_mul_ends_le (I := I) (exc := exc)
    (DivisionToolkitV2.concreteStepRoundEnds_mono _ _) (st0 I exc)
  have hW' : (mkD I exc).W (mkEnv I exc) = WK I exc := rfl
  change (PhysicalDivision.geo s1.chart).length + _ ≤
    (PhysicalDivision.geo (initK I exc)).length + _ at hlen
  omega

/-- **What the fast lift needs from a finished `k ≥ 16` attempt**, with `m` queries. A finished
division is valid with `M` queries for some `M` with `k |N| ≤ 2 M`, where `N` is the set of the
ends of its child banks that are not ends of `E`. A first-attempt success also has `|N| ≤ W` and
`k |N| ≤ m`. -/
def K16EndsPost {n : ℕ} (I : DivIn k) (exc : Finset (Fin k)) (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) : K16StepOutcome k I.posSet.card → ℕ → Prop
  | .done res, m =>
      (∃ M : ℕ, PhysicalDivisionResult.Valid C_div_k16 V buyers I.E I.G I.preScores res M ∧
        k * (resNewEnds I.E res).card ≤ 2 * M) ∧
      ((∃ L : List (PhysicalDivision.RPiece k (SColor k)), res = I.resultOf L ∧
          (resNewEnds I.E res).card ≤ WK I exc ∧ k * (resNewEnds I.E res).card ≤ m) ∨
        ∃ (inp : PhysicalDivision.B3In k (KCol I exc)) (out : MeasuredGap.B3Out k)
          (fs : Fin k → Fin k → ℝ) (l₀ : Fin k) (bv : Bool → Fin k → List ℝ),
          res = (measLayoutK I.E I.posSet
            (DivisionToolkitV2.divB3RefundToMGInput (mkCtx I exc) inp).side
            out fs l₀ inp.chart bv).toResult)
  | .restart _, _ => True

/-- The outcomes of the controller, with the new ends of their charts. -/
theorem processK_ends_spec {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    (hR : I.Recorded (fun a => V (buyers a))) (hF : I.PlanFacts (fun a => V (buyers a)))
    (hk16 : 16 ≤ k) (hacct : I.acct.Valid 84 4 I.G I.preScores (fun a => V (buyers a)))
    (hβ : lam k ^ 30 ≤ I.plan.beta) (hS : 8 * (k : ℝ) * lam k ≤ I.plan.spare)
    (hexc : I.ExcOK (2 * H_levels k + 4) exc) (l₀ : Fin k)
    (hsegs : I.E.segs.length ≤ (1000 * (k + 2)) ^ 10)
    (o : PhysicalDivision.DivOutcome k (KCol I exc) (OutK k)) (m₁ : ℕ)
    (ho : ((PhysicalDivision.DivPost (fun a => V (buyers a)) (mkD I exc) (mkEnv I exc)
        (post3K I exc (fun a => V (buyers a))) o ∧
      m₁ ≤ PhysicalDivision.DivCost (mkD I exc) (mkEnv I exc)
        (DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc)) o) ∧
      ∀ st' s1, o = .rounded st' s1 → st'.opt = none → st' = st0 I exc) ∧
      GrowOut (st0 I exc).chart o m₁) :
    PhysicalDivision.SpecN (fun a => V (buyers a))
      (fun r m₂ => K16Post I exc V buyers r (m₁ + m₂) ∧ K16EndsPost I exc V buyers r (m₁ + m₂))
      (processK I exc l₀ o) := by
  obtain ⟨ho', hgrow⟩ := ho
  refine specN_and (processK_spec hR hF hk16 hacct hβ hS hexc l₀ hsegs o m₁ ho') ?_
  obtain ⟨⟨hpost, hm⟩, hleaf⟩ := ho'
  match o, hpost, hm, hleaf, hgrow with
  | .rounded st s1, hpost, hm, hleaf, hgrow =>
      rcases hopt : st.opt with _ | ⟨Q, c₀⟩
      · have he : processK I exc l₀ (.rounded st s1) =
            .pure (.done (I.resultOf (projL I exc s1.chart))) := by
          simp only [processK, hopt]
        rw [he]
        have hst := hleaf st s1 rfl hopt
        have hval := firstK_valid hR hF hk16 hacct hβ hS hexc hpost hopt hm
        subst hst
        obtain ⟨nb, hsub, hcard, hk⟩ := hgrow
        have hlen := first_chart_length_le' hpost
        have hN : ∀ c, EndsIn I.E nb ((I.resultOf (projL I exc s1.chart)).child c).bank := by
          intro c
          refine endsIn_of_ends (X := DivisionToolkitV2.pieceListEnds
            (PhysicalDivision.geo (projL I exc s1.chart))) ?_ fun s hs => colorChart_ends hs
          rw [pieceListEnds_projL]
          intro x hx
          rcases Finset.mem_union.mp (hsub hx) with h0 | h1
          · exact Finset.mem_union_left _ (initK_ends h0)
          · exact Finset.mem_union_right _ h1
        have hc := Finset.card_le_card (resNewEnds_subset hN)
        have hkc : k * (resNewEnds I.E (I.resultOf (projL I exc s1.chart))).card ≤ k * nb.card :=
          Nat.mul_le_mul_left _ hc
        have hst0 : (st0 I exc).chart = initK I exc := rfl
        rw [hst0] at hcard
        refine PhysicalDivision.SpecN.pure ⟨⟨m₁, hval, by omega⟩,
          Or.inl ⟨_, rfl, by omega, by omega⟩⟩
      · have he : processK I exc l₀ (.rounded st s1) = .pure (.restart ⟨st, s1, Q, c₀⟩) := by
          simp only [processK, hopt]
        rw [he]
        exact PhysicalDivision.SpecN.pure trivial
  | .measured st s1 inp (some (out, fs)), hpost, hm, _, hgrow =>
      have he : processK I exc l₀ (.measured st s1 inp (some (out, fs))) =
          (readBoth inp.chart out).map fun bv =>
            .done (measLayoutK I.E I.posSet
              (DivisionToolkitV2.divB3RefundToMGInput (mkCtx I exc) inp).side
              out fs l₀ inp.chart bv).toResult := by
        simp only [processK]
      rw [he, RWTree.map]
      have hpost' := hpost
      obtain ⟨hP3, -⟩ := hpost'
      obtain ⟨⟨out', fs', u, heq, -, -, -, nb₂, hnb1, hnb2, hnbk⟩, -, -, -⟩ := hP3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
      obtain ⟨nb₁, hsub₁, -, hk₁⟩ := hgrow
      have hst0 : (st0 I exc).chart = initK I exc := rfl
      rw [hst0] at hsub₁
      have hends : ∀ σ, DivisionToolkitV2.mgChartEnds (MeasuredGap.childOf out σ) ⊆
          DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo inp.chart) ∪ nb₂ := by
        intro σ; cases σ
        · exact hnb2
        · exact hnb1
      have hB3 : k * nb₂.card ≤ (mkEnv I exc).c₃ *
          (k * DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc) (some (out, fs))) +
          (mkEnv I exc).L₃ := hnbk
      set DC := PhysicalDivision.DivCost (mkD I exc) (mkEnv I exc)
        (DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc)) (.measured st s1 inp (some (out, fs)))
        with hDC_def
      have hDC : (mkEnv I exc).c₃ *
          (k * DivisionToolkitV2.divB3RefundEPlus (mkCtx I exc) (some (out, fs))) +
          (mkEnv I exc).L₃ ≤ DC := by
        rw [hDC_def]
        show _ ≤ _ + _ + (_ + _)
        omega
      refine PhysicalDivision.SpecN.bind
        (measuredK_valid hR hF hk16 hacct hβ hexc hpost (m₁ := DC) le_rfl l₀)
        fun bv m₂ hval => PhysicalDivision.SpecN.pure ?_
      set res := (measLayoutK I.E I.posSet
        (DivisionToolkitV2.divB3RefundToMGInput (mkCtx I exc) inp).side
        out fs l₀ inp.chart bv).toResult with hres
      have hN : ∀ c, EndsIn I.E (nb₁ ∪ nb₂) (res.child c).bank := by
        intro c
        refine endsIn_of_ends (X := DivisionToolkitV2.pieceListEnds
            (PhysicalDivision.geo inp.chart) ∪
            DivisionToolkitV2.segListEnds (K16.rawOf out (sideOf c))) ?_
          fun s hs => childBankOfRaw_ends hs
        intro x hx
        have hx' : x ∈ DivisionToolkitV2.pieceListEnds (PhysicalDivision.geo inp.chart) ∪ nb₂ := by
          rcases Finset.mem_union.mp hx with h0 | h1
          · exact Finset.mem_union_left _ h0
          · rw [segListEnds_rawOf] at h1
            exact hends _ h1
        rcases Finset.mem_union.mp hx' with h0 | h2
        · rcases Finset.mem_union.mp (hsub₁ h0) with h00 | h1
          · exact Finset.mem_union_left _ (initK_ends h00)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
      have hc := Finset.card_le_card (resNewEnds_subset hN)
      have hkc : k * (resNewEnds I.E res).card ≤ k * nb₁.card + k * nb₂.card :=
        (Nat.mul_le_mul_left _ hc).trans (card_union_mul_le k nb₁ nb₂)
      exact ⟨⟨DC + m₂, hval, by omega⟩, Or.inr ⟨inp, out, fs, l₀, bv, rfl⟩⟩
  | .measured st s1 inp none, hpost, _, _, _ =>
      exfalso
      obtain ⟨⟨⟨out', fs', u, heq, -⟩, -⟩, -⟩ := hpost
      exact absurd heq (by simp)
  | .fuelOut, hpost, _, _, _ => exact absurd hpost id

/-- **The new ends of a `k ≥ 16` attempt** (`k16FirstAttempt_newEnds_le`). Along with
`runK16Attempt_spec`, a finished division `res` with `m` queries satisfies `K16EndsPost`: let `N`
be the set of the ends of its child banks that are not ends of `E`.
* A first-attempt success has `|N| ≤ W`, a polynomial in `k` that does not depend on the number of
  segments of `E`, and `k |N| ≤ m`.
* Every finished division, in particular a measured split, is valid with `M` queries for some `M`
  with `k |N| ≤ 2 M`. So `∑ c, k_sub c · |N| ≤ 2 C_div_k16 (k² (1 + s) + k e₊)` (see
  `k16_endsCost_costOK`). -/
theorem k16FirstAttempt_newEnds_le {n k : ℕ} (V : Fin n → CakeValuation)
    (buyers : Fin k ↪ Fin n) (E : Chart) (bvals : Fin k → List ℝ)
    (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ)
    (acct : UnspentAccount k E) (plan : RawDivisionPlan k E)
    (hk16 : 16 ≤ k) (hE : E.Valid)
    (hbvals : ∀ a : Fin k, bvals a = E.segs.map (fun s => (V (buyers a)).val (Set.Icc s.a s.b)))
    (hint : InternalPlanHyp E G_div preScores acct plan (fun a => V (buyers a))) :
    SpecDep V
      (fun r m =>
        K16Post (k16Input E bvals G_div preScores acct plan)
          (k16Exc (k16Input E bvals G_div preScores acct plan)) V buyers r m ∧
        K16EndsPost (k16Input E bvals G_div preScores acct plan)
          (k16Exc (k16Input E bvals G_div preScores acct plan)) V buyers r m)
      (runK16Attempt buyers E bvals G_div preScores acct plan) := by
  set I := k16Input E bvals G_div preScores acct plan with hI
  set exc := k16Exc I with hexc_def
  have hR : I.Recorded (fun a => V (buyers a)) := ⟨hE, hbvals⟩
  have hF : I.PlanFacts (fun a => V (buyers a)) := DivIn.planFacts hR hint.proper
  have hexc : I.ExcOK (2 * H_levels k + 4) exc := I.exc_spec hint.exc_span
  have hβ : lam k ^ 30 ≤ I.plan.beta := by rw [lam_eq]; exact hint.lam30_le_beta
  have hS : 8 * (k : ℝ) * lam k ≤ I.plan.spare := by
    rw [lam_eq]; exact hint.spare_ge_reserve
  have hk : 0 < k := by omega
  unfold runK16Attempt
  rw [dite_eq_left hk]
  refine OracleDivAtoms.specDep_of_specN (DivisionToolkitV2.specN_relabel buyers ?_)
  unfold attemptK
  exact PhysicalDivision.SpecN.bind
    (specN_and_leavesN
      (OracleDivK16Setup.SpecN.and_leaves
        (loopK_spec hR hF hk16 hint.acct_valid hβ hS hexc hint.segs_le)
        (divLoop_first_leaves _ _ _ _ _ _))
      (divLoop_grow _ _ _ _ _ _))
    fun o m₁ ho => processK_ends_spec hR hF hk16 hint.acct_valid hβ hS hexc ⟨0, hk⟩
      hint.segs_le o m₁ ho

/-- **The weighted new ends of a finished `k ≥ 16` division meet a Section B.5 bound**: with
`e₊` the closed comparisons and `s = k - max k_sub`,
`∑ c, k_sub c · |newEnds E (bank c)| ≤ 2 C_div_k16 (k² (1 + s) + k e₊)`. -/
theorem k16_endsCost_costOK {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {res : PhysicalDivisionResult k} {m : ℕ}
    (h : K16EndsPost I exc V buyers (.done res) m) :
    CostOK (2 * C_div_k16) I.G res (endsCost I.E res) := by
  obtain ⟨⟨M, hval, hM⟩, -⟩ := h
  obtain ⟨hsem, e, he, hMle⟩ := valid_iff.mp hval
  have h1 := endsCost_le_resNewEnds (A := I.E) hsem.buyers_disj
  refine ⟨e, he, ?_⟩
  rw [mul_assoc]
  omega

end K16Ends

end LeanCubic.UpperBound.OracleDivFastLift
