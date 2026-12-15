import LeanAlmostCubic.Model

/-!
# Section 1: Physical charts and recorded intervals

This file formalizes the query conventions of Section 1 of `good_docs/near_cubic.tex`
(PDF p. 1), which Sections 2.1, 4.2 and 4.3 rely on: disjoint physical intervals are ordered
in a chart, with each buyer's value of each interval recorded in a register.

* Tracked intervals (`IsTracked`): every chart interval is `[a, b)` or `[a, b]`, starting from
  the whole cake `[0, 1]` (`cakeInterval`, `cakeChart`).
* Splitting an interval at a register `x` with `a ≤ x ≤ b` into `leftHalf = [a, x)` and
  `rightHalf = [x, b⟩` (the kind of the original). The halves are always disjoint
  (`disjoint_halves`), cover the interval even for `x = a` and `x = b` (`halves_union`), are
  valid (`valid_leftHalf`, `valid_rightHalf`), and their values add up (`val_halves_add`).
* Splitting at several sorted registers `a ≤ x₁ ≤ ⋯ ≤ x_m ≤ b` (`splitAt`, `ChainLE`), with
  pairwise disjoint pieces covering the interval and values adding up (`sum_val_splitAt`).
* Recorded segments (`RecordedSeg`) and charts (`Chart`, `ChartValid`) for a group `B`, with
  prefix stability under extension of the register file (`ChartValid.of_isPrefix`) and
  additivity of the recorded values (`ChartValid.val_chartSet_eq_totalReading`).
* The cut convention: a target `0 ≤ t ≤ P_m` is either a recorded boundary `t = P_q`
  (`ChartValid.boundary_split`, no query needed), or lies strictly inside the value of a
  unique segment (`ChartValid.target_dichotomy`). In the second case a single cut from the start
  of that segment is a valid query (`ChartValid.interior_cut_query`), every legal reply stays
  strictly inside the segment, also on plateaus (`ChartValid.interior_cut_reply_mem`), and the
  reply splits the chart into two charts of values `t` and `P_m - t`
  (`ChartValid.interior_split`, `ChartValid.splitLeft_valid`, `ChartValid.splitRight_valid`).
* Positions in a chart (`ChartPos`), their prefix sets, and chart order comparison
  (`ChartValid.prefixSet_mono`, `ChartValid.val_prefixSet_mono`).
-/

namespace LeanAlmostCubic.Section1

open Set MeasureTheory

variable {n : ℕ}

/-! ### Finite unions over lists -/

lemma biUnion_list_cons {α : Type*} (f : α → Set ℝ) (a : α) (L : List α) :
    (⋃ x ∈ a :: L, f x) = f a ∪ ⋃ x ∈ L, f x := by
  ext y; simp

lemma biUnion_list_append {α : Type*} (f : α → Set ℝ) (L₁ L₂ : List α) :
    (⋃ x ∈ L₁ ++ L₂, f x) = (⋃ x ∈ L₁, f x) ∪ ⋃ x ∈ L₂, f x := by
  ext y; simp [or_and_right, exists_or]

lemma measurableSet_biUnion_list {α : Type*} {f : α → Set ℝ} {L : List α}
    (h : ∀ x ∈ L, MeasurableSet (f x)) : MeasurableSet (⋃ x ∈ L, f x) := by
  induction L with
  | nil => simp
  | cons a L ih =>
      rw [biUnion_list_cons]
      exact (h a List.mem_cons_self).union (ih fun x hx => h x (List.mem_cons_of_mem a hx))

lemma disjoint_biUnion_list {α β : Type*} {f : α → Set ℝ} {g : β → Set ℝ} {L₁ : List α}
    {L₂ : List β} (h : ∀ x ∈ L₁, ∀ y ∈ L₂, Disjoint (f x) (g y)) :
    Disjoint (⋃ x ∈ L₁, f x) (⋃ y ∈ L₂, g y) := by
  exact Set.disjoint_iUnion₂_left.mpr fun x hx =>
    Set.disjoint_iUnion₂_right.mpr fun y hy => h x hx y hy

/-- The value of a finite union of pairwise disjoint measurable sets is the sum of their
values. -/
lemma val_biUnion_list (v : CakeValuation) {α : Type*} {f : α → Set ℝ} {L : List α}
    (hm : ∀ x ∈ L, MeasurableSet (f x)) (hd : L.Pairwise fun x y => Disjoint (f x) (f y)) :
    v.val (⋃ x ∈ L, f x) = (L.map fun x => v.val (f x)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      rw [List.pairwise_cons] at hd
      have hm' : ∀ x ∈ L, MeasurableSet (f x) := fun x hx => hm x (List.mem_cons_of_mem a hx)
      rw [biUnion_list_cons, v.val_union_disjoint, ih hm' hd.2, List.map_cons, List.sum_cons]
      · simp only [Set.disjoint_iUnion_right]
        exact fun x hx => hd.1 x hx
      · exact measurableSet_biUnion_list hm'

/-! ### Tracked intervals -/

/-- The kinds `[a, b)` and `[a, b]` of the intervals in a chart. -/
def IsTrackedKind (k : IntervalKind) : Prop := k = .Ico ∨ k = .Icc

/-- A register interval of kind `[a, b)` or `[a, b]`. -/
def IsTracked (I : RegInterval) : Prop := IsTrackedKind I.kind

/-- A register interval `[a, b)` or `[a, b]`, the intervals of a physical chart. -/
def TrackedInterval : Type := {I : RegInterval // IsTracked I}

lemma IsTrackedKind.Ico_subset_toSet {k : IntervalKind} (hk : IsTrackedKind k) (a b : ℝ) :
    Ico a b ⊆ k.toSet a b := by
  rcases hk with rfl | rfl
  · exact subset_rfl
  · exact Ico_subset_Icc_self

lemma IsTrackedKind.Ico_union_toSet {k : IntervalKind} (hk : IsTrackedKind k) {a x b : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) : Ico a x ∪ k.toSet x b = k.toSet a b := by
  rcases hk with rfl | rfl
  · exact Ico_union_Ico_eq_Ico hax hxb
  · exact Ico_union_Icc_eq_Icc hax hxb

/-- `[a, x)` never meets an interval that starts at `x`. -/
lemma disjoint_Ico_toSet (k : IntervalKind) (a x b : ℝ) : Disjoint (Ico a x) (k.toSet x b) :=
  Set.disjoint_left.mpr fun _ hy hy' => (not_le.mpr hy.2) (k.toSet_subset_Icc x b hy').1

lemma IsTracked.Ico_subset_toSet {regs : List ℝ} {I : RegInterval} (hI : IsTracked I) :
    Ico (evalReg regs I.leftReg) (evalReg regs I.rightReg) ⊆ I.toSet regs :=
  IsTrackedKind.Ico_subset_toSet hI _ _

/-- The initial cake `[0, 1]`, read from a register holding `0` and a register holding `1`. -/
def cakeInterval (rZero rOne : Reg) : RegInterval := ⟨.Icc, rZero, rOne⟩

lemma isTracked_cakeInterval (rZero rOne : Reg) : IsTracked (cakeInterval rZero rOne) :=
  Or.inr rfl

lemma cakeInterval_toSet {regs : List ℝ} {rZero rOne : Reg} (h0 : evalReg regs rZero = 0)
    (h1 : evalReg regs rOne = 1) : (cakeInterval rZero rOne).toSet regs = Cake := by
  simp [cakeInterval, RegInterval.toSet, IntervalKind.toSet, h0, h1, Cake]

lemma valid_cakeInterval {regs : List ℝ} {rZero rOne : Reg} (hz : rZero < regs.length)
    (ho : rOne < regs.length) (h0 : evalReg regs rZero = 0) (h1 : evalReg regs rOne = 1) :
    ValidRegInterval regs (cakeInterval rZero rOne) := by
  refine ⟨hz, ho, ?_, ?_, ?_⟩ <;> simp [cakeInterval, h0, h1]

/-! ### Splitting an interval at one point -/

/-- The left part `[a, x)` of `I` split at the register `rx`. -/
def leftHalf (I : RegInterval) (rx : Reg) : RegInterval := ⟨.Ico, I.leftReg, rx⟩

/-- The right part `[x, b)` or `[x, b]` (the kind of `I`) of `I` split at the register `rx`. -/
def rightHalf (I : RegInterval) (rx : Reg) : RegInterval := ⟨I.kind, rx, I.rightReg⟩

section Halves

variable {regs : List ℝ} {I : RegInterval} {rx : Reg}

@[simp]
lemma leftHalf_toSet :
    (leftHalf I rx).toSet regs = Ico (evalReg regs I.leftReg) (evalReg regs rx) := rfl

@[simp]
lemma rightHalf_toSet :
    (rightHalf I rx).toSet regs = I.kind.toSet (evalReg regs rx) (evalReg regs I.rightReg) := rfl

lemma isTracked_leftHalf (I : RegInterval) (rx : Reg) : IsTracked (leftHalf I rx) := Or.inl rfl

lemma isTracked_rightHalf (hI : IsTracked I) (rx : Reg) : IsTracked (rightHalf I rx) := hI

/-- The two halves are disjoint for every split point, without any order condition. -/
lemma disjoint_halves (regs : List ℝ) (I : RegInterval) (rx : Reg) :
    Disjoint ((leftHalf I rx).toSet regs) ((rightHalf I rx).toSet regs) :=
  disjoint_Ico_toSet _ _ _ _

/-- For `a ≤ x ≤ b`, including `x = a` and `x = b`, the two halves cover `I`. -/
lemma halves_union (hI : IsTracked I) (hax : evalReg regs I.leftReg ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ evalReg regs I.rightReg) :
    (leftHalf I rx).toSet regs ∪ (rightHalf I rx).toSet regs = I.toSet regs :=
  IsTrackedKind.Ico_union_toSet hI hax hxb

lemma leftHalf_subset (hI : IsTracked I) (hax : evalReg regs I.leftReg ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ evalReg regs I.rightReg) :
    (leftHalf I rx).toSet regs ⊆ I.toSet regs :=
  (halves_union hI hax hxb).symm ▸ subset_union_left

lemma rightHalf_subset (hI : IsTracked I) (hax : evalReg regs I.leftReg ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ evalReg regs I.rightReg) :
    (rightHalf I rx).toSet regs ⊆ I.toSet regs :=
  (halves_union hI hax hxb).symm ▸ subset_union_right

lemma valid_leftHalf (hI : ValidRegInterval regs I) (hrx : rx < regs.length)
    (hax : evalReg regs I.leftReg ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ evalReg regs I.rightReg) :
    ValidRegInterval regs (leftHalf I rx) :=
  ⟨hI.1, hrx, hI.2.2.1, hax, hxb.trans hI.2.2.2.2⟩

lemma valid_rightHalf (hI : ValidRegInterval regs I) (hrx : rx < regs.length)
    (hax : evalReg regs I.leftReg ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ evalReg regs I.rightReg) :
    ValidRegInterval regs (rightHalf I rx) :=
  ⟨hrx, hI.2.1, hI.2.2.1.trans hax, hxb, hI.2.2.2.2⟩

lemma val_leftHalf (v : CakeValuation) (hax : evalReg regs I.leftReg ≤ evalReg regs rx) :
    v.val ((leftHalf I rx).toSet regs) =
      v.val (Icc (evalReg regs I.leftReg) (evalReg regs rx)) :=
  v.val_Ico_eq_Icc hax

lemma val_rightHalf (v : CakeValuation) (hxb : evalReg regs rx ≤ evalReg regs I.rightReg) :
    v.val ((rightHalf I rx).toSet regs) =
      v.val (Icc (evalReg regs rx) (evalReg regs I.rightReg)) :=
  v.val_toSet _ hxb

lemma val_halves_add (v : CakeValuation) (hI : IsTracked I)
    (hax : evalReg regs I.leftReg ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ evalReg regs I.rightReg) :
    v.val ((leftHalf I rx).toSet regs) + v.val ((rightHalf I rx).toSet regs) =
      v.val (I.toSet regs) := by
  rw [← halves_union hI hax hxb, v.val_union_disjoint (disjoint_halves regs I rx)
    (IntervalKind.measurableSet_toSet _ _ _)]

end Halves

/-- `V([a, x]) + V([x, b]) = V([a, b])` for `a ≤ x ≤ b`. -/
lemma val_Icc_add (v : CakeValuation) {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    v.val (Icc a x) + v.val (Icc x b) = v.val (Icc a b) := by
  rw [← v.val_Ico_eq_Icc hax, ← Ico_union_Icc_eq_Icc hax hxb,
    v.val_union_disjoint (show Disjoint (Ico a x) (Icc x b) from disjoint_Ico_toSet .Icc a x b)
      measurableSet_Icc]

/-! ### Splitting an interval at several points -/

/-- `ChainLE regs l [x₁, …, x_m] r` says `l ≤ x₁ ≤ ⋯ ≤ x_m ≤ r` for the register contents. -/
def ChainLE (regs : List ℝ) : Reg → List Reg → Reg → Prop
  | l, [], r => evalReg regs l ≤ evalReg regs r
  | l, x :: xs, r => evalReg regs l ≤ evalReg regs x ∧ ChainLE regs x xs r

lemma ChainLE.le {regs : List ℝ} {l r : Reg} {xs : List Reg} (h : ChainLE regs l xs r) :
    evalReg regs l ≤ evalReg regs r := by
  induction xs generalizing l with
  | nil => exact h
  | cons x xs ih => exact h.1.trans (ih h.2)

/-- `splitAt I [x₁, …, x_m]` is `[a, x₁), [x₁, x₂), …, [x_m, b⟩`, where the last interval
has the kind of `I`. -/
def splitAt (I : RegInterval) : List Reg → List RegInterval
  | [] => [I]
  | r :: rs => leftHalf I r :: splitAt (rightHalf I r) rs

section SplitAt

variable {regs : List ℝ}

@[simp]
lemma splitAt_nil (I : RegInterval) : splitAt I [] = [I] := rfl

@[simp]
lemma splitAt_cons (I : RegInterval) (r : Reg) (rs : List Reg) :
    splitAt I (r :: rs) = leftHalf I r :: splitAt (rightHalf I r) rs := rfl

@[simp]
lemma length_splitAt (I : RegInterval) (rxs : List Reg) :
    (splitAt I rxs).length = rxs.length + 1 := by
  induction rxs generalizing I with
  | nil => rfl
  | cons r rs ih => simp [ih]

/-- The left endpoints of the pieces are `a, x₁, …, x_m`. -/
lemma map_leftReg_splitAt (I : RegInterval) (rxs : List Reg) :
    (splitAt I rxs).map RegInterval.leftReg = I.leftReg :: rxs := by
  induction rxs generalizing I with
  | nil => rfl
  | cons r rs ih => simp [ih, leftHalf, rightHalf]

/-- The right endpoints of the pieces are `x₁, …, x_m, b`. -/
lemma map_rightReg_splitAt (I : RegInterval) (rxs : List Reg) :
    (splitAt I rxs).map RegInterval.rightReg = rxs ++ [I.rightReg] := by
  induction rxs generalizing I with
  | nil => rfl
  | cons r rs ih => simp [ih, leftHalf, rightHalf]

/-- All pieces are half-open except the last one, which has the kind of `I`. -/
lemma map_kind_splitAt (I : RegInterval) (rxs : List Reg) :
    (splitAt I rxs).map RegInterval.kind = List.replicate rxs.length .Ico ++ [I.kind] := by
  induction rxs generalizing I with
  | nil => rfl
  | cons r rs ih => simp [ih, leftHalf, rightHalf, List.replicate_succ]

lemma isTracked_of_mem_splitAt {I : RegInterval} (hI : IsTracked I) {rxs : List Reg} :
    ∀ J ∈ splitAt I rxs, IsTracked J := by
  induction rxs generalizing I with
  | nil => simpa using hI
  | cons r rs ih =>
      intro J hJ
      rcases List.mem_cons.mp hJ with rfl | hJ
      · exact isTracked_leftHalf I r
      · exact ih (isTracked_rightHalf hI r) J hJ

lemma valid_of_mem_splitAt {I : RegInterval} (hI : ValidRegInterval regs I) {rxs : List Reg}
    (hrxs : ∀ r ∈ rxs, r < regs.length) (hch : ChainLE regs I.leftReg rxs I.rightReg) :
    ∀ J ∈ splitAt I rxs, ValidRegInterval regs J := by
  induction rxs generalizing I with
  | nil => simpa using hI
  | cons r rs ih =>
      intro J hJ
      have hr : r < regs.length := hrxs r List.mem_cons_self
      have hxb : evalReg regs r ≤ evalReg regs I.rightReg := ChainLE.le hch.2
      rcases List.mem_cons.mp hJ with rfl | hJ
      · exact valid_leftHalf hI hr hch.1 hxb
      · exact ih (valid_rightHalf hI hr hch.1 hxb)
          (fun r' hr' => hrxs r' (List.mem_cons_of_mem r hr')) hch.2 J hJ

/-- The pieces of `splitAt I rxs` cover `I`. -/
lemma evalBundle_splitAt {I : RegInterval} (hI : IsTracked I) {rxs : List Reg}
    (hch : ChainLE regs I.leftReg rxs I.rightReg) :
    evalBundle regs (splitAt I rxs) = I.toSet regs := by
  induction rxs generalizing I with
  | nil => simp [evalBundle]
  | cons r rs ih =>
      have hxb : evalReg regs r ≤ evalReg regs I.rightReg := ChainLE.le hch.2
      rw [splitAt_cons, evalBundle, biUnion_list_cons, ← evalBundle,
        ih (isTracked_rightHalf hI r) hch.2, halves_union hI hch.1 hxb]

lemma subset_of_mem_splitAt {I : RegInterval} (hI : IsTracked I) {rxs : List Reg}
    (hch : ChainLE regs I.leftReg rxs I.rightReg) :
    ∀ J ∈ splitAt I rxs, J.toSet regs ⊆ I.toSet regs := fun J hJ => by
  rw [← evalBundle_splitAt hI hch]
  exact Set.subset_iUnion₂ (s := fun (K : RegInterval) (_ : K ∈ splitAt I rxs) => K.toSet regs)
    J hJ

/-- The pieces of `splitAt I rxs` are pairwise disjoint. -/
lemma pairwise_disjoint_splitAt {I : RegInterval} (hI : IsTracked I) {rxs : List Reg}
    (hch : ChainLE regs I.leftReg rxs I.rightReg) :
    (splitAt I rxs).Pairwise fun J K => Disjoint (J.toSet regs) (K.toSet regs) := by
  induction rxs generalizing I with
  | nil => simp
  | cons r rs ih =>
      rw [splitAt_cons, List.pairwise_cons]
      refine ⟨fun K hK => ?_, ih (isTracked_rightHalf hI r) hch.2⟩
      exact (disjoint_halves regs I r).mono_right
        (subset_of_mem_splitAt (isTracked_rightHalf hI r) hch.2 K hK)

/-- The values of the pieces of `splitAt I rxs` add up to the value of `I`. -/
lemma sum_val_splitAt (v : CakeValuation) {I : RegInterval} (hI : IsTracked I)
    {rxs : List Reg} (hch : ChainLE regs I.leftReg rxs I.rightReg) :
    ((splitAt I rxs).map fun J => v.val (J.toSet regs)).sum = v.val (I.toSet regs) := by
  have h := val_biUnion_list v (f := fun J : RegInterval => J.toSet regs) (L := splitAt I rxs)
    (fun J _ => IntervalKind.measurableSet_toSet _ _ _) (pairwise_disjoint_splitAt hI hch)
  rw [← h]
  exact congrArg v.val (evalBundle_splitAt hI hch)

end SplitAt

/-! ### Recorded segments -/

/-- A chart interval `seg` together with, for each buyer `i`, the register `valReg i` that
records `V_i(seg)`. Only the registers of the buyers in the active group are meaningful. -/
structure RecordedSeg (n : ℕ) where
  seg : RegInterval
  valReg : Fin n → Reg

instance : Inhabited (RecordedSeg n) := ⟨⟨⟨.Icc, 0, 0⟩, fun _ => 0⟩⟩

/-- `s` is a valid recorded segment for the group `B`: it is `[a, b)` or `[a, b]` with
`0 ≤ a ≤ b ≤ 1`, and it records the exact value `V_i(s)` of every buyer `i ∈ B`. -/
structure RecordedSeg.Valid (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (s : RecordedSeg n) : Prop where
  tracked : IsTracked s.seg
  valid : ValidRegInterval regs s.seg
  valReg_lt : ∀ i ∈ B, s.valReg i < regs.length
  reading_eq : ∀ i ∈ B, evalReg regs (s.valReg i) = (V i).val (s.seg.toSet regs)

namespace RecordedSeg

variable {regs regs' : List ℝ} {V : Fin n → CakeValuation} {B B' : Finset (Fin n)}
  {s : RecordedSeg n}

lemma Valid.mono (hs : s.Valid regs V B) (hB : B' ⊆ B) : s.Valid regs V B' :=
  ⟨hs.tracked, hs.valid, fun i hi => hs.valReg_lt i (hB hi), fun i hi => hs.reading_eq i (hB hi)⟩

/-- Prefix stability: extending the register file keeps the interval. -/
lemma Valid.toSet_of_isPrefix (hs : s.Valid regs V B) (h : regs <+: regs') :
    s.seg.toSet regs' = s.seg.toSet regs :=
  RegInterval.toSet_of_isPrefix h hs.valid

/-- Prefix stability: extending the register file keeps the recorded values. -/
lemma Valid.reading_of_isPrefix (hs : s.Valid regs V B) (h : regs <+: regs') {i : Fin n}
    (hi : i ∈ B) : evalReg regs' (s.valReg i) = evalReg regs (s.valReg i) :=
  evalReg_of_isPrefix h (hs.valReg_lt i hi)

/-- Prefix stability: a valid recorded segment stays valid when the register file is
extended. -/
lemma Valid.of_isPrefix (hs : s.Valid regs V B) (h : regs <+: regs') : s.Valid regs' V B :=
  ⟨hs.tracked, hs.valid.of_isPrefix h, fun i hi => lt_length_of_isPrefix h (hs.valReg_lt i hi),
    fun i hi => by rw [hs.reading_of_isPrefix h hi, hs.toSet_of_isPrefix h, hs.reading_eq i hi]⟩

lemma Valid.measurableSet (_hs : s.Valid regs V B) : MeasurableSet (s.seg.toSet regs) :=
  IntervalKind.measurableSet_toSet _ _ _

lemma Valid.left_le_right (hs : s.Valid regs V B) :
    evalReg regs s.seg.leftReg ≤ evalReg regs s.seg.rightReg :=
  hs.valid.2.2.2.1

/-- The value of a valid recorded segment is the value of the closed interval `[a, b]`. -/
lemma Valid.val_eq_Icc (hs : s.Valid regs V B) (v : CakeValuation) :
    v.val (s.seg.toSet regs) = v.val (Icc (evalReg regs s.seg.leftReg)
      (evalReg regs s.seg.rightReg)) :=
  v.val_toSet _ hs.left_le_right

lemma Valid.reading_nonneg (hs : s.Valid regs V B) {i : Fin n} (hi : i ∈ B) :
    0 ≤ evalReg regs (s.valReg i) :=
  (hs.reading_eq i hi).symm ▸ (V i).val_nonneg _

end RecordedSeg

/-! ### Charts -/

/-- An ordered chart: a list of recorded segments `s_0, …, s_{m-1}` of disjoint physical
intervals. -/
abbrev Chart (n : ℕ) := List (RecordedSeg n)

/-- The cake covered by a chart. -/
def chartSet (regs : List ℝ) (C : Chart n) : Set ℝ := ⋃ s ∈ C, s.seg.toSet regs

/-- The register intervals of a chart, as an output bundle. -/
def chartSegs (C : Chart n) : List RegInterval := C.map RecordedSeg.seg

/-- The readings `V_i(s_0), …, V_i(s_{m-1})` recorded in a chart for buyer `i`. -/
def readings (regs : List ℝ) (C : Chart n) (i : Fin n) : List ℝ :=
  C.map fun s => evalReg regs (s.valReg i)

/-- The recorded prefix value `P_q = ∑_{r < q} V_i(s_r)`. -/
def prefixReading (regs : List ℝ) (C : Chart n) (i : Fin n) (q : ℕ) : ℝ :=
  ((readings regs C i).take q).sum

/-- The recorded total value `P_m = ∑_{r < m} V_i(s_r)`. -/
def totalReading (regs : List ℝ) (C : Chart n) (i : Fin n) : ℝ :=
  (readings regs C i).sum

/-- A chart is valid for the group `B` if its segments are valid recorded segments for `B`
whose intervals are pairwise disjoint. -/
structure ChartValid (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (C : Chart n) : Prop where
  seg_valid : ∀ s ∈ C, s.Valid regs V B
  pairwise_disjoint : C.Pairwise fun s t => Disjoint (s.seg.toSet regs) (t.seg.toSet regs)

section ChartBasics

variable {regs regs' : List ℝ} {V : Fin n → CakeValuation} {B B' : Finset (Fin n)}
  {C C' : Chart n}

@[simp]
lemma chartSet_nil : chartSet regs ([] : Chart n) = ∅ := by simp [chartSet]

lemma chartSet_cons (s : RecordedSeg n) (C : Chart n) :
    chartSet regs (s :: C) = s.seg.toSet regs ∪ chartSet regs C :=
  biUnion_list_cons _ _ _

lemma chartSet_append (C₁ C₂ : Chart n) :
    chartSet regs (C₁ ++ C₂) = chartSet regs C₁ ∪ chartSet regs C₂ :=
  biUnion_list_append _ _ _

lemma subset_chartSet {s : RecordedSeg n} (hs : s ∈ C) : s.seg.toSet regs ⊆ chartSet regs C :=
  Set.subset_iUnion₂ (s := fun (t : RecordedSeg n) (_ : t ∈ C) => t.seg.toSet regs) s hs

lemma chartSet_mono (h : List.Sublist C' C) : chartSet regs C' ⊆ chartSet regs C :=
  Set.iUnion₂_subset fun _ hs => subset_chartSet (h.subset hs)

lemma evalBundle_chartSegs (regs : List ℝ) (C : Chart n) :
    evalBundle regs (chartSegs C) = chartSet regs C := by
  ext x; simp [evalBundle, chartSegs, chartSet]

@[simp]
lemma length_readings (regs : List ℝ) (C : Chart n) (i : Fin n) :
    (readings regs C i).length = C.length := by
  simp [readings]

lemma readings_take (regs : List ℝ) (C : Chart n) (i : Fin n) (q : ℕ) :
    readings regs (C.take q) i = (readings regs C i).take q := by
  simp [readings, List.map_take]

lemma readings_drop (regs : List ℝ) (C : Chart n) (i : Fin n) (q : ℕ) :
    readings regs (C.drop q) i = (readings regs C i).drop q := by
  simp [readings, List.map_drop]

lemma prefixReading_zero (regs : List ℝ) (C : Chart n) (i : Fin n) :
    prefixReading regs C i 0 = 0 := by
  simp [prefixReading]

lemma prefixReading_length (regs : List ℝ) (C : Chart n) (i : Fin n) :
    prefixReading regs C i C.length = totalReading regs C i := by
  rw [prefixReading, totalReading, ← length_readings regs C i, List.take_length]

lemma prefixReading_eq_totalReading_take (regs : List ℝ) (C : Chart n) (i : Fin n) (q : ℕ) :
    prefixReading regs C i q = totalReading regs (C.take q) i := by
  simp [prefixReading, totalReading, readings_take]

lemma ChartValid.nil : ChartValid regs V B ([] : Chart n) :=
  ⟨by simp, List.Pairwise.nil⟩

lemma ChartValid.mono (hC : ChartValid regs V B C) (hB : B' ⊆ B) : ChartValid regs V B' C :=
  ⟨fun s hs => (hC.seg_valid s hs).mono hB, hC.pairwise_disjoint⟩

lemma ChartValid.sublist (hC : ChartValid regs V B C) (h : List.Sublist C' C) : ChartValid regs V B C' :=
  ⟨fun s hs => hC.seg_valid s (h.subset hs), hC.pairwise_disjoint.sublist h⟩

lemma ChartValid.take (hC : ChartValid regs V B C) (q : ℕ) : ChartValid regs V B (C.take q) :=
  hC.sublist (List.take_sublist q C)

lemma ChartValid.drop (hC : ChartValid regs V B C) (q : ℕ) : ChartValid regs V B (C.drop q) :=
  hC.sublist (List.drop_sublist q C)

/-- Prefix stability: extending the register file keeps the cake of a valid chart. -/
lemma ChartValid.chartSet_of_isPrefix (hC : ChartValid regs V B C) (h : regs <+: regs') :
    chartSet regs' C = chartSet regs C :=
  Set.iUnion₂_congr fun s hs => (hC.seg_valid s hs).toSet_of_isPrefix h

/-- Prefix stability: extending the register file keeps the readings of a valid chart. -/
lemma ChartValid.readings_of_isPrefix (hC : ChartValid regs V B C) (h : regs <+: regs')
    {i : Fin n} (hi : i ∈ B) : readings regs' C i = readings regs C i :=
  List.map_congr_left fun s hs => (hC.seg_valid s hs).reading_of_isPrefix h hi

/-- Prefix stability: a valid chart stays valid when the register file is extended. -/
lemma ChartValid.of_isPrefix (hC : ChartValid regs V B C) (h : regs <+: regs') :
    ChartValid regs' V B C := by
  refine ⟨fun s hs => (hC.seg_valid s hs).of_isPrefix h, ?_⟩
  refine hC.pairwise_disjoint.imp_of_mem fun {s t} hs ht hd => ?_
  rw [(hC.seg_valid s hs).toSet_of_isPrefix h, (hC.seg_valid t ht).toSet_of_isPrefix h]
  exact hd

lemma ChartValid.measurableSet (hC : ChartValid regs V B C) :
    MeasurableSet (chartSet regs C) :=
  measurableSet_biUnion_list fun s hs => (hC.seg_valid s hs).measurableSet

lemma ChartValid.isCakeBundle (hC : ChartValid regs V B C) : IsCakeBundle (chartSet regs C) := by
  refine ⟨C.map fun s => s.seg.toSet regs, ?_, ?_⟩
  · intro J hJ
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hJ
    exact (hC.seg_valid s hs).valid.isCakeInterval
  · ext x; simp [chartSet]

lemma ChartValid.subset_cake (hC : ChartValid regs V B C) : chartSet regs C ⊆ Cake :=
  hC.isCakeBundle.subset_cake

/-- Additivity of true values on a valid chart, for every buyer. -/
lemma ChartValid.val_chartSet (hC : ChartValid regs V B C) (v : CakeValuation) :
    v.val (chartSet regs C) = (C.map fun s => v.val (s.seg.toSet regs)).sum :=
  val_biUnion_list v (fun s hs => (hC.seg_valid s hs).measurableSet) hC.pairwise_disjoint

/-- Additivity of recorded values on a valid chart: for every buyer `i ∈ B`,
`V_i(⋃ s ∈ C, s) = ∑ s ∈ C, (recorded V_i(s))`. -/
lemma ChartValid.val_chartSet_eq_totalReading (hC : ChartValid regs V B C) {i : Fin n}
    (hi : i ∈ B) : (V i).val (chartSet regs C) = totalReading regs C i := by
  rw [hC.val_chartSet, totalReading, readings]
  exact congrArg List.sum (List.map_congr_left fun s hs => ((hC.seg_valid s hs).reading_eq i hi).symm)

/-- Additivity of recorded values, written out. -/
lemma ChartValid.val_iUnion_eq_sum (hC : ChartValid regs V B C) {i : Fin n} (hi : i ∈ B) :
    (V i).val (⋃ s ∈ C, s.seg.toSet regs) = (C.map fun s => evalReg regs (s.valReg i)).sum :=
  hC.val_chartSet_eq_totalReading hi

/-- Additivity of recorded values, stated for the output bundle of the chart. -/
lemma ChartValid.val_evalBundle (hC : ChartValid regs V B C) {i : Fin n} (hi : i ∈ B) :
    (V i).val (evalBundle regs (chartSegs C)) = totalReading regs C i := by
  rw [evalBundle_chartSegs, hC.val_chartSet_eq_totalReading hi]

lemma ChartValid.readings_nonneg (hC : ChartValid regs V B C) {i : Fin n} (hi : i ∈ B) :
    ∀ x ∈ readings regs C i, 0 ≤ x := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  exact (hC.seg_valid s hs).reading_nonneg hi

/-- The recorded prefix value `P_q` is the value of the first `q` segments. -/
lemma ChartValid.val_take (hC : ChartValid regs V B C) {i : Fin n} (hi : i ∈ B) (q : ℕ) :
    (V i).val (chartSet regs (C.take q)) = prefixReading regs C i q := by
  rw [(hC.take q).val_chartSet_eq_totalReading hi, prefixReading_eq_totalReading_take]

/-- The segments of a valid chart from position `q` on are disjoint from the segments
before `q`. -/
lemma ChartValid.disjoint_take_drop (hC : ChartValid regs V B C) (q : ℕ) :
    Disjoint (chartSet regs (C.take q)) (chartSet regs (C.drop q)) := by
  have h := hC.pairwise_disjoint
  rw [← List.take_append_drop q C, List.pairwise_append] at h
  exact disjoint_biUnion_list h.2.2

lemma chartSet_take_union_drop (regs : List ℝ) (C : Chart n) (q : ℕ) :
    chartSet regs (C.take q) ∪ chartSet regs (C.drop q) = chartSet regs C := by
  rw [← chartSet_append, List.take_append_drop]

end ChartBasics

/-- The chart `[[0, 1]]` of the whole cake, with the readings `vals`. -/
def cakeChart (rZero rOne : Reg) (vals : Fin n → Reg) : Chart n :=
  [⟨cakeInterval rZero rOne, vals⟩]

lemma chartSet_cakeChart {regs : List ℝ} {rZero rOne : Reg} (vals : Fin n → Reg)
    (h0 : evalReg regs rZero = 0) (h1 : evalReg regs rOne = 1) :
    chartSet regs (cakeChart rZero rOne vals) = Cake := by
  rw [cakeChart, chartSet_cons, chartSet_nil, union_empty, cakeInterval_toSet h0 h1]

lemma chartValid_cakeChart {regs : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)}
    {rZero rOne : Reg} {vals : Fin n → Reg} (hz : rZero < regs.length)
    (ho : rOne < regs.length) (h0 : evalReg regs rZero = 0) (h1 : evalReg regs rOne = 1)
    (hvals : ∀ i ∈ B, vals i < regs.length ∧ evalReg regs (vals i) = (V i).val Cake) :
    ChartValid regs V B (cakeChart rZero rOne vals) := by
  refine ⟨fun s hs => ?_, List.pairwise_singleton _ _⟩
  rw [cakeChart, List.mem_singleton] at hs
  subst hs
  exact ⟨isTracked_cakeInterval _ _, valid_cakeInterval hz ho h0 h1, fun i hi => (hvals i hi).1,
    fun i hi => by rw [(hvals i hi).2, cakeInterval_toSet h0 h1]⟩

/-! ### Prefix sums of nonnegative readings -/

section PrefixSums

variable {w : List ℝ}

lemma sum_take_mono (hw : ∀ x ∈ w, 0 ≤ x) {q q' : ℕ} (h : q ≤ q') :
    (w.take q).sum ≤ (w.take q').sum := by
  have htt : w.take q = (w.take q').take q := by rw [List.take_take, min_eq_left h]
  have hsplit := List.sum_take_add_sum_drop (w.take q') q
  have hnn : 0 ≤ ((w.take q').drop q).sum :=
    List.sum_nonneg fun x hx => hw x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
  rw [htt]
  linarith

/-- An interior target index is unique. -/
lemma interior_index_unique (hw : ∀ x ∈ w, 0 ≤ x) {t : ℝ} {q q' : ℕ}
    (h : (w.take q).sum < t ∧ t < (w.take (q + 1)).sum)
    (h' : (w.take q').sum < t ∧ t < (w.take (q' + 1)).sum) : q = q' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := sum_take_mono hw (Nat.succ_le_of_lt hlt)
    linarith [h.2, h'.1]
  · have := sum_take_mono hw (Nat.succ_le_of_lt hlt)
    linarith [h.1, h'.2]

/-- An interior target is not a boundary target. -/
lemma sum_take_ne_of_interior (hw : ∀ x ∈ w, 0 ≤ x) {t : ℝ} {q : ℕ}
    (h : (w.take q).sum < t ∧ t < (w.take (q + 1)).sum) (q' : ℕ) : (w.take q').sum ≠ t := by
  intro heq
  rcases le_or_gt q' q with hle | hlt
  · have := sum_take_mono hw hle
    linarith [h.1]
  · have := sum_take_mono hw (Nat.succ_le_of_lt hlt)
    linarith [h.2]

/-- A target `0 ≤ t ≤ ∑ w` of nonnegative readings is either a prefix sum, or lies strictly
between two consecutive prefix sums for exactly one index. -/
lemma prefix_sum_dichotomy (hw : ∀ x ∈ w, 0 ≤ x) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ w.sum) :
    (∃ q ≤ w.length, (w.take q).sum = t) ∨
      ∃! q, q < w.length ∧ (w.take q).sum < t ∧ t < (w.take (q + 1)).sum := by
  classical
  set q := Nat.findGreatest (fun q => (w.take q).sum ≤ t) w.length with hqdef
  have hspec : (w.take q).sum ≤ t :=
    Nat.findGreatest_spec (P := fun q => (w.take q).sum ≤ t) (Nat.zero_le _) (by simpa using ht0)
  have hqle : q ≤ w.length := Nat.findGreatest_le _
  rcases hspec.eq_or_lt with heq | hlt
  · exact Or.inl ⟨q, hqle, heq⟩
  · right
    have hqlt : q < w.length := by
      rcases hqle.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [h, List.take_length] at hlt
        linarith
    have hhi : t < (w.take (q + 1)).sum :=
      lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun q => (w.take q).sum ≤ t)
        (Nat.lt_succ_self q) hqlt)
    exact ⟨q, ⟨hqlt, hlt, hhi⟩, fun q' hq' =>
      (interior_index_unique hw ⟨hlt, hhi⟩ ⟨hq'.2.1, hq'.2.2⟩).symm⟩

end PrefixSums

/-! ### Segments of a chart -/

/-- The segment `s_q` of a chart (a default segment if `q` is out of range). -/
def chartSeg (C : Chart n) (q : ℕ) : RecordedSeg n := C.getD q default

/-- The start `a_q` of the segment `s_q`. -/
def segStart (regs : List ℝ) (C : Chart n) (q : ℕ) : ℝ := evalReg regs (chartSeg C q).seg.leftReg

/-- The end `b_q` of the segment `s_q`. -/
def segEnd (regs : List ℝ) (C : Chart n) (q : ℕ) : ℝ := evalReg regs (chartSeg C q).seg.rightReg

section ChartSegs

variable {regs : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)} {C : Chart n}
  {q : ℕ}

lemma chartSeg_eq_getElem (hq : q < C.length) : chartSeg C q = C[q] :=
  (List.getElem_eq_getD default).symm

lemma chart_decomp (hq : q < C.length) : C = C.take q ++ chartSeg C q :: C.drop (q + 1) := by
  rw [chartSeg_eq_getElem hq, ← List.drop_eq_getElem_cons hq, List.take_append_drop]

lemma chartSeg_mem_drop (hq : q < C.length) : chartSeg C q ∈ C.drop q := by
  rw [chartSeg_eq_getElem hq, List.drop_eq_getElem_cons hq]
  exact List.mem_cons_self

lemma chartSeg_mem (hq : q < C.length) : chartSeg C q ∈ C :=
  List.mem_of_mem_drop (chartSeg_mem_drop hq)

lemma ChartValid.chartSeg_valid (hC : ChartValid regs V B C) (hq : q < C.length) :
    (chartSeg C q).Valid regs V B :=
  hC.seg_valid _ (chartSeg_mem hq)

lemma prefixReading_succ (i : Fin n) (hq : q < C.length) :
    prefixReading regs C i (q + 1) =
      prefixReading regs C i q + evalReg regs ((chartSeg C q).valReg i) := by
  have hq' : q < (readings regs C i).length := by rw [length_readings]; exact hq
  rw [prefixReading, prefixReading, List.sum_take_succ _ _ hq', chartSeg_eq_getElem hq]
  simp [readings]

/-- For a buyer `i ∈ B`, `P_{q+1} = P_q + V_i([a_q, b_q])`. -/
lemma ChartValid.prefixReading_succ_eq (hC : ChartValid regs V B C) {i : Fin n} (hi : i ∈ B)
    (hq : q < C.length) :
    prefixReading regs C i (q + 1) =
      prefixReading regs C i q + (V i).val (Icc (segStart regs C q) (segEnd regs C q)) := by
  rw [prefixReading_succ i hq, (hC.chartSeg_valid hq).reading_eq i hi,
    (hC.chartSeg_valid hq).val_eq_Icc, segStart, segEnd]

lemma ChartValid.segStart_nonneg (hC : ChartValid regs V B C) (hq : q < C.length) :
    0 ≤ segStart regs C q :=
  (hC.chartSeg_valid hq).valid.2.2.1

lemma ChartValid.segStart_le_segEnd (hC : ChartValid regs V B C) (hq : q < C.length) :
    segStart regs C q ≤ segEnd regs C q :=
  (hC.chartSeg_valid hq).valid.2.2.2.1

lemma ChartValid.segEnd_le_one (hC : ChartValid regs V B C) (hq : q < C.length) :
    segEnd regs C q ≤ 1 :=
  (hC.chartSeg_valid hq).valid.2.2.2.2

end ChartSegs

/-! ### Locating a target in a chart

A target `0 ≤ t ≤ P_m` of a buyer `i ∈ B` is either a boundary target `t = P_q`, which the
recorded endpoints already realize, or it lies strictly inside the value of exactly one
segment `s_q`. In the second case a single cut from `a_q` at the local target `t - P_q` is a
valid query, and every legal reply stays strictly inside `s_q`, even on plateaus. -/

/-- A reply to a cut from `a` at a target strictly between `0` and `V([a, b])` lies strictly
between `a` and `b`. This holds for every legal reply, including every point of a plateau. -/
lemma cut_reply_mem_Ioo (v : CakeValuation) {a b x t : ℝ} (ht0 : 0 < t)
    (htb : t < v.val (Icc a b)) (hx : v.val (Icc a x) = t) : a < x ∧ x < b := by
  constructor
  · by_contra h
    have hsub : Icc a x ⊆ {a} := fun y hy =>
      Set.mem_singleton_iff.mpr (le_antisymm (hy.2.trans (not_lt.mp h)) hy.1)
    have := v.val_mono hsub
    rw [v.val_singleton] at this
    linarith
  · by_contra h
    have := v.val_mono (Icc_subset_Icc_right (not_lt.mp h) : Icc a b ⊆ Icc a x)
    linarith

section Locate

variable {regs : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)} {C : Chart n}
  {i : Fin n} {t : ℝ}

/-- Every target `0 ≤ t ≤ P_m` is either a boundary target `t = P_q` for some `q ≤ m`, or
there is a unique `q < m` with `P_q < t < P_{q+1}`. -/
theorem ChartValid.target_dichotomy (hC : ChartValid regs V B C) (hi : i ∈ B) (ht0 : 0 ≤ t)
    (ht1 : t ≤ totalReading regs C i) :
    (∃ q ≤ C.length, prefixReading regs C i q = t) ∨
      ∃! q, q < C.length ∧ prefixReading regs C i q < t ∧ t < prefixReading regs C i (q + 1) := by
  have h := prefix_sum_dichotomy (hC.readings_nonneg hi) ht0 ht1
  rw [length_readings] at h
  exact h

/-- The two cases of `ChartValid.target_dichotomy` exclude each other. -/
theorem ChartValid.prefixReading_ne_of_interior (hC : ChartValid regs V B C) (hi : i ∈ B)
    {q : ℕ} (h : prefixReading regs C i q < t ∧ t < prefixReading regs C i (q + 1)) (q' : ℕ) :
    prefixReading regs C i q' ≠ t :=
  sum_take_ne_of_interior (hC.readings_nonneg hi) h q'

/-- Boundary target `t = P_q`: the first `q` segments and the remaining segments already split
the chart into two valid charts of values `t` and `P_m - t`, with no further query. -/
theorem ChartValid.boundary_split (hC : ChartValid regs V B C) (hi : i ∈ B) {q : ℕ}
    (ht : prefixReading regs C i q = t) :
    ChartValid regs V B (C.take q) ∧ ChartValid regs V B (C.drop q) ∧
      Disjoint (chartSet regs (C.take q)) (chartSet regs (C.drop q)) ∧
      chartSet regs (C.take q) ∪ chartSet regs (C.drop q) = chartSet regs C ∧
      (V i).val (chartSet regs (C.take q)) = t ∧
      (V i).val (chartSet regs (C.drop q)) = totalReading regs C i - t := by
  refine ⟨hC.take q, hC.drop q, hC.disjoint_take_drop q, chartSet_take_union_drop regs C q,
    (hC.val_take hi q).trans ht, ?_⟩
  rw [(hC.drop q).val_chartSet_eq_totalReading hi, ← ht, totalReading, totalReading,
    prefixReading, readings_drop, ← List.sum_take_add_sum_drop (readings regs C i) q]
  ring

/-- Interior target `P_q < t < P_{q+1}`: the local target `t - P_q` lies strictly between `0`
and the value `V_i([a_q, b_q])` of the segment, which is at most `V_i([a_q, 1])`. -/
theorem ChartValid.interior_local (hC : ChartValid regs V B C) (hi : i ∈ B) {q : ℕ}
    (hq : q < C.length) (hlo : prefixReading regs C i q < t)
    (hhi : t < prefixReading regs C i (q + 1)) :
    0 < t - prefixReading regs C i q ∧
      t - prefixReading regs C i q < (V i).val (Icc (segStart regs C q) (segEnd regs C q)) ∧
      (V i).val (Icc (segStart regs C q) (segEnd regs C q)) ≤
        (V i).val (Icc (segStart regs C q) 1) := by
  rw [hC.prefixReading_succ_eq hi hq] at hhi
  exact ⟨by linarith, by linarith, (V i).val_mono (Icc_subset_Icc_right (hC.segEnd_le_one hq))⟩

/-- Interior target: the cut from the start register of `s_q` at a register `rt` holding the
local target `t - P_q` satisfies all side conditions of a Robertson–Webb cut query. -/
theorem ChartValid.interior_cut_query (hC : ChartValid regs V B C) (hi : i ∈ B) {q : ℕ}
    (hq : q < C.length) (hlo : prefixReading regs C i q < t)
    (hhi : t < prefixReading regs C i (q + 1)) {rt : Reg}
    (hrt : evalReg regs rt = t - prefixReading regs C i q) :
    (chartSeg C q).seg.leftReg < regs.length ∧
      0 ≤ evalReg regs (chartSeg C q).seg.leftReg ∧
      evalReg regs (chartSeg C q).seg.leftReg ≤ 1 ∧
      0 ≤ evalReg regs rt ∧
      evalReg regs rt ≤ (V i).val (Icc (evalReg regs (chartSeg C q).seg.leftReg) 1) := by
  obtain ⟨h0, h1, h2⟩ := hC.interior_local hi hq hlo hhi
  refine ⟨(hC.chartSeg_valid hq).valid.1, hC.segStart_nonneg hq,
    (hC.segStart_le_segEnd hq).trans (hC.segEnd_le_one hq), ?_, ?_⟩
  · rw [hrt]; exact h0.le
  · rw [hrt]; exact (h1.trans_le h2).le

/-- Plateau-proof containment: every legal reply `x` to the cut from `a_q` at the local
target `t - P_q` satisfies `a_q < x < b_q`. -/
theorem ChartValid.interior_cut_reply_mem (hC : ChartValid regs V B C) (hi : i ∈ B) {q : ℕ}
    (hq : q < C.length) (hlo : prefixReading regs C i q < t)
    (hhi : t < prefixReading regs C i (q + 1)) {x : ℝ}
    (hx : (V i).val (Icc (segStart regs C q) x) = t - prefixReading regs C i q) :
    segStart regs C q < x ∧ x < segEnd regs C q := by
  obtain ⟨h0, h1, -⟩ := hC.interior_local hi hq hlo hhi
  exact cut_reply_mem_Ioo (V i) h0 h1 hx

end Locate

/-! ### Refining a chart at a cut point -/

/-- The recorded left half `[a, x)` of `s`, with new readings `lv`. -/
def splitSegLeft (s : RecordedSeg n) (rx : Reg) (lv : Fin n → Reg) : RecordedSeg n :=
  ⟨leftHalf s.seg rx, lv⟩

/-- The recorded right half `[x, b⟩` of `s`, with new readings `rv`. -/
def splitSegRight (s : RecordedSeg n) (rx : Reg) (rv : Fin n → Reg) : RecordedSeg n :=
  ⟨rightHalf s.seg rx, rv⟩

/-- `C_left = [s_0, …, s_{q-1}, [a_q, x)]`. -/
def splitLeft (C : Chart n) (q : ℕ) (rx : Reg) (lv : Fin n → Reg) : Chart n :=
  C.take q ++ [splitSegLeft (chartSeg C q) rx lv]

/-- `C_right = [[x, b_q⟩, s_{q+1}, …, s_{m-1}]`. -/
def splitRight (C : Chart n) (q : ℕ) (rx : Reg) (rv : Fin n → Reg) : Chart n :=
  splitSegRight (chartSeg C q) rx rv :: C.drop (q + 1)

/-- The chart `C` with `s_q` replaced by its two halves at `x`. -/
def refineAt (C : Chart n) (q : ℕ) (rx : Reg) (lv rv : Fin n → Reg) : Chart n :=
  splitLeft C q rx lv ++ splitRight C q rx rv

section Refine

variable {regs : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)} {C : Chart n}
  {q : ℕ} {rx : Reg} {lv rv : Fin n → Reg}

lemma refineAt_eq (C : Chart n) (q : ℕ) (rx : Reg) (lv rv : Fin n → Reg) :
    refineAt C q rx lv rv =
      C.take q ++ splitSegLeft (chartSeg C q) rx lv :: splitSegRight (chartSeg C q) rx rv ::
        C.drop (q + 1) := by
  simp [refineAt, splitLeft, splitRight]

lemma length_splitLeft (hq : q < C.length) : (splitLeft C q rx lv).length = q + 1 := by
  simp [splitLeft]
  omega

lemma length_splitRight (hq : q < C.length) : (splitRight C q rx rv).length = C.length - q := by
  simp [splitRight]
  omega

/-- Replacing a segment by its two halves at a point `a ≤ x ≤ b` keeps a valid chart valid,
provided the new readings are exact for the group. -/
lemma ChartValid.refine_mid {pre post : Chart n} {s : RecordedSeg n}
    (hC : ChartValid regs V B (pre ++ s :: post)) (hrx : rx < regs.length)
    (hax : evalReg regs s.seg.leftReg ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ evalReg regs s.seg.rightReg)
    (hlv : ∀ j ∈ B, lv j < regs.length ∧
      evalReg regs (lv j) = (V j).val (Icc (evalReg regs s.seg.leftReg) (evalReg regs rx)))
    (hrv : ∀ j ∈ B, rv j < regs.length ∧
      evalReg regs (rv j) = (V j).val (Icc (evalReg regs rx) (evalReg regs s.seg.rightReg))) :
    ChartValid regs V B (pre ++ splitSegLeft s rx lv :: splitSegRight s rx rv :: post) := by
  have hs : s.Valid regs V B := hC.seg_valid s (List.mem_append_right _ List.mem_cons_self)
  have hL : (splitSegLeft s rx lv).Valid regs V B :=
    ⟨isTracked_leftHalf _ _, valid_leftHalf hs.valid hrx hax hxb, fun j hj => (hlv j hj).1,
      fun j hj => (hlv j hj).2.trans (val_leftHalf (V j) hax).symm⟩
  have hR : (splitSegRight s rx rv).Valid regs V B :=
    ⟨isTracked_rightHalf hs.tracked _, valid_rightHalf hs.valid hrx hax hxb,
      fun j hj => (hrv j hj).1,
      fun j hj => (hrv j hj).2.trans (val_rightHalf (V j) hxb).symm⟩
  have hLs : (splitSegLeft s rx lv).seg.toSet regs ⊆ s.seg.toSet regs :=
    leftHalf_subset hs.tracked hax hxb
  have hRs : (splitSegRight s rx rv).seg.toSet regs ⊆ s.seg.toSet regs :=
    rightHalf_subset hs.tracked hax hxb
  have hpw := hC.pairwise_disjoint
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨hpre, ⟨hs_post, hpost⟩, hcross⟩ := hpw
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact hC.seg_valid t (List.mem_append_left _ ht)
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hL
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hR
    · exact hC.seg_valid t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
  · rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons]
    refine ⟨hpre, ⟨fun u hu => ?_, fun u hu => ?_, hpost⟩, fun a ha u hu => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact disjoint_halves regs s.seg rx
      · exact (hs_post u hu).mono_left hLs
    · exact (hs_post u hu).mono_left hRs
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact (hcross a ha s List.mem_cons_self).mono_right hLs
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (hcross a ha s List.mem_cons_self).mono_right hRs
      · exact hcross a ha u (List.mem_cons_of_mem _ hu)

/-- Refining a valid chart at a point `a_q ≤ x ≤ b_q` gives a valid chart, provided the new
readings are exact for the group. -/
theorem ChartValid.refined (hC : ChartValid regs V B C) (hq : q < C.length)
    (hrx : rx < regs.length) (hax : segStart regs C q ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ segEnd regs C q)
    (hlv : ∀ j ∈ B, lv j < regs.length ∧
      evalReg regs (lv j) = (V j).val (Icc (segStart regs C q) (evalReg regs rx)))
    (hrv : ∀ j ∈ B, rv j < regs.length ∧
      evalReg regs (rv j) = (V j).val (Icc (evalReg regs rx) (segEnd regs C q))) :
    ChartValid regs V B (refineAt C q rx lv rv) := by
  have hC' : ChartValid regs V B (C.take q ++ chartSeg C q :: C.drop (q + 1)) := by
    rw [← chart_decomp hq]; exact hC
  rw [refineAt_eq]
  exact hC'.refine_mid hrx hax hxb hlv hrv

/-- The set-level part of `ChartValid.refineAt`, which needs no readings. -/
lemma ChartValid.refined_empty (hC : ChartValid regs V B C) (hq : q < C.length)
    (hrx : rx < regs.length) (hax : segStart regs C q ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ segEnd regs C q) :
    ChartValid regs V ∅ (refineAt C q rx lv rv) :=
  (hC.mono (Finset.empty_subset B)).refined hq hrx hax hxb (fun j hj => by simp at hj)
    (fun j hj => by simp at hj)

/-- Adding exact readings for the group `B` to a set-level valid chart. -/
lemma ChartValid.of_empty (hC : ChartValid regs V ∅ C)
    (hr : ∀ s ∈ C, ∀ j ∈ B, s.valReg j < regs.length ∧
      evalReg regs (s.valReg j) = (V j).val (s.seg.toSet regs)) :
    ChartValid regs V B C :=
  ⟨fun s hs => ⟨(hC.seg_valid s hs).tracked, (hC.seg_valid s hs).valid,
    fun j hj => (hr s hs j hj).1, fun j hj => (hr s hs j hj).2⟩, hC.pairwise_disjoint⟩

/-- The left part `C_left` of a chart split at `a_q ≤ x ≤ b_q` is a valid chart, provided
the readings of `[a_q, x)` are exact for the group. -/
theorem ChartValid.splitLeft_valid (hC : ChartValid regs V B C) (hq : q < C.length)
    (hrx : rx < regs.length) (hax : segStart regs C q ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ segEnd regs C q)
    (hlv : ∀ j ∈ B, lv j < regs.length ∧
      evalReg regs (lv j) = (V j).val (Icc (segStart regs C q) (evalReg regs rx))) :
    ChartValid regs V B (splitLeft C q rx lv) := by
  refine ((hC.refined_empty (lv := lv) (rv := lv) hq hrx hax hxb).sublist
    (List.sublist_append_left _ _)).of_empty fun s hs j hj => ?_
  rcases List.mem_append.mp hs with hs | hs
  · exact ⟨(hC.seg_valid s (List.mem_of_mem_take hs)).valReg_lt j hj,
      (hC.seg_valid s (List.mem_of_mem_take hs)).reading_eq j hj⟩
  · rw [List.mem_singleton] at hs
    subst hs
    exact ⟨(hlv j hj).1, (hlv j hj).2.trans (val_leftHalf (V j) hax).symm⟩

/-- The right part `C_right` of a chart split at `a_q ≤ x ≤ b_q` is a valid chart, provided
the readings of `[x, b_q⟩` are exact for the group. -/
theorem ChartValid.splitRight_valid (hC : ChartValid regs V B C) (hq : q < C.length)
    (hrx : rx < regs.length) (hax : segStart regs C q ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ segEnd regs C q)
    (hrv : ∀ j ∈ B, rv j < regs.length ∧
      evalReg regs (rv j) = (V j).val (Icc (evalReg regs rx) (segEnd regs C q))) :
    ChartValid regs V B (splitRight C q rx rv) := by
  refine ((hC.refined_empty (lv := rv) (rv := rv) hq hrx hax hxb).sublist
    (List.sublist_append_right _ _)).of_empty fun s hs j hj => ?_
  rcases List.mem_cons.mp hs with rfl | hs
  · exact ⟨(hrv j hj).1, (hrv j hj).2.trans (val_rightHalf (V j) hxb).symm⟩
  · exact ⟨(hC.seg_valid s (List.mem_of_mem_drop hs)).valReg_lt j hj,
      (hC.seg_valid s (List.mem_of_mem_drop hs)).reading_eq j hj⟩

lemma chartSet_splitLeft (regs : List ℝ) (C : Chart n) (q : ℕ) (rx : Reg) (lv : Fin n → Reg) :
    chartSet regs (splitLeft C q rx lv) =
      chartSet regs (C.take q) ∪ Ico (segStart regs C q) (evalReg regs rx) := by
  rw [splitLeft, chartSet_append, chartSet_cons, chartSet_nil, union_empty]
  rfl

lemma chartSet_splitRight (regs : List ℝ) (C : Chart n) (q : ℕ) (rx : Reg) (rv : Fin n → Reg) :
    chartSet regs (splitRight C q rx rv) =
      (chartSeg C q).seg.kind.toSet (evalReg regs rx) (segEnd regs C q) ∪
        chartSet regs (C.drop (q + 1)) := by
  rw [splitRight, chartSet_cons]
  rfl

/-- The two halves of a chart split at `a_q ≤ x ≤ b_q` cover the chart. -/
lemma ChartValid.splitLeft_union_splitRight (hC : ChartValid regs V B C) (hq : q < C.length)
    (hax : segStart regs C q ≤ evalReg regs rx) (hxb : evalReg regs rx ≤ segEnd regs C q) :
    chartSet regs (splitLeft C q rx lv) ∪ chartSet regs (splitRight C q rx rv) =
      chartSet regs C := by
  rw [← chartSet_append, ← refineAt, refineAt_eq]
  conv_rhs => rw [chart_decomp hq]
  have hU : (splitSegLeft (chartSeg C q) rx lv).seg.toSet regs ∪
      (splitSegRight (chartSeg C q) rx rv).seg.toSet regs = (chartSeg C q).seg.toSet regs :=
    halves_union (hC.chartSeg_valid hq).tracked hax hxb
  rw [chartSet_append, chartSet_append, chartSet_cons, chartSet_cons, chartSet_cons, ← hU]
  simp only [union_assoc]

/-- The two halves of a chart split at `a_q ≤ x ≤ b_q` are disjoint. -/
lemma ChartValid.disjoint_splitLeft_splitRight (hC : ChartValid regs V B C) (hq : q < C.length)
    (hrx : rx < regs.length) (hax : segStart regs C q ≤ evalReg regs rx)
    (hxb : evalReg regs rx ≤ segEnd regs C q) :
    Disjoint (chartSet regs (splitLeft C q rx lv)) (chartSet regs (splitRight C q rx rv)) := by
  have h := (hC.refined_empty (lv := lv) (rv := rv) hq hrx hax hxb).pairwise_disjoint
  rw [refineAt, List.pairwise_append] at h
  exact disjoint_biUnion_list h.2.2

end Refine

/-! ### Splitting a chart at an interior target -/

section InteriorSplit

variable {regs : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)} {C : Chart n}
  {i : Fin n} {t : ℝ}

/-- Interior target `P_q < t < P_{q+1}`, and a legal reply `x` (held in `rx`) to the cut from
`a_q` at the local target `t - P_q`. Then `a_q < x < b_q`, and splitting `s_q` at `x` splits
the chart into `C_left` with `q + 1` segments and `C_right` with `m - q` segments, which
partition the cake of the chart and have values `t` and `P_m - t` for buyer `i`. The new
readings `lv` and `rv` play no role here (see `ChartValid.splitLeft_valid` and
`ChartValid.splitRight_valid` for the validity of the two charts). -/
theorem ChartValid.interior_split (hC : ChartValid regs V B C) (hi : i ∈ B) {q : ℕ}
    (hq : q < C.length) (hlo : prefixReading regs C i q < t)
    (hhi : t < prefixReading regs C i (q + 1)) {rx : Reg} (hrx : rx < regs.length)
    (hx : (V i).val (Icc (segStart regs C q) (evalReg regs rx)) = t - prefixReading regs C i q)
    (lv rv : Fin n → Reg) :
    segStart regs C q < evalReg regs rx ∧ evalReg regs rx < segEnd regs C q ∧
      (splitLeft C q rx lv).length = q + 1 ∧ (splitRight C q rx rv).length = C.length - q ∧
      Disjoint (chartSet regs (splitLeft C q rx lv)) (chartSet regs (splitRight C q rx rv)) ∧
      chartSet regs (splitLeft C q rx lv) ∪ chartSet regs (splitRight C q rx rv) =
        chartSet regs C ∧
      (V i).val (chartSet regs (splitLeft C q rx lv)) = t ∧
      (V i).val (chartSet regs (splitRight C q rx rv)) = totalReading regs C i - t := by
  obtain ⟨hax, hxb⟩ := hC.interior_cut_reply_mem hi hq hlo hhi hx
  have hdisj := hC.disjoint_splitLeft_splitRight (lv := lv) (rv := rv) hq hrx hax.le hxb.le
  have hunion := hC.splitLeft_union_splitRight (lv := lv) (rv := rv) hq hax.le hxb.le
  have hE := hC.refined_empty (lv := lv) (rv := rv) hq hrx hax.le hxb.le
  have hIco : Ico (segStart regs C q) (evalReg regs rx) ⊆ (chartSet regs (C.take q))ᶜ := by
    have h1 : Ico (segStart regs C q) (evalReg regs rx) ⊆ chartSet regs (C.drop q) :=
      (Ico_subset_Ico_right hxb.le).trans
        ((hC.chartSeg_valid hq).tracked.Ico_subset_toSet.trans
          (subset_chartSet (chartSeg_mem_drop hq)))
    exact h1.trans (hC.disjoint_take_drop q).subset_compl_left
  have hLval : (V i).val (chartSet regs (splitLeft C q rx lv)) = t := by
    rw [chartSet_splitLeft, (V i).val_union_disjoint
      (Set.disjoint_left.mpr fun y hy hy' => hIco hy' hy) measurableSet_Ico, hC.val_take hi,
      (V i).val_Ico_eq_Icc hax.le, hx]
    ring
  have hRm : MeasurableSet (chartSet regs (splitRight C q rx rv)) :=
    (hE.sublist (List.sublist_append_right _ _)).measurableSet
  refine ⟨hax, hxb, length_splitLeft hq, length_splitRight hq, hdisj, hunion, hLval, ?_⟩
  have h := (V i).val_union_disjoint hdisj hRm
  rw [hunion, hC.val_chartSet_eq_totalReading hi, hLval] at h
  linarith

end InteriorSplit

/-! ### Positions in a chart

A position in a chart is a segment index together with a register holding a point of that
segment. Marks such as the weighted median of Section 2.1, the earliest slot mark and the
cutoff `x_s` of Section 4.2, and the template and spare marks of Section 4.3 are positions,
and they are compared in chart order. -/

/-- A position in a chart: the point held in `ptReg` inside the segment `s_segIdx`. -/
structure ChartPos where
  segIdx : ℕ
  ptReg : Reg
  deriving DecidableEq, Repr

namespace ChartPos

/-- `p` lies in its segment: `segIdx < m` and `a_segIdx ≤ pt ≤ b_segIdx`. -/
def Valid (regs : List ℝ) (C : Chart n) (p : ChartPos) : Prop :=
  p.segIdx < C.length ∧ p.ptReg < regs.length ∧
    segStart regs C p.segIdx ≤ evalReg regs p.ptReg ∧ evalReg regs p.ptReg ≤ segEnd regs C p.segIdx

/-- The cake of the chart before `p`: `s_0 ∪ ⋯ ∪ s_{segIdx-1} ∪ [a_segIdx, pt)`. -/
def prefixSet (regs : List ℝ) (C : Chart n) (p : ChartPos) : Set ℝ :=
  chartSet regs (C.take p.segIdx) ∪ Ico (segStart regs C p.segIdx) (evalReg regs p.ptReg)

/-- `p₁` is at or before `p₂` in chart order. -/
def AtOrBefore (regs : List ℝ) (p₁ p₂ : ChartPos) : Prop :=
  p₁.segIdx < p₂.segIdx ∨
    (p₁.segIdx = p₂.segIdx ∧ evalReg regs p₁.ptReg ≤ evalReg regs p₂.ptReg)

lemma atOrBefore_refl (regs : List ℝ) (p : ChartPos) : AtOrBefore regs p p :=
  Or.inr ⟨rfl, le_rfl⟩

lemma AtOrBefore.trans {regs : List ℝ} {p₁ p₂ p₃ : ChartPos} (h₁₂ : AtOrBefore regs p₁ p₂)
    (h₂₃ : AtOrBefore regs p₂ p₃) : AtOrBefore regs p₁ p₃ := by
  rcases h₁₂ with h | ⟨h, h'⟩ <;> rcases h₂₃ with g | ⟨g, g'⟩
  · exact Or.inl (h.trans g)
  · exact Or.inl (h.trans_eq g)
  · exact Or.inl (h.trans_lt g)
  · exact Or.inr ⟨h.trans g, h'.trans g'⟩

/-- Chart order is total. -/
lemma atOrBefore_total (regs : List ℝ) (p₁ p₂ : ChartPos) :
    AtOrBefore regs p₁ p₂ ∨ AtOrBefore regs p₂ p₁ := by
  rcases lt_trichotomy p₁.segIdx p₂.segIdx with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total (evalReg regs p₁.ptReg) (evalReg regs p₂.ptReg) with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

/-- The position at the start of `s_q` has the first `q` segments before it. -/
lemma prefixSet_start (regs : List ℝ) (C : Chart n) (q : ℕ) :
    prefixSet regs C ⟨q, (chartSeg C q).seg.leftReg⟩ = chartSet regs (C.take q) := by
  simp [prefixSet, segStart]

/-- The cake before the position `(q, x)` is the left part of the chart split at `x`. -/
lemma chartSet_splitLeft_eq_prefixSet (regs : List ℝ) (C : Chart n) (q : ℕ) (rx : Reg)
    (lv : Fin n → Reg) : chartSet regs (splitLeft C q rx lv) = prefixSet regs C ⟨q, rx⟩ :=
  chartSet_splitLeft regs C q rx lv

end ChartPos

section Positions

open ChartPos

variable {regs : List ℝ} {V : Fin n → CakeValuation} {B : Finset (Fin n)} {C : Chart n}
  {p p₁ p₂ : ChartPos}

lemma ChartValid.Ico_subset_chartSeg (hC : ChartValid regs V B C) (hp : p.Valid regs C) :
    Ico (segStart regs C p.segIdx) (evalReg regs p.ptReg) ⊆ (chartSeg C p.segIdx).seg.toSet regs :=
  (Ico_subset_Ico_right hp.2.2.2).trans (hC.chartSeg_valid hp.1).tracked.Ico_subset_toSet

lemma ChartValid.prefixSet_subset_take_succ (hC : ChartValid regs V B C) (hp : p.Valid regs C) :
    prefixSet regs C p ⊆ chartSet regs (C.take (p.segIdx + 1)) := by
  refine union_subset (chartSet_mono (List.take_sublist_take_left (Nat.le_succ _)))
    ((hC.Ico_subset_chartSeg hp).trans (subset_chartSet ?_))
  rw [chartSeg_eq_getElem hp.1, List.take_add_one, List.getElem?_eq_getElem hp.1]
  exact List.mem_append_right _ (by simp)

lemma ChartValid.prefixSet_subset_chartSet (hC : ChartValid regs V B C) (hp : p.Valid regs C) :
    prefixSet regs C p ⊆ chartSet regs C :=
  (hC.prefixSet_subset_take_succ hp).trans (chartSet_mono (List.take_sublist _ _))

/-- Chart order comparison: a position at or before another has a smaller prefix set. -/
theorem ChartValid.prefixSet_mono (hC : ChartValid regs V B C) (hp₁ : p₁.Valid regs C)
    (h : AtOrBefore regs p₁ p₂) : prefixSet regs C p₁ ⊆ prefixSet regs C p₂ := by
  rcases h with h | ⟨h, h'⟩
  · calc prefixSet regs C p₁ ⊆ chartSet regs (C.take (p₁.segIdx + 1)) :=
          hC.prefixSet_subset_take_succ hp₁
      _ ⊆ chartSet regs (C.take p₂.segIdx) := chartSet_mono (List.take_sublist_take_left h)
      _ ⊆ prefixSet regs C p₂ := subset_union_left
  · unfold prefixSet
    rw [h]
    exact union_subset_union_right _ (Ico_subset_Ico_right h')

/-- Chart order comparison: a position at or before another has a smaller prefix value, for
every buyer. -/
theorem ChartValid.val_prefixSet_mono (hC : ChartValid regs V B C) (hp₁ : p₁.Valid regs C)
    (h : AtOrBefore regs p₁ p₂) (j : Fin n) :
    (V j).val (prefixSet regs C p₁) ≤ (V j).val (prefixSet regs C p₂) :=
  (V j).val_mono (hC.prefixSet_mono hp₁ h)

/-- The value of the cake before a position, for every valuation. -/
theorem ChartValid.val_prefixSet (hC : ChartValid regs V B C) (hp : p.Valid regs C)
    (v : CakeValuation) :
    v.val (prefixSet regs C p) = v.val (chartSet regs (C.take p.segIdx)) +
      v.val (Icc (segStart regs C p.segIdx) (evalReg regs p.ptReg)) := by
  have h1 : Ico (segStart regs C p.segIdx) (evalReg regs p.ptReg) ⊆
      chartSet regs (C.drop p.segIdx) :=
    (hC.Ico_subset_chartSeg hp).trans (subset_chartSet (chartSeg_mem_drop hp.1))
  rw [prefixSet, v.val_union_disjoint ((hC.disjoint_take_drop _).mono_right h1)
    measurableSet_Ico, v.val_Ico_eq_Icc hp.2.2.1]

/-- The value of the cake before a position, for a buyer `i ∈ B`, in terms of the readings:
`V_i(prefix) = P_segIdx + V_i([a_segIdx, pt])`. -/
theorem ChartValid.val_prefixSet_eq_reading (hC : ChartValid regs V B C) (hp : p.Valid regs C)
    {i : Fin n} (hi : i ∈ B) :
    (V i).val (prefixSet regs C p) = prefixReading regs C i p.segIdx +
      (V i).val (Icc (segStart regs C p.segIdx) (evalReg regs p.ptReg)) := by
  rw [hC.val_prefixSet hp, hC.val_take hi]

/-- The start of a segment is a valid position. -/
lemma ChartValid.start_valid (hC : ChartValid regs V B C) {q : ℕ} (hq : q < C.length) :
    (ChartPos.mk q (chartSeg C q).seg.leftReg).Valid regs C :=
  ⟨hq, (hC.chartSeg_valid hq).valid.1, le_rfl, hC.segStart_le_segEnd hq⟩

/-- Interior target: a legal reply `x` to the cut from `a_q` at `t - P_q` is a valid position
of the chart with value `t` before it, i.e., a mark of value `t` for buyer `i`. -/
theorem ChartValid.interior_cut_pos (hC : ChartValid regs V B C) {i : Fin n} (hi : i ∈ B)
    {q : ℕ} (hq : q < C.length) {t : ℝ} (hlo : prefixReading regs C i q < t)
    (hhi : t < prefixReading regs C i (q + 1)) {rx : Reg} (hrx : rx < regs.length)
    (hx : (V i).val (Icc (segStart regs C q) (evalReg regs rx)) = t - prefixReading regs C i q) :
    (ChartPos.mk q rx).Valid regs C ∧ (V i).val (prefixSet regs C ⟨q, rx⟩) = t := by
  obtain ⟨hax, hxb⟩ := hC.interior_cut_reply_mem hi hq hlo hhi hx
  have hp : (ChartPos.mk q rx).Valid regs C := ⟨hq, hrx, hax.le, hxb.le⟩
  refine ⟨hp, ?_⟩
  rw [hC.val_prefixSet_eq_reading hp hi]
  simp only at hx ⊢
  rw [hx]
  ring

end Positions

end LeanAlmostCubic.Section1
