import LeanCubic.UpperBound.ProtocolDriver
import LeanCubic.UpperBound.DivisionToolkit

namespace LeanCubic.UpperBound.OracleDivOutcomes

open LeanCubic.UpperBound

/-! ## Section 1: Assembling a `PhysicalDivisionResult` from grants and part banks

Every outcome of a division (a rounded attempt, with or without options, and a measured split)
ends with the same picture: titles hold physical grants, each positive child receives a bank, and
the child's buyers, titles and open comparisons are read off in parent indices. We record this
picture `V`-free as a `Layout`, and prove once that the semantic clauses of
`PhysicalDivisionResult.Valid` follow from inequalities on the physical scores. -/

section Layout

variable {k : ℕ}

/-- `V`-free picture of a division in parent indices: the grants of the titles, the buyer set,
bank, recorded bank values and open comparisons of each child, the recorded scores, and the
division matching. -/
structure Layout (k : ℕ) where
  grants : Fin k → Chart
  m : ℕ
  S : Fin m → Finset (Fin k)
  bank : Fin m → Chart
  bankVals : Fin m → Fin k → List ℝ
  Gc : Fin m → Finset (Fin k × Fin k)
  sc : Fin k → Fin k → ℝ
  M : Fin k ≃ Fin k

namespace Layout

variable (L : Layout k)

/-- The buyers of child `c`, listed in increasing order. -/
noncomputable def childBuyers (c : Fin L.m) : Fin (L.S c).card ↪ Fin k :=
  ((L.S c).orderEmbOfFin rfl).toEmbedding

/-- The child subproblem of child `c`: its titles are the matched titles of its buyers, and its
open comparisons are those of `Gc c`. -/
noncomputable def child (c : Fin L.m) : DivisionChild k where
  k_sub := (L.S c).card
  buyers := L.childBuyers c
  titles := (L.childBuyers c).trans L.M.toEmbedding
  G := ⟨Finset.univ.filter fun e =>
    (L.childBuyers c e.1, L.M (L.childBuyers c e.2)) ∈ L.Gc c⟩
  bank := L.bank c
  bankVals := fun a' => L.bankVals c (L.childBuyers c a')
  scores := fun a' b' => L.sc (L.childBuyers c a') (L.M (L.childBuyers c b'))
  M₀ := Equiv.refl _

/-- The division result of a layout. -/
noncomputable def toResult : PhysicalDivisionResult k :=
  ⟨L.grants, L.m, L.child, L.M⟩

lemma range_childBuyers (c : Fin L.m) : Set.range (L.childBuyers c) = ↑(L.S c) := by
  simp [childBuyers, Finset.range_orderEmbOfFin]

lemma mem_range_buyers {c : Fin L.m} {a : Fin k} :
    a ∈ Set.range (L.child c).buyers ↔ a ∈ L.S c := by
  change a ∈ Set.range (L.childBuyers c) ↔ _
  rw [range_childBuyers]; rfl

lemma childBuyers_mem (c : Fin L.m) (a' : Fin (L.S c).card) : L.childBuyers c a' ∈ L.S c := by
  have : L.childBuyers c a' ∈ Set.range (L.childBuyers c) := ⟨a', rfl⟩
  rwa [range_childBuyers] at this

lemma mem_range_titles {c : Fin L.m} {b : Fin k} :
    b ∈ Set.range (L.child c).titles ↔ L.M.symm b ∈ L.S c := by
  change b ∈ Set.range ((L.childBuyers c).trans L.M.toEmbedding) ↔ _
  constructor
  · rintro ⟨a', rfl⟩
    simpa using L.childBuyers_mem c a'
  · intro h
    have : L.M.symm b ∈ Set.range (L.childBuyers c) := by rw [range_childBuyers]; exact h
    obtain ⟨a', ha'⟩ := this
    exact ⟨a', by simp [ha']⟩

lemma exists_childBuyers {c : Fin L.m} {a : Fin k} (ha : a ∈ L.S c) :
    ∃ a', L.childBuyers c a' = a := by
  have : a ∈ Set.range (L.childBuyers c) := by rw [range_childBuyers]; exact ha
  exact this

/-- The child's open comparisons correspond exactly to `Gc c`. -/
lemma child_numEdges (c : Fin L.m)
    (hGc : ∀ e ∈ L.Gc c, e.1 ∈ L.S c ∧ L.M.symm e.2 ∈ L.S c) :
    (L.child c).G.numEdges = (L.Gc c).card := by
  classical
  unfold BipOpenGraph.numEdges
  change (Finset.univ.filter fun e : Fin (L.S c).card × Fin (L.S c).card =>
    (L.childBuyers c e.1, L.M (L.childBuyers c e.2)) ∈ L.Gc c).card = _
  refine Finset.card_bij (fun e _ => (L.childBuyers c e.1, L.M (L.childBuyers c e.2)))
    (fun e he => (Finset.mem_filter.mp he).2) ?_ ?_
  · intro e₁ _ e₂ _ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  · intro e he
    obtain ⟨h1, h2⟩ := hGc e he
    obtain ⟨a', ha'⟩ := L.exists_childBuyers h1
    obtain ⟨b', hb'⟩ := L.exists_childBuyers h2
    refine ⟨(a', b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [ha', hb', Equiv.apply_symm_apply]; exact he
    · simp [ha', hb']

end Layout

/-- The physical score `preScores a b + v_a(grant b)` of a layout. -/
noncomputable def physScore {n : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (preScores : Fin k → Fin k → ℝ) (grants : Fin k → Chart) (a b : Fin k) : ℝ :=
  preScores a b + (V (buyers a)).val (grants b).toSet

/-- **The hypotheses of the assembly theorem**: the grants and banks partition `E`, the children
have disjoint nonempty proper buyer sets, the division matching is open, `Gc c` lists open
comparisons inside child `c` containing the matched ones, the recorded bank values and scores are
exact, every kept comparison has shortfall within the child's entrance tolerance, every closed
comparison inside a child and every comparison leaving a child is guarded, and the frozen buyers
are null with exact favorites. -/
structure Layout.Hyp {n : ℕ} (L : Layout k) (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (E : Chart) (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ) : Prop where
  m_pos : 1 ≤ L.m
  grants_valid : ∀ b, (L.grants b).Valid
  bank_valid : ∀ c, (L.bank c).Valid
  grants_disj : Pairwise fun b₁ b₂ : Fin k => Disjoint (L.grants b₁).toSet (L.grants b₂).toSet
  bank_disj : Pairwise fun c₁ c₂ : Fin L.m => Disjoint (L.bank c₁).toSet (L.bank c₂).toSet
  grant_bank_disj : ∀ b c, Disjoint (L.grants b).toSet (L.bank c).toSet
  cover : (⋃ b, (L.grants b).toSet) ∪ (⋃ c, (L.bank c).toSet) = E.toSet
  S_ne : ∀ c, (L.S c).Nonempty
  S_lt : ∀ c, (L.S c).card < k
  S_disj : Pairwise fun c₁ c₂ : Fin L.m => Disjoint (L.S c₁) (L.S c₂)
  M_perf : G_div.IsPerfectMatching L.M
  Gc_sub : ∀ c, ∀ e ∈ L.Gc c, e ∈ G_div.edges ∧ e.1 ∈ L.S c ∧ L.M.symm e.2 ∈ L.S c
  Gc_M : ∀ c, ∀ i ∈ L.S c, (i, L.M i) ∈ L.Gc c
  bankVals : ∀ c, ∀ i ∈ L.S c, L.bankVals c i =
    (L.bank c).segs.map (fun s => (V (buyers i)).val (Set.Icc s.a s.b))
  sc_eq : ∀ c, ∀ e ∈ L.Gc c, L.sc e.1 e.2 = physScore V buyers preScores L.grants e.1 e.2
  short : ∀ c, ∀ e ∈ L.Gc c,
    physScore V buyers preScores L.grants e.1 e.2 ≤
      physScore V buyers preScores L.grants e.1 (L.M e.1) +
        tauParam (L.S c).card * (V (buyers e.1)).val (L.bank c).toSet
  closed : ∀ c, ∀ i ∈ L.S c, ∀ l, L.M.symm l ∈ L.S c → (i, l) ∈ G_div.edges → (i, l) ∉ L.Gc c →
    physScore V buyers preScores L.grants i l + (V (buyers i)).val (L.bank c).toSet ≤
      physScore V buyers preScores L.grants i (L.M i)
  cross : ∀ c, ∀ i ∈ L.S c, ∀ l, L.M.symm l ∉ L.S c → (i, l) ∈ G_div.edges →
    (∀ c', L.M.symm l ∈ L.S c' →
      physScore V buyers preScores L.grants i l + (V (buyers i)).val (L.bank c').toSet ≤
        physScore V buyers preScores L.grants i (L.M i)) ∧
    ((∀ c', L.M.symm l ∉ L.S c') →
      physScore V buyers preScores L.grants i l ≤ physScore V buyers preScores L.grants i (L.M i))
  frozen : ∀ a, (∀ c, a ∉ L.S c) →
    (V (buyers a)).val E.toSet = 0 ∧
    ∀ b, (a, b) ∈ G_div.edges →
      physScore V buyers preScores L.grants a b ≤ physScore V buyers preScores L.grants a (L.M a)

/-- **Assembly theorem**: a layout satisfying `Layout.Hyp`, whose comparisons closed outside the
children are counted by `e_plus` and whose query count obeys the Section B.5 bound, yields a valid
`PhysicalDivisionResult`. -/
theorem Layout.valid {n C_div m_div e_plus : ℕ} {L : Layout k} {V : Fin n → CakeValuation}
    {buyers : Fin k ↪ Fin n} {E : Chart} {G_div : BipOpenGraph (Fin k) (Fin k)}
    {preScores : Fin k → Fin k → ℝ} (H : L.Hyp V buyers E G_div preScores)
    (hedges : e_plus + ∑ c : Fin L.m, (L.Gc c).card ≤ G_div.numEdges)
    (hcost : m_div ≤ C_div * (k ^ 2 *
      (1 + (k - Finset.univ.sup (fun c : Fin L.m => (L.S c).card))) + k * e_plus)) :
    PhysicalDivisionResult.Valid C_div V buyers E G_div preScores L.toResult m_div := by
  classical
  have hGc : ∀ c, ∀ e ∈ L.Gc c, e.1 ∈ L.S c ∧ L.M.symm e.2 ∈ L.S c :=
    fun c e he => (H.Gc_sub c e he).2
  refine ⟨H.m_pos, H.grants_valid, H.bank_valid, H.grants_disj, H.bank_disj, H.grant_bank_disj,
    H.cover, ?_, ?_, ?_, H.M_perf, ?_, ?_, ?_, ?_, ?_, ⟨e_plus, ?_, ?_⟩⟩
  · -- child sizes
    intro c
    exact ⟨Finset.card_pos.mpr (H.S_ne c), H.S_lt c⟩
  · -- disjoint buyers
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    exact Finset.disjoint_left.mp (H.S_disj hne) ((L.mem_range_buyers (c := c₁)).mp ha₁)
      ((L.mem_range_buyers (c := c₂)).mp ha₂)
  · -- disjoint titles
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro b hb₁ hb₂
    exact Finset.disjoint_left.mp (H.S_disj hne) ((L.mem_range_titles (c := c₁)).mp hb₁)
      ((L.mem_range_titles (c := c₂)).mp hb₂)
  · -- buyers ↔ matched titles
    intro c a
    refine (L.mem_range_buyers (c := c)).trans (Iff.trans ?_ (L.mem_range_titles (c := c)).symm)
    change a ∈ L.S c ↔ L.M.symm (L.M a) ∈ L.S c
    rw [Equiv.symm_apply_apply]
  · -- child matching agrees with `M_div`
    intro c a'
    rfl
  · -- per-child clauses
    intro c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      exact (H.Gc_sub c _ he').1
    · intro a'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact H.Gc_M c _ (L.childBuyers_mem c a')
    · intro a'
      exact H.bankVals c _ (L.childBuyers_mem c a')
    · intro a' b' he
      have he' := (Finset.mem_filter.mp he).2
      exact H.sc_eq c _ he'
    · intro a'
      change BipOpenGraph.rowShortfall (L.child c).G (L.child c).scores (Equiv.refl _) a' ≤ _
      unfold BipOpenGraph.rowShortfall
      split_ifs with hne
      · refine Finset.sup'_le hne _ fun b' hb' => ?_
        have he : (a', b') ∈ (L.child c).G.edges := (BipOpenGraph.mem_neighbors).mp hb'
        have he' := (Finset.mem_filter.mp he).2
        have hM : (L.childBuyers c a', L.M (L.childBuyers c a')) ∈ L.Gc c :=
          H.Gc_M c _ (L.childBuyers_mem c a')
        have h1 := H.sc_eq c _ he'
        have h2 := H.sc_eq c _ hM
        have h3 := H.short c _ he'
        change L.sc (L.childBuyers c a') (L.M (L.childBuyers c b')) -
            L.sc (L.childBuyers c a') (L.M (L.childBuyers c a')) ≤
          tauParam (L.S c).card * (V (buyers (L.childBuyers c a'))).val (L.bank c).toSet
        simp only at h1 h2 h3
        rw [h1, h2]
        linarith
      · exact mul_nonneg (tauParam_nonneg _) ((V _).val_nonneg _)
    · intro a' b' hG hnot
      have hnot' : (L.childBuyers c a', L.M (L.childBuyers c b')) ∉ L.Gc c := by
        intro h
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have := H.closed c _ (L.childBuyers_mem c a') (L.M (L.childBuyers c b'))
        (by simpa using L.childBuyers_mem c b') hG hnot'
      exact this
  · -- cross-part guards
    intro c a' b
    dsimp only
    intro hb hab
    have hb' : L.M.symm b ∉ L.S c := fun h => hb ((L.mem_range_titles (c := c)).mpr h)
    obtain ⟨h1, h2⟩ := H.cross c _ (L.childBuyers_mem c a') b hb' hab
    refine ⟨fun c' hc' => h1 c' ((L.mem_range_titles (c := c')).mp hc'),
      fun hall => h2 fun c' hc' => ?_⟩
    exact hall c' ((L.mem_range_titles (c := c')).mpr hc')
  · -- frozen buyers
    intro a ha
    exact H.frozen a fun c hc => ha c ((L.mem_range_buyers (c := c)).mpr hc)
  · -- closed-edge accounting
    have : ∑ c : Fin L.m, (L.child c).G.numEdges = ∑ c : Fin L.m, (L.Gc c).card :=
      Finset.sum_congr rfl fun c _ => L.child_numEdges c (hGc c)
    change e_plus + ∑ c : Fin L.m, (L.child c).G.numEdges ≤ G_div.numEdges
    rw [this]; exact hedges
  · exact hcost

/-- The open comparisons inside distinct children are distinct comparisons of `G_div`, so the
child edge counts sum to at most `G_div.numEdges` minus the comparisons closed outside them. -/
lemma Layout.sum_Gc_card_le {n : ℕ} {L : Layout k} {V : Fin n → CakeValuation}
    {buyers : Fin k ↪ Fin n} {E : Chart} {G_div : BipOpenGraph (Fin k) (Fin k)}
    {preScores : Fin k → Fin k → ℝ} (H : L.Hyp V buyers E G_div preScores) :
    ∑ c : Fin L.m, (L.Gc c).card = (Finset.univ.biUnion L.Gc).card ∧
      Finset.univ.biUnion L.Gc ⊆ G_div.edges := by
  classical
  refine ⟨(Finset.card_biUnion ?_).symm, ?_⟩
  · intro c₁ _ c₂ _ hne
    change Disjoint (L.Gc c₁) (L.Gc c₂)
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    exact Finset.disjoint_left.mp (H.S_disj hne) (H.Gc_sub c₁ e h₁).2.1 (H.Gc_sub c₂ e h₂).2.1
  · intro e he
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp he
    exact (H.Gc_sub c e hc).1

end Layout



/-! ## Section 2: Charts of the pieces owned by a set of colors

After a successful attempt every piece of the recorded chart has an owner, and its readings in all
`k` rows are recorded. To hand a title or a child the pieces of some colors, we list these pieces
as chart segments `[lo, hi)`, sort them by left end, and keep their readings alongside, so that the
child's bank values cost no queries. -/

section ColorCharts

variable {k : ℕ} {Color : Type}

/-- Whether an owner is a color satisfying `P`. -/
def ownedBy (P : Color → Bool) : Option Color → Bool
  | some c => P c
  | none => false

/-- The recorded pieces owned by a color satisfying `P`, as segments `[lo, hi)` with readings. -/
def ownedPairs (L : List (PhysicalDivision.RPiece k Color)) (P : Color → Bool) :
    List (ChartSeg × (Fin k → ℝ)) :=
  (L.filter fun s => ownedBy P s.1.own).map fun s => (DivisionToolkit.pieceToCISeg s.1, s.2)

/-- Recorded segments sorted by left end. -/
noncomputable def sortPairs (l : List (ChartSeg × (Fin k → ℝ))) : List (ChartSeg × (Fin k → ℝ)) :=
  l.insertionSort fun p q => p.1.a ≤ q.1.a

/-- The chart of sorted recorded segments. -/
noncomputable def pairsChart (l : List (ChartSeg × (Fin k → ℝ))) : Chart :=
  ⟨(sortPairs l).map Prod.fst⟩

/-- The readings of row `i` on the sorted recorded segments. -/
noncomputable def pairsVals (l : List (ChartSeg × (Fin k → ℝ))) (i : Fin k) : List ℝ :=
  (sortPairs l).map fun p => p.2 i

/-- The set covered by the pieces owned by a color satisfying `P`. -/
def ownedSet (L : List (PhysicalDivision.Piece Color)) (P : Color → Bool) : Set ℝ :=
  ⋃ s ∈ L, ⋃ (_ : ownedBy P s.own = true), s.set

lemma ownedSet_nil (P : Color → Bool) : ownedSet ([] : List (PhysicalDivision.Piece Color)) P = ∅ := by
  simp [ownedSet]

lemma ownedSet_cons (s : PhysicalDivision.Piece Color) (L : List (PhysicalDivision.Piece Color))
    (P : Color → Bool) :
    ownedSet (s :: L) P = (⋃ (_ : ownedBy P s.own = true), s.set) ∪ ownedSet L P := by
  simp [ownedSet]

lemma measurableSet_ownedSet (L : List (PhysicalDivision.Piece Color)) (P : Color → Bool) :
    MeasurableSet (ownedSet L P) := by
  induction L with
  | nil => simp [ownedSet]
  | cons s L ih =>
      rw [ownedSet_cons]
      refine MeasurableSet.union ?_ ih
      cases h : ownedBy P s.own
      · simp only [Bool.false_eq_true, Set.iUnion_false, MeasurableSet.empty]
      · simp only [Set.iUnion_true]; exact s.measurableSet

lemma ownedSet_subset_chartSet (L : List (PhysicalDivision.Piece Color)) (P : Color → Bool) :
    ownedSet L P ⊆ PhysicalDivision.chartSet L := by
  intro x hx
  simp only [ownedSet, Set.mem_iUnion] at hx
  obtain ⟨s, hs, -, hx⟩ := hx
  exact Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩

lemma segListSet_ownedPairs (L : List (PhysicalDivision.RPiece k Color)) (P : Color → Bool) :
    DivisionToolkit.segListSet ((ownedPairs L P).map Prod.fst) =
      ownedSet (PhysicalDivision.geo L) P := by
  induction L with
  | nil => simp [ownedPairs, ownedSet, PhysicalDivision.geo]
  | cons s L ih =>
      simp only [PhysicalDivision.geo, List.map_cons] at ih ⊢
      rw [ownedSet_cons]
      by_cases h : ownedBy P s.1.own = true
      · simp only [ownedPairs, List.filter_cons, h, ↓reduceIte, List.map_cons,
          DivisionToolkit.segListSet_cons, DivisionToolkit.pieceToCISeg_toSet, Set.iUnion_true]
        rw [← ih]; rfl
      · have h' : ownedBy P s.1.own = false := by simpa using h
        simp only [ownedPairs, List.filter_cons, h', Bool.false_eq_true, ↓reduceIte,
          Set.iUnion_false, Set.empty_union]
        rw [← ih]; rfl

/-- Facts about the pieces of a correct recorded chart owned by a color satisfying `P`. -/
lemma ownedPairs_facts {V : Fin k → CakeValuation} {L : List (PhysicalDivision.RPiece k Color)}
    (hOK : PhysicalDivision.ChartOK V L) (P : Color → Bool) :
    (∀ q ∈ ownedPairs L P, q.1.Valid ∧ DivisionToolkit.segNonempty q.1 = true ∧ q.1.rc = false) ∧
    ((ownedPairs L P).map Prod.fst).Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) ∧
    (∀ q ∈ ownedPairs L P, ∀ i, q.2 i = (V i).val (Set.Icc q.1.a q.1.b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
    have hsL := (List.mem_filter.mp hs).1
    have hv : s.1.Valid := hOK.1.1 s.1 (List.mem_map_of_mem hsL)
    refine ⟨⟨hv.1, hv.2.1.le, hv.2.2⟩, ?_, rfl⟩
    simp [DivisionToolkit.segNonempty, DivisionToolkit.pieceToCISeg, hv.2.1]
  · unfold ownedPairs
    rw [List.map_map]
    have hpw : (PhysicalDivision.geo L).Pairwise
        (fun s t : PhysicalDivision.Piece Color => Disjoint s.set t.set) := hOK.1.2
    have hpw' : L.Pairwise (fun s t : PhysicalDivision.RPiece k Color =>
        Disjoint s.1.set t.1.set) := by
      simpa [PhysicalDivision.geo, List.pairwise_map] using hpw
    rw [List.pairwise_map]
    refine (hpw'.filter _).imp ?_
    intro s t h
    simpa [DivisionToolkit.pieceToCISeg_toSet] using h
  · intro q hq i
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
    have hsL := (List.mem_filter.mp hs).1
    have hv : s.1.Valid := hOK.1.1 s.1 (List.mem_map_of_mem hsL)
    rw [hOK.2 s hsL i]
    change (V i).val (Set.Ico s.1.lo s.1.hi) = (V i).val (Set.Icc s.1.lo s.1.hi)
    rw [← Set.Ico_union_right hv.2.1.le,
      (V i).val_union_disjoint (by simp) (measurableSet_singleton _), (V i).val_singleton, add_zero]

/-- With nonempty segments, the sorted chart is the canonical chart of the segments. -/
lemma pairsChart_eq_canonicalize {l : List (ChartSeg × (Fin k → ℝ))}
    (hne : ∀ q ∈ l, DivisionToolkit.segNonempty q.1 = true) :
    pairsChart l = DivisionToolkit.canonicalizeChart (l.map Prod.fst) := by
  unfold pairsChart DivisionToolkit.canonicalizeChart sortPairs
  congr 1
  rw [List.filter_eq_self.mpr (by
    intro s hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
    exact hne q hq)]
  exact List.map_insertionSort _ _ Prod.fst _ (fun _ _ _ _ => Iff.rfl)

lemma pairsChart_valid {l : List (ChartSeg × (Fin k → ℝ))}
    (hv : ∀ q ∈ l, q.1.Valid ∧ DivisionToolkit.segNonempty q.1 = true)
    (hd : (l.map Prod.fst).Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet)) :
    (pairsChart l).Valid := by
  rw [pairsChart_eq_canonicalize fun q hq => (hv q hq).2]
  refine DivisionToolkit.canonicalizeChart_valid ?_ hd
  intro s hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
  exact (hv q hq).1

lemma pairsChart_toSet {l : List (ChartSeg × (Fin k → ℝ))}
    (hv : ∀ q ∈ l, q.1.Valid ∧ DivisionToolkit.segNonempty q.1 = true) :
    (pairsChart l).toSet = DivisionToolkit.segListSet (l.map Prod.fst) := by
  rw [pairsChart_eq_canonicalize fun q hq => (hv q hq).2]
  refine DivisionToolkit.canonicalizeChart_toSet ?_
  intro s hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
  exact (hv q hq).1

lemma pairsVals_eq {V : Fin k → CakeValuation} {l : List (ChartSeg × (Fin k → ℝ))} {i : Fin k}
    (hval : ∀ q ∈ l, q.2 i = (V i).val (Set.Icc q.1.a q.1.b)) :
    pairsVals l i = (pairsChart l).segs.map (fun s => (V i).val (Set.Icc s.a s.b)) := by
  unfold pairsVals pairsChart
  dsimp only
  rw [List.map_map]
  refine List.map_congr_left fun q hq => ?_
  have hq' : q ∈ l := (List.mem_insertionSort _).mp hq
  exact hval q hq'

/-- The recorded readings of row `i` on the pieces owned by `P` sum to the value of their union. -/
lemma sum_ownedPairs {V : Fin k → CakeValuation} {L : List (PhysicalDivision.RPiece k Color)}
    (hOK : PhysicalDivision.ChartOK V L) (P : Color → Bool) (i : Fin k) :
    ((ownedPairs L P).map fun q => q.2 i).sum =
      (V i).val (ownedSet (PhysicalDivision.geo L) P) := by
  obtain ⟨hv, hd, hval⟩ := ownedPairs_facts hOK P
  have hvalid := pairsChart_valid (l := ownedPairs L P) (fun q hq => ⟨(hv q hq).1, (hv q hq).2.1⟩) hd
  rw [← segListSet_ownedPairs, ← pairsChart_toSet (fun q hq => ⟨(hv q hq).1, (hv q hq).2.1⟩),
    hvalid.val_toSet_Icc (V i), ← pairsVals_eq (fun q hq => hval q hq i)]
  unfold pairsVals sortPairs
  exact ((List.perm_insertionSort _ _).map _).sum_eq.symm

end ColorCharts


/-! ## Section 3: From a rounded division to a layout

After a successful attempt, every color's pieces go to a title or to the bank of a positive part.
We route them by a `V`-free `RoundedPlan`, and show that the resulting layout satisfies
`Layout.Hyp` as soon as every destination is worth its intended value up to `err` in each positive
row, and the intended values have the margins of Section B.4: kept comparisons inside a part are
supported, comparisons leaving a part trail by `Δ`, and each bank is worth between `γlo` and `γhi`
of the bank `E`. -/

section Rounded

variable {k : ℕ} {Color : Type}

/-- Where the grant of a color goes: to a title, or to the bank of a positive part. -/
inductive Dest (k m : ℕ)
  | title (l : Fin k)
  | bank (p : Fin m)
  deriving DecidableEq

/-- `V`-free routing of a rounded division: the destination of each color, the positive part of
each buyer (`none` for a frozen null buyer), the division matching, and the title `l₀` that also
receives the right ends of the segments of `E`, a null set. -/
structure RoundedPlan (k : ℕ) (Color : Type) where
  m : ℕ
  dest : Color → Dest k m
  part : Fin k → Option (Fin m)
  M : Fin k ≃ Fin k
  l₀ : Fin k

namespace RoundedPlan

variable (R : RoundedPlan k Color)

/-- The colors sent to `d`. -/
def toDest (d : Dest k R.m) : Color → Bool :=
  fun c => decide (R.dest c = d)

/-- The pieces sent to `d`. -/
def destSet (L : List (PhysicalDivision.Piece Color)) (d : Dest k R.m) : Set ℝ :=
  ownedSet L (R.toDest d)

end RoundedPlan

/-- The layout of a rounded division: title `l` holds the pieces sent to it (and the right ends
of `E` if `l = l₀`), and part `p` receives the pieces sent to its bank, with their recorded
readings. The open comparisons of a child are all comparisons of `G_div` inside its part. -/
noncomputable def roundedLayout (E : Chart) (G_div : BipOpenGraph (Fin k) (Fin k))
    (preScores : Fin k → Fin k → ℝ) (R : RoundedPlan k Color)
    (L : List (PhysicalDivision.RPiece k Color)) : Layout k where
  grants l := DivisionToolkit.canonicalizeChart
    ((ownedPairs L (R.toDest (.title l))).map Prod.fst ++
      (if l = R.l₀ then DivisionToolkit.remPtsList E else []))
  m := R.m
  S p := Finset.univ.filter fun i => R.part i = some p
  bank p := pairsChart (ownedPairs L (R.toDest (.bank p)))
  bankVals p i := pairsVals (ownedPairs L (R.toDest (.bank p))) i
  Gc p := G_div.edges.filter fun e => R.part e.1 = some p ∧ R.part (R.M.symm e.2) = some p
  sc i l := preScores i l + ((ownedPairs L (R.toDest (.title l))).map fun q => q.2 i).sum
  M := R.M

/-- **The margins of a rounded division** (Section B.4): the intended values `Tgt i d` of the
destinations support every kept comparison inside a part, trail by `Δ` on every comparison leaving
a part, and give each bank between `γlo` and `γhi` of `E`; frozen buyers are null and hold exact
favorites; and the tolerance `err` of the rounding fits the entrance tolerance and the margins. -/
structure RoundedMargins {n : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (E : Chart) (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ)
    (R : RoundedPlan k Color) (Tgt : Fin k → Dest k R.m → ℝ) (err γlo γhi Δ : ℝ) : Prop where
  m_pos : 1 ≤ R.m
  part_ne : ∀ p, ∃ i, R.part i = some p
  part_lt : ∀ p, ∃ i, R.part i ≠ some p
  pos_iff : ∀ i, R.part i ≠ none ↔ 0 < (V (buyers i)).val E.toSet
  M_perf : G_div.IsPerfectMatching R.M
  within : ∀ i p l, R.part i = some p → (i, l) ∈ G_div.edges → R.part (R.M.symm l) = some p →
    preScores i l + Tgt i (.title l) ≤ preScores i (R.M i) + Tgt i (.title (R.M i))
  outside : ∀ i p l, R.part i = some p → (i, l) ∈ G_div.edges → R.part (R.M.symm l) ≠ some p →
    preScores i l + Tgt i (.title l) + Δ * (V (buyers i)).val E.toSet ≤
      preScores i (R.M i) + Tgt i (.title (R.M i))
  bank_lo : ∀ i p, R.part i = some p → γlo * (V (buyers i)).val E.toSet ≤ Tgt i (.bank p)
  bank_hi : ∀ i p, R.part i ≠ none → Tgt i (.bank p) ≤ γhi * (V (buyers i)).val E.toSet
  null_fav : ∀ a b, R.part a = none → (a, b) ∈ G_div.edges → preScores a b ≤ preScores a (R.M a)
  err_nonneg : 0 ≤ err
  γhi_nonneg : 0 ≤ γhi
  num_short : 2 * err ≤ tauParam k * (γlo - err)
  num_out : γhi + 3 * err ≤ Δ

lemma ownedSet_disjoint {L : List (PhysicalDivision.Piece Color)} (hL : PhysicalDivision.GeoOK L)
    {P Q : Color → Bool} (hPQ : ∀ c, P c = true → Q c = true → False) :
    Disjoint (ownedSet L P) (ownedSet L Q) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [ownedSet, Set.mem_iUnion] at hx hx'
  obtain ⟨s, hs, hsP, hxs⟩ := hx
  obtain ⟨t, ht, htQ, hxt⟩ := hx'
  by_cases hst : s = t
  · subst hst
    cases ho : s.own with
    | none => rw [ho] at hsP; exact Bool.false_ne_true hsP
    | some c =>
        rw [ho] at hsP htQ
        exact hPQ c hsP htQ
  · exact Set.disjoint_left.mp (hL.disjoint_of_ne hs ht hst) hxs hxt

lemma mem_ownedSet {L : List (PhysicalDivision.Piece Color)} {P : Color → Bool}
    {s : PhysicalDivision.Piece Color} (hs : s ∈ L) (hP : ownedBy P s.own = true) {x : ℝ}
    (hx : x ∈ s.set) : x ∈ ownedSet L P := by
  simp only [ownedSet, Set.mem_iUnion]
  exact ⟨s, hs, hP, hx⟩

lemma tauParam_anti {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : tauParam b ≤ tauParam a := by
  unfold tauParam
  have ha' : (0 : ℝ) < 1000 * (a : ℝ) := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hab' : (1000 * (a : ℝ)) ≤ 1000 * (b : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  exact inv_anti₀ (pow_pos ha' 12) (pow_le_pow_left₀ ha'.le hab' 12)

/-- The null set of right ends of `E` and the half-open segments of `E` partition `E`. -/
lemma remPts_facts {k : ℕ} (V : Fin k → CakeValuation) {E : Chart} (hE : E.Valid) :
    (∀ s ∈ DivisionToolkit.remPtsList E, s.Valid) ∧
    (DivisionToolkit.remPtsList E).Pairwise (fun s₁ s₂ => Disjoint s₁.toSet s₂.toSet) ∧
    Disjoint (DivisionToolkit.unionSegIco E)
      (DivisionToolkit.segListSet (DivisionToolkit.remPtsList E)) ∧
    DivisionToolkit.unionSegIco E ∪ DivisionToolkit.segListSet (DivisionToolkit.remPtsList E) =
      E.toSet ∧
    (∀ i : Fin k, (V i).val (DivisionToolkit.segListSet (DivisionToolkit.remPtsList E)) = 0) := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, h10, h11, h12⟩ :=
    DivisionToolkit.stepModeInitChart_props (Color := Unit) (V := V) hE
      (bvals := fun i => E.segs.map (fun s => (V i).val (Set.Icc s.a s.b))) (fun _ => rfl)
  exact ⟨h8, h9, h10, h11, h12⟩

section RoundedHyp

variable {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
  {E : Chart} {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
  {R : RoundedPlan k Color} {L : List (PhysicalDivision.RPiece k Color)}

lemma toDest_disjoint (R : RoundedPlan k Color) {d₁ d₂ : Dest k R.m} (hne : d₁ ≠ d₂) (c : Color) :
    R.toDest d₁ c = true → R.toDest d₂ c = true → False := by
  intro h₁ h₂
  simp only [RoundedPlan.toDest, decide_eq_true_eq] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

lemma destSet_disjoint (hL : PhysicalDivision.GeoOK (PhysicalDivision.geo L)) {d₁ d₂ : Dest k R.m}
    (hne : d₁ ≠ d₂) :
    Disjoint (R.destSet (PhysicalDivision.geo L) d₁) (R.destSet (PhysicalDivision.geo L) d₂) :=
  ownedSet_disjoint hL (toDest_disjoint R hne)

lemma grants_toSet (hOK : PhysicalDivision.ChartOK (fun i => V (buyers i)) L) (hE : E.Valid)
    (l : Fin k) :
    ((roundedLayout E G_div preScores R L).grants l).toSet =
      R.destSet (PhysicalDivision.geo L) (.title l) ∪
        (if l = R.l₀ then DivisionToolkit.segListSet (DivisionToolkit.remPtsList E) else ∅) := by
  obtain ⟨hv, -, -⟩ := ownedPairs_facts hOK (R.toDest (.title l))
  obtain ⟨hrv, -, -, -, -⟩ := remPts_facts (fun i => V (buyers i)) hE
  change (DivisionToolkit.canonicalizeChart _).toSet = _
  rw [DivisionToolkit.canonicalizeChart_toSet, DivisionToolkit.segListSet_append,
    segListSet_ownedPairs]
  · split_ifs <;> simp [RoundedPlan.destSet]
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
      exact (hv q hq).1
    · split_ifs at hs with h
      · exact hrv s hs
      · simp at hs

lemma roundedLayout_S (p : Fin R.m) :
    (roundedLayout E G_div preScores R L).S p = Finset.univ.filter fun i => R.part i = some p :=
  rfl

lemma filter_part_card_lt (R : RoundedPlan k Color) (p : Fin R.m) {i : Fin k}
    (hi : R.part i ≠ some p) : (Finset.univ.filter fun j => R.part j = some p).card < k := by
  have h := Finset.card_lt_univ_of_notMem (s := Finset.univ.filter fun j => R.part j = some p)
    (x := i) (fun h => hi (Finset.mem_filter.mp h).2)
  simpa using h

lemma roundedLayout_M : (roundedLayout E G_div preScores R L).M = R.M := rfl

lemma bank_toSet (hOK : PhysicalDivision.ChartOK (fun i => V (buyers i)) L)
    (p : Fin (roundedLayout E G_div preScores R L).m) :
    ((roundedLayout E G_div preScores R L).bank p).toSet =
      R.destSet (PhysicalDivision.geo L) (.bank p) := by
  obtain ⟨hv, -, -⟩ := ownedPairs_facts hOK (R.toDest (.bank p))
  change (pairsChart _).toSet = _
  rw [pairsChart_toSet (fun q hq => ⟨(hv q hq).1, (hv q hq).2.1⟩), segListSet_ownedPairs]
  rfl

lemma destSet_subset (d : Dest k R.m) :
    R.destSet (PhysicalDivision.geo L) d ⊆ PhysicalDivision.chartSet (PhysicalDivision.geo L) :=
  ownedSet_subset_chartSet _ _

lemma grant_val (hOK : PhysicalDivision.ChartOK (fun i => V (buyers i)) L) (hE : E.Valid)
    (l : Fin k) (i : Fin k) :
    (V (buyers i)).val ((roundedLayout E G_div preScores R L).grants l).toSet =
      (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) (.title l)) := by
  obtain ⟨-, -, -, -, hrem0⟩ := remPts_facts (fun i => V (buyers i)) hE
  rw [grants_toSet hOK hE l]
  split_ifs with h
  · refine le_antisymm ?_ ((V (buyers i)).val_mono Set.subset_union_left)
    calc (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) (.title l) ∪
          DivisionToolkit.segListSet (DivisionToolkit.remPtsList E))
        ≤ (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) (.title l)) +
          (V (buyers i)).val (DivisionToolkit.segListSet (DivisionToolkit.remPtsList E)) :=
          MeasureTheory.measureReal_union_le _ _
      _ = _ := by rw [hrem0 i, add_zero]
  · rw [Set.union_empty]

lemma sc_eq_val (hOK : PhysicalDivision.ChartOK (fun i => V (buyers i)) L) (hE : E.Valid)
    (i l : Fin k) :
    (roundedLayout E G_div preScores R L).sc i l =
      physScore V buyers preScores (roundedLayout E G_div preScores R L).grants i l := by
  change preScores i l + _ = preScores i l + _
  rw [grant_val hOK hE l i, sum_ownedPairs hOK _ i]
  rfl

lemma grants_subset (hU : PhysicalDivision.chartSet (PhysicalDivision.geo L) =
      DivisionToolkit.unionSegIco E) (hOK : PhysicalDivision.ChartOK (fun i => V (buyers i)) L)
    (hE : E.Valid) (l : Fin k) :
    ((roundedLayout E G_div preScores R L).grants l).toSet ⊆ E.toSet := by
  obtain ⟨-, -, -, hunion, -⟩ := remPts_facts (fun i => V (buyers i)) hE
  rw [grants_toSet hOK hE l, ← hunion]
  refine Set.union_subset_union ((destSet_subset _).trans hU.le) ?_
  split_ifs
  · exact le_rfl
  · exact Set.empty_subset _

/-- **A rounded division gives a valid layout**: on a completed chart whose pieces are all owned
and cover the half-open segments of `E`, if every destination is worth its intended value within
`err` in each positive row, then the margins of Section B.4 give every hypothesis of
`Layout.valid`. -/
theorem roundedLayout_hyp (hE : E.Valid) (hOK : PhysicalDivision.ChartOK (fun i => V (buyers i)) L)
    (hU : PhysicalDivision.chartSet (PhysicalDivision.geo L) = DivisionToolkit.unionSegIco E)
    (hown : ∀ s ∈ PhysicalDivision.geo L, s.own ≠ none)
    {Tgt : Fin k → Dest k R.m → ℝ} {err γlo γhi Δ : ℝ}
    (H : RoundedMargins V buyers E G_div preScores R Tgt err γlo γhi Δ)
    (hacc : ∀ i, R.part i ≠ none → ∀ d,
      |(V (buyers i)).val (R.destSet (PhysicalDivision.geo L) d) - Tgt i d| ≤
        err * (V (buyers i)).val E.toSet) :
    (roundedLayout E G_div preScores R L).Hyp V buyers E G_div preScores := by
  obtain ⟨hrv, hrd, hdisjU, hunion, hrem0⟩ := remPts_facts (fun i => V (buyers i)) hE
  have hgeo := hOK.1
  -- values of the grants and banks
  have hgv : ∀ i l, (V (buyers i)).val ((roundedLayout E G_div preScores R L).grants l).toSet =
      (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) (.title l)) :=
    fun i l => grant_val hOK hE l i
  have hbv : ∀ i p, (V (buyers i)).val ((roundedLayout E G_div preScores R L).bank p).toSet =
      (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) (.bank p)) :=
    fun i p => by rw [bank_toSet hOK p]
  have hacc' : ∀ i, R.part i ≠ none → ∀ d,
      (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) d) ≤
          Tgt i d + err * (V (buyers i)).val E.toSet ∧
        Tgt i d - err * (V (buyers i)).val E.toSet ≤
          (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) d) := by
    intro i hi d
    have := abs_le.mp (hacc i hi d)
    constructor <;> linarith [this.1, this.2]
  have hphys : ∀ i l, physScore V buyers preScores (roundedLayout E G_div preScores R L).grants i l =
      preScores i l + (V (buyers i)).val (R.destSet (PhysicalDivision.geo L) (.title l)) := by
    intro i l; unfold physScore; rw [hgv]
  have hγ : 0 < k → 0 ≤ γlo - err := by
    intro hk
    by_contra hneg
    push Not at hneg
    have hk : 0 < tauParam k := tauParam_pos hk
    have : tauParam k * (γlo - err) < 0 := mul_neg_of_pos_of_neg hk hneg
    have h2 := H.num_short
    have h3 := H.err_nonneg
    linarith
  -- disjointness of the null right ends from the pieces
  have hdestRem : ∀ d, Disjoint (R.destSet (PhysicalDivision.geo L) d)
      (DivisionToolkit.segListSet (DivisionToolkit.remPtsList E)) := fun d =>
    hdisjU.mono_left ((destSet_subset d).trans hU.le)
  refine
    { m_pos := H.m_pos
      grants_valid := ?_
      bank_valid := ?_
      grants_disj := ?_
      bank_disj := ?_
      grant_bank_disj := ?_
      cover := ?_
      S_ne := ?_
      S_lt := ?_
      S_disj := ?_
      M_perf := H.M_perf
      Gc_sub := ?_
      Gc_M := ?_
      bankVals := ?_
      sc_eq := ?_
      short := ?_
      closed := ?_
      cross := ?_
      frozen := ?_ }
  · -- grants are valid charts
    intro l
    obtain ⟨hv, hd, -⟩ := ownedPairs_facts hOK (R.toDest (.title l))
    refine DivisionToolkit.canonicalizeChart_valid ?_ ?_
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
        exact (hv q hq).1
      · split_ifs at hs with h
        · exact hrv s hs
        · simp at hs
    · refine List.pairwise_append.mpr ⟨hd, ?_, ?_⟩
      · split_ifs
        · exact hrd
        · exact List.Pairwise.nil
      · intro s₁ hs₁ s₂ hs₂
        split_ifs at hs₂ with h
        · have h1 : s₁.toSet ⊆ R.destSet (PhysicalDivision.geo L) (.title l) := by
            rw [RoundedPlan.destSet, ← segListSet_ownedPairs]
            exact fun x hx => Set.mem_iUnion₂.mpr ⟨s₁, hs₁, hx⟩
          have h2 : s₂.toSet ⊆ DivisionToolkit.segListSet (DivisionToolkit.remPtsList E) :=
            fun x hx => Set.mem_iUnion₂.mpr ⟨s₂, hs₂, hx⟩
          exact (hdestRem _).mono h1 h2
        · simp at hs₂
  · -- banks are valid charts
    intro p
    obtain ⟨hv, hd, -⟩ := ownedPairs_facts hOK (R.toDest (.bank p))
    exact pairsChart_valid (fun q hq => ⟨(hv q hq).1, (hv q hq).2.1⟩) hd
  · -- grants are disjoint
    intro l₁ l₂ hne
    rw [grants_toSet hOK hE l₁, grants_toSet hOK hE l₂]
    have hd := destSet_disjoint (R := R) hgeo (d₁ := .title l₁) (d₂ := .title l₂)
      (fun h => hne (Dest.title.inj h))
    refine Disjoint.union_left (Disjoint.union_right hd ?_) (Disjoint.union_right ?_ ?_)
    · split_ifs
      · exact hdestRem _
      · exact Set.disjoint_empty _
    · split_ifs
      · exact (hdestRem _).symm
      · exact Set.empty_disjoint _
    · split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Set.disjoint_empty _
      · exact Set.empty_disjoint _
      · exact Set.empty_disjoint _
  · -- banks are disjoint
    intro p₁ p₂ hne
    rw [bank_toSet hOK p₁, bank_toSet hOK p₂]
    exact destSet_disjoint hgeo (fun h => hne (Dest.bank.inj h))
  · -- grants and banks are disjoint
    intro l p
    rw [grants_toSet hOK hE l, bank_toSet hOK p]
    refine Disjoint.union_left (destSet_disjoint hgeo (by simp)) ?_
    split_ifs
    · exact (hdestRem _).symm
    · exact Set.empty_disjoint _
  · -- grants and banks cover `E`
    change (⋃ l, ((roundedLayout E G_div preScores R L).grants l).toSet) ∪ (⋃ p, ((roundedLayout E G_div preScores R L).bank p).toSet) = E.toSet
    simp_rw [grants_toSet hOK hE, bank_toSet hOK]
    rw [← hunion, ← hU]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ((⟨l, hl | hl⟩) | ⟨p, hp⟩)
      · exact Or.inl (destSet_subset _ hl)
      · split_ifs at hl
        · exact Or.inr hl
        · exact hl.elim
      · exact Or.inl (destSet_subset _ hp)
    · rintro (hx | hx)
      · simp only [PhysicalDivision.chartSet, Set.mem_iUnion] at hx
        obtain ⟨s, hs, hxs⟩ := hx
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hown s hs)
        have hmem : x ∈ R.destSet (PhysicalDivision.geo L) (R.dest c) :=
          mem_ownedSet hs (by simp [ownedBy, hc, RoundedPlan.toDest]) hxs
        cases hdc : R.dest c with
        | title l => rw [hdc] at hmem; exact Or.inl ⟨l, Or.inl hmem⟩
        | bank p => rw [hdc] at hmem; exact Or.inr ⟨p, hmem⟩
      · exact Or.inl ⟨R.l₀, Or.inr (by simpa using hx)⟩
  · intro p
    obtain ⟨i, hi⟩ := H.part_ne p
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · intro p
    obtain ⟨i, hi⟩ := H.part_lt p
    rw [roundedLayout_S (p := p)]
    exact filter_part_card_lt R p hi
  · intro p₁ p₂ hne
    rw [roundedLayout_S (p := p₁), roundedLayout_S (p := p₂), Finset.disjoint_left]
    intro i h₁ h₂
    have := (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
    exact hne (Option.some.inj this)
  · intro p e he
    obtain ⟨he, h1, h2⟩ := Finset.mem_filter.mp he
    exact ⟨he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  · intro p i hi
    have hi' : R.part i = some p := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨H.M_perf i, hi', ?_⟩
    show R.part (R.M.symm (R.M i)) = some p
    simpa using hi'
  · intro p i _
    obtain ⟨-, -, hval⟩ := ownedPairs_facts hOK (R.toDest (.bank p))
    exact pairsVals_eq (V := fun i => V (buyers i)) (fun q hq => hval q hq i)
  · intro p e _
    exact sc_eq_val hOK hE e.1 e.2
  · -- kept comparisons inside a part
    intro p e he
    obtain ⟨hedge, h1, h2⟩ := Finset.mem_filter.mp he
    have hpos : R.part e.1 ≠ none := by rw [h1]; exact Option.some_ne_none p
    have hw := H.within e.1 p e.2 h1 hedge h2
    obtain ⟨hl1, -⟩ := hacc' e.1 hpos (.title e.2)
    obtain ⟨-, hl2⟩ := hacc' e.1 hpos (.title (R.M e.1))
    obtain ⟨-, hb⟩ := hacc' e.1 hpos (.bank p)
    have hblo := H.bank_lo e.1 p h1
    have hS1 : 1 ≤ ((roundedLayout E G_div preScores R L).S p).card := Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h1⟩⟩
    have hSk : ((roundedLayout E G_div preScores R L).S p).card ≤ k := by
      calc ((roundedLayout E G_div preScores R L).S p).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := by simp
    have hτ := tauParam_anti hS1 hSk
    have hγ' := hγ (lt_of_lt_of_le zero_lt_one (hS1.trans hSk))
    have hv0 := (V (buyers e.1)).val_nonneg E.toSet
    rw [hphys, hphys, hbv]
    have hns := H.num_short
    have key : 2 * err * (V (buyers e.1)).val E.toSet ≤
        tauParam ((roundedLayout E G_div preScores R L).S p).card * ((γlo - err) * (V (buyers e.1)).val E.toSet) := by
      calc 2 * err * (V (buyers e.1)).val E.toSet
          ≤ tauParam k * (γlo - err) * (V (buyers e.1)).val E.toSet :=
            mul_le_mul_of_nonneg_right hns hv0
        _ ≤ tauParam ((roundedLayout E G_div preScores R L).S p).card * (γlo - err) * (V (buyers e.1)).val E.toSet := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ hγ') hv0
        _ = _ := by ring
    have hbank : (γlo - err) * (V (buyers e.1)).val E.toSet ≤
        (V (buyers e.1)).val (R.destSet (PhysicalDivision.geo L) (.bank p)) := by
      nlinarith
    have hτ0 : 0 ≤ tauParam ((roundedLayout E G_div preScores R L).S p).card := tauParam_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hbank hτ0
    rw [roundedLayout_M]
    linarith
  · -- the open comparisons of a child are all comparisons inside its part
    intro p i hi l hl hedge hnot
    exact absurd (Finset.mem_filter.mpr ⟨hedge, (Finset.mem_filter.mp hi).2,
      (Finset.mem_filter.mp hl).2⟩) hnot
  · -- comparisons leaving a part
    intro p i hi l hl hedge
    have hip : R.part i = some p := (Finset.mem_filter.mp hi).2
    have hlp : R.part (R.M.symm l) ≠ some p := fun h =>
      hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hpos : R.part i ≠ none := by rw [hip]; exact Option.some_ne_none p
    have hout := H.outside i p l hip hedge hlp
    obtain ⟨hl1, -⟩ := hacc' i hpos (.title l)
    obtain ⟨-, hl2⟩ := hacc' i hpos (.title (R.M i))
    have hno := H.num_out
    have hγhi := H.γhi_nonneg
    have he0 := H.err_nonneg
    have hv0 := (V (buyers i)).val_nonneg E.toSet
    have hΔ : (γhi + 3 * err) * (V (buyers i)).val E.toSet ≤ Δ * (V (buyers i)).val E.toSet :=
      mul_le_mul_of_nonneg_right hno hv0
    refine ⟨fun c' _ => ?_, fun _ => ?_⟩
    · obtain ⟨hb1, -⟩ := hacc' i hpos (.bank c')
      have hbh := H.bank_hi i c' hpos
      rw [roundedLayout_M, hphys, hphys, hbv]
      have : γhi * (V (buyers i)).val E.toSet + 3 * (err * (V (buyers i)).val E.toSet) ≤
          Δ * (V (buyers i)).val E.toSet := by linarith
      linarith
    · rw [roundedLayout_M, hphys, hphys]
      have h1 : 0 ≤ γhi * (V (buyers i)).val E.toSet := mul_nonneg hγhi hv0
      have : γhi * (V (buyers i)).val E.toSet + 3 * (err * (V (buyers i)).val E.toSet) ≤
          Δ * (V (buyers i)).val E.toSet := by linarith
      have h2 : 0 ≤ err * (V (buyers i)).val E.toSet := mul_nonneg he0 hv0
      linarith
  · -- frozen buyers
    intro a ha
    have hnone : R.part a = none := by
      by_contra h
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp h
      exact ha p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    have hv0 : (V (buyers a)).val E.toSet = 0 := by
      have h := (H.pos_iff a).not.mp (not_not.mpr hnone)
      exact le_antisymm (not_lt.mp h) ((V (buyers a)).val_nonneg _)
    have hz : ∀ l, (V (buyers a)).val ((roundedLayout E G_div preScores R L).grants l).toSet = 0 := fun l =>
      le_antisymm (((V (buyers a)).val_mono (grants_subset hU hOK hE l)).trans hv0.le)
        ((V (buyers a)).val_nonneg _)
    refine ⟨hv0, fun b hb => ?_⟩
    unfold physScore
    rw [hz, hz, add_zero, add_zero]
    exact H.null_fav a b hnone hb

end RoundedHyp

end Rounded


/-! ## Section 4: A success on the first attempt

On a first attempt there are no options: the colors are the base colors of the plan, and each goes
to a title or to a part's bank. The attempt grants every color within `σ e_o` of its intended
total in each positive row (`DivisionToolkit.b1_done_accuracy_step`), so a destination that
receives at most `ncol` colors is worth its intended value within `ncol σ e_o`. With the margins
of Section B.4, the rounded layout is then a valid division, and the first attempt's cost
`16 σ κ (1 + s)` is the bound of Section B.5. -/

section FirstAttempt

variable {k : ℕ} {Color : Type}

/-- The intended value of destination `d`: the intended totals of the colors sent there. -/
def destTgt (R : RoundedPlan k Color) (ord : List Color) (O : Fin k → Color → ℝ) (i : Fin k)
    (d : Dest k R.m) : ℝ :=
  ((ord.filter (R.toDest d)).map (O i)).sum

lemma destSet_eq_biUnion (R : RoundedPlan k Color) {G : List (PhysicalDivision.Piece Color)}
    {ord : List Color} (hown : ∀ s ∈ G, ∀ c, s.own = some c → c ∈ ord) (d : Dest k R.m) :
    R.destSet G d = ⋃ c ∈ ord.filter (R.toDest d), PhysicalDivision.ownSet (some c) G := by
  ext x
  simp only [RoundedPlan.destSet, ownedSet, PhysicalDivision.ownSet, Set.mem_iUnion,
    List.mem_filter, exists_prop]
  constructor
  · rintro ⟨s, hs, hP, hx⟩
    cases ho : s.own with
    | none => rw [ho] at hP; exact absurd hP Bool.false_ne_true
    | some c =>
        rw [ho] at hP
        exact ⟨c, ⟨hown s hs c ho, hP⟩, s, hs, ho, hx⟩
  · rintro ⟨c, ⟨-, hc⟩, s, hs, ho, hx⟩
    exact ⟨s, hs, by rw [ho]; exact hc, hx⟩

lemma measurableSet_biUnion_list {α : Type} (f : α → Set ℝ) (hf : ∀ a, MeasurableSet (f a)) :
    ∀ cs : List α, MeasurableSet (⋃ c ∈ cs, f c)
  | [] => by simp
  | c :: cs => by
      have : (⋃ c' ∈ c :: cs, f c') = f c ∪ ⋃ c' ∈ cs, f c' := by
        ext x; simp
      rw [this]
      exact (hf c).union (measurableSet_biUnion_list f hf cs)

lemma val_biUnion_ownSet (v : CakeValuation) {G : List (PhysicalDivision.Piece Color)}
    (hG : PhysicalDivision.GeoOK G) :
    ∀ cs : List Color, cs.Nodup →
      v.val (⋃ c ∈ cs, PhysicalDivision.ownSet (some c) G) =
        (cs.map fun c => v.val (PhysicalDivision.ownSet (some c) G)).sum
  | [], _ => by simp
  | c :: cs, hnd => by
      have hc : c ∉ cs := (List.nodup_cons.mp hnd).1
      have hset : (⋃ c' ∈ c :: cs, PhysicalDivision.ownSet (some c') G) =
          PhysicalDivision.ownSet (some c) G ∪ ⋃ c' ∈ cs, PhysicalDivision.ownSet (some c') G := by
        ext x; simp
      have hdisj : Disjoint (PhysicalDivision.ownSet (some c) G)
          (⋃ c' ∈ cs, PhysicalDivision.ownSet (some c') G) := by
        rw [Set.disjoint_iUnion₂_right]
        intro c' hc'
        exact PhysicalDivision.disjoint_ownSet hG (fun h => hc (h ▸ hc'))
      rw [hset, v.val_union_disjoint hdisj
          (measurableSet_biUnion_list _ (fun c' => PhysicalDivision.measurableSet_ownSet _ G) cs),
        val_biUnion_ownSet v hG cs (List.nodup_cons.mp hnd).2, List.map_cons, List.sum_cons]

lemma abs_sum_map_sub_le {α : Type} (f g : α → ℝ) {e : ℝ} :
    ∀ cs : List α, (∀ c ∈ cs, |f c - g c| ≤ e) →
      |(cs.map f).sum - (cs.map g).sum| ≤ cs.length * e
  | [], _ => by simp
  | c :: cs, h => by
      have h1 := h c List.mem_cons_self
      have h2 := abs_sum_map_sub_le f g cs fun c' hc' => h c' (List.mem_cons_of_mem c hc')
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      calc |f c + (cs.map f).sum - (g c + (cs.map g).sum)|
          = |(f c - g c) + ((cs.map f).sum - (cs.map g).sum)| := by ring_nf
        _ ≤ |f c - g c| + |(cs.map f).sum - (cs.map g).sum| := abs_add_le _ _
        _ ≤ e + cs.length * e := add_le_add h1 h2
        _ = (cs.length + 1) * e := by ring

/-- **Accuracy of a destination**: if every color is granted within `e` of its intended total, a
destination receiving `j` colors is worth its intended value within `j e`. -/
lemma destSet_acc (R : RoundedPlan k Color) (v : CakeValuation)
    {G : List (PhysicalDivision.Piece Color)} (hG : PhysicalDivision.GeoOK G) {ord : List Color}
    (hnd : ord.Nodup) (hown : ∀ s ∈ G, ∀ c, s.own = some c → c ∈ ord) (O : Color → ℝ) {e : ℝ}
    (hacc : ∀ c ∈ ord, |v.val (PhysicalDivision.ownSet (some c) G) - O c| ≤ e) (d : Dest k R.m) :
    |v.val (R.destSet G d) - ((ord.filter (R.toDest d)).map O).sum| ≤
      (ord.filter (R.toDest d)).length * e := by
  rw [destSet_eq_biUnion R hown d, val_biUnion_ownSet v hG _ (hnd.filter _)]
  exact abs_sum_map_sub_le _ _ _ fun c hc => hacc c (List.mem_of_mem_filter hc)

end FirstAttempt

section FirstAttemptSpec

open PhysicalDivision

variable {k : ℕ} {Base Out : Type} [DecidableEq Base]

omit [DecidableEq Base] in
/-- The hypotheses of an attempt run from a controller state (as in `DivisionToolkit`). -/
lemma stepB1Hyp_of_stepDivHyp {V : Fin k → CakeValuation} {D : DivData k Base}
    {E : DivEnv k (DColor Base D.p)}
    {oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut}
    {sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
      List (ℝ → ℝ)}
    {b3 : B3In k (DColor Base D.p) → RWTree k Out} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : DivisionToolkit.StepDivHyp V D E oracle sel b3 Post3 ePlus Adm)
    (st : DivState k (DColor Base D.p)) (hdes : st.des ⊆ D.pos)
    (hopt : ∀ Q c₀, st.opt = some (Q, c₀) →
      (∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) ∧ c₀ ∈ Set.Icc (0 : ℝ) 1) :
    DivisionToolkit.StepB1Hyp V (D.attP st) (D.attX V E st) oracle (sel (D.rates st.opt)) Adm where
  nodup := D.order_nodup H.ordB_nodup st.opt
  f_nonneg := D.rates_nonneg H.f₀_nonneg H.f₁_nonneg H.Λ_nonneg hopt
  tot_eq := H.tot_eq
  tot_pos := H.tot_pos
  des_sub := hdes
  eF_nonneg := H.eF_nonneg
  eF_le := H.eF_le
  eO_pos := H.eO_pos
  Bc_le := H.Bc_le
  cost_mono := H.cost_mono
  ends_mono := H.ends_mono
  adm := H.adm
  oracle := H.oracle
  sel := H.sel st.opt

omit [DecidableEq Base] in
/-- **The cost of a first-attempt success** (Section B.5): `16 σ κ min(1 + min(p, s), thr)`, at
most `16 σ₀ κ₀ k² (1 + s)`. -/
lemma divCost_first_le {D : DivData k Base} {E : DivEnv k (DColor Base D.p)} {ePlus : Out → ℕ}
    {st : DivState k (DColor Base D.p)} {s1 : B1State k (DColor Base D.p)} (hfirst : st.opt = none)
    {σ₀ κ₀ : ℕ} (hσ : E.σ ≤ σ₀ * k) (hκ : E.κ ≤ κ₀ * k) :
    DivCost D E ePlus (.rounded st s1) ≤ 16 * σ₀ * κ₀ * (k ^ 2 * (1 + D.s)) := by
  simp only [DivCost, hfirst, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_zero,
    add_zero, DivData.firstCost]
  have h1 : min (1 + min D.p D.s) D.thr ≤ 1 + D.s :=
    (min_le_left _ _).trans (Nat.add_le_add_left (min_le_right _ _) 1)
  have h2 : E.σ * E.κ ≤ σ₀ * κ₀ * k ^ 2 := by
    calc E.σ * E.κ ≤ (σ₀ * k) * (κ₀ * k) := Nat.mul_le_mul hσ hκ
      _ = σ₀ * κ₀ * k ^ 2 := by ring
  calc 16 * E.σ * E.κ * min (1 + min D.p D.s) D.thr
      = 16 * (E.σ * E.κ) * min (1 + min D.p D.s) D.thr := by ring
    _ ≤ 16 * (σ₀ * κ₀ * k ^ 2) * (1 + D.s) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h1
    _ = 16 * σ₀ * κ₀ * (k ^ 2 * (1 + D.s)) := by ring

/-- **A success on the first attempt gives a valid division** (Sections B.4 and B.5). The
controller returns a rounded state `s1` on the half-open segments of `E`, with no options. Route
its colors by `R`, with at most `ncol` colors per destination and `ncol σ e_o ≤ err`. If the
intended values `destTgt` have the margins of Section B.4 and the largest part `C` of the
controller is a largest child, then the rounded layout is a valid `PhysicalDivisionResult` for any
`C_div ≥ 16 σ₀ κ₀`. -/
theorem firstAttempt_valid {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {D : DivData k Base} {Env : DivEnv k (DColor Base D.p)}
    {oracle : RoundIn k (DColor Base D.p) → RWTree k RoundOut}
    {sel : (DColor Base D.p → ℝ → ℝ) → List (DColor Base D.p) → List (Piece (DColor Base D.p)) →
      List (ℝ → ℝ)}
    {b3 : B3In k (DColor Base D.p) → RWTree k Out} {Post3 : B3In k (DColor Base D.p) → Out → Prop}
    {ePlus : Out → ℕ} {Adm : ℕ → Prop}
    (H : DivisionToolkit.StepDivHyp (fun i => V (buyers i)) D Env oracle sel b3 Post3 ePlus Adm)
    {st : DivState k (DColor Base D.p)} {s1 : B1State k (DColor Base D.p)}
    (hpost : DivPost (fun i => V (buyers i)) D Env Post3 (.rounded st s1))
    (hfirst : st.opt = none)
    {E : Chart} (hE : E.Valid) (hU : Env.U = DivisionToolkit.unionSegIco E)
    {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
    (R : RoundedPlan k (DColor Base D.p)) {err γlo γhi Δ : ℝ} {ncol : ℕ}
    (hcount : ∀ d, ((D.order none).filter (R.toDest d)).length ≤ ncol)
    (herr : (ncol : ℝ) * ((Env.σ : ℝ) * D.eO) ≤ err)
    (Hm : RoundedMargins V buyers E G_div preScores R
      (destTgt R (D.order none) fun j c => ∫ x in Env.U, D.rates none c x ∂(V (buyers j)).measure)
      err γlo γhi Δ)
    (hpos : ∀ i, R.part i ≠ none → i ∈ D.pos)
    (hC : ∀ p, (Finset.univ.filter fun i => R.part i = some p).card ≤ D.C.card)
    {σ₀ κ₀ : ℕ} (hσ : Env.σ ≤ σ₀ * k) (hκ : Env.κ ≤ κ₀ * k)
    {m : ℕ} (hm : m ≤ DivCost D Env ePlus (.rounded st s1))
    {C_div : ℕ} (hCdiv : 16 * σ₀ * κ₀ ≤ C_div) :
    PhysicalDivisionResult.Valid C_div V buyers E G_div preScores
      (roundedLayout E G_div preScores R s1.chart).toResult m := by
  obtain ⟨hI, hw, -, -, hfst, -⟩ := hpost
  have hdes : st.des = ∅ := (hfst hfirst).1
  have hopt : ∀ Q c₀, st.opt = some (Q, c₀) →
      (∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) ∧ c₀ ∈ Set.Icc (0 : ℝ) 1 := by
    intro Q c₀ h; rw [hfirst] at h; exact absurd h (by simp)
  have H1 := stepB1Hyp_of_stepDivHyp H st (by rw [hdes]; exact Finset.empty_subset _) hopt
  have hσeO : (((D.attX (fun i => V (buyers i)) Env st).order.map
      (D.attX (fun i => V (buyers i)) Env st).Bc).sum : ℝ) * (D.attP st).eO ≤
        (Env.σ : ℝ) * D.eO := by
    have h := H.sumBc st.opt
    have hle : (((D.order st.opt).map Env.Bc).sum : ℝ) ≤ (Env.σ : ℝ) := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right hle H.eO_pos.le
  have hσeF : (((D.attX (fun i => V (buyers i)) Env st).order.map
      (D.attX (fun i => V (buyers i)) Env st).Bc).sum : ℝ) * (D.attP st).eF ≤
        (Env.σ : ℝ) * D.eF := by
    have h := H.sumBc st.opt
    have hle : (((D.order st.opt).map Env.Bc).sum : ℝ) ≤ (Env.σ : ℝ) := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right hle H.eF_nonneg
  obtain ⟨hacc, -⟩ := DivisionToolkit.b1_done_accuracy_step H1 hI hw hσeO hσeF
  have hcover : chartSet (geo s1.chart) = DivisionToolkit.unionSegIco E := hI.cover.trans hU
  have hown_none : ∀ s ∈ geo s1.chart, s.own ≠ none := hI.doneOwned hw
  have hown_in : ∀ s ∈ geo s1.chart, ∀ c, s.own = some c → c ∈ D.order none := by
    intro s hs c hc
    have := (hI.own s hs c hc).1
    change c ∈ D.order st.opt at this
    rwa [hfirst] at this
  obtain ⟨-, -, hdisjU, hunion, hrem0⟩ := remPts_facts (fun i => V (buyers i)) hE
  have hvalE : ∀ i, (V (buyers i)).val Env.U = (V (buyers i)).val E.toSet := by
    intro i
    rw [hU, ← hunion, (V (buyers i)).val_union_disjoint hdisjU
      (by rw [← DivisionToolkit.canonicalizeChart_toSet (remPts_facts (fun i => V (buyers i)) hE).1]
          exact Chart.measurableSet_toSet _), hrem0 i, add_zero]
  have hdest : ∀ i, R.part i ≠ none → ∀ d,
      |(V (buyers i)).val (R.destSet (geo s1.chart) d) -
          destTgt R (D.order none)
            (fun j c => ∫ x in Env.U, D.rates none c x ∂(V (buyers j)).measure) i d| ≤
        err * (V (buyers i)).val E.toSet := by
    intro i hi d
    have hord : (D.attX (fun i => V (buyers i)) Env st).order = D.order none := by
      change D.order st.opt = _; rw [hfirst]
    have hacc_i : ∀ c ∈ D.order none,
        |(V (buyers i)).val (ownSet (some c) (geo s1.chart)) -
            ∫ x in Env.U, D.rates none c x ∂(V (buyers i)).measure| ≤
          (Env.σ : ℝ) * D.eO * (V (buyers i)).val E.toSet := by
      intro c hc
      have h := hacc i (hpos i hi) c (by rw [hord]; exact hc)
      have hO : (D.attX (fun i => V (buyers i)) Env st).O i c =
          ∫ x in Env.U, D.rates none c x ∂(V (buyers i)).measure := by
        change ∫ x in Env.U, D.rates st.opt c x ∂(V (buyers i)).measure = _
        rw [hfirst]
      rw [hO] at h
      change _ ≤ (Env.σ : ℝ) * D.eO * (V (buyers i)).val Env.U at h
      rwa [hvalE] at h
    have h := destSet_acc R (V (buyers i)) hI.chartOK.1
      (D.order_nodup H.ordB_nodup none) hown_in
      (fun c => ∫ x in Env.U, D.rates none c x ∂(V (buyers i)).measure) hacc_i d
    have hcnt : (((D.order none).filter (R.toDest d)).length : ℝ) ≤ ncol := by
      exact_mod_cast hcount d
    have hpos' : 0 ≤ (Env.σ : ℝ) * D.eO * (V (buyers i)).val E.toSet :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) H.eO_pos.le) ((V (buyers i)).val_nonneg _)
    calc _ ≤ (((D.order none).filter (R.toDest d)).length : ℝ) *
          ((Env.σ : ℝ) * D.eO * (V (buyers i)).val E.toSet) := h
      _ ≤ (ncol : ℝ) * ((Env.σ : ℝ) * D.eO * (V (buyers i)).val E.toSet) :=
          mul_le_mul_of_nonneg_right hcnt hpos'
      _ = ((ncol : ℝ) * ((Env.σ : ℝ) * D.eO)) * (V (buyers i)).val E.toSet := by ring
      _ ≤ err * (V (buyers i)).val E.toSet :=
          mul_le_mul_of_nonneg_right herr ((V (buyers i)).val_nonneg _)
  have HL := roundedLayout_hyp hE hI.chartOK hcover hown_none Hm hdest
  obtain ⟨hsum, hsub⟩ := Layout.sum_Gc_card_le HL
  refine Layout.valid (e_plus := 0) HL ?_ ?_
  · rw [zero_add, hsum]
    exact Finset.card_le_card hsub
  · have hsup : Finset.univ.sup
        (fun c : Fin (roundedLayout E G_div preScores R s1.chart).m =>
          ((roundedLayout E G_div preScores R s1.chart).S c).card) ≤ D.C.card :=
      Finset.sup_le fun c _ => hC c
    have hs : D.s ≤ k - Finset.univ.sup
        (fun c : Fin (roundedLayout E G_div preScores R s1.chart).m =>
          ((roundedLayout E G_div preScores R s1.chart).S c).card) := by
      unfold DivData.s; omega
    have h1 := divCost_first_le (ePlus := ePlus) (s1 := s1) hfirst hσ hκ
    calc m ≤ 16 * σ₀ * κ₀ * (k ^ 2 * (1 + D.s)) := hm.trans h1
      _ ≤ C_div * (k ^ 2 * (1 + D.s)) := Nat.mul_le_mul_right _ hCdiv
      _ ≤ C_div * (k ^ 2 * (1 + (k - Finset.univ.sup
            (fun c : Fin (roundedLayout E G_div preScores R s1.chart).m =>
              ((roundedLayout E G_div preScores R s1.chart).S c).card))) + k * 0) := by
          rw [mul_zero, add_zero]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hs 1))

end FirstAttemptSpec


/-! ## Section 5: A measured split at the large-rank stop

At the large-rank stop the controller restores the bank and calls Section B.3 through
`DivisionToolkit.concreteDivB3Refund`. Its postcondition does not remember the restored chart, and
Section B.3 sees the frozen titles through the clipped table `A₀` of
`DivisionToolkit.divB3RefundToMGInput`. We first strengthen the specification of the call so that
its postcondition also records the restored chart and the fact that the clipping is inactive on every
frozen title that meets the frozen entrance bound. -/

section MeasuredSpec

open PhysicalDivision MeasureTheory

variable {k : ℕ}

/-- The strengthened postcondition of the refund-enabled Section B.3 call. -/
def MeasuredPost {Color : Type} (V : Fin k → CakeValuation) (ctx : DivisionToolkit.DivB3RefundCtx k)
    (inp : B3In k Color) (optOut : Option (MeasuredGap.B3Out k)) : Prop :=
  DivisionToolkit.ConcreteDivB3RefundPost V ctx inp optOut ∧
  ChartOK V inp.chart ∧ chartSet (geo inp.chart) = ctx.U ∧
  ∀ i f, ctx.A₀ i f + ∫ x in ctx.U, ctx.refund f x ∂(V i).measure ≤
      ctx.A₀ i (ctx.M₀ i) + ∫ x in ctx.U, ctx.refund (ctx.M₀ i) x ∂(V i).measure +
        ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ *
          ((V i).val ctx.U - ∑ l : Fin k, ∫ x in ctx.U, ctx.refund l x ∂(V i).measure) →
    (DivisionToolkit.divB3RefundToMGInput ctx inp).A₀ i f = ctx.A₀ i f

/-- **The strengthened specification of the refund-enabled Section B.3 call**: the same query
bound as `DivisionToolkit.concreteDivB3Refund_step_spec`, with `MeasuredPost`. -/
theorem concreteDivB3Refund_measured_spec {Base Color : Type}
    {V : Fin k → CakeValuation} {ctx : DivisionToolkit.DivB3RefundCtx k} (hctx : ctx.Valid V)
    (f₀ : Base → ℝ → ℝ)
    (href_in_f₀ : ∀ l ∈ ctx.refundTitles, ∃ b : Base, f₀ b = ctx.refund l)
    {d_Γ d_τ d_r : ℕ}
    (hd_pow : 1 / ctx.d_min ≤ (k : ℝ) ^ d_Γ)
    (hτ_pow : 1 / ctx.τnext ≤ (k : ℝ) ^ d_τ)
    (hr_pow : 1 / ctx.rstar ≤ (k : ℝ) ^ d_r) :
    DivisionToolkit.StepB3Spec V ctx.U ctx.pos ctx.d_min f₀
      (DivisionToolkit.concreteDivB3Refund (Color := Color) ctx)
      (MeasuredPost (Color := Color) V ctx)
      (DivisionToolkit.divB3RefundEPlus ctx)
      (DivisionToolkit.b3PolyC3 (DivisionToolkit.divB3RefundCL d_Γ d_τ d_r)
        (DivisionToolkit.divB3CR d_Γ))
      (DivisionToolkit.b3RefundPolyCL (DivisionToolkit.divB3RefundCL d_Γ d_τ d_r)
          (DivisionToolkit.divB3CR d_Γ) * k ^ 2 * ⌈(k : ℝ) ^ (0.95 : ℝ)⌉₊) := by
  intro inp hOK hnone hU_set hf0_step hQ_step hQ_01 hq_int hgap hsplit
  have hbase := DivisionToolkit.concreteDivB3Refund_step_spec (Color := Color) hctx f₀ href_in_f₀
    hd_pow hτ_pow hr_pow inp hOK hnone hU_set hf0_step hQ_step hQ_01 hq_int hgap hsplit
  refine hbase.mono fun out m hm => ⟨⟨hm.1, hOK, hU_set, ?_⟩, hm.2⟩
  -- the clipping of the frozen titles is inactive under the frozen entrance bound
  intro i f hfe
  let recU := DivisionToolkit.rpieceListToRChart inp.chart
  let segs := recU.map PriceGrid.RSeg.seg
  let b3Inp := DivisionToolkit.divB3RefundToMGInput ctx inp
  obtain ⟨hokU, hrecU_set⟩ := DivisionToolkit.rpieceListToRChart_ok_and_set hOK
  have hmeas_U : MeasurableSet ctx.U := by
    rw [← hU_set]; exact measurableSet_chartSet _
  have hsegs_disj : segs.Pairwise (fun s t => Disjoint s.toSet t.toSet) := by
    rw [List.pairwise_map]; exact hokU.disj
  have hsegs_val : ∀ s ∈ segs, s.Valid := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact hokU.valid r hr
  have hsegs_union : (⋃ s ∈ segs, s.toSet) = ctx.U := by
    rw [← hU_set, ← hrecU_set]
    ext x; simp [segs, recU, PriceGrid.RChart.toSet]
  have href_step_segs : ∀ l ∈ ctx.refundTitles, ∀ s ∈ segs,
      DivisionToolkit.StepConstOn (ctx.refund l) s := by
    intro l hl s hs
    obtain ⟨b, hb⟩ := href_in_f₀ l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    intro x hx
    rw [← hb]
    exact hf0_step b p.1 (List.mem_map_of_mem hp) x hx
  have href_eqOn : ∀ l : Fin k, Set.EqOn (b3Inp.refund l) (ctx.refund l) ctx.U := by
    intro l x hx
    by_cases hl : l ∈ ctx.refundTitles
    · have hdef : b3Inp.refund l = DivisionToolkit.canonStepFn segs (ctx.refund l) := by
        change (if l ∈ ctx.refundTitles then DivisionToolkit.canonStepFn segs (ctx.refund l)
          else fun _ => 0) = _
        exact ite_eq_left hl
      rw [hdef]
      rw [← hsegs_union] at hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
      exact (DivisionToolkit.canonStepFn_eq_on hsegs_disj (href_step_segs l hl)).1 s hs x hxs
    · have hdef : b3Inp.refund l = fun _ => 0 := by
        change (if l ∈ ctx.refundTitles then DivisionToolkit.canonStepFn segs (ctx.refund l)
          else fun _ => 0) = _
        exact ite_eq_right hl
      rw [hdef, hctx.refund_zero l hl x]
  have href_recU_all : ∀ l : Fin k, ∀ r ∈ recU,
      DivisionToolkit.StepConstOn (b3Inp.refund l) r.seg := by
    intro l r hr
    by_cases hl : l ∈ ctx.refundTitles
    · have hdef : b3Inp.refund l = DivisionToolkit.canonStepFn segs (ctx.refund l) := by
        change (if l ∈ ctx.refundTitles then DivisionToolkit.canonStepFn segs (ctx.refund l)
          else fun _ => 0) = _
        exact ite_eq_left hl
      rw [hdef]
      exact DivisionToolkit.canonStepFn_stepConstOn hsegs_val hsegs_disj (href_step_segs l hl)
        r.seg (List.mem_map_of_mem hr)
    · have hdef : b3Inp.refund l = fun _ => 0 := by
        change (if l ∈ ctx.refundTitles then DivisionToolkit.canonStepFn segs (ctx.refund l)
          else fun _ => 0) = _
        exact ite_eq_right hl
      rw [hdef]
      intro _ _; rfl
  have href_int_eq : ∀ (i l : Fin k),
      DivisionToolkit.rchartStepInt recU (b3Inp.refund l) i =
        ∫ x in ctx.U, ctx.refund l x ∂(V i).measure := by
    intro i l
    rw [DivisionToolkit.rchartStepInt_eq_setIntegral hokU (href_recU_all l) i, hrecU_set, hU_set,
      setIntegral_congr_fun hmeas_U (href_eqOn l)]
  have hvalU_eq : ∀ i : Fin k, PriceGrid.RChart.rval recU i = (V i).val ctx.U := by
    intro i; rw [← hokU.val_eq i, hrecU_set, hU_set]; rfl
  change (if ctx.M₀.symm f ∈ ctx.pos then ctx.A₀ i f else min (ctx.A₀ i f)
    (ctx.A₀ i (ctx.M₀ i) + DivisionToolkit.rchartStepInt recU (b3Inp.refund (ctx.M₀ i)) i -
      DivisionToolkit.rchartStepInt recU (b3Inp.refund f) i +
      ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ *
        (PriceGrid.RChart.rval recU i -
          ∑ l : Fin k, DivisionToolkit.rchartStepInt recU (b3Inp.refund l) i))) = _
  split_ifs
  · rfl
  · rw [href_int_eq, href_int_eq, hvalU_eq]
    simp_rw [href_int_eq]
    refine min_eq_left ?_
    linarith

end MeasuredSpec


/-! ### The layout of a measured split

The two children are the two sides of the measured gap among the positive buyers. Title `l` holds
its Section B.3 holding `H l` (and the null set of right ends of `E` if `l = l₀`), and a child's open
comparisons are those that Section B.3 leaves open in its rows. The child banks are canonical charts
of `Cplus` and `Cminus`; their readings and the final scores are recorded `V`-free in a
`MeasuredRec`. -/

section Measured

open PhysicalDivision MeasureTheory

variable {k : ℕ}

/-- `V`-free readings recorded after a measured split: the values of the two child banks on their
segments in every row, and the final scores. -/
structure MeasuredRec (k : ℕ) where
  bankVals : Bool → Fin k → List ℝ
  sc : Fin k → Fin k → ℝ

/-- The side of child `c`. -/
def sideOf (c : Fin 2) : Bool := decide (c = 1)

lemma sideOf_ne {c₁ c₂ : Fin 2} (h : c₁ ≠ c₂) : sideOf c₁ ≠ sideOf c₂ := by
  fin_cases c₁ <;> fin_cases c₂ <;> simp_all [sideOf]

lemma exists_sideOf (σ : Bool) : ∃ c : Fin 2, sideOf c = σ := by
  cases σ
  · exact ⟨0, by simp [sideOf]⟩
  · exact ⟨1, by simp [sideOf]⟩

/-- The layout of a measured split. -/
noncomputable def measuredLayout (E : Chart) (pos : Finset (Fin k)) (side : Fin k → Bool)
    (out : MeasuredGap.B3Out k) (rec : MeasuredRec k) (l₀ : Fin k) : Layout k where
  grants l := DivisionToolkit.canonicalizeChart ((out.H l).map DivisionToolkit.mgSegToCISeg ++
    (if l = l₀ then DivisionToolkit.remPtsList E else []))
  m := 2
  S c := pos.filter fun j => side j = sideOf c
  bank c := DivisionToolkit.mgChartToCIChart (MeasuredGap.childOf out (sideOf c))
  bankVals c := rec.bankVals (sideOf c)
  Gc c := out.G.edges.filter fun e => e.1 ∈ pos ∧ side e.1 = sideOf c
  sc := rec.sc
  M := out.M

lemma segListSet_mg (C : MeasuredGap.Chart) :
    DivisionToolkit.segListSet (C.map DivisionToolkit.mgSegToCISeg) = MeasuredGap.chartSet C := by
  ext x; simp [DivisionToolkit.segListSet, MeasuredGap.chartSet]

/-- **What the measured split must match**: the context of the Section B.3 call is the restored
bank `E` with scores `preScores`, its open comparisons are those of `G_div` among positive rows and
titles, its entrance matching is open in `G_div`, its next entrance tolerance is at most `τ_k`,
frozen titles meet the frozen entrance bound, and null rows hold exact favorites. -/
structure MeasuredCompat {n : ℕ} (V : Fin n → CakeValuation) (buyers : Fin k ↪ Fin n)
    (E : Chart) (G_div : BipOpenGraph (Fin k) (Fin k)) (preScores : Fin k → Fin k → ℝ)
    (ctx : DivisionToolkit.DivB3RefundCtx k) : Prop where
  U_eq : ctx.U = DivisionToolkit.unionSegIco E
  A₀_eq : ctx.A₀ = preScores
  M₀_perf : G_div.IsPerfectMatching ctx.M₀
  G_sub : ctx.G_pos.edges ⊆ G_div.edges
  G_sup : ∀ e ∈ G_div.edges, e.1 ∈ ctx.pos → ctx.M₀.symm e.2 ∈ ctx.pos → e ∈ ctx.G_pos.edges
  τ_le : ctx.τnext ≤ tauParam k
  frozen_entry : ∀ i ∈ ctx.pos, ∀ f, ctx.M₀.symm f ∉ ctx.pos → (i, f) ∈ G_div.edges →
    ctx.A₀ i f + ∫ x in ctx.U, ctx.refund f x ∂(V (buyers i)).measure ≤
      ctx.A₀ i (ctx.M₀ i) + ∫ x in ctx.U, ctx.refund (ctx.M₀ i) x ∂(V (buyers i)).measure +
        ((MeasuredGap.bigN k : ℝ) ^ 8)⁻¹ *
          ((V (buyers i)).val ctx.U -
            ∑ l : Fin k, ∫ x in ctx.U, ctx.refund l x ∂(V (buyers i)).measure)
  null_fav : ∀ a, a ∉ ctx.pos → ∀ b, (a, b) ∈ G_div.edges → preScores a b ≤ preScores a (ctx.M₀ a)

section MeasuredHyp

variable {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n} {E : Chart}
  {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
  {ctx : DivisionToolkit.DivB3RefundCtx k} {Color : Type} {inp : B3In k Color}
  {out : MeasuredGap.B3Out k} {rec : MeasuredRec k} {l₀ : Fin k}

/-- **A measured split gives a valid layout**: from the strengthened postcondition of the
Section B.3 call, a compatible context, both sides of the gap occupied, and exact recorded
readings, every hypothesis of `Layout.valid` holds. -/
theorem measuredLayout_hyp (hE : E.Valid) (hctx : ctx.Valid fun i => V (buyers i))
    (hpost : MeasuredPost (fun i => V (buyers i)) ctx inp (some out))
    (hC : MeasuredCompat V buyers E G_div preScores ctx)
    (hside : ∀ σ, ∃ j ∈ ctx.pos, (DivisionToolkit.divB3RefundToMGInput ctx inp).side j = σ)
    (hrec_bank : ∀ σ, ∀ i ∈ ctx.pos, (DivisionToolkit.divB3RefundToMGInput ctx inp).side i = σ →
      rec.bankVals σ i = (DivisionToolkit.mgChartToCIChart (MeasuredGap.childOf out σ)).segs.map
        (fun s => (V (buyers i)).val (Set.Icc s.a s.b)))
    (hrec_sc : ∀ i ∈ ctx.pos, ∀ l, (i, l) ∈ out.G.edges →
      rec.sc i l = preScores i l + (V (buyers i)).val (MeasuredGap.chartSet (out.H l))) :
    (measuredLayout E ctx.pos (DivisionToolkit.divB3RefundToMGInput ctx inp).side out rec l₀).Hyp
      V buyers E G_div preScores := by
  obtain ⟨⟨out', u, hout, hyp, hP⟩, hOKc, hUc, hfroz⟩ := hpost
  have hout' : out' = out := (Option.some.inj hout).symm
  subst out'
  set b3Inp := DivisionToolkit.divB3RefundToMGInput ctx inp with hb3Inp
  set side := b3Inp.side with hside_def
  set V' : Fin k → CakeValuation := fun i => V (buyers i) with hV'
  obtain ⟨hrv, hrd, hdisjU, hunion, hrem0⟩ := remPts_facts V' hE
  -- the restored bank of the call is `unionSegIco E`
  have hUset : MeasuredGap.chartSet b3Inp.U = DivisionToolkit.unionSegIco E := by
    change MeasuredGap.chartSet (DivisionToolkit.rchartToMGChart
      (DivisionToolkit.rpieceListToRChart inp.chart)) = _
    rw [DivisionToolkit.rchartToMGChart_chartSet,
      (DivisionToolkit.rpieceListToRChart_ok_and_set hOKc).2, hUc, hC.U_eq]
  obtain ⟨hpv, hpd, hpu⟩ := hP.phys
  have hfam_sub : ∀ j, MeasuredGap.chartSet (MeasuredGap.outFam out j) ⊆
      DivisionToolkit.unionSegIco E := by
    intro j; rw [← hUset, ← hpu]
    exact Set.subset_iUnion (fun j => MeasuredGap.chartSet (MeasuredGap.outFam out j)) j
  have hchild : ∀ σ, MeasuredGap.childOf out σ = MeasuredGap.outFam out (.inr σ) := by
    intro σ; cases σ <;> rfl
  have hremE : DivisionToolkit.segListSet (DivisionToolkit.remPtsList E) ⊆ E.toSet := by
    rw [← hunion]; exact Set.subset_union_right
  have hUE : DivisionToolkit.unionSegIco E ⊆ E.toSet := by
    rw [← hunion]; exact Set.subset_union_left
  -- the sets of the grants and banks
  have hgrant : ∀ l, ((measuredLayout E ctx.pos side out rec l₀).grants l).toSet =
      MeasuredGap.chartSet (out.H l) ∪
        (if l = l₀ then DivisionToolkit.segListSet (DivisionToolkit.remPtsList E) else ∅) := by
    intro l
    change (DivisionToolkit.canonicalizeChart _).toSet = _
    rw [DivisionToolkit.canonicalizeChart_toSet, DivisionToolkit.segListSet_append, segListSet_mg]
    · split_ifs <;> simp
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact (hpv (.inl l)).1 t ht
      · split_ifs at hs
        · exact hrv s hs
        · simp at hs
  have hbank : ∀ c, ((measuredLayout E ctx.pos side out rec l₀).bank c).toSet =
      MeasuredGap.chartSet (MeasuredGap.childOf out (sideOf c)) := by
    intro c
    change (DivisionToolkit.mgChartToCIChart _).toSet = _
    rw [DivisionToolkit.mgChartToCIChart_toSet (by rw [hchild]; exact hpv _)]
  have hHrem : ∀ l, Disjoint (MeasuredGap.chartSet (out.H l))
      (DivisionToolkit.segListSet (DivisionToolkit.remPtsList E)) :=
    fun l => hdisjU.mono_left (hfam_sub (.inl l))
  have hgval : ∀ i l, (V (buyers i)).val ((measuredLayout E ctx.pos side out rec l₀).grants l).toSet =
      (V (buyers i)).val (MeasuredGap.chartSet (out.H l)) := by
    intro i l
    rw [hgrant]
    split_ifs
    · refine le_antisymm ?_ ((V (buyers i)).val_mono Set.subset_union_left)
      calc (V (buyers i)).val (MeasuredGap.chartSet (out.H l) ∪
            DivisionToolkit.segListSet (DivisionToolkit.remPtsList E))
          ≤ (V (buyers i)).val (MeasuredGap.chartSet (out.H l)) +
            (V (buyers i)).val (DivisionToolkit.segListSet (DivisionToolkit.remPtsList E)) :=
            MeasureTheory.measureReal_union_le _ _
        _ = _ := by rw [show (V (buyers i)).val (DivisionToolkit.segListSet
              (DivisionToolkit.remPtsList E)) = 0 from hrem0 i, add_zero]
    · rw [Set.union_empty]
  have hgsub : ∀ l, ((measuredLayout E ctx.pos side out rec l₀).grants l).toSet ⊆ E.toSet := by
    intro l; rw [hgrant]
    refine Set.union_subset ((hfam_sub (.inl l)).trans hUE) ?_
    split_ifs
    · exact hremE
    · exact Set.empty_subset _
  -- matching facts
  have hMfix : ∀ j, j ∉ ctx.pos → out.M j = ctx.M₀ j := hP.M_fix
  have hMpos : ∀ l, out.M.symm l ∈ ctx.pos ↔ ctx.M₀.symm l ∈ ctx.pos := by
    intro l
    constructor
    · intro h
      by_contra h'
      have h1 : out.M (ctx.M₀.symm l) = l := by rw [hMfix _ h', Equiv.apply_symm_apply]
      have h2 : ctx.M₀.symm l = out.M.symm l := (Equiv.eq_symm_apply out.M).mpr h1
      exact h' (h2 ▸ h)
    · intro h
      by_contra h'
      have h1 : ctx.M₀ (out.M.symm l) = l := by rw [← hMfix _ h', Equiv.apply_symm_apply]
      have h2 : out.M.symm l = ctx.M₀.symm l := (Equiv.eq_symm_apply ctx.M₀).mpr h1
      exact h' (h2 ▸ h)
  have hGpos : ∀ e ∈ out.G.edges, e.1 ∈ ctx.pos ∧ ctx.M₀.symm e.2 ∈ ctx.pos :=
    fun e he => hctx.G_pos_ok e (hP.G_sub he)
  have hGdiv : ∀ e ∈ out.G.edges, e ∈ G_div.edges := fun e he => hC.G_sub (hP.G_sub he)
  have hside_edge : ∀ e ∈ out.G.edges, side (out.M.symm e.2) = side e.1 := by
    intro e he
    have hj : out.M.symm e.2 ∈ ctx.pos := (hMpos e.2).mpr (hGpos e he).2
    have hjl : (out.M.symm e.2, e.2) ∈ out.G.edges := by
      simpa using hP.M_open _ hj
    exact (hP.not_mixed e.2 e.1 (hGpos e he).1 _ hj he hjl).symm
  -- scores on positive titles
  have hA : ∀ i l, ctx.M₀.symm l ∈ ctx.pos → b3Inp.A₀ i l = preScores i l := by
    intro i l hl
    change (if ctx.M₀.symm l ∈ ctx.pos then ctx.A₀ i l else _) = _
    rw [ite_eq_left hl, hC.A₀_eq]
  have hfin : ∀ i l, ctx.M₀.symm l ∈ ctx.pos →
      MeasuredGap.finalScore V' b3Inp out i l =
        physScore V buyers preScores (measuredLayout E ctx.pos side out rec l₀).grants i l := by
    intro i l hl
    unfold MeasuredGap.finalScore physScore
    rw [hA i l hl, hgval]
  have hfinM : ∀ i ∈ ctx.pos, MeasuredGap.finalScore V' b3Inp out i (out.M i) =
      physScore V buyers preScores (measuredLayout E ctx.pos side out rec l₀).grants i (out.M i) := by
    intro i hi
    exact hfin i _ ((hMpos _).mp (by simpa using hi))
  have hτ_child : ∀ c : Fin 2, 1 ≤ (ctx.pos.filter fun j => side j = sideOf c).card →
      ctx.τnext ≤ tauParam (ctx.pos.filter fun j => side j = sideOf c).card := by
    intro c h1
    refine hC.τ_le.trans (tauParam_anti h1 ?_)
    calc (ctx.pos.filter fun j => side j = sideOf c).card ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_le_univ _
      _ = k := by simp
  refine
    { m_pos := (by norm_num : (1 : ℕ) ≤ 2)
      grants_valid := ?_
      bank_valid := ?_
      grants_disj := ?_
      bank_disj := ?_
      grant_bank_disj := ?_
      cover := ?_
      S_ne := ?_
      S_lt := ?_
      S_disj := ?_
      M_perf := ?_
      Gc_sub := ?_
      Gc_M := ?_
      bankVals := ?_
      sc_eq := ?_
      short := ?_
      closed := ?_
      cross := ?_
      frozen := ?_ }
  · -- grants are valid charts
    intro l
    refine DivisionToolkit.canonicalizeChart_valid ?_ ?_
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact (hpv (.inl l)).1 t ht
      · split_ifs at hs
        · exact hrv s hs
        · simp at hs
    · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]; exact (hpv (.inl l)).2
      · split_ifs
        · exact hrd
        · exact List.Pairwise.nil
      · intro s₁ hs₁ s₂ hs₂
        split_ifs at hs₂
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs₁
          have h1 : (DivisionToolkit.mgSegToCISeg t).toSet ⊆ MeasuredGap.chartSet (out.H l) :=
            MeasuredGap.subset_chartSet_of_mem ht
          have h2 : s₂.toSet ⊆ DivisionToolkit.segListSet (DivisionToolkit.remPtsList E) :=
            fun x hx => Set.mem_iUnion₂.mpr ⟨s₂, hs₂, hx⟩
          exact (hHrem l).mono h1 h2
        · simp at hs₂
  · -- banks are valid charts
    intro c
    exact DivisionToolkit.mgChartToCIChart_valid (by rw [hchild]; exact hpv _)
  · -- grants are disjoint
    intro l₁ l₂ hne
    rw [hgrant, hgrant]
    have hd : Disjoint (MeasuredGap.chartSet (out.H l₁)) (MeasuredGap.chartSet (out.H l₂)) :=
      hpd (.inl l₁) (.inl l₂) (fun h => hne (Sum.inl.inj h))
    refine Disjoint.union_left (Disjoint.union_right hd ?_) (Disjoint.union_right ?_ ?_)
    · split_ifs
      · exact hHrem _
      · exact Set.disjoint_empty _
    · split_ifs
      · exact (hHrem _).symm
      · exact Set.empty_disjoint _
    · split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Set.disjoint_empty _
      · exact Set.empty_disjoint _
      · exact Set.empty_disjoint _
  · -- banks are disjoint
    intro c₁ c₂ hne
    rw [hbank, hbank, hchild, hchild]
    exact hpd _ _ (fun h => sideOf_ne hne (Sum.inr.inj h))
  · -- grants and banks are disjoint
    intro l c
    rw [hgrant, hbank, hchild]
    refine Disjoint.union_left (hpd (.inl l) (.inr (sideOf c)) (by simp)) ?_
    split_ifs
    · exact (hdisjU.mono_left (hfam_sub _)).symm
    · exact Set.empty_disjoint _
  · -- grants and banks cover `E`
    change (⋃ l, ((measuredLayout E ctx.pos side out rec l₀).grants l).toSet) ∪
      (⋃ c, ((measuredLayout E ctx.pos side out rec l₀).bank c).toSet) = E.toSet
    simp_rw [hgrant, hbank]
    rw [← hunion, ← hUset, ← hpu]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨l, hl | hl⟩ | ⟨c, hc⟩)
      · exact Or.inl ⟨.inl l, hl⟩
      · split_ifs at hl
        · exact Or.inr hl
        · exact hl.elim
      · rw [hchild] at hc; exact Or.inl ⟨_, hc⟩
    · rintro (⟨j, hj⟩ | hx)
      · rcases j with l | σ
        · exact Or.inl ⟨l, Or.inl hj⟩
        · obtain ⟨c, hc⟩ := exists_sideOf σ
          refine Or.inr ⟨c, ?_⟩
          rw [hchild, hc]; exact hj
      · exact Or.inl ⟨l₀, Or.inr (by simpa using hx)⟩
  · -- both sides are occupied
    intro c
    obtain ⟨j, hj, hjs⟩ := hside (sideOf c)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjs⟩⟩
  · -- each side misses a buyer
    intro c
    obtain ⟨j, hj, hjs⟩ := hside (!sideOf c)
    change (ctx.pos.filter fun j => side j = sideOf c).card < k
    have h := Finset.card_lt_univ_of_notMem (s := ctx.pos.filter fun j => side j = sideOf c)
      (x := j) (fun h => by
        have := (Finset.mem_filter.mp h).2
        rw [hjs] at this
        cases hsc : sideOf c <;> simp [hsc] at this)
    simpa using h
  · -- the sides are disjoint
    intro c₁ c₂ hne
    change Disjoint (ctx.pos.filter fun j => side j = sideOf c₁)
      (ctx.pos.filter fun j => side j = sideOf c₂)
    rw [Finset.disjoint_left]
    intro j h₁ h₂
    exact sideOf_ne hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  · -- the division matching is open
    intro i
    by_cases hi : i ∈ ctx.pos
    · exact hGdiv _ (hP.M_open i hi)
    · change (i, out.M i) ∈ G_div.edges
      rw [hMfix i hi]; exact hC.M₀_perf i
  · -- the child comparisons
    intro c e he
    obtain ⟨heG, h1, h2⟩ := Finset.mem_filter.mp he
    refine ⟨hGdiv e heG, Finset.mem_filter.mpr ⟨h1, h2⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact (hMpos e.2).mpr (hGpos e heG).2
    · change side (out.M.symm e.2) = sideOf c
      rw [hside_edge e heG]; exact h2
  · intro c i hi
    obtain ⟨hip, his⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hP.M_open i hip, hip, his⟩
  · intro c i hi
    obtain ⟨hip, his⟩ := Finset.mem_filter.mp hi
    exact hrec_bank (sideOf c) i hip his
  · intro c e he
    obtain ⟨heG, h1, -⟩ := Finset.mem_filter.mp he
    change rec.sc e.1 e.2 = _
    rw [hrec_sc e.1 h1 e.2 heG]
    unfold physScore
    rw [hgval]
  · -- kept comparisons: the final regret meets the child's entrance tolerance
    intro c e he
    obtain ⟨heG, h1, h2⟩ := Finset.mem_filter.mp he
    have hrow := hP.rows e.1 h1
    have hreg := hrow.open_regret e.2 heG
    have hcr := hrow.child_regret
    rw [hfin e.1 e.2 (hGpos e heG).2, hfinM e.1 h1] at hreg
    have hcard : 1 ≤ (ctx.pos.filter fun j => side j = sideOf c).card :=
      Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
    have hτ := hτ_child c hcard
    have hchildv : (V (buyers e.1)).val (MeasuredGap.chartSet (MeasuredGap.childOf out (b3Inp.side e.1))) =
        (V (buyers e.1)).val ((measuredLayout E ctx.pos side out rec l₀).bank c).toSet := by
      rw [hbank]; congr 3
    have hv0 := (V (buyers e.1)).val_nonneg
      ((measuredLayout E ctx.pos side out rec l₀).bank c).toSet
    have hτn : ctx.τnext * (V (buyers e.1)).val ((measuredLayout E ctx.pos side out rec l₀).bank c).toSet ≤
        tauParam (ctx.pos.filter fun j => side j = sideOf c).card *
          (V (buyers e.1)).val ((measuredLayout E ctx.pos side out rec l₀).bank c).toSet :=
      mul_le_mul_of_nonneg_right hτ hv0
    have hcr' : MeasuredGap.κOf b3Inp * (V (buyers e.1)).val (MeasuredGap.chartSet out.S) ≤
        ctx.τnext * (V (buyers e.1)).val ((measuredLayout E ctx.pos side out rec l₀).bank c).toSet := by
      rw [← hchildv]; exact hcr
    change physScore V buyers preScores _ e.1 e.2 ≤
      physScore V buyers preScores _ e.1 (out.M e.1) +
        tauParam (ctx.pos.filter fun j => side j = sideOf c).card * _
    linarith
  · -- closed comparisons inside a child
    intro c i hi l hl hedge hnot
    obtain ⟨hip, his⟩ := Finset.mem_filter.mp hi
    have hlp : ctx.M₀.symm l ∈ ctx.pos := (hMpos l).mp (Finset.mem_filter.mp hl).1
    have hG0 : (i, l) ∈ ctx.G_pos.edges := hC.G_sup _ hedge hip hlp
    have hnotG : (i, l) ∉ out.G.edges := fun h =>
      hnot (Finset.mem_filter.mpr ⟨h, hip, his⟩)
    have hcm := (hP.rows i hip).closed_margin l hG0 hnotG
    rw [hfin i l hlp, hfinM i hip] at hcm
    have hsub : (V (buyers i)).val ((measuredLayout E ctx.pos side out rec l₀).bank c).toSet ≤
        (V (buyers i)).val (MeasuredGap.chartSet out.S) := by
      rw [hbank]
      refine (V (buyers i)).val_mono ?_
      rw [hP.S_eq]
      cases sideOf c
      · exact Set.subset_union_right
      · exact Set.subset_union_left
    change physScore V buyers preScores _ i l + _ ≤ physScore V buyers preScores _ i (out.M i)
    linarith
  · -- comparisons leaving a child
    intro c i hi l hl hedge
    obtain ⟨hip, his⟩ := Finset.mem_filter.mp hi
    refine ⟨fun c' hc' => ?_, fun hall => ?_⟩
    · obtain ⟨hjp, hjs⟩ := Finset.mem_filter.mp hc'
      have hlp : ctx.M₀.symm l ∈ ctx.pos := (hMpos l).mp hjp
      have hG0 : (i, l) ∈ ctx.G_pos.edges := hC.G_sup _ hedge hip hlp
      have hcc : c' ≠ c := by
        rintro rfl
        exact hl (Finset.mem_filter.mpr ⟨hjp, hjs⟩)
      have hsj : side (out.M.symm l) ≠ side i := by
        intro h
        apply sideOf_ne hcc
        rw [← hjs, ← his]
        exact h
      have hjp' : out.M.symm l ∈ ctx.pos := hjp
      have hjl : (out.M.symm l, l) ∈ out.G.edges := by simpa using hP.M_open _ hjp'
      have hcg := (hP.rows i hip).cross_guard l hG0 ⟨_, hjp', hjl, hsj⟩
      rw [hfin i l hlp, hfinM i hip] at hcg
      have hopp : MeasuredGap.childOf out (!b3Inp.side i) =
          MeasuredGap.childOf out (sideOf c') := by
        congr 1
        have h3 : side (out.M.symm l) = sideOf c' := hjs
        have h4 : b3Inp.side i = side i := rfl
        rw [h4, ← h3]
        cases h1 : side i <;> cases h2 : side (out.M.symm l) <;> simp_all
      rw [hopp] at hcg
      change physScore V buyers preScores _ i l +
        (V (buyers i)).val ((measuredLayout E ctx.pos side out rec l₀).bank c').toSet ≤
          physScore V buyers preScores _ i (out.M i)
      rw [hbank]
      exact hcg.le
    · have hjn : out.M.symm l ∉ ctx.pos := by
        intro hjp
        obtain ⟨c', hc'⟩ := exists_sideOf (side (out.M.symm l))
        exact hall c' (Finset.mem_filter.mpr ⟨hjp, hc'.symm⟩)
      have hlf : ctx.M₀.symm l ∉ ctx.pos := fun h => hjn ((hMpos l).mpr h)
      have hfm := (hP.rows i hip).frozen_margin l hlf
      have hAeq : b3Inp.A₀ i l = preScores i l := by
        rw [hfroz i l (hC.frozen_entry i hip l hlf hedge), hC.A₀_eq]
      have hfl : MeasuredGap.finalScore V' b3Inp out i l =
          physScore V buyers preScores (measuredLayout E ctx.pos side out rec l₀).grants i l := by
        unfold MeasuredGap.finalScore physScore
        rw [hAeq, hgval]
      rw [hfl, hfinM i hip] at hfm
      have hS0 := (V (buyers i)).val_nonneg (MeasuredGap.chartSet out.S)
      change physScore V buyers preScores _ i l ≤ physScore V buyers preScores _ i (out.M i)
      linarith
  · -- frozen buyers
    intro a ha
    have hap : a ∉ ctx.pos := by
      intro hap
      obtain ⟨c, hc⟩ := exists_sideOf (side a)
      exact ha c (Finset.mem_filter.mpr ⟨hap, hc.symm⟩)
    have hU0 : (V (buyers a)).val (DivisionToolkit.unionSegIco E) = 0 := by
      have h := (hctx.pos_iff a).not.mp hap
      rw [hC.U_eq] at h
      exact le_antisymm (not_lt.mp h) ((V (buyers a)).val_nonneg _)
    have hv0 : (V (buyers a)).val E.toSet = 0 := by
      rw [← hunion]
      refine le_antisymm ?_ ((V (buyers a)).val_nonneg _)
      calc (V (buyers a)).val (DivisionToolkit.unionSegIco E ∪
            DivisionToolkit.segListSet (DivisionToolkit.remPtsList E))
          ≤ (V (buyers a)).val (DivisionToolkit.unionSegIco E) +
            (V (buyers a)).val (DivisionToolkit.segListSet (DivisionToolkit.remPtsList E)) :=
            MeasureTheory.measureReal_union_le _ _
        _ = 0 := by rw [hU0, show (V (buyers a)).val (DivisionToolkit.segListSet
              (DivisionToolkit.remPtsList E)) = 0 from hrem0 a, add_zero]
    have hz : ∀ l, (V (buyers a)).val ((measuredLayout E ctx.pos side out rec l₀).grants l).toSet = 0 :=
      fun l => le_antisymm (((V (buyers a)).val_mono (hgsub l)).trans hv0.le)
        ((V (buyers a)).val_nonneg _)
    refine ⟨hv0, fun b hb => ?_⟩
    unfold physScore
    rw [hz, hz, add_zero, add_zero]
    change preScores a b ≤ preScores a (out.M a)
    rw [hMfix a hap]
    exact hC.null_fav a hap b hb

end MeasuredHyp

end Measured


section MeasuredSpecFinal

open PhysicalDivision

variable {k : ℕ} {Base : Type} [DecidableEq Base]

omit [DecidableEq Base] in
lemma sum_measured_Gc_card {pos : Finset (Fin k)} {side : Fin k → Bool}
    {out : MeasuredGap.B3Out k} (hpos : ∀ e ∈ out.G.edges, e.1 ∈ pos) :
    ∑ c : Fin 2, (out.G.edges.filter fun e => e.1 ∈ pos ∧ side e.1 = sideOf c).card =
      out.G.edges.card := by
  rw [Fin.sum_univ_two]
  have h0 : sideOf 0 = false := by simp [sideOf]
  have h1 : sideOf 1 = true := by simp [sideOf]
  rw [h0, h1]
  have e1 : out.G.edges.filter (fun e => e.1 ∈ pos ∧ side e.1 = false) =
      out.G.edges.filter (fun e => ¬ side e.1 = true) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, -, h⟩; exact ⟨he, by simp [h]⟩
    · rintro ⟨he, h⟩; exact ⟨he, hpos e he, by simpa using h⟩
  have e2 : out.G.edges.filter (fun e => e.1 ∈ pos ∧ side e.1 = true) =
      out.G.edges.filter (fun e => side e.1 = true) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, -, h⟩; exact ⟨he, h⟩
    · rintro ⟨he, h⟩; exact ⟨he, hpos e he, h⟩
  rw [e1, e2, add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- **A measured split at the large-rank stop gives a valid division** (Sections B.3–B.5). The
controller ends in `.measured` with the strengthened postcondition `MeasuredPost` of the
refund-enabled Section B.3 call, whose context is compatible with the division. Given readings
`rec` of the child banks and final scores, recorded with `m_rec` extra queries within the
Section B.5 budget, the measured layout is a valid `PhysicalDivisionResult`. -/
theorem measured_valid {n : ℕ} {V : Fin n → CakeValuation} {buyers : Fin k ↪ Fin n}
    {D : DivData k Base} {Env : DivEnv k (DColor Base D.p)}
    {ctx : DivisionToolkit.DivB3RefundCtx k}
    {st : DivState k (DColor Base D.p)} {s1 : B1State k (DColor Base D.p)}
    {inp : B3In k (DColor Base D.p)} {optOut : Option (MeasuredGap.B3Out k)}
    (hpost : DivPost (fun i => V (buyers i)) D Env (MeasuredPost (fun i => V (buyers i)) ctx)
      (.measured st s1 inp optOut))
    {E : Chart} (hE : E.Valid) (hctx : ctx.Valid fun i => V (buyers i))
    {G_div : BipOpenGraph (Fin k) (Fin k)} {preScores : Fin k → Fin k → ℝ}
    (hC : MeasuredCompat V buyers E G_div preScores ctx) (hposD : D.pos = ctx.pos)
    {out : MeasuredGap.B3Out k} (hout : optOut = some out) {rec : MeasuredRec k}
    (hrec_bank : ∀ σ, ∀ i ∈ ctx.pos, (DivisionToolkit.divB3RefundToMGInput ctx inp).side i = σ →
      rec.bankVals σ i = (DivisionToolkit.mgChartToCIChart (MeasuredGap.childOf out σ)).segs.map
        (fun s => (V (buyers i)).val (Set.Icc s.a s.b)))
    (hrec_sc : ∀ i ∈ ctx.pos, ∀ l, (i, l) ∈ out.G.edges →
      rec.sc i l = preScores i l + (V (buyers i)).val (MeasuredGap.chartSet (out.H l)))
    (l₀ : Fin k) {σ₀ κ₀ cL : ℕ} (hσ : Env.σ ≤ σ₀ * k) (hκ : Env.κ ≤ κ₀ * k)
    (hL₃ : Env.L₃ ≤ cL * k ^ 2 * D.thr)
    {m m_rec C_rec : ℕ}
    (hm : m ≤ DivCost D Env (DivisionToolkit.divB3RefundEPlus ctx) (.measured st s1 inp optOut) +
      m_rec)
    (hmrec : m_rec ≤ C_rec * (k ^ 2 * (1 + sMeas D inp) +
      k * DivisionToolkit.divB3RefundEPlus ctx optOut))
    {C_div : ℕ} (hC1 : 6 * (28 * σ₀ * κ₀ + cL) + 16 * σ₀ * κ₀ + C_rec ≤ C_div)
    (hc3 : Env.c₃ + C_rec ≤ C_div) :
    PhysicalDivisionResult.Valid C_div V buyers E G_div preScores
      (measuredLayout E ctx.pos (DivisionToolkit.divB3RefundToMGInput ctx inp).side out rec
        l₀).toResult m := by
  have hcharge := divCost_charge (ePlus := DivisionToolkit.divB3RefundEPlus ctx) hσ hκ hL₃ hpost
  obtain ⟨hP3, -, hrep, hgap, -, -, -, -⟩ := hpost
  subst hout
  obtain ⟨⟨out', u, hout', hyp, hP⟩, hOKc, hUc, hfroz⟩ := hP3
  have hoo : out' = out := (Option.some.inj hout').symm
  subst out'
  obtain ⟨hlohi, -, -, hlo3, hhi3⟩ := hgap
  dsimp only at hlohi hlo3 hhi3
  -- both sides of the gap are occupied
  have hside : ∀ σ, ∃ j ∈ ctx.pos, (DivisionToolkit.divB3RefundToMGInput ctx inp).side j = σ := by
    intro σ
    obtain ⟨j₀, hj₀⟩ := hctx.pos_ne
    rw [← hposD] at hj₀
    have hne : 1 ≤ (D.pos.image s1.rep).card :=
      Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hj₀⟩
    cases σ
    · have h3 : 1 ≤ ((D.pos.image s1.rep).filter (fun a => inp.q a ≤ inp.lo)).card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp h3
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha1
      refine ⟨s1.rep j, hposD ▸ hrep.mem j hj, ?_⟩
      change decide (inp.hi ≤ inp.q (s1.rep j)) = false
      exact decide_eq_false (by linarith)
    · have h3 : 1 ≤ ((D.pos.image s1.rep).filter (fun a => inp.hi ≤ inp.q a)).card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp h3
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha1
      refine ⟨s1.rep j, hposD ▸ hrep.mem j hj, ?_⟩
      change decide (inp.hi ≤ inp.q (s1.rep j)) = true
      exact decide_eq_true ha2
  have HL := measuredLayout_hyp (l₀ := l₀) hE hctx
    ⟨⟨out, u, rfl, hyp, hP⟩, hOKc, hUc, hfroz⟩ hC hside hrec_bank hrec_sc
  set side := (DivisionToolkit.divB3RefundToMGInput ctx inp).side with hside_def
  have hGpos : ∀ e ∈ out.G.edges, e.1 ∈ ctx.pos := fun e he => (hctx.G_pos_ok e (hP.G_sub he)).1
  set eP := DivisionToolkit.divB3RefundEPlus ctx (some out) with heP
  have heP' : eP = ctx.G_pos.edges.card - out.G.edges.card := rfl
  have hsubG : out.G.edges.card ≤ ctx.G_pos.edges.card := Finset.card_le_card hP.G_sub
  have hGdiv : ctx.G_pos.edges.card ≤ G_div.numEdges := Finset.card_le_card hC.G_sub
  -- the two sides
  set a := (ctx.pos.filter fun j => side j = false).card with ha
  set b := (ctx.pos.filter fun j => side j = true).card with hb
  have hab : a + b ≤ k := by
    have h := Finset.card_filter_add_card_filter_not (s := ctx.pos) (fun j => side j = true)
    have hf : ctx.pos.filter (fun j => ¬ side j = true) = ctx.pos.filter (fun j => side j = false) :=
      Finset.filter_congr fun j _ => by simp
    rw [hf] at h
    have hk : ctx.pos.card ≤ k := by
      calc ctx.pos.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := by simp
    omega
  have hsup : Finset.univ.sup (fun c : Fin 2 =>
      (ctx.pos.filter fun j => side j = sideOf c).card) ≤ max a b := by
    refine Finset.sup_le fun c _ => ?_
    fin_cases c
    · have : sideOf 0 = false := by simp [sideOf]
      simp only [Fin.zero_eta, Fin.isValue, this]
      exact le_max_left _ _
    · have : sideOf 1 = true := by simp [sideOf]
      simp only [Fin.mk_one, Fin.isValue, this]
      exact le_max_right _ _
  have hsm : sMeas D inp ≤ min a b := by
    unfold sMeas
    rw [hposD]
    refine min_le_min (Finset.card_le_card fun j hj => ?_) (Finset.card_le_card fun j hj => ?_)
    · obtain ⟨hjp, hjq⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hjp, ?_⟩
      change decide (inp.hi ≤ inp.q j) = false
      exact decide_eq_false (by linarith)
    · obtain ⟨hjp, hjq⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjp, decide_eq_true hjq⟩
  have hsk : sMeas D inp ≤ k - Finset.univ.sup (fun c : Fin 2 =>
      (ctx.pos.filter fun j => side j = sideOf c).card) := by
    have h1 : min a b ≤ k - max a b := by
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h]; omega
      · rw [min_eq_right h, max_eq_left h]; omega
    omega
  refine Layout.valid (e_plus := eP) HL ?_ ?_
  · change eP + ∑ c : Fin 2, (out.G.edges.filter fun e => e.1 ∈ ctx.pos ∧ side e.1 = sideOf c).card ≤
      G_div.numEdges
    rw [sum_measured_Gc_card hGpos, heP']
    omega
  · -- the query bound of Section B.5
    simp only [sEff, ePlusOf, tCharge, mul_zero, add_zero] at hcharge
    set C₁ := 6 * (28 * σ₀ * κ₀ + cL) + 16 * σ₀ * κ₀ with hC₁
    set sM := sMeas D inp with hsM
    set X := k ^ 2 * (1 + sM) with hX
    set Y := k * eP with hY
    set X' := k ^ 2 * (1 + (k - Finset.univ.sup (fun c : Fin 2 =>
      (ctx.pos.filter fun j => side j = sideOf c).card))) with hX'
    have hDC : DivCost D Env (DivisionToolkit.divB3RefundEPlus ctx) (.measured st s1 inp (some out)) ≤
        C₁ * X + Env.c₃ * Y := by
      refine hcharge.trans (Nat.add_le_add_right ?_ _)
      calc C₁ * k ^ 2 * (1 + min D.p sM) = C₁ * (k ^ 2 * (1 + min D.p sM)) := by ring
        _ ≤ C₁ * X := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.add_le_add_left (min_le_right _ _) 1))
    have hXX : X ≤ X' := Nat.mul_le_mul_left _ (Nat.add_le_add_left hsk 1)
    have h2 : (C₁ + C_rec) * X ≤ C_div * X' := Nat.mul_le_mul hC1 hXX
    have h3 : (Env.c₃ + C_rec) * Y ≤ C_div * Y := Nat.mul_le_mul_right _ hc3
    change m ≤ C_div * (X' + Y)
    calc m ≤ DivCost D Env (DivisionToolkit.divB3RefundEPlus ctx) (.measured st s1 inp (some out)) +
          m_rec := hm
      _ ≤ (C₁ * X + Env.c₃ * Y) + C_rec * (X + Y) := Nat.add_le_add hDC hmrec
      _ = (C₁ + C_rec) * X + (Env.c₃ + C_rec) * Y := by ring
      _ ≤ C_div * X' + C_div * Y := Nat.add_le_add h2 h3
      _ = C_div * (X' + Y) := by ring

end MeasuredSpecFinal


/-! ## Section 6: The quantitative bounds of a prescribed plan

After a restart succeeds, the largest part `C` receives a prescribed division
(`PhysicalDivision.child_prescribed_division`): constant rates (the shifted combined subsidies in
units of `γ₀`), two parts (the primary families), no refunds, and margin `Λ^{15}` in child units,
where `Λ = P₀^{-700}` is the parent's parameter. Since this margin depends only on the parent's `k`
and not on the parent's `β`, the prescribed plan meets the same bound `β ≥ (1000 k_C)^{-21000}` at
every level, and nothing compounds. -/

section Prescribed

/-- A plan with constant rates and no refunds meets the span and atom bounds of
`RawDivisionPlan.HasQuantBounds` with no exceptional titles. -/
theorem hasQuantBounds_of_const {k : ℕ} {B : Chart} {b₀ C_ref C_atom : ℕ}
    {plan : RawDivisionPlan k B} (rate : Fin k → ℝ) (hconst : ∀ b r, plan.f b r = rate b)
    (hβ : (1000 * (k : ℝ)) ^ (-(b₀ : ℤ)) ≤ plan.beta) :
    plan.HasQuantBounds b₀ C_ref C_atom (fun _ _ => 0) := by
  refine ⟨hβ, ⟨∅, by simp, fun _ _ _ => rfl, fun _ => 1, ?_, fun b _ => ?_⟩, ?_⟩
  · exact Submodule.subset_span ⟨0, rfl⟩
  · have hf : plan.f b = rate b • (1 : StepFn B) := by
      funext r; simp [hconst b r]
    rw [hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · have hfam : appendStepFn plan.f (fun (_ : Fin k) (_ : Fin B.segs.length) => (0 : ℝ)) =
        fun c (_ : Fin B.segs.length) =>
          if h : c.1 < k then rate ⟨c.1, h⟩ else (0 : ℝ) := by
      funext c r
      unfold appendStepFn
      split_ifs with h
      · exact hconst _ r
      · rfl
    rw [hfam, numLogicalAtoms_eq_one_of_const]
    exact one_le_atomBound k C_atom

/-- The prescribed margin `Λ^{15}` with `Λ = P₀(k)^{-D₀}` is at least `(1000 k_C)^{-30 D₀}` for a
child of `k_C > k/2` buyers. -/
theorem prescribed_beta_ge_gen {k kC D₀ : ℕ} (hkC : 1 ≤ kC) (hk : k < 2 * kC) :
    (1000 * (kC : ℝ)) ^ (-(((2 * (D₀ * 15) : ℕ) : ℤ))) ≤ (PhysicalDivision.Lam 1000 D₀ k) ^ 15 := by
  have hkC' : (1 : ℝ) ≤ (kC : ℝ) := by exact_mod_cast hkC
  have hk' : (k : ℝ) + 2 ≤ 3 * (kC : ℝ) := by
    have : (k : ℝ) + 1 ≤ 2 * (kC : ℝ) := by exact_mod_cast hk
    linarith
  have hP0 : PhysicalDivision.P0 1000 k ≤ (1000 * (kC : ℝ)) ^ 2 := by
    unfold PhysicalDivision.P0
    push_cast
    nlinarith
  have hP0pos : 0 < PhysicalDivision.P0 1000 k := by
    unfold PhysicalDivision.P0; positivity
  have hLam : (PhysicalDivision.Lam 1000 D₀ k) ^ 15 =
      ((PhysicalDivision.P0 1000 k) ^ (D₀ * 15))⁻¹ := by
    unfold PhysicalDivision.Lam
    rw [← pow_mul, inv_pow]
  have hlhs : (1000 * (kC : ℝ)) ^ (-(((2 * (D₀ * 15) : ℕ) : ℤ))) =
      (((1000 * (kC : ℝ)) ^ 2) ^ (D₀ * 15))⁻¹ := by
    rw [zpow_neg, zpow_natCast, pow_mul]
  rw [hLam, hlhs]
  exact inv_anti₀ (pow_pos hP0pos _) (pow_le_pow_left₀ hP0pos.le hP0 _)

/-- **The prescribed margin meets the child's bound** (Section B.4, "Passing the division to the
child"): for a child of `k_C > k/2` buyers, `(1000 k_C)^{-21000} ≤ Λ^{15}` with
`Λ = P₀(k)^{-700}`. -/
theorem prescribed_beta_ge {k kC : ℕ} (hkC : 1 ≤ kC) (hk : k < 2 * kC) :
    (1000 * (kC : ℝ)) ^ (-(21000 : ℤ)) ≤ (PhysicalDivision.Lam 1000 700 k) ^ 15 := by
  have h := prescribed_beta_ge_gen (D₀ := 700) hkC hk
  have e : (21000 : ℤ) = ((2 * (700 * 15) : ℕ) : ℤ) := by norm_num
  rw [e]
  exact h

end Prescribed

end LeanCubic.UpperBound.OracleDivOutcomes
