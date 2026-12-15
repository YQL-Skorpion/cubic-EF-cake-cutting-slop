import Mathlib

/-!
# When is a comparison settled?

This file formalizes the paragraph "When is a comparison settled?" of Section 1 of
`good_docs/near_cubic.tex` (lines 56–63, PDF p. 1) and the closing envy-freeness argument of
Section 5 (lines 805–814, PDF p. 14).

We work with an abstract profile of valuations `v i : Set ℝ → ℝ` that vanish on `∅`, are
nonnegative and monotone, and are additive on disjoint measurable sets (`ValProfile`).

A `GlobalBoard` records the positive-total buyers, the list of active and finished groups and one
bundle for every label. Each group has its buyers, its labels, its open graph, its matching, its
bank and a terminal flag (`GroupState`). The structural invariants are collected in
`GlobalBoard.Valid`. The witness invariant `WitnessInvariant` states that every comparison that is
no longer open is settled by an open label of the buyer's own group, whose advantage covers the
rival label together with the whole bank of the rival's group.

We prove that the invariants hold initially (Theorem A, `initBoard_valid`, `initBoard_witness`,
and `zeroAlloc_*` for the all-zero case), and that they survive

* a retirement, which pays slacks from the bank and deletes edges (Theorem B, `retireAt_valid`),
* a division into child groups (Theorem C, `divideAt_valid`, with the null-child criterion
  `crossOK_of_null`),
* the three ways a group finishes (Theorem D, `finishAt_valid_of_singleton`,
  `finishAt_valid_of_null`, `markTerminalAt_valid`).

Finally, once every group is terminal, the matched labels form a complete allocation that is
exactly envy-free (Theorem E, `finalAlloc_pairwiseDisjoint`, `iUnion_finalAlloc`,
`finalAlloc_envyFree`, and `exists_envyFree_allocation`).

All transitions are instances of one local replacement step (`ReplaceOK`, `replace_valid`,
`replace_witness`), in which a group `g` is replaced by a list of new groups.
-/

namespace LeanAlmostCubic.Section1

open Set

variable {n : ℕ}

/-! ### Valuations -/

/-- A profile of valuations of the cake by `n` buyers. -/
structure ValProfile (n : ℕ) where
  /-- The value of a set for buyer `i`. -/
  v : Fin n → Set ℝ → ℝ
  map_empty : ∀ i, v i ∅ = 0
  nonneg : ∀ i S, 0 ≤ v i S
  mono : ∀ i {S T : Set ℝ}, S ⊆ T → v i S ≤ v i T
  add_of_disjoint : ∀ i {S T : Set ℝ}, Disjoint S T → MeasurableSet S → MeasurableSet T →
    v i (S ∪ T) = v i S + v i T

namespace ValProfile

variable (P : ValProfile n)

/-- Comparing two disjoint measurable pairs whose unions are nested. -/
theorem add_le_add_of_union_subset (i : Fin n) {A B C D : Set ℝ}
    (hAB : Disjoint A B) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hCD : Disjoint C D) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h : A ∪ B ⊆ C ∪ D) : P.v i A + P.v i B ≤ P.v i C + P.v i D := by
  rw [← P.add_of_disjoint i hAB hA hB, ← P.add_of_disjoint i hCD hC hD]
  exact P.mono i h

/-- A set of value zero adds nothing to a disjoint measurable set. -/
theorem union_eq_of_null (i : Fin n) {A S : Set ℝ} (hAS : Disjoint A S)
    (hA : MeasurableSet A) (hS : MeasurableSet S) (h0 : P.v i S = 0) :
    P.v i (A ∪ S) = P.v i A := by
  rw [P.add_of_disjoint i hAS hA hS, h0, add_zero]

end ValProfile

/-! ### Groups and the global board -/

/-- One group of buyers, with its labels, open graph, matching and bank. -/
structure GroupState (n : ℕ) where
  buyers : Finset (Fin n)
  labels : Finset (Fin n)
  /-- `openEdge i ℓ`: buyer `i` still has to compare her share with label `ℓ`. -/
  openEdge : Fin n → Fin n → Prop
  matching : Fin n → Fin n
  bank : Set ℝ
  isTerminal : Bool

namespace GroupState

/-- The structural invariants of a single group. -/
structure Valid (g : GroupState n) : Prop where
  nonempty : g.buyers.Nonempty
  edge_mem : ∀ i ℓ, g.openEdge i ℓ → i ∈ g.buyers ∧ ℓ ∈ g.labels
  bijOn : Set.BijOn g.matching g.buyers g.labels
  match_open : ∀ i ∈ g.buyers, g.openEdge i (g.matching i)
  bank_meas : MeasurableSet g.bank

theorem Valid.card_eq {g : GroupState n} (hg : g.Valid) : g.buyers.card = g.labels.card :=
  Finset.card_nbij g.matching hg.bijOn.mapsTo hg.bijOn.injOn hg.bijOn.surjOn

theorem Valid.match_mem {g : GroupState n} (hg : g.Valid) {i : Fin n} (hi : i ∈ g.buyers) :
    g.matching i ∈ g.labels :=
  hg.bijOn.mapsTo hi

theorem Valid.labels_nonempty {g : GroupState n} (hg : g.Valid) : g.labels.Nonempty := by
  obtain ⟨i, hi⟩ := hg.nonempty
  exact ⟨_, hg.match_mem hi⟩

/-- Every buyer of `g` is matched to a favorite among her open labels. -/
def OpenFavorites (P : ValProfile n) (bundle : Fin n → Set ℝ) (g : GroupState n) : Prop :=
  ∀ i ∈ g.buyers, ∀ ℓ ∈ g.labels, g.openEdge i ℓ →
    P.v i (bundle ℓ) ≤ P.v i (bundle (g.matching i))

/-- A terminal group has an empty bank and gives every buyer an open favorite. -/
def TerminalOK (P : ValProfile n) (bundle : Fin n → Set ℝ) (g : GroupState n) : Prop :=
  g.isTerminal = true → g.bank = ∅ ∧ g.OpenFavorites P bundle

end GroupState

/-- The global state: positive-total buyers, the active and finished groups, and the bundle held by
each label. -/
structure GlobalBoard (n : ℕ) where
  posBuyers : Finset (Fin n)
  groups : List (GroupState n)
  bundle : Fin n → Set ℝ

/-- The partition and cake invariants of the global board. -/
structure GlobalBoard.Valid (P : ValProfile n) (B : GlobalBoard n) : Prop where
  zero_of_not_mem : ∀ i ∉ B.posBuyers, P.v i (Icc 0 1) = 0
  pos_of_mem : ∀ i ∈ B.posBuyers, 0 < P.v i (Icc 0 1)
  bundle_eq_empty : B.posBuyers.Nonempty → ∀ ℓ ∉ B.posBuyers, B.bundle ℓ = ∅
  group_valid : ∀ g ∈ B.groups, g.Valid
  terminal : ∀ g ∈ B.groups, g.TerminalOK P B.bundle
  buyers_pw : B.groups.Pairwise (fun g h => Disjoint g.buyers h.buyers)
  labels_pw : B.groups.Pairwise (fun g h => Disjoint g.labels h.labels)
  buyers_cover : ∀ i, i ∈ B.posBuyers ↔ ∃ g ∈ B.groups, i ∈ g.buyers
  labels_cover : ∀ ℓ, ℓ ∈ B.posBuyers ↔ ∃ g ∈ B.groups, ℓ ∈ g.labels
  bundle_meas : ∀ ℓ, MeasurableSet (B.bundle ℓ)
  bundle_pw : Pairwise (fun ℓ ℓ' => Disjoint (B.bundle ℓ) (B.bundle ℓ'))
  bank_bundle : ∀ g ∈ B.groups, ∀ ℓ, Disjoint g.bank (B.bundle ℓ)
  bank_pw : B.groups.Pairwise (fun g h => Disjoint g.bank h.bank)
  cover : (⋃ ℓ, B.bundle ℓ) ∪ (⋃ g ∈ B.groups, g.bank) = Icc 0 1

/-- **Future-bank witness domination.** If buyer `i` of group `g` no longer has an open edge to a
label `ℓ` of group `h`, then an open label `w` of `g` beats `ℓ` by at least the whole bank of `h`,
i.e. by all the cake that could ever be added to `ℓ`. -/
def WitnessInvariant (P : ValProfile n) (B : GlobalBoard n) : Prop :=
  ∀ g ∈ B.groups, ∀ h ∈ B.groups, ∀ i ∈ g.buyers, ∀ ℓ ∈ h.labels, ¬ (g = h ∧ g.openEdge i ℓ) →
    ∃ w ∈ g.labels, g.openEdge i w ∧ P.v i (B.bundle ℓ) + P.v i h.bank ≤ P.v i (B.bundle w)

/-! ### Pairwise disjoint lists -/

section Pairwise

variable {α β : Type*} [PartialOrder β] [OrderBot β] {f : α → β}

theorem pw_disjoint_of_ne {l : List α} (h : l.Pairwise (fun a b => Disjoint (f a) (f b)))
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : Disjoint (f a) (f b) := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha]; exact h.1 _ hb
    · rw [hb]; exact (h.1 _ ha).symm
    · exact ih h.2 ha hb

theorem pw_disjoint_split {pre post : List α} {g : α}
    (h : (pre ++ g :: post).Pairwise (fun a b => Disjoint (f a) (f b))) :
    ∀ a ∈ pre ++ post, Disjoint (f a) (f g) := by
  rw [List.pairwise_append, List.pairwise_cons] at h
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact h.2.2 a ha g List.mem_cons_self
  · exact (h.2.1.1 a ha).symm

theorem pw_disjoint_replace {pre post cs : List α} {g : α}
    (h : (pre ++ g :: post).Pairwise (fun a b => Disjoint (f a) (f b)))
    (hcs : cs.Pairwise (fun a b => Disjoint (f a) (f b))) (hsub : ∀ c ∈ cs, f c ≤ f g) :
    (pre ++ cs ++ post).Pairwise (fun a b => Disjoint (f a) (f b)) := by
  rw [List.pairwise_append, List.pairwise_cons] at h
  obtain ⟨hpre, ⟨hgpost, hpost⟩, hcross⟩ := h
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨hpre, hcs, ?_⟩, hpost, ?_⟩
  · intro a ha c hc
    exact (hcross a ha g List.mem_cons_self).mono_right (hsub c hc)
  · intro a ha b hb
    rcases List.mem_append.1 ha with ha | ha
    · exact hcross a ha b (List.mem_cons_of_mem _ hb)
    · exact (hgpost b hb).mono_left (hsub a ha)

end Pairwise

/-! ### Consequences of validity -/

namespace GlobalBoard

variable {P : ValProfile n} {B : GlobalBoard n}

theorem Valid.eq_of_mem_buyers (hB : B.Valid P) {g h : GroupState n} (hg : g ∈ B.groups)
    (hh : h ∈ B.groups) {i : Fin n} (hig : i ∈ g.buyers) (hih : i ∈ h.buyers) : g = h := by
  by_contra hne
  exact Finset.disjoint_left.1 (pw_disjoint_of_ne hB.buyers_pw hg hh hne) hig hih

theorem Valid.eq_of_mem_labels (hB : B.Valid P) {g h : GroupState n} (hg : g ∈ B.groups)
    (hh : h ∈ B.groups) {ℓ : Fin n} (hg' : ℓ ∈ g.labels) (hh' : ℓ ∈ h.labels) : g = h := by
  by_contra hne
  exact Finset.disjoint_left.1 (pw_disjoint_of_ne hB.labels_pw hg hh hne) hg' hh'

theorem Valid.mem_pos_of_buyer (hB : B.Valid P) {g : GroupState n} (hg : g ∈ B.groups)
    {i : Fin n} (hi : i ∈ g.buyers) : i ∈ B.posBuyers :=
  (hB.buyers_cover i).2 ⟨g, hg, hi⟩

theorem Valid.mem_pos_of_label (hB : B.Valid P) {g : GroupState n} (hg : g ∈ B.groups)
    {ℓ : Fin n} (hℓ : ℓ ∈ g.labels) : ℓ ∈ B.posBuyers :=
  (hB.labels_cover ℓ).2 ⟨g, hg, hℓ⟩

theorem Valid.bundle_subset (hB : B.Valid P) (ℓ : Fin n) : B.bundle ℓ ⊆ Icc 0 1 := by
  rw [← hB.cover]
  exact subset_union_of_subset_left (subset_iUnion _ ℓ) _

theorem Valid.bank_subset (hB : B.Valid P) {g : GroupState n} (hg : g ∈ B.groups) :
    g.bank ⊆ Icc 0 1 := by
  rw [← hB.cover]
  intro x hx
  exact Or.inr (mem_iUnion₂.2 ⟨g, hg, hx⟩)

/-- The groups of a valid board are distinct. -/
theorem Valid.nodup (hB : B.Valid P) : B.groups.Nodup := by
  have key : ∀ l : List (GroupState n), (∀ g ∈ l, g.Valid) →
      l.Pairwise (fun g h => Disjoint g.buyers h.buyers) → l.Nodup := by
    intro l hv hpw
    induction l with
    | nil => exact List.nodup_nil
    | cons x l ih =>
      rw [List.pairwise_cons] at hpw
      refine List.nodup_cons.2 ⟨fun hx => ?_, ih (fun g hg => hv g (List.mem_cons_of_mem _ hg))
        hpw.2⟩
      obtain ⟨i, hi⟩ := (hv x List.mem_cons_self).nonempty
      exact Finset.disjoint_left.1 (hpw.1 x hx) hi hi
  exact key _ hB.group_valid hB.buyers_pw

/-- The witness invariant, indexed by positions in the list of groups. -/
theorem _root_.LeanAlmostCubic.Section1.WitnessInvariant.getElem (hW : WitnessInvariant P B)
    (hB : B.Valid P) (a b : Fin B.groups.length) {i ℓ : Fin n} (hi : i ∈ B.groups[a].buyers)
    (hℓ : ℓ ∈ B.groups[b].labels) (hne : ¬ (a = b ∧ B.groups[a].openEdge i ℓ)) :
    ∃ w ∈ B.groups[a].labels, B.groups[a].openEdge i w ∧
      P.v i (B.bundle ℓ) + P.v i B.groups[b].bank ≤ P.v i (B.bundle w) := by
  refine hW _ (List.getElem_mem _) _ (List.getElem_mem _) i hi ℓ hℓ ?_
  rintro ⟨hab, ho⟩
  refine hne ⟨?_, ho⟩
  exact Fin.ext ((hB.nodup.getElem_inj_iff).1 hab)

end GlobalBoard

/-! ### One local step: replacing a group by new groups -/

namespace GlobalBoard

/-- The board in which the group between `pre` and `post` has been replaced by the list `cs`, and
the bundles by `bundle'`. -/
def replace (B : GlobalBoard n) (pre post cs : List (GroupState n)) (bundle' : Fin n → Set ℝ) :
    GlobalBoard n :=
  ⟨B.posBuyers, pre ++ cs ++ post, bundle'⟩

theorem mem_replace_groups {pre post cs : List (GroupState n)} {h : GroupState n} :
    h ∈ pre ++ cs ++ post ↔ h ∈ cs ∨ h ∈ pre ++ post := by
  simp only [List.mem_append]
  tauto

/-- The local conditions under which replacing group `g` by the groups `cs` and the bundles by
`bundle'` preserves every invariant. Only the labels of `g` may change their bundles, they may only
gain cake from the bank of `g`, and the new banks share out the rest of this bank. The last two
fields carry the witnesses: an open label of `g` can be replaced by an open label of the new group
that is worth at least as much (`upgrade`), and every edge of `g` that closes is settled
(`closed`). -/
structure ReplaceOK (P : ValProfile n) (B : GlobalBoard n) (g : GroupState n)
    (cs : List (GroupState n)) (bundle' : Fin n → Set ℝ) : Prop where
  valid : ∀ c ∈ cs, c.Valid
  buyers_pw : cs.Pairwise (fun a b => Disjoint a.buyers b.buyers)
  labels_pw : cs.Pairwise (fun a b => Disjoint a.labels b.labels)
  bank_pw : cs.Pairwise (fun a b => Disjoint a.bank b.bank)
  buyers_iff : ∀ i, i ∈ g.buyers ↔ ∃ c ∈ cs, i ∈ c.buyers
  labels_iff : ∀ ℓ, ℓ ∈ g.labels ↔ ∃ c ∈ cs, ℓ ∈ c.labels
  bundle_out : ∀ ℓ ∉ g.labels, bundle' ℓ = B.bundle ℓ
  bundle_le : ∀ ℓ ∈ g.labels, B.bundle ℓ ⊆ bundle' ℓ
  bundle_sub : ∀ ℓ ∈ g.labels, bundle' ℓ ⊆ B.bundle ℓ ∪ g.bank
  bundle_meas : ∀ ℓ ∈ g.labels, MeasurableSet (bundle' ℓ)
  bundle_pw : ∀ ℓ ∈ g.labels, ∀ ℓ' ∈ g.labels, ℓ ≠ ℓ' → Disjoint (bundle' ℓ) (bundle' ℓ')
  bank_sub : ∀ c ∈ cs, c.bank ⊆ g.bank
  bank_bundle : ∀ c ∈ cs, ∀ ℓ ∈ g.labels, Disjoint c.bank (bundle' ℓ)
  bank_cover : g.bank ⊆ (⋃ ℓ ∈ g.labels, bundle' ℓ) ∪ ⋃ c ∈ cs, c.bank
  terminal : ∀ c ∈ cs, c.TerminalOK P bundle'
  upgrade : ∀ c ∈ cs, ∀ i ∈ c.buyers, ∀ w ∈ g.labels, g.openEdge i w →
    ∃ w' ∈ c.labels, c.openEdge i w' ∧ P.v i (B.bundle w) ≤ P.v i (bundle' w')
  closed : ∀ c ∈ cs, ∀ c' ∈ cs, ∀ i ∈ c.buyers, ∀ ℓ ∈ c'.labels, g.openEdge i ℓ →
    ¬ (c = c' ∧ c.openEdge i ℓ) →
    ∃ w ∈ c.labels, c.openEdge i w ∧ P.v i (bundle' ℓ) + P.v i c'.bank ≤ P.v i (bundle' w)

variable {P : ValProfile n} {B : GlobalBoard n} {pre post cs : List (GroupState n)}
  {g : GroupState n} {bundle' : Fin n → Set ℝ}

/-- Facts about the old board that we use for every local step. -/
private theorem split_facts (hB : B.Valid P) (hsplit : B.groups = pre ++ g :: post) :
    g ∈ B.groups ∧ (∀ h ∈ pre ++ post, h ∈ B.groups) ∧
    (∀ h ∈ B.groups, h = g ∨ h ∈ pre ++ post) ∧
    (∀ h ∈ pre ++ post, Disjoint h.buyers g.buyers) ∧
    (∀ h ∈ pre ++ post, Disjoint h.labels g.labels) ∧
    (∀ h ∈ pre ++ post, Disjoint h.bank g.bank) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self
  · intro h hh
    rw [hsplit]
    rcases List.mem_append.1 hh with hh | hh
    · exact List.mem_append_left _ hh
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hh)
  · intro h hh
    rw [hsplit, List.mem_append, List.mem_cons] at hh
    rcases hh with hh | hh | hh
    · exact Or.inr (List.mem_append_left _ hh)
    · exact Or.inl hh
    · exact Or.inr (List.mem_append_right _ hh)
  · exact pw_disjoint_split (f := GroupState.buyers) (hsplit ▸ hB.buyers_pw)
  · exact pw_disjoint_split (f := GroupState.labels) (hsplit ▸ hB.labels_pw)
  · exact pw_disjoint_split (f := GroupState.bank) (hsplit ▸ hB.bank_pw)

/-- A new label together with a new bank is worth at most the old label together with the old
bank of `g`. -/
theorem ReplaceOK.add_le (hB : B.Valid P) (hg : g ∈ B.groups)
    (hR : ReplaceOK P B g cs bundle') {c : GroupState n} (hc : c ∈ cs) {ℓ : Fin n}
    (hℓ : ℓ ∈ g.labels) (i : Fin n) :
    P.v i (bundle' ℓ) + P.v i c.bank ≤ P.v i (B.bundle ℓ) + P.v i g.bank := by
  refine P.add_le_add_of_union_subset i (hR.bank_bundle c hc ℓ hℓ).symm (hR.bundle_meas ℓ hℓ)
    (hR.valid c hc).bank_meas (hB.bank_bundle g hg ℓ).symm (hB.bundle_meas ℓ)
    (hB.group_valid g hg).bank_meas ?_
  exact union_subset (hR.bundle_sub ℓ hℓ) ((hR.bank_sub c hc).trans subset_union_right)

/-- **Local replacement preserves the board invariants.** -/
theorem replace_valid (hB : B.Valid P) (hsplit : B.groups = pre ++ g :: post)
    (hR : ReplaceOK P B g cs bundle') : (B.replace pre post cs bundle').Valid P := by
  obtain ⟨hg, hold, hsplit', hdB, hdL, hdK⟩ := split_facts hB hsplit
  have hgV := hB.group_valid g hg
  have hcsB : ∀ c ∈ cs, c.buyers ⊆ g.buyers := fun c hc i hi => (hR.buyers_iff i).2 ⟨c, hc, hi⟩
  have hcsL : ∀ c ∈ cs, c.labels ⊆ g.labels := fun c hc ℓ hℓ => (hR.labels_iff ℓ).2 ⟨c, hc, hℓ⟩
  -- labels of the untouched groups keep their bundles
  have hout : ∀ h ∈ pre ++ post, ∀ ℓ ∈ h.labels, bundle' ℓ = B.bundle ℓ := fun h hh ℓ hℓ =>
    hR.bundle_out ℓ (Finset.disjoint_left.1 (hdL h hh) hℓ)
  refine
    { zero_of_not_mem := hB.zero_of_not_mem
      pos_of_mem := hB.pos_of_mem
      bundle_eq_empty := ?_
      group_valid := ?_
      terminal := ?_
      buyers_pw := ?_
      labels_pw := ?_
      buyers_cover := ?_
      labels_cover := ?_
      bundle_meas := ?_
      bundle_pw := ?_
      bank_bundle := ?_
      bank_pw := ?_
      cover := ?_ }
  · intro hne ℓ hℓ
    have hℓg : ℓ ∉ g.labels := fun h => hℓ (hB.mem_pos_of_label hg h)
    show bundle' ℓ = ∅
    rw [hR.bundle_out ℓ hℓg]
    exact hB.bundle_eq_empty hne ℓ hℓ
  · intro h hh
    rcases mem_replace_groups.1 hh with hh | hh
    · exact hR.valid h hh
    · exact hB.group_valid h (hold h hh)
  · intro h hh
    rcases mem_replace_groups.1 hh with hh | hh
    · exact hR.terminal h hh
    · intro ht
      obtain ⟨hbank, hfav⟩ := hB.terminal h (hold h hh) ht
      refine ⟨hbank, ?_⟩
      intro i hi ℓ hℓ hie
      show P.v i (bundle' ℓ) ≤ P.v i (bundle' (h.matching i))
      rw [hout h hh ℓ hℓ, hout h hh _ ((hB.group_valid h (hold h hh)).match_mem hi)]
      exact hfav i hi ℓ hℓ hie
  · exact pw_disjoint_replace (f := GroupState.buyers) (hsplit ▸ hB.buyers_pw) hR.buyers_pw hcsB
  · exact pw_disjoint_replace (f := GroupState.labels) (hsplit ▸ hB.labels_pw) hR.labels_pw hcsL
  · intro i
    show i ∈ B.posBuyers ↔ ∃ h ∈ pre ++ cs ++ post, i ∈ h.buyers
    rw [hB.buyers_cover i]
    constructor
    · rintro ⟨h, hh, hi⟩
      rcases hsplit' h hh with rfl | hh'
      · obtain ⟨c, hc, hic⟩ := (hR.buyers_iff i).1 hi
        exact ⟨c, mem_replace_groups.2 (Or.inl hc), hic⟩
      · exact ⟨h, mem_replace_groups.2 (Or.inr hh'), hi⟩
    · rintro ⟨h, hh, hi⟩
      rcases mem_replace_groups.1 hh with hh | hh
      · exact ⟨g, hg, hcsB h hh hi⟩
      · exact ⟨h, hold h hh, hi⟩
  · intro ℓ
    show ℓ ∈ B.posBuyers ↔ ∃ h ∈ pre ++ cs ++ post, ℓ ∈ h.labels
    rw [hB.labels_cover ℓ]
    constructor
    · rintro ⟨h, hh, hℓ⟩
      rcases hsplit' h hh with rfl | hh'
      · obtain ⟨c, hc, hℓc⟩ := (hR.labels_iff ℓ).1 hℓ
        exact ⟨c, mem_replace_groups.2 (Or.inl hc), hℓc⟩
      · exact ⟨h, mem_replace_groups.2 (Or.inr hh'), hℓ⟩
    · rintro ⟨h, hh, hℓ⟩
      rcases mem_replace_groups.1 hh with hh | hh
      · exact ⟨g, hg, hcsL h hh hℓ⟩
      · exact ⟨h, hold h hh, hℓ⟩
  · intro ℓ
    show MeasurableSet (bundle' ℓ)
    by_cases hℓ : ℓ ∈ g.labels
    · exact hR.bundle_meas ℓ hℓ
    · rw [hR.bundle_out ℓ hℓ]; exact hB.bundle_meas ℓ
  · -- a new bundle of `g` lies in the old bundle and the bank of `g`
    have hmix : ∀ ℓ ∈ g.labels, ∀ ℓ' ∉ g.labels, Disjoint (bundle' ℓ) (bundle' ℓ') := by
      intro ℓ hℓ ℓ' hℓ'
      rw [hR.bundle_out ℓ' hℓ']
      have hne : ℓ ≠ ℓ' := fun h => hℓ' (h ▸ hℓ)
      exact (Disjoint.union_left (hB.bundle_pw hne) (hB.bank_bundle g hg ℓ')).mono_left
        (hR.bundle_sub ℓ hℓ)
    intro ℓ ℓ' hne
    show Disjoint (bundle' ℓ) (bundle' ℓ')
    by_cases hℓ : ℓ ∈ g.labels <;> by_cases hℓ' : ℓ' ∈ g.labels
    · exact hR.bundle_pw ℓ hℓ ℓ' hℓ' hne
    · exact hmix ℓ hℓ ℓ' hℓ'
    · exact (hmix ℓ' hℓ' ℓ hℓ).symm
    · rw [hR.bundle_out ℓ hℓ, hR.bundle_out ℓ' hℓ']; exact hB.bundle_pw hne
  · intro h hh ℓ
    show Disjoint h.bank (bundle' ℓ)
    rcases mem_replace_groups.1 hh with hh | hh
    · by_cases hℓ : ℓ ∈ g.labels
      · exact hR.bank_bundle h hh ℓ hℓ
      · rw [hR.bundle_out ℓ hℓ]
        exact (hB.bank_bundle g hg ℓ).mono_left (hR.bank_sub h hh)
    · by_cases hℓ : ℓ ∈ g.labels
      · exact (Disjoint.union_right (hB.bank_bundle h (hold h hh) ℓ) (hdK h hh)).mono_right
          (hR.bundle_sub ℓ hℓ)
      · rw [hR.bundle_out ℓ hℓ]; exact hB.bank_bundle h (hold h hh) ℓ
  · exact pw_disjoint_replace (f := GroupState.bank) (hsplit ▸ hB.bank_pw) hR.bank_pw
      hR.bank_sub
  · show (⋃ ℓ, bundle' ℓ) ∪ (⋃ h ∈ pre ++ cs ++ post, h.bank) = Icc 0 1
    rw [← hB.cover]
    apply Subset.antisymm
    · rintro x (hx | hx)
      · obtain ⟨ℓ, hx⟩ := mem_iUnion.1 hx
        by_cases hℓ : ℓ ∈ g.labels
        · rcases hR.bundle_sub ℓ hℓ hx with hx | hx
          · exact Or.inl (mem_iUnion.2 ⟨ℓ, hx⟩)
          · exact Or.inr (mem_iUnion₂.2 ⟨g, hg, hx⟩)
        · rw [hR.bundle_out ℓ hℓ] at hx
          exact Or.inl (mem_iUnion.2 ⟨ℓ, hx⟩)
      · obtain ⟨h, hh, hx⟩ := mem_iUnion₂.1 hx
        rcases mem_replace_groups.1 hh with hh | hh
        · exact Or.inr (mem_iUnion₂.2 ⟨g, hg, hR.bank_sub h hh hx⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨h, hold h hh, hx⟩)
    · rintro x (hx | hx)
      · obtain ⟨ℓ, hx⟩ := mem_iUnion.1 hx
        by_cases hℓ : ℓ ∈ g.labels
        · exact Or.inl (mem_iUnion.2 ⟨ℓ, hR.bundle_le ℓ hℓ hx⟩)
        · rw [← hR.bundle_out ℓ hℓ] at hx
          exact Or.inl (mem_iUnion.2 ⟨ℓ, hx⟩)
      · obtain ⟨h, hh, hx⟩ := mem_iUnion₂.1 hx
        rcases hsplit' h hh with rfl | hh'
        · rcases hR.bank_cover hx with hx | hx
          · obtain ⟨ℓ, -, hx⟩ := mem_iUnion₂.1 hx
            exact Or.inl (mem_iUnion.2 ⟨ℓ, hx⟩)
          · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
            exact Or.inr (mem_iUnion₂.2 ⟨c, mem_replace_groups.2 (Or.inl hc), hx⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨h, mem_replace_groups.2 (Or.inr hh'), hx⟩)

/-- **Local replacement preserves witness domination.** -/
theorem replace_witness (hB : B.Valid P) (hW : WitnessInvariant P B)
    (hsplit : B.groups = pre ++ g :: post) (hR : ReplaceOK P B g cs bundle') :
    WitnessInvariant P (B.replace pre post cs bundle') := by
  obtain ⟨hg, hold, -, hdB, hdL, -⟩ := split_facts hB hsplit
  have hcsB : ∀ c ∈ cs, c.buyers ⊆ g.buyers := fun c hc i hi => (hR.buyers_iff i).2 ⟨c, hc, hi⟩
  have hcsL : ∀ c ∈ cs, c.labels ⊆ g.labels := fun c hc ℓ hℓ => (hR.labels_iff ℓ).2 ⟨c, hc, hℓ⟩
  have hout : ∀ h ∈ pre ++ post, ∀ ℓ ∈ h.labels, bundle' ℓ = B.bundle ℓ := fun h hh ℓ hℓ =>
    hR.bundle_out ℓ (Finset.disjoint_left.1 (hdL h hh) hℓ)
  intro h₁ hh₁ h₂ hh₂ i hi ℓ hℓ hne
  show ∃ w ∈ h₁.labels, h₁.openEdge i w ∧ P.v i (bundle' ℓ) + P.v i h₂.bank ≤ P.v i (bundle' w)
  rcases mem_replace_groups.1 hh₁ with hc₁ | ho₁ <;>
    rcases mem_replace_groups.1 hh₂ with hc₂ | ho₂
  · -- both groups are new
    have hig : i ∈ g.buyers := hcsB h₁ hc₁ hi
    have hℓg : ℓ ∈ g.labels := hcsL h₂ hc₂ hℓ
    by_cases ho : g.openEdge i ℓ
    · exact hR.closed h₁ hc₁ h₂ hc₂ i hi ℓ hℓ ho hne
    · obtain ⟨w, hw, hwo, hle⟩ := hW g hg g hg i hig ℓ hℓg (fun h => ho h.2)
      obtain ⟨w', hw', hw'o, hle'⟩ := hR.upgrade h₁ hc₁ i hi w hw hwo
      exact ⟨w', hw', hw'o, (hR.add_le hB hg hc₂ hℓg i).trans (hle.trans hle')⟩
  · -- the buyer's group is new, the rival group is untouched
    have hig : i ∈ g.buyers := hcsB h₁ hc₁ hi
    have hℓg : ℓ ∉ g.labels := Finset.disjoint_left.1 (hdL h₂ ho₂) hℓ
    obtain ⟨w, hw, hwo, hle⟩ := hW g hg h₂ (hold h₂ ho₂) i hig ℓ hℓ
      (fun h => hℓg (h.1 ▸ hℓ))
    obtain ⟨w', hw', hw'o, hle'⟩ := hR.upgrade h₁ hc₁ i hi w hw hwo
    refine ⟨w', hw', hw'o, ?_⟩
    rw [hR.bundle_out ℓ hℓg]
    exact hle.trans hle'
  · -- the buyer's group is untouched, the rival group is new
    have hig : i ∉ g.buyers := Finset.disjoint_left.1 (hdB h₁ ho₁) hi
    have hℓg : ℓ ∈ g.labels := hcsL h₂ hc₂ hℓ
    obtain ⟨w, hw, hwo, hle⟩ := hW h₁ (hold h₁ ho₁) g hg i hi ℓ hℓg
      (fun h => hig (h.1 ▸ hi))
    refine ⟨w, hw, hwo, ?_⟩
    rw [hout h₁ ho₁ w hw]
    exact (hR.add_le hB hg hc₂ hℓg i).trans hle
  · -- both groups are untouched
    obtain ⟨w, hw, hwo, hle⟩ := hW h₁ (hold h₁ ho₁) h₂ (hold h₂ ho₂) i hi ℓ hℓ hne
    refine ⟨w, hw, hwo, ?_⟩
    rw [hout h₁ ho₁ w hw, hout h₂ ho₂ ℓ hℓ]
    exact hle

end GlobalBoard

/-! ### Splitting the list of groups at a position -/

theorem list_split {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length) :
    l = l.take k ++ l[k] :: l.drop (k + 1) := by
  conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]

theorem list_set_eq_split {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length) (a : α) :
    l.set k a = l.take k ++ [a] ++ l.drop (k + 1) := by
  rw [List.set_eq_take_append_cons_drop]
  simp [hk]

/-! ### Grants from the bank -/

/-- Label `ℓ` of the set `L` receives `grant ℓ` on top of its bundle. -/
def grantBundle (bundle : Fin n → Set ℝ) (L : Finset (Fin n)) (grant : Fin n → Set ℝ) :
    Fin n → Set ℝ :=
  fun ℓ => if ℓ ∈ L then bundle ℓ ∪ grant ℓ else bundle ℓ

theorem grantBundle_of_mem {bundle grant : Fin n → Set ℝ} {L : Finset (Fin n)} {ℓ : Fin n}
    (h : ℓ ∈ L) : grantBundle bundle L grant ℓ = bundle ℓ ∪ grant ℓ := by
  simp [grantBundle, h]

theorem grantBundle_of_not_mem {bundle grant : Fin n → Set ℝ} {L : Finset (Fin n)} {ℓ : Fin n}
    (h : ℓ ∉ L) : grantBundle bundle L grant ℓ = bundle ℓ := by
  simp [grantBundle, h]

theorem subset_grantBundle (bundle grant : Fin n → Set ℝ) (L : Finset (Fin n)) (ℓ : Fin n) :
    bundle ℓ ⊆ grantBundle bundle L grant ℓ := by
  by_cases h : ℓ ∈ L
  · rw [grantBundle_of_mem h]; exact subset_union_left
  · rw [grantBundle_of_not_mem h]

/-- The grants that a group hands out from its bank: measurable, pairwise disjoint subsets of the
bank, one for each label of the group. -/
structure GrantOK (g : GroupState n) (grant : Fin n → Set ℝ) : Prop where
  sub : ∀ ℓ ∈ g.labels, grant ℓ ⊆ g.bank
  meas : ∀ ℓ ∈ g.labels, MeasurableSet (grant ℓ)
  pw : ∀ ℓ ∈ g.labels, ∀ ℓ' ∈ g.labels, ℓ ≠ ℓ' → Disjoint (grant ℓ) (grant ℓ')

namespace GrantOK

variable {P : ValProfile n} {B : GlobalBoard n} {g : GroupState n} {grant : Fin n → Set ℝ}

theorem bundle_sub (hG : GrantOK g grant) {ℓ : Fin n} (hℓ : ℓ ∈ g.labels) :
    grantBundle B.bundle g.labels grant ℓ ⊆ B.bundle ℓ ∪ g.bank := by
  rw [grantBundle_of_mem hℓ]
  exact union_subset_union_right _ (hG.sub ℓ hℓ)

theorem bundle_meas (hB : B.Valid P) (hG : GrantOK g grant) {ℓ : Fin n}
    (hℓ : ℓ ∈ g.labels) : MeasurableSet (grantBundle B.bundle g.labels grant ℓ) := by
  rw [grantBundle_of_mem hℓ]
  exact (hB.bundle_meas ℓ).union (hG.meas ℓ hℓ)

theorem bundle_pw (hB : B.Valid P) (hg : g ∈ B.groups) (hG : GrantOK g grant)
    {ℓ ℓ' : Fin n} (hℓ : ℓ ∈ g.labels) (hℓ' : ℓ' ∈ g.labels) (hne : ℓ ≠ ℓ') :
    Disjoint (grantBundle B.bundle g.labels grant ℓ) (grantBundle B.bundle g.labels grant ℓ') := by
  rw [grantBundle_of_mem hℓ, grantBundle_of_mem hℓ']
  refine Disjoint.union_left (Disjoint.union_right (hB.bundle_pw hne) ?_)
    (Disjoint.union_right ?_ (hG.pw ℓ hℓ ℓ' hℓ' hne))
  · exact ((hB.bank_bundle g hg ℓ).mono_left (hG.sub ℓ' hℓ')).symm
  · exact (hB.bank_bundle g hg ℓ').mono_left (hG.sub ℓ hℓ)

end GrantOK

namespace GlobalBoard

variable {P : ValProfile n} {B : GlobalBoard n} {pre post cs : List (GroupState n)}
  {g : GroupState n} {grant : Fin n → Set ℝ}

/-! ### Theorem B: retirement, i.e. paying the slacks inside one group -/

/-- The group after it pays its slacks: the edges in `marks` are deleted and the grants leave the
bank. -/
def _root_.LeanAlmostCubic.Section1.GroupState.retire (g : GroupState n)
    (grant : Fin n → Set ℝ) (marks : Fin n → Fin n → Prop) : GroupState n :=
  { g with
    openEdge := fun i ℓ => g.openEdge i ℓ ∧ ¬ marks i ℓ
    bank := g.bank \ ⋃ ℓ ∈ g.labels, grant ℓ
    isTerminal := false }

/-- The local step behind every retirement. The new group `g'` keeps the buyers, labels and
matching of `g`, deletes the edges in `marks`, and keeps as bank what the grants leave over. -/
theorem replaceOK_retire (hB : B.Valid P) (hg : g ∈ B.groups) {g' : GroupState n}
    {marks : Fin n → Fin n → Prop}
    (hb : g'.buyers = g.buyers) (hl : g'.labels = g.labels) (hm : g'.matching = g.matching)
    (he : ∀ i ℓ, g'.openEdge i ℓ ↔ g.openEdge i ℓ ∧ ¬ marks i ℓ)
    (hbank : g'.bank = g.bank \ ⋃ ℓ ∈ g.labels, grant ℓ) (hG : GrantOK g grant)
    (hmark : ∀ i ∈ g.buyers, ¬ marks i (g.matching i))
    (hpay : ∀ i ∈ g.buyers, ∀ ℓ ∈ g.labels, g.openEdge i ℓ → marks i ℓ →
      P.v i (grantBundle B.bundle g.labels grant ℓ) + P.v i g'.bank ≤
        P.v i (grantBundle B.bundle g.labels grant (g.matching i)))
    (hterm : g'.TerminalOK P (grantBundle B.bundle g.labels grant)) :
    ReplaceOK P B g [g'] (grantBundle B.bundle g.labels grant) := by
  have hgV := hB.group_valid g hg
  have hbank_sub : g'.bank ⊆ g.bank := by rw [hbank]; exact sdiff_subset
  refine
    { valid := ?_
      buyers_pw := List.pairwise_singleton _ _
      labels_pw := List.pairwise_singleton _ _
      bank_pw := List.pairwise_singleton _ _
      buyers_iff := ?_
      labels_iff := ?_
      bundle_out := fun ℓ hℓ => grantBundle_of_not_mem hℓ
      bundle_le := fun ℓ _ => subset_grantBundle _ _ _ ℓ
      bundle_sub := fun ℓ hℓ => hG.bundle_sub hℓ
      bundle_meas := fun ℓ hℓ => hG.bundle_meas hB hℓ
      bundle_pw := fun ℓ hℓ ℓ' hℓ' hne => hG.bundle_pw hB hg hℓ hℓ' hne
      bank_sub := ?_
      bank_bundle := ?_
      bank_cover := ?_
      terminal := ?_
      upgrade := ?_
      closed := ?_ }
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    refine ⟨by rw [hb]; exact hgV.nonempty, ?_, by rw [hm, hb, hl]; exact hgV.bijOn, ?_, ?_⟩
    · intro i ℓ h
      rw [he] at h
      rw [hb, hl]
      exact hgV.edge_mem i ℓ h.1
    · intro i hi
      rw [hb] at hi
      rw [he, hm]
      exact ⟨hgV.match_open i hi, hmark i hi⟩
    · rw [hbank]
      exact hgV.bank_meas.diff (Finset.measurableSet_biUnion _ hG.meas)
  · intro i; simp [hb]
  · intro ℓ; simp [hl]
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    exact hbank_sub
  · intro c hc ℓ hℓ
    obtain rfl := List.mem_singleton.1 hc
    rw [grantBundle_of_mem hℓ]
    refine Disjoint.union_right ((hB.bank_bundle g hg ℓ).mono_left hbank_sub) ?_
    rw [hbank]
    exact disjoint_sdiff_left.mono_right (fun x hx => mem_iUnion₂.2 ⟨ℓ, hℓ, hx⟩)
  · intro x hx
    by_cases hx' : x ∈ ⋃ ℓ ∈ g.labels, grant ℓ
    · obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_iUnion₂.1 hx'
      refine Or.inl (mem_iUnion₂.2 ⟨ℓ, hℓ, ?_⟩)
      rw [grantBundle_of_mem hℓ]
      exact Or.inr hxℓ
    · refine Or.inr (mem_iUnion₂.2 ⟨g', List.mem_singleton_self _, ?_⟩)
      rw [hbank]
      exact ⟨hx, hx'⟩
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    exact hterm
  · intro c hc i hi w hw hwo
    obtain rfl := List.mem_singleton.1 hc
    have hi' : i ∈ g.buyers := by rw [← hb]; exact hi
    by_cases hmw : marks i w
    · refine ⟨g.matching i, by rw [hl]; exact hgV.match_mem hi', ?_, ?_⟩
      · rw [he]; exact ⟨hgV.match_open i hi', hmark i hi'⟩
      · exact (P.mono i (subset_grantBundle _ _ _ w)).trans
          ((le_add_of_nonneg_right (P.nonneg i _)).trans (hpay i hi' w hw hwo hmw))
    · exact ⟨w, by rw [hl]; exact hw, (he _ _).2 ⟨hwo, hmw⟩,
        P.mono i (subset_grantBundle _ _ _ w)⟩
  · intro c hc c' hc' i hi ℓ hℓ ho hne
    obtain rfl := List.mem_singleton.1 hc
    obtain rfl := List.mem_singleton.1 hc'
    have hi' : i ∈ g.buyers := by rw [← hb]; exact hi
    have hℓ' : ℓ ∈ g.labels := by rw [← hl]; exact hℓ
    have hmk : marks i ℓ := by
      by_contra hmk
      exact hne ⟨rfl, (he _ _).2 ⟨ho, hmk⟩⟩
    refine ⟨g.matching i, by rw [hl]; exact hgV.match_mem hi', ?_, hpay i hi' ℓ hℓ' ho hmk⟩
    rw [he]
    exact ⟨hgV.match_open i hi', hmark i hi'⟩

/-- **Theorem B (retirement), for any position of the group.** Group `g` hands out the grants,
which only enlarge the bundles of its labels, and deletes the edges in `marks`. The matched label
must stay open, and every deleted edge must be paid for: the matched label beats the deleted
label by the whole remaining bank. -/
theorem retire_valid (hB : B.Valid P) (hW : WitnessInvariant P B)
    (hsplit : B.groups = pre ++ g :: post) {marks : Fin n → Fin n → Prop}
    (hG : GrantOK g grant) (hmark : ∀ i ∈ g.buyers, ¬ marks i (g.matching i))
    (hpay : ∀ i ∈ g.buyers, ∀ ℓ ∈ g.labels, g.openEdge i ℓ → marks i ℓ →
      P.v i (grantBundle B.bundle g.labels grant ℓ) + P.v i (g.retire grant marks).bank ≤
        P.v i (grantBundle B.bundle g.labels grant (g.matching i))) :
    (B.replace pre post [g.retire grant marks] (grantBundle B.bundle g.labels grant)).Valid P ∧
      WitnessInvariant P
        (B.replace pre post [g.retire grant marks] (grantBundle B.bundle g.labels grant)) := by
  have hg : g ∈ B.groups := by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self
  have hR : ReplaceOK P B g [g.retire grant marks] (grantBundle B.bundle g.labels grant) :=
    replaceOK_retire hB hg rfl rfl rfl (fun _ _ => Iff.rfl) rfl hG hmark hpay
      (fun h => absurd h Bool.false_ne_true)
  exact ⟨replace_valid hB hsplit hR, replace_witness hB hW hsplit hR⟩

/-- Retirement of the group at position `idx`. -/
def retireAt (B : GlobalBoard n) (idx : Fin B.groups.length) (grant : Fin n → Set ℝ)
    (marks : Fin n → Fin n → Prop) : GlobalBoard n :=
  ⟨B.posBuyers, B.groups.set idx (B.groups[idx].retire grant marks),
    grantBundle B.bundle B.groups[idx].labels grant⟩

theorem retireAt_eq (B : GlobalBoard n) (idx : Fin B.groups.length) (grant : Fin n → Set ℝ)
    (marks : Fin n → Fin n → Prop) :
    B.retireAt idx grant marks =
      B.replace (B.groups.take idx) (B.groups.drop (idx + 1))
        [B.groups[idx].retire grant marks] (grantBundle B.bundle B.groups[idx].labels grant) := by
  unfold retireAt replace
  rw [list_set_eq_split _ _ idx.2]

/-- **Theorem B (retirement).** Paying the slacks inside the group at position `idx` preserves the
board invariants and witness domination. -/
theorem retireAt_valid (hB : B.Valid P) (hW : WitnessInvariant P B) (idx : Fin B.groups.length)
    (hidx : B.groups[idx] = g) {marks : Fin n → Fin n → Prop}
    (hG : GrantOK g grant) (hmark : ∀ i ∈ g.buyers, ¬ marks i (g.matching i))
    (hpay : ∀ i ∈ g.buyers, ∀ ℓ ∈ g.labels, g.openEdge i ℓ → marks i ℓ →
      P.v i (grantBundle B.bundle g.labels grant ℓ) + P.v i (g.retire grant marks).bank ≤
        P.v i (grantBundle B.bundle g.labels grant (g.matching i))) :
    (B.retireAt idx grant marks).Valid P ∧ WitnessInvariant P (B.retireAt idx grant marks) := by
  subst hidx
  rw [retireAt_eq]
  exact retire_valid hB hW (list_split _ _ idx.2) hG hmark hpay

end GlobalBoard

/-! ### Theorem C: dividing a group -/

/-- The cross-group condition at a division, for one child `c`: the label that the matching of
`c` gives to a buyer beats every label of another child that she can still compare with, by the
whole bank of that child. -/
def CrossOK (P : ValProfile n) (bundle' : Fin n → Set ℝ) (g : GroupState n)
    (cs : List (GroupState n)) (c : GroupState n) : Prop :=
  ∀ c' ∈ cs, c ≠ c' → ∀ i ∈ c.buyers, ∀ ℓ ∈ c'.labels, g.openEdge i ℓ →
    P.v i (bundle' ℓ) + P.v i c'.bank ≤ P.v i (bundle' (c.matching i))

/-- The hypotheses of a division of `g` into the children `cs`. The children split the buyers
and the labels of `g`, keep the open edges of `g` inside each child, and share the bank of `g`
with the grants. -/
structure DivideOK (P : ValProfile n) (B : GlobalBoard n) (g : GroupState n)
    (cs : List (GroupState n)) (grant : Fin n → Set ℝ) : Prop where
  valid : ∀ c ∈ cs, c.Valid
  edge_iff : ∀ c ∈ cs, ∀ i ℓ, c.openEdge i ℓ ↔ g.openEdge i ℓ ∧ i ∈ c.buyers ∧ ℓ ∈ c.labels
  buyers_pw : cs.Pairwise (fun a b => Disjoint a.buyers b.buyers)
  labels_pw : cs.Pairwise (fun a b => Disjoint a.labels b.labels)
  bank_pw : cs.Pairwise (fun a b => Disjoint a.bank b.bank)
  buyers_iff : ∀ i, i ∈ g.buyers ↔ ∃ c ∈ cs, i ∈ c.buyers
  labels_iff : ∀ ℓ, ℓ ∈ g.labels ↔ ∃ c ∈ cs, ℓ ∈ c.labels
  grantOK : GrantOK g grant
  bank_sub : ∀ c ∈ cs, c.bank ⊆ g.bank
  bank_grant : ∀ c ∈ cs, ∀ ℓ ∈ g.labels, Disjoint c.bank (grant ℓ)
  bank_cover : g.bank ⊆ (⋃ ℓ ∈ g.labels, grant ℓ) ∪ ⋃ c ∈ cs, c.bank
  terminal : ∀ c ∈ cs, c.TerminalOK P (grantBundle B.bundle g.labels grant)
  cross : ∀ c ∈ cs, CrossOK P (grantBundle B.bundle g.labels grant) g cs c

namespace GlobalBoard

variable {P : ValProfile n} {B : GlobalBoard n} {pre post cs : List (GroupState n)}
  {g : GroupState n} {grant : Fin n → Set ℝ}

/-- A division is a local step. -/
theorem replaceOK_divide (hB : B.Valid P) (hg : g ∈ B.groups) (hD : DivideOK P B g cs grant) :
    ReplaceOK P B g cs (grantBundle B.bundle g.labels grant) := by
  refine
    { valid := hD.valid
      buyers_pw := hD.buyers_pw
      labels_pw := hD.labels_pw
      bank_pw := hD.bank_pw
      buyers_iff := hD.buyers_iff
      labels_iff := hD.labels_iff
      bundle_out := fun ℓ hℓ => grantBundle_of_not_mem hℓ
      bundle_le := fun ℓ _ => subset_grantBundle _ _ _ ℓ
      bundle_sub := fun ℓ hℓ => hD.grantOK.bundle_sub hℓ
      bundle_meas := fun ℓ hℓ => hD.grantOK.bundle_meas hB hℓ
      bundle_pw := fun ℓ hℓ ℓ' hℓ' hne => hD.grantOK.bundle_pw hB hg hℓ hℓ' hne
      bank_sub := hD.bank_sub
      bank_bundle := ?_
      bank_cover := ?_
      terminal := hD.terminal
      upgrade := ?_
      closed := ?_ }
  · intro c hc ℓ hℓ
    rw [grantBundle_of_mem hℓ]
    exact Disjoint.union_right ((hB.bank_bundle g hg ℓ).mono_left (hD.bank_sub c hc))
      (hD.bank_grant c hc ℓ hℓ)
  · intro x hx
    rcases hD.bank_cover hx with hx | hx
    · obtain ⟨ℓ, hℓ, hxℓ⟩ := mem_iUnion₂.1 hx
      refine Or.inl (mem_iUnion₂.2 ⟨ℓ, hℓ, ?_⟩)
      rw [grantBundle_of_mem hℓ]
      exact Or.inr hxℓ
    · exact Or.inr hx
  · intro c hc i hi w hw hwo
    obtain ⟨c', hc', hwc'⟩ := (hD.labels_iff w).1 hw
    by_cases hcc : c = c'
    · subst hcc
      exact ⟨w, hwc', (hD.edge_iff c hc i w).2 ⟨hwo, hi, hwc'⟩,
        P.mono i (subset_grantBundle _ _ _ w)⟩
    · refine ⟨c.matching i, (hD.valid c hc).match_mem hi, (hD.valid c hc).match_open i hi, ?_⟩
      exact (P.mono i (subset_grantBundle _ _ _ w)).trans
        ((le_add_of_nonneg_right (P.nonneg i _)).trans (hD.cross c hc c' hc' hcc i hi w hwc' hwo))
  · intro c hc c' hc' i hi ℓ hℓ ho hne
    by_cases hcc : c = c'
    · subst hcc
      exact absurd ⟨rfl, (hD.edge_iff c hc i ℓ).2 ⟨ho, hi, hℓ⟩⟩ hne
    · exact ⟨c.matching i, (hD.valid c hc).match_mem hi, (hD.valid c hc).match_open i hi,
        hD.cross c hc c' hc' hcc i hi ℓ hℓ ho⟩

/-- **Theorem C (division), for any position of the group.** -/
theorem divide_valid (hB : B.Valid P) (hW : WitnessInvariant P B)
    (hsplit : B.groups = pre ++ g :: post) (hD : DivideOK P B g cs grant) :
    (B.replace pre post cs (grantBundle B.bundle g.labels grant)).Valid P ∧
      WitnessInvariant P (B.replace pre post cs (grantBundle B.bundle g.labels grant)) := by
  have hg : g ∈ B.groups := by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self
  have hR := replaceOK_divide hB hg hD
  exact ⟨replace_valid hB hsplit hR, replace_witness hB hW hsplit hR⟩

/-- Division of the group at position `idx` into the children `cs`. -/
def divideAt (B : GlobalBoard n) (idx : Fin B.groups.length) (cs : List (GroupState n))
    (grant : Fin n → Set ℝ) : GlobalBoard n :=
  B.replace (B.groups.take idx) (B.groups.drop (idx + 1)) cs
    (grantBundle B.bundle B.groups[idx].labels grant)

/-- **Theorem C (division).** Replacing the group at position `idx` by its children preserves the
board invariants and witness domination. -/
theorem divideAt_valid (hB : B.Valid P) (hW : WitnessInvariant P B) (idx : Fin B.groups.length)
    (hidx : B.groups[idx] = g) (hD : DivideOK P B g cs grant) :
    (B.divideAt idx cs grant).Valid P ∧ WitnessInvariant P (B.divideAt idx cs grant) := by
  subst hidx
  exact divide_valid hB hW (list_split _ _ idx.2) hD

/-- **A null child needs no margin.** If no buyer of the child `c` values the bank of `g`, and its
matching gives every buyer a favorite among her open labels of `g` (before the grants), then `c`
satisfies the cross-group condition of a division. -/
theorem crossOK_of_null (hB : B.Valid P) (hg : g ∈ B.groups) (hG : GrantOK g grant)
    (hsub : ∀ c' ∈ cs, c'.bank ⊆ g.bank) {c : GroupState n}
    (hnull : ∀ i ∈ c.buyers, P.v i g.bank = 0)
    (hfav : ∀ i ∈ c.buyers, ∀ ℓ ∈ g.labels, g.openEdge i ℓ →
      P.v i (B.bundle ℓ) ≤ P.v i (B.bundle (c.matching i))) :
    CrossOK P (grantBundle B.bundle g.labels grant) g cs c := by
  intro c' hc' _ i hi ℓ _ ho
  have hℓ : ℓ ∈ g.labels := ((hB.group_valid g hg).edge_mem i ℓ ho).2
  have h1 : P.v i (grantBundle B.bundle g.labels grant ℓ) ≤ P.v i (B.bundle ℓ) := by
    calc P.v i (grantBundle B.bundle g.labels grant ℓ) ≤ P.v i (B.bundle ℓ ∪ g.bank) :=
          P.mono i (hG.bundle_sub hℓ)
      _ = P.v i (B.bundle ℓ) := P.union_eq_of_null i (hB.bank_bundle g hg ℓ).symm
          (hB.bundle_meas ℓ) (hB.group_valid g hg).bank_meas (hnull i hi)
  have h2 : P.v i c'.bank = 0 :=
    le_antisymm ((P.mono i (hsub c' hc')).trans (hnull i hi).le) (P.nonneg i _)
  rw [h2, add_zero]
  exact h1.trans ((hfav i hi ℓ hℓ ho).trans (P.mono i (subset_grantBundle _ _ _ _)))

/-- The same criterion when the favorites are measured after the grants. -/
theorem crossOK_of_null' (hsub : ∀ c' ∈ cs, c'.bank ⊆ g.bank) {c : GroupState n}
    (hnull : ∀ i ∈ c.buyers, P.v i g.bank = 0)
    (hfav : ∀ i ∈ c.buyers, ∀ ℓ, g.openEdge i ℓ →
      P.v i (grantBundle B.bundle g.labels grant ℓ) ≤
        P.v i (grantBundle B.bundle g.labels grant (c.matching i))) :
    CrossOK P (grantBundle B.bundle g.labels grant) g cs c := by
  intro c' hc' _ i hi ℓ _ ho
  have h2 : P.v i c'.bank = 0 :=
    le_antisymm ((P.mono i (hsub c' hc')).trans (hnull i hi).le) (P.nonneg i _)
  rw [h2, add_zero]
  exact hfav i hi ℓ ho

end GlobalBoard

/-! ### Theorem D: finishing a group -/

/-- The group after it gives away its bank and becomes terminal. -/
def GroupState.finished (g : GroupState n) : GroupState n :=
  { g with bank := ∅, isTerminal := true }

theorem GroupState.withTerminal_eq_finished {g : GroupState n} (h : g.bank = ∅) :
    { g with isTerminal := true } = g.finished := by
  obtain ⟨b, l, e, m, k, t⟩ := g
  simp only at h
  subst h
  rfl

/-- Label `ℓ₀` receives the set `S` on top of its bundle. -/
def giveBank (bundle : Fin n → Set ℝ) (ℓ₀ : Fin n) (S : Set ℝ) : Fin n → Set ℝ :=
  fun ℓ => if ℓ = ℓ₀ then bundle ℓ ∪ S else bundle ℓ

theorem giveBank_empty (bundle : Fin n → Set ℝ) (ℓ₀ : Fin n) : giveBank bundle ℓ₀ ∅ = bundle := by
  funext ℓ
  by_cases h : ℓ = ℓ₀ <;> simp [giveBank, h]

theorem giveBank_subset (bundle : Fin n → Set ℝ) (ℓ₀ : Fin n) (S : Set ℝ) (ℓ : Fin n) :
    giveBank bundle ℓ₀ S ℓ ⊆ bundle ℓ ∪ S := by
  by_cases h : ℓ = ℓ₀ <;> simp [giveBank, h]

theorem subset_giveBank (bundle : Fin n → Set ℝ) (ℓ₀ : Fin n) (S : Set ℝ) (ℓ : Fin n) :
    bundle ℓ ⊆ giveBank bundle ℓ₀ S ℓ := by
  by_cases h : ℓ = ℓ₀ <;> simp [giveBank, h]

namespace GlobalBoard

variable {P : ValProfile n} {B : GlobalBoard n} {pre post : List (GroupState n)}
  {g : GroupState n}

/-- **Finishing a group, for any position of the group.** Giving the whole bank of `g` to one of
its labels and making `g` terminal preserves everything, provided that every buyer of `g` then
holds an open favorite. -/
theorem finish_valid (hB : B.Valid P) (hW : WitnessInvariant P B)
    (hsplit : B.groups = pre ++ g :: post) {ℓ₀ : Fin n} (hℓ₀ : ℓ₀ ∈ g.labels)
    (hfav : g.OpenFavorites P (giveBank B.bundle ℓ₀ g.bank)) :
    (B.replace pre post [g.finished] (giveBank B.bundle ℓ₀ g.bank)).Valid P ∧
      WitnessInvariant P (B.replace pre post [g.finished] (giveBank B.bundle ℓ₀ g.bank)) := by
  have hg : g ∈ B.groups := by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self
  have hgV := hB.group_valid g hg
  set grant : Fin n → Set ℝ := fun ℓ => if ℓ = ℓ₀ then g.bank else ∅ with hgrant
  have hgb : grantBundle B.bundle g.labels grant = giveBank B.bundle ℓ₀ g.bank := by
    funext ℓ
    by_cases h : ℓ = ℓ₀
    · subst h; simp [grantBundle, giveBank, grant, hℓ₀]
    · simp [grantBundle, giveBank, grant, h]
  have hG : GrantOK g grant := by
    refine ⟨fun ℓ _ => ?_, fun ℓ _ => ?_, fun ℓ _ ℓ' _ hne => ?_⟩
    · by_cases h : ℓ = ℓ₀ <;> simp [grant, h]
    · by_cases h : ℓ = ℓ₀
      · simp only [grant, h, ite_true]; exact hgV.bank_meas
      · simp [grant, h]
    · by_cases h : ℓ = ℓ₀
      · have h' : ℓ' ≠ ℓ₀ := fun h' => hne (h.trans h'.symm)
        simp [grant, h']
      · simp [grant, h]
  have hbank : g.finished.bank = g.bank \ ⋃ ℓ ∈ g.labels, grant ℓ := by
    refine (sdiff_eq_empty.2 (fun x hx => mem_iUnion₂.2 ⟨ℓ₀, hℓ₀, ?_⟩)).symm
    simp only [grant, ite_true]
    exact hx
  have hR : ReplaceOK P B g [g.finished] (grantBundle B.bundle g.labels grant) := by
    refine replaceOK_retire (marks := fun _ _ => False) hB hg rfl rfl rfl
      (fun _ _ => ⟨fun h => ⟨h, not_false⟩, And.left⟩) hbank hG (fun _ _ => not_false)
      (fun _ _ _ _ _ h => h.elim) ?_
    intro _
    refine ⟨rfl, ?_⟩
    rw [hgb]
    exact hfav
  rw [hgb] at hR
  exact ⟨replace_valid hB hsplit hR, replace_witness hB hW hsplit hR⟩

/-- The group at position `idx` gives its bank to label `ℓ₀` and becomes terminal. -/
def finishAt (B : GlobalBoard n) (idx : Fin B.groups.length) (ℓ₀ : Fin n) : GlobalBoard n :=
  ⟨B.posBuyers, B.groups.set idx B.groups[idx].finished, giveBank B.bundle ℓ₀ B.groups[idx].bank⟩

theorem finishAt_eq (B : GlobalBoard n) (idx : Fin B.groups.length) (ℓ₀ : Fin n) :
    B.finishAt idx ℓ₀ =
      B.replace (B.groups.take idx) (B.groups.drop (idx + 1)) [B.groups[idx].finished]
        (giveBank B.bundle ℓ₀ B.groups[idx].bank) := by
  unfold finishAt replace
  rw [list_set_eq_split _ _ idx.2]

/-- Finishing the group at position `idx` preserves everything when every buyer then holds an
open favorite. -/
theorem finishAt_valid (hB : B.Valid P) (hW : WitnessInvariant P B) (idx : Fin B.groups.length)
    (hidx : B.groups[idx] = g) {ℓ₀ : Fin n} (hℓ₀ : ℓ₀ ∈ g.labels)
    (hfav : g.OpenFavorites P (giveBank B.bundle ℓ₀ g.bank)) :
    (B.finishAt idx ℓ₀).Valid P ∧ WitnessInvariant P (B.finishAt idx ℓ₀) := by
  subst hidx
  rw [finishAt_eq]
  exact finish_valid hB hW (list_split _ _ idx.2) hℓ₀ hfav

/-- **Theorem D, singleton group.** A sole remaining buyer takes her label and the bank. -/
theorem finishAt_valid_of_singleton (hB : B.Valid P) (hW : WitnessInvariant P B)
    (idx : Fin B.groups.length) (hidx : B.groups[idx] = g) (hcard : g.buyers.card = 1)
    {ℓ₀ : Fin n} (hℓ₀ : ℓ₀ ∈ g.labels) :
    (B.finishAt idx ℓ₀).Valid P ∧ WitnessInvariant P (B.finishAt idx ℓ₀) := by
  have hgV : g.Valid := hB.group_valid g (hidx ▸ List.getElem_mem _)
  refine finishAt_valid hB hW idx hidx hℓ₀ ?_
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hgV.card_eq ▸ hcard)
  intro i hi ℓ hℓ _
  have h1 : ℓ = a := Finset.mem_singleton.1 (ha ▸ hℓ)
  have h2 : g.matching i = a := Finset.mem_singleton.1 (ha ▸ hgV.match_mem hi)
  rw [h1, h2]

/-- **Theorem D, all-null group.** If no buyer values the bank and the matching already gives
every buyer an open favorite, the group can finish by giving its bank to any one label. -/
theorem finishAt_valid_of_null (hB : B.Valid P) (hW : WitnessInvariant P B)
    (idx : Fin B.groups.length) (hidx : B.groups[idx] = g)
    (hnull : ∀ i ∈ g.buyers, P.v i g.bank = 0) (hfav : g.OpenFavorites P B.bundle)
    {ℓ₀ : Fin n} (hℓ₀ : ℓ₀ ∈ g.labels) :
    (B.finishAt idx ℓ₀).Valid P ∧ WitnessInvariant P (B.finishAt idx ℓ₀) := by
  have hg : g ∈ B.groups := hidx ▸ List.getElem_mem _
  have hgV : g.Valid := hB.group_valid g hg
  refine finishAt_valid hB hW idx hidx hℓ₀ ?_
  intro i hi ℓ hℓ ho
  calc P.v i (giveBank B.bundle ℓ₀ g.bank ℓ) ≤ P.v i (B.bundle ℓ ∪ g.bank) :=
        P.mono i (giveBank_subset _ _ _ _)
    _ = P.v i (B.bundle ℓ) := P.union_eq_of_null i (hB.bank_bundle g hg ℓ).symm
        (hB.bundle_meas ℓ) hgV.bank_meas (hnull i hi)
    _ ≤ P.v i (B.bundle (g.matching i)) := hfav i hi ℓ hℓ ho
    _ ≤ P.v i (giveBank B.bundle ℓ₀ g.bank (g.matching i)) := P.mono i (subset_giveBank _ _ _ _)

/-- The group at position `idx` becomes terminal, without any change of cake. -/
def markTerminalAt (B : GlobalBoard n) (idx : Fin B.groups.length) : GlobalBoard n :=
  ⟨B.posBuyers, B.groups.set idx { B.groups[idx] with isTerminal := true }, B.bundle⟩

/-- **Theorem D, zero shortfall.** A group with an empty bank in which every buyer holds an open
favorite can simply be marked terminal. -/
theorem markTerminalAt_valid (hB : B.Valid P) (hW : WitnessInvariant P B)
    (idx : Fin B.groups.length) (hidx : B.groups[idx] = g) (hempty : g.bank = ∅)
    (hfav : g.OpenFavorites P B.bundle) :
    (B.markTerminalAt idx).Valid P ∧ WitnessInvariant P (B.markTerminalAt idx) := by
  have hgV : g.Valid := hB.group_valid g (hidx ▸ List.getElem_mem _)
  obtain ⟨i₀, hi₀⟩ := hgV.nonempty
  have heq : B.markTerminalAt idx = B.finishAt idx (g.matching i₀) := by
    unfold markTerminalAt finishAt
    rw [hidx, GroupState.withTerminal_eq_finished hempty, hempty, giveBank_empty]
  rw [heq]
  refine finishAt_valid hB hW idx hidx (hgV.match_mem hi₀) ?_
  rw [hempty, giveBank_empty]
  exact hfav

end GlobalBoard

/-! ### Theorem A: initialization -/

/-- The buyers with positive total value. -/
noncomputable def ValProfile.posSet (P : ValProfile n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i => 0 < P.v i (Icc 0 1))

theorem ValProfile.mem_posSet (P : ValProfile n) {i : Fin n} :
    i ∈ P.posSet ↔ 0 < P.v i (Icc 0 1) := by
  classical
  unfold ValProfile.posSet
  simp

theorem ValProfile.eq_zero_of_not_mem_posSet (P : ValProfile n) {i : Fin n}
    (hi : i ∉ P.posSet) : P.v i (Icc 0 1) = 0 :=
  le_antisymm (not_lt.1 (fun h => hi (P.mem_posSet.2 h))) (P.nonneg i _)

/-- The all-zero allocation: buyer `0` takes the whole cake. -/
def zeroAlloc [NeZero n] : Fin n → Set ℝ := fun i => if i = 0 then Icc 0 1 else ∅

theorem zeroAlloc_subset [NeZero n] (i : Fin n) : (zeroAlloc i : Set ℝ) ⊆ Icc 0 1 := by
  by_cases h : i = 0 <;> simp [zeroAlloc, h]

/-- **Theorem A, all-zero case: the allocation is a partition.** -/
theorem zeroAlloc_pairwiseDisjoint [NeZero n] :
    Pairwise (fun i j : Fin n => Disjoint (zeroAlloc i) (zeroAlloc j)) := by
  intro i j hij
  by_cases hi : i = 0
  · have hj : j ≠ 0 := fun hj => hij (hi.trans hj.symm)
    simp [zeroAlloc, hj]
  · simp [zeroAlloc, hi]

/-- **Theorem A, all-zero case: the allocation is complete.** -/
theorem iUnion_zeroAlloc [NeZero n] : (⋃ i : Fin n, zeroAlloc i) = Icc 0 1 := by
  apply Subset.antisymm (iUnion_subset zeroAlloc_subset)
  intro x hx
  exact mem_iUnion.2 ⟨0, by simpa [zeroAlloc] using hx⟩

/-- **Theorem A, all-zero case: nobody envies anybody.** -/
theorem zeroAlloc_envyFree [NeZero n] (P : ValProfile n) (hzero : ∀ i, P.v i (Icc 0 1) = 0)
    (i j : Fin n) : P.v i (zeroAlloc j) ≤ P.v i (zeroAlloc i) :=
  calc P.v i (zeroAlloc j) ≤ P.v i (Icc 0 1) := P.mono i (zeroAlloc_subset j)
    _ = 0 := hzero i
    _ ≤ P.v i (zeroAlloc i) := P.nonneg i _

/-- The single initial group: all positive-total buyers, all labels empty, the complete open graph,
and the whole cake as bank. -/
def initGroup (S : Finset (Fin n)) : GroupState n :=
  ⟨S, S, fun i ℓ => i ∈ S ∧ ℓ ∈ S, id, Icc 0 1, false⟩

/-- The initial board. -/
def initBoard (S : Finset (Fin n)) : GlobalBoard n :=
  ⟨S, [initGroup S], fun _ => ∅⟩

/-- **Theorem A, positive case: the initial board is valid.** -/
theorem initBoard_valid (P : ValProfile n) {S : Finset (Fin n)} (hne : S.Nonempty)
    (hzero : ∀ i ∉ S, P.v i (Icc 0 1) = 0) (hpos : ∀ i ∈ S, 0 < P.v i (Icc 0 1)) :
    (initBoard S).Valid P := by
  have hmem : ∀ g ∈ (initBoard S).groups, g = initGroup S := fun g hg => List.mem_singleton.1 hg
  refine
    { zero_of_not_mem := hzero
      pos_of_mem := hpos
      bundle_eq_empty := fun _ _ _ => rfl
      group_valid := ?_
      terminal := ?_
      buyers_pw := List.pairwise_singleton _ _
      labels_pw := List.pairwise_singleton _ _
      buyers_cover := ?_
      labels_cover := ?_
      bundle_meas := fun _ => MeasurableSet.empty
      bundle_pw := fun _ _ _ => disjoint_empty _
      bank_bundle := fun _ _ _ => disjoint_empty _
      bank_pw := List.pairwise_singleton _ _
      cover := ?_ }
  · intro g hg
    rw [hmem g hg]
    exact ⟨hne, fun _ _ h => h, Set.bijOn_id _, fun _ hi => ⟨hi, hi⟩, measurableSet_Icc⟩
  · intro g hg h
    rw [hmem g hg] at h
    exact absurd h Bool.false_ne_true
  · intro i; simp [initBoard, initGroup]
  · intro ℓ; simp [initBoard, initGroup]
  · simp [initBoard, initGroup]

/-- **Theorem A, positive case: witness domination holds initially**, since every comparison is
still open. -/
theorem initBoard_witness (P : ValProfile n) (S : Finset (Fin n)) :
    WitnessInvariant P (initBoard S) := by
  intro g hg h hh i hi ℓ hℓ hne
  obtain rfl := List.mem_singleton.1 hg
  obtain rfl := List.mem_singleton.1 hh
  exact absurd ⟨rfl, ⟨hi, hℓ⟩⟩ hne

/-- The board of the all-zero case: no groups, and buyer `0` holds the whole cake. -/
def zeroBoard (n : ℕ) [NeZero n] : GlobalBoard n :=
  ⟨∅, [], zeroAlloc⟩

theorem zeroBoard_valid [NeZero n] (P : ValProfile n) (hzero : ∀ i, P.v i (Icc 0 1) = 0) :
    (zeroBoard n).Valid P := by
  refine
    { zero_of_not_mem := fun i _ => hzero i
      pos_of_mem := fun i hi => absurd hi (Finset.notMem_empty i)
      bundle_eq_empty := fun h => absurd h Finset.not_nonempty_empty
      group_valid := fun _ h => absurd h List.not_mem_nil
      terminal := fun _ h => absurd h List.not_mem_nil
      buyers_pw := List.Pairwise.nil
      labels_pw := List.Pairwise.nil
      buyers_cover := fun i => by simp [zeroBoard]
      labels_cover := fun ℓ => by simp [zeroBoard]
      bundle_meas := ?_
      bundle_pw := zeroAlloc_pairwiseDisjoint
      bank_bundle := fun _ h => absurd h List.not_mem_nil
      bank_pw := List.Pairwise.nil
      cover := ?_ }
  · intro ℓ
    by_cases h : ℓ = 0
    · simp only [zeroBoard, zeroAlloc, h, ite_true]; exact measurableSet_Icc
    · simp [zeroBoard, zeroAlloc, h]
  · simp only [zeroBoard, List.not_mem_nil, iUnion_of_empty, iUnion_empty, union_empty]
    exact iUnion_zeroAlloc

theorem zeroBoard_witness [NeZero n] (P : ValProfile n) : WitnessInvariant P (zeroBoard n) :=
  fun _ h => absurd h List.not_mem_nil

/-! ### Theorem E: the final allocation is complete and exactly envy-free -/

namespace GlobalBoard

variable {P : ValProfile n} {B : GlobalBoard n}

open Classical in
/-- The final allocation: buyer `i` of group `g` receives the bundle of her matched label, and a
zero-total buyer receives nothing. -/
noncomputable def finalAlloc (B : GlobalBoard n) (i : Fin n) : Set ℝ :=
  if h : ∃ g ∈ B.groups, i ∈ g.buyers then B.bundle (h.choose.matching i) else ∅

theorem finalAlloc_eq (hB : B.Valid P) {g : GroupState n} (hg : g ∈ B.groups) {i : Fin n}
    (hi : i ∈ g.buyers) : B.finalAlloc i = B.bundle (g.matching i) := by
  unfold finalAlloc
  split
  · next h => rw [hB.eq_of_mem_buyers h.choose_spec.1 hg h.choose_spec.2 hi]
  · next h => exact absurd ⟨g, hg, hi⟩ h

theorem finalAlloc_of_not_mem (hB : B.Valid P) {i : Fin n} (hi : i ∉ B.posBuyers) :
    B.finalAlloc i = ∅ := by
  unfold finalAlloc
  split
  · next h => exact absurd ((hB.buyers_cover i).2 h) hi
  · rfl

theorem finalAlloc_subset (hB : B.Valid P) (i : Fin n) : B.finalAlloc i ⊆ Icc 0 1 := by
  unfold finalAlloc
  split
  · exact hB.bundle_subset _
  · exact empty_subset _

/-- **Theorem E (1): the shares are pairwise disjoint.** -/
theorem finalAlloc_pairwiseDisjoint (hB : B.Valid P) :
    Pairwise (fun i j => Disjoint (B.finalAlloc i) (B.finalAlloc j)) := by
  intro i j hij
  by_cases hi : i ∈ B.posBuyers
  · by_cases hj : j ∈ B.posBuyers
    · obtain ⟨g, hg, hig⟩ := (hB.buyers_cover i).1 hi
      obtain ⟨h, hh, hjh⟩ := (hB.buyers_cover j).1 hj
      rw [finalAlloc_eq hB hg hig, finalAlloc_eq hB hh hjh]
      refine hB.bundle_pw (fun heq => ?_)
      by_cases hgh : g = h
      · subst hgh
        exact hij ((hB.group_valid g hg).bijOn.injOn hig hjh heq)
      · exact Finset.disjoint_left.1 (pw_disjoint_of_ne hB.labels_pw hg hh hgh)
          ((hB.group_valid g hg).match_mem hig) (heq ▸ (hB.group_valid h hh).match_mem hjh)
    · rw [finalAlloc_of_not_mem hB hj]; exact disjoint_empty _
  · rw [finalAlloc_of_not_mem hB hi]; exact empty_disjoint _

/-- **Theorem E (2): the shares cover the cake.** -/
theorem iUnion_finalAlloc (hB : B.Valid P) (hT : ∀ g ∈ B.groups, g.isTerminal = true)
    (hne : B.posBuyers.Nonempty) : (⋃ i, B.finalAlloc i) = Icc 0 1 := by
  apply Subset.antisymm (iUnion_subset (finalAlloc_subset hB))
  intro x hx
  rw [← hB.cover] at hx
  rcases hx with hx | hx
  · obtain ⟨ℓ, hxℓ⟩ := mem_iUnion.1 hx
    by_cases hℓ : ℓ ∈ B.posBuyers
    · obtain ⟨g, hg, hℓg⟩ := (hB.labels_cover ℓ).1 hℓ
      obtain ⟨i, hi, hiℓ⟩ := (hB.group_valid g hg).bijOn.surjOn hℓg
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [finalAlloc_eq hB hg hi, hiℓ]
      exact hxℓ
    · rw [hB.bundle_eq_empty hne ℓ hℓ] at hxℓ
      exact hxℓ.elim
  · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.1 hx
    rw [(hB.terminal g hg (hT g hg)).1] at hxg
    exact hxg.elim

/-- **Theorem E (3): exact envy-freeness.** Once every group is terminal, nobody envies anybody,
including the zero-total buyers. Within a group, an open label is beaten by the open favorite. A
closed or cross-group label is beaten by its witness, since the rival bank is empty, and the
witness is itself an open label. -/
theorem finalAlloc_envyFree (hB : B.Valid P) (hW : WitnessInvariant P B)
    (hT : ∀ g ∈ B.groups, g.isTerminal = true) (i j : Fin n) :
    P.v i (B.finalAlloc j) ≤ P.v i (B.finalAlloc i) := by
  by_cases hi : i ∈ B.posBuyers
  · by_cases hj : j ∈ B.posBuyers
    · obtain ⟨g, hg, hig⟩ := (hB.buyers_cover i).1 hi
      obtain ⟨h, hh, hjh⟩ := (hB.buyers_cover j).1 hj
      rw [finalAlloc_eq hB hg hig, finalAlloc_eq hB hh hjh]
      obtain ⟨-, hfav⟩ := hB.terminal g hg (hT g hg)
      have hℓ := (hB.group_valid h hh).match_mem hjh
      by_cases ho : g = h ∧ g.openEdge i (h.matching j)
      · exact hfav i hig _ (ho.1 ▸ hℓ) ho.2
      · obtain ⟨w, hw, hwo, hle⟩ := hW g hg h hh i hig _ hℓ ho
        rw [(hB.terminal h hh (hT h hh)).1, P.map_empty, add_zero] at hle
        exact hle.trans (hfav i hig w hw hwo)
    · rw [finalAlloc_of_not_mem hB hj, P.map_empty]
      exact P.nonneg _ _
  · calc P.v i (B.finalAlloc j) ≤ P.v i (Icc 0 1) := P.mono i (finalAlloc_subset hB j)
      _ = 0 := hB.zero_of_not_mem i hi
      _ ≤ P.v i (B.finalAlloc i) := P.nonneg _ _

/-- **Exact envy-freeness from any finished board.** Every valid board on which witness domination
holds and all groups are terminal yields a complete, exactly envy-free allocation. If some buyer
has positive total, it is `finalAlloc`; otherwise it is the bundles themselves. -/
theorem exists_envyFree_allocation (hB : B.Valid P) (hW : WitnessInvariant P B)
    (hT : ∀ g ∈ B.groups, g.isTerminal = true) :
    ∃ X : Fin n → Set ℝ, Pairwise (fun i j => Disjoint (X i) (X j)) ∧
      (⋃ i, X i) = Icc 0 1 ∧ ∀ i j, P.v i (X j) ≤ P.v i (X i) := by
  by_cases hne : B.posBuyers.Nonempty
  · exact ⟨B.finalAlloc, finalAlloc_pairwiseDisjoint hB, iUnion_finalAlloc hB hT hne,
      finalAlloc_envyFree hB hW hT⟩
  · have hempty : B.posBuyers = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    have hgroups : B.groups = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 (fun g hg => ?_)
      obtain ⟨i, hi⟩ := (hB.group_valid g hg).nonempty
      have := hB.mem_pos_of_buyer hg hi
      rw [hempty] at this
      exact Finset.notMem_empty i this
    have hzero : ∀ i, P.v i (Icc 0 1) = 0 := fun i =>
      hB.zero_of_not_mem i (by rw [hempty]; exact Finset.notMem_empty i)
    refine ⟨B.bundle, hB.bundle_pw, ?_, fun i j => ?_⟩
    · have h := hB.cover
      rw [hgroups] at h
      simpa using h
    · calc P.v i (B.bundle j) ≤ P.v i (Icc 0 1) := P.mono i (hB.bundle_subset j)
        _ = 0 := hzero i
        _ ≤ P.v i (B.bundle i) := P.nonneg _ _

end GlobalBoard

end LeanAlmostCubic.Section1
