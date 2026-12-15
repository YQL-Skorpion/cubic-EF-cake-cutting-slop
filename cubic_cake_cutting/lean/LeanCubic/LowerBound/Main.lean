import LeanCubic.LowerBound.Transcript
import LeanCubic.LowerBound.ShortfallCore

/-!
# Section 2 Final Glue and Proof of Theorem 2.1 (`cubic_lower_bound_proof`)

This module connects the Section 2.2 adversary transcript state machine and prefix-query simulation
(`LeanCubic.LowerBound.Transcript`) with the Sections 2.3–2.4 combinatorial and algebraic core
(`LeanCubic.LowerBound.ShortfallCore`) to prove **Theorem 2.1** (`cubic_lower_bound_proof`,
Section 2, pp. 1, 6):

For every `n ≥ 10` and every correct deterministic Robertson–Webb protocol `P` for `n` buyers,
there exist a valuation profile `V`, a reachable halting transcript `rs`, and an output allocation
`alloc` such that `P` makes strictly more than `⌊n / 10⌋^3 / 2` queries on `(V, rs)`.
-/

namespace LeanCubic.LowerBound

open Set MeasureTheory
open scoped BigOperators Classical

noncomputable section

/-! ### 1. List Summation Helpers and Persistent Cell-Name Labeling -/

private lemma sum_fin_eq_list_map_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ i : Fin l.length, f (l[i.1]'i.2)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      have hsucc := Fin.sum_univ_succ (fun i : Fin (rest.length + 1) => f ((a :: rest)[i.1]'i.2))
      simpa [ih] using hsucc

private lemma list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (f : α → ℝ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      obtain ⟨ha, hnd⟩ := List.nodup_cons.mp hl
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using ha), ih hnd]

/-- Every buyer `r` among `grp`'s four signed members or the uniform buyers `stF.uniformBuyers`
has all piece boundaries of `A r` inside `grp.grid`. -/
private lemma tracked_piece_boundary_mem_grid {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {stF : AdvState n} (hstF : stF.WF)
    {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P (realizeProfile stF) rs)
    (hdone : P.step rs = .done A)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile stF) rs i ⊆ stF.buyerPoints i)
    {grp : GroupState n} (hgrp : grp ∈ stF.groups)
    {r : Fin n} (hr : r ∈ grp.signedMembers ∪ stF.uniformBuyers) :
    ∀ x : ℝ, IsPieceBoundary (A r) x → x ∈ grp.grid := by
  obtain ⟨hp, hm, hu⟩ :=
    final_group_piece_boundaries_mem_grid hP hstF hrs hdone hqpts hgrp
  intro x hx
  rcases Finset.mem_union.mp hr with hs | hunif
  · simp only [GroupState.signedMembers, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hp x (Or.inl hx)
    · exact hp x (Or.inr hx)
    · exact hm x (Or.inl hx)
    · exact hm x (Or.inr hx)
  · exact hu r hunif x hx

private lemma group_idx_eq_of_cell_name_mem {n : ℕ} {stF : AdvState n} (hstF : stF.WF)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < stF.groups.length) (hi₂ : i₂ < stF.groups.length)
    {nm : ℕ}
    (h₁ : nm ∈ (stF.groups[i₁]'hi₁).cells.map GroupCell.name)
    (h₂ : nm ∈ (stF.groups[i₂]'hi₂).cells.map GroupCell.name) :
    i₁ = i₂ := by
  by_contra hne
  have hd := hstF.groups_names_disjoint i₁ i₂ hi₁ hi₂ hne
  exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr h₁) (List.mem_toFinset.mpr h₂)

private lemma list_idx_eq_of_map_nodup {α β : Type*} {l : List α} {f : α → β}
    (hnd : (l.map f).Nodup) {j₁ j₂ : ℕ} (hj₁ : j₁ < l.length) (hj₂ : j₂ < l.length)
    (heq : f (l[j₁]'hj₁) = f (l[j₂]'hj₂)) :
    j₁ = j₂ := by
  by_contra hne
  have hpw := List.pairwise_iff_getElem.mp hnd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpw j₁ j₂ (by simp [hj₁]) (by simp [hj₂]) hlt (by simpa using heq)
  · exact hpw j₂ j₁ (by simp [hj₂]) (by simp [hj₁]) hgt (by simpa using heq.symm)

/-- Predicate stating that persistent final cell name `nm` belongs to a final cell of some group
`grp = stF.groups[i]` that is owned by a tracked buyer `r ∈ grp.signedMembers ∪ stF.uniformBuyers`. -/
private def OwnsCellName {n : ℕ} (stF : AdvState n) (A : Fin n → Set ℝ)
    (nm : ℕ) (r : Fin n) : Prop :=
  ∃ (i : ℕ) (hi : i < stF.groups.length),
    let grp := stF.groups[i]'hi
    ∃ (cIdx : Fin (numCells grp.grid)) (hcLen : cIdx.1 < grp.cells.length),
      (grp.cells[cIdx.1]'hcLen).name = nm ∧
      r ∈ grp.signedMembers ∪ stF.uniformBuyers ∧
      cIdx ∈ ownedCells grp.grid (A r)

/-- Global final cell-name label `ℕ → Option (Fin n)` (Section 2.3, p. 4, lines 163–166):
assigns `some r` if `nm` is the final cell name of a group cell owned by `r ∈ signed_g ∪ U`,
and `none` (`*`) otherwise. -/
private noncomputable def globalLabel {n : ℕ} (stF : AdvState n) (A : Fin n → Set ℝ)
    (nm : ℕ) : Option (Fin n) :=
  if h : ∃ r : Fin n, OwnsCellName stF A nm r then some h.choose else none

private lemma ownsCellName_unique {n : ℕ} {P : RWProtocol n} (hP : IsCorrectProtocol P)
    {stF : AdvState n} (hstF : stF.WF) {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P (realizeProfile stF) rs)
    (hdone : P.step rs = .done A)
    (hcef : IsCompleteEnvyFree (realizeProfile stF) A)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile stF) rs i ⊆ stF.buyerPoints i)
    {nm : ℕ} {r₁ r₂ : Fin n}
    (ho₁ : OwnsCellName stF A nm r₁) (ho₂ : OwnsCellName stF A nm r₂) :
    r₁ = r₂ := by
  obtain ⟨i₁, hi₁, cIdx₁, hcLen₁, hnm₁, hr₁, hown₁⟩ := ho₁
  obtain ⟨i₂, hi₂, cIdx₂, hcLen₂, hnm₂, _hr₂, hown₂⟩ := ho₂
  have hmem₁ : nm ∈ (stF.groups[i₁]'hi₁).cells.map GroupCell.name :=
    hnm₁ ▸ List.mem_map_of_mem (List.getElem_mem hcLen₁)
  have hmem₂ : nm ∈ (stF.groups[i₂]'hi₂).cells.map GroupCell.name :=
    hnm₂ ▸ List.mem_map_of_mem (List.getElem_mem hcLen₂)
  have hi_eq : i₁ = i₂ := group_idx_eq_of_cell_name_mem hstF hi₁ hi₂ hmem₁ hmem₂
  subst hi_eq
  let grp := stF.groups[i₁]'hi₁
  have hgrp : grp ∈ stF.groups := List.getElem_mem hi₁
  have hwf := hstF.groups_wf grp hgrp
  have hj_eq : cIdx₁.1 = cIdx₂.1 :=
    list_idx_eq_of_map_nodup hwf.cells_names_nodup hcLen₁ hcLen₂ (hnm₁.trans hnm₂.symm)
  have hc_eq : cIdx₁ = cIdx₂ := Fin.ext hj_eq
  subst hc_eq
  by_contra hne
  have hbound₁ := tracked_piece_boundary_mem_grid hP hstF hrs hdone hqpts hgrp hr₁
  have hdisj :=
    (hcef.1.1 r₁).disjoint_ownedCells_of_disjoint hwf.cells_wf.isGrid hbound₁ (hcef.1.2 hne)
  exact Finset.disjoint_left.mp hdisj hown₁ hown₂

private lemma globalLabel_eq_some_iff {n : ℕ} {P : RWProtocol n} (hP : IsCorrectProtocol P)
    {stF : AdvState n} (hstF : stF.WF) {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P (realizeProfile stF) rs)
    (hdone : P.step rs = .done A)
    (hcef : IsCompleteEnvyFree (realizeProfile stF) A)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile stF) rs i ⊆ stF.buyerPoints i)
    (nm : ℕ) (r : Fin n) :
    globalLabel stF A nm = some r ↔ OwnsCellName stF A nm r := by
  unfold globalLabel
  constructor
  · intro h
    split_ifs at h with hex
    · injection h with heq
      rw [← heq]
      exact hex.choose_spec
  · intro ho
    have hex : ∃ r' : Fin n, OwnsCellName stF A nm r' := ⟨r, ho⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    exact ownsCellName_unique hP hstF hrs hdone hcef hqpts hex.choose_spec ho

private lemma globalLabel_mem_tracked_of_name_mem {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {stF : AdvState n} (hstF : stF.WF)
    {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P (realizeProfile stF) rs)
    (hdone : P.step rs = .done A)
    (hcef : IsCompleteEnvyFree (realizeProfile stF) A)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile stF) rs i ⊆ stF.buyerPoints i)
    {i : ℕ} (hi : i < stF.groups.length) {nm : ℕ}
    (hnm : nm ∈ (stF.groups[i]'hi).cells.map GroupCell.name)
    {r : Fin n} (hlab : globalLabel stF A nm = some r) :
    r ∈ (stF.groups[i]'hi).signedMembers ∪ stF.uniformBuyers := by
  have ho := (globalLabel_eq_some_iff hP hstF hrs hdone hcef hqpts nm r).mp hlab
  obtain ⟨i', hi', cIdx', hcLen', hnm', hr', _⟩ := ho
  have hmem' : nm ∈ (stF.groups[i']'hi').cells.map GroupCell.name :=
    hnm' ▸ List.mem_map_of_mem (List.getElem_mem hcLen')
  have hi_eq : i' = i := group_idx_eq_of_cell_name_mem hstF hi' hi hmem' hnm
  subst hi_eq
  exact hr'

private lemma globalLabel_cell_eq_some_iff_mem_ownedCells {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {stF : AdvState n} (hstF : stF.WF)
    {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P (realizeProfile stF) rs)
    (hdone : P.step rs = .done A)
    (hcef : IsCompleteEnvyFree (realizeProfile stF) A)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile stF) rs i ⊆ stF.buyerPoints i)
    {i : ℕ} (hi : i < stF.groups.length)
    (cIdx : Fin (numCells (stF.groups[i]'hi).grid))
    (hcLen : cIdx.1 < (stF.groups[i]'hi).cells.length)
    {r : Fin n} (hr : r ∈ (stF.groups[i]'hi).signedMembers ∪ stF.uniformBuyers) :
    globalLabel stF A ((stF.groups[i]'hi).cells[cIdx.1]'hcLen).name = some r ↔
      cIdx ∈ ownedCells (stF.groups[i]'hi).grid (A r) := by
  rw [globalLabel_eq_some_iff hP hstF hrs hdone hcef hqpts]
  constructor
  · rintro ⟨i', hi', cIdx', hcLen', hnm', _hr', hown'⟩
    have hmem : ((stF.groups[i]'hi).cells[cIdx.1]'hcLen).name ∈
        (stF.groups[i]'hi).cells.map GroupCell.name :=
      List.mem_map_of_mem (List.getElem_mem hcLen)
    have hmem' : ((stF.groups[i]'hi).cells[cIdx.1]'hcLen).name ∈
        (stF.groups[i']'hi').cells.map GroupCell.name :=
      hnm' ▸ List.mem_map_of_mem (List.getElem_mem hcLen')
    have hi_eq : i' = i := group_idx_eq_of_cell_name_mem hstF hi' hi hmem' hmem
    subst hi_eq
    have hwf := hstF.groups_wf _ (List.getElem_mem hi')
    have hj_eq : cIdx'.1 = cIdx.1 :=
      list_idx_eq_of_map_nodup hwf.cells_names_nodup hcLen' hcLen hnm'
    have hc_eq : cIdx' = cIdx := Fin.ext hj_eq
    rwa [← hc_eq]
  · intro hown
    exact ⟨i, hi, cIdx, hcLen, rfl, hr, hown⟩

/-! ### 2. Constructing `GlobalTransferSystem n` from `stF` -/

private def toGlobalTransfer {n : ℕ} (label : ℕ → Option (Fin n))
    (τ : TransferRecord) : GlobalTransfer n where
  time := τ.time
  group := τ.group
  amount := τ.amount
  newLen := τ.newLen
  rPlus := label τ.recip
  rMinus := label τ.donor

private def toGroupSplit (τ : TransferRecord) : GroupSplit where
  donor := τ.donor
  recip := τ.recip
  amount := τ.amount
  newLen := τ.newLen

private lemma transfer_time_strictMono {n : ℕ} {stF : AdvState n} (hstF : stF.WF)
    {i j : ℕ} (hi : i < stF.transfers.length) (hj : j < stF.transfers.length) (hij : i < j) :
    (stF.transfers[i]'hi).time < (stF.transfers[j]'hj).time := by
  have hpw := List.pairwise_iff_getElem.mp hstF.transfers_time_sorted.pairwise
  have h1 := hpw i j (by simp [hi]) (by simp [hj]) hij
  rw [List.getElem_map, List.getElem_map] at h1
  exact h1

private lemma transfer_idx_eq_of_time_eq {n : ℕ} {stF : AdvState n} (hstF : stF.WF)
    {i j : ℕ} (hi : i < stF.transfers.length) (hj : j < stF.transfers.length)
    (heq : (stF.transfers[i]'hi).time = (stF.transfers[j]'hj).time) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd heq (ne_of_lt (transfer_time_strictMono hstF hi hj hlt))
  · exact absurd heq (ne_of_gt (transfer_time_strictMono hstF hj hi hgt))

private lemma transfer_idx_lt_of_time_lt {n : ℕ} {stF : AdvState n} (hstF : stF.WF)
    {i j : ℕ} (hi : i < stF.transfers.length) (hj : j < stF.transfers.length)
    (hlt : (stF.transfers[i]'hi).time < (stF.transfers[j]'hj).time) :
    i < j := by
  by_contra hnot
  rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | hji
  · exact Nat.lt_irrefl _ hlt
  · exact Nat.lt_asymm hlt (transfer_time_strictMono hstF hj hi hji)

private noncomputable def findTransferByTime? {n : ℕ} (stF : AdvState n) (t : ℕ) :
    Option (Fin stF.transfers.length) :=
  if h : ∃ idx : Fin stF.transfers.length, (stF.transfers[idx.1]'idx.2).time = t then
    some h.choose
  else
    none

private lemma findTransferByTime?_apply {n : ℕ} {stF : AdvState n} (hstF : stF.WF)
    (idx : Fin stF.transfers.length) :
    findTransferByTime? stF (stF.transfers[idx.1]'idx.2).time = some idx := by
  have hex : ∃ j : Fin stF.transfers.length,
      (stF.transfers[j.1]'j.2).time = (stF.transfers[idx.1]'idx.2).time := ⟨idx, rfl⟩
  simp only [findTransferByTime?, hex, ↓reduceDIte, Option.some.injEq]
  ext
  exact transfer_idx_eq_of_time_eq hstF hex.choose.2 idx.2 hex.choose_spec

private noncomputable def mkGlobalTransferSystem {n : ℕ} {stF : AdvState n} (hstF : stF.WF)
    (label : ℕ → Option (Fin n)) : GlobalTransferSystem n where
  transfers := (stF.transfers.map (toGlobalTransfer label)).toFinset
  time_bounds := by
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ₀
    have hs := hstF.transfers_spec idx hidx
    exact ⟨hs.1, hs.2.1.trans hstF.stepCount_le_Q⟩
  time_inj := by
    intro τ₁ h₁ τ₂ h₂ heq
    obtain ⟨τ₁₀, h₁₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_coe.mp h₁))
    obtain ⟨τ₂₀, h₂₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_coe.mp h₂))
    obtain ⟨idx₁, hidx₁, rfl⟩ := List.mem_iff_getElem.mp h₁₀
    obtain ⟨idx₂, hidx₂, rfl⟩ := List.mem_iff_getElem.mp h₂₀
    have hidx_eq : idx₁ = idx₂ := transfer_idx_eq_of_time_eq hstF hidx₁ hidx₂ heq
    subst hidx_eq
    rfl
  group_bounds := by
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
    exact hstF.transfer_group_lt_k hτ₀
  time_gt_block := by
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ₀
    exact (hstF.transfers_spec idx hidx).2.2.2.2.1
  newLen_nonneg := by
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ₀
    exact (hstF.transfers_spec idx hidx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.le
  newLen_le := by
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ₀
    exact (hstF.transfers_spec idx hidx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  scale := fun τ =>
    match findTransferByTime? stF τ.time with
    | some idx => (stF.transfers[idx.1]'idx.2).sParam
    | none => 1
  scale_pos := by
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ₀
    have hf := findTransferByTime?_apply hstF ⟨idx, hidx⟩
    dsimp only [toGlobalTransfer]
    rw [hf]
    exact (hstF.transfers_spec idx hidx).2.2.2.2.2.2.2.2.2.2.2.2.1
  X_before := fun τ =>
    match findTransferByTime? stF τ.time with
    | some idx => (stF.transfers[idx.1]'idx.2).X_before
    | none => ∅
  X_before_card := by
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ₀
    have hf := findTransferByTime?_apply hstF ⟨idx, hidx⟩
    dsimp only [toGlobalTransfer]
    rw [hf]
    exact hstF.transfer_X_before_card_le idx hidx
  amounts_before := fun τ =>
    match findTransferByTime? stF τ.time with
    | some idx => (stF.transfers[idx.1]'idx.2).hs_before
    | none => []
  amounts_before_len := by
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ₀
    have hf := findTransferByTime?_apply hstF ⟨idx, hidx⟩
    dsimp only [toGlobalTransfer]
    rw [hf]
    dsimp only []
    rw [(hstF.transfers_spec idx hidx).2.2.2.2.2.2.2.2.2.2.2.1,
        List.length_map, List.length_take]
    have hlen := hstF.transfers_length_le.trans hstF.stepCount_le_Q
    omega
  amounts_before_mem := by
    intro τ hτ τ' hτ' hlt
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
    obtain ⟨τ'₀, hτ'₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ')
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ₀
    obtain ⟨idx', hidx', rfl⟩ := List.mem_iff_getElem.mp hτ'₀
    have hf := findTransferByTime?_apply hstF ⟨idx, hidx⟩
    have hidx_lt : idx' < idx := transfer_idx_lt_of_time_lt hstF hidx' hidx hlt
    dsimp only [toGlobalTransfer]
    rw [hf]
    dsimp only []
    rw [(hstF.transfers_spec idx hidx).2.2.2.2.2.2.2.2.2.2.2.1]
    refine List.mem_map_of_mem ?_
    have hidx_take : idx' < (stF.transfers.take idx).length := by simp; omega
    have hget_take : (stF.transfers.take idx)[idx']'hidx_take = stF.transfers[idx']'hidx' :=
      List.getElem_take
    rw [← hget_take]
    exact List.getElem_mem hidx_take
  amount_eq := by
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ₀
    have hf := findTransferByTime?_apply hstF ⟨idx, hidx⟩
    dsimp only [toGlobalTransfer]
    rw [hf]
    exact (hstF.transfers_spec idx hidx).2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ### 3. Piece Volumes, Eq. (7) Group Valuations, and `SignedGroupAllocation` -/

private lemma piece_volume_eq_group_cells_sum {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {stF : AdvState n} (hstF : stF.WF)
    {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P (realizeProfile stF) rs)
    (hdone : P.step rs = .done A)
    (hcef : IsCompleteEnvyFree (realizeProfile stF) A)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile stF) rs i ⊆ stF.buyerPoints i)
    {i : ℕ} (hi : i < stF.groups.length)
    {r : Fin n} (hr : r ∈ (stF.groups[i]'hi).signedMembers ∪ stF.uniformBuyers) :
    volume.real (A r) =
      ((stF.groups[i]'hi).cells.map (fun c =>
        (if globalLabel stF A c.name = some r then (1 : ℝ) else 0) * c.len)).sum := by
  let grp := stF.groups[i]'hi
  have hgrp : grp ∈ stF.groups := List.getElem_mem hi
  have hwf := hstF.groups_wf grp hgrp
  have hc := hwf.cells_wf
  have hbound := tracked_piece_boundary_mem_grid hP hstF hrs hdone hqpts hgrp hr
  rw [(hcef.1.1 r).volume_real_eq_sum_ownedCells hc.isGrid hbound]
  change (∑ cIdx ∈ ownedCells grp.grid (A r), cellLen grp.grid cIdx) = _
  have hsum_univ :
      (∑ cIdx ∈ ownedCells grp.grid (A r), cellLen grp.grid cIdx) =
      ∑ cIdx : Fin (numCells grp.grid),
        (if globalLabel stF A (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).name = some r
         then (1 : ℝ) else 0) *
          (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).len := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ ownedCells grp.grid (A r))]
    have hfilt : Finset.univ.filter (· ∈ ownedCells grp.grid (A r)) =
        ownedCells grp.grid (A r) := by ext x; simp
    rw [hfilt]
    have hzero :
        (∑ cIdx ∈ Finset.univ.filter (· ∉ ownedCells grp.grid (A r)),
          (if globalLabel stF A (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).name = some r
           then (1 : ℝ) else 0) *
            (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).len) = 0 := by
      refine Finset.sum_eq_zero fun cIdx hcIdx => ?_
      have hnot : cIdx ∉ ownedCells grp.grid (A r) := (Finset.mem_filter.mp hcIdx).2
      have hlab_ne :
          globalLabel stF A (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).name ≠ some r :=
        fun h => hnot ((globalLabel_cell_eq_some_iff_mem_ownedCells
          hP hstF hrs hdone hcef hqpts hi cIdx (hc.r_lt_length cIdx) hr).mp h)
      simp [hlab_ne]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun cIdx hcIdx => ?_
    have hlab_eq :
        globalLabel stF A (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).name = some r :=
      (globalLabel_cell_eq_some_iff_mem_ownedCells
        hP hstF hrs hdone hcef hqpts hi cIdx (hc.r_lt_length cIdx) hr).mpr hcIdx
    simp [hlab_eq, GroupState.grid, hc.cellLen_eq cIdx]
  rw [hsum_univ]
  let e : Fin (numCells grp.grid) ≃ Fin grp.cells.length := finCongr hc.numCells_eq
  have heq := Equiv.sum_comp e (fun j : Fin grp.cells.length =>
    (if globalLabel stF A (grp.cells[j.1]'j.2).name = some r then (1 : ℝ) else 0) *
      (grp.cells[j.1]'j.2).len)
  exact heq.trans (sum_fin_eq_list_map_sum grp.cells (fun c =>
    (if globalLabel stF A c.name = some r then (1 : ℝ) else 0) * c.len))

private lemma group_transfers_map_toGlobal_nodup {n : ℕ} {stF : AdvState n} (hstF : stF.WF)
    (label : ℕ → Option (Fin n)) {grp : GroupState n} (hgrp : grp ∈ stF.groups) :
    (grp.transfers.map (toGlobalTransfer label)).Nodup := by
  have htime_nd : (stF.transfers.map TransferRecord.time).Nodup :=
    hstF.transfers_time_sorted.pairwise.nodup
  have hall_nd : (stF.transfers.map (toGlobalTransfer label)).Nodup := by
    have hmap_time :
        (stF.transfers.map (toGlobalTransfer label)).map GlobalTransfer.time =
          stF.transfers.map TransferRecord.time := by
      rw [List.map_map]
      rfl
    exact List.Nodup.of_map GlobalTransfer.time (hmap_time ▸ htime_nd)
  have hsub : grp.transfers.Sublist stF.transfers := by
    rw [hstF.group_transfers_eq_filter grp hgrp]
    exact List.filter_sublist
  exact (hsub.map (toGlobalTransfer label)).nodup hall_nd

private lemma group_member_val_eq {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {stF : AdvState n} (hstF : stF.WF)
    {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P (realizeProfile stF) rs)
    (hdone : P.step rs = .done A)
    (hcef : IsCompleteEnvyFree (realizeProfile stF) A)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile stF) rs i ⊆ stF.buyerPoints i)
    {i : ℕ} (hi : i < stF.groups.length)
    {a : Fin n} (ha : a ∈ (stF.groups[i]'hi).members)
    {r : Fin n} (hr : r ∈ (stF.groups[i]'hi).signedMembers ∪ stF.uniformBuyers) :
    (realizeProfile stF a).val (A r) =
      volume.real (A r) +
        (stF.groups[i]'hi).memberSign a *
          ∑ t ∈ (mkGlobalTransferSystem hstF (globalLabel stF A)).effectiveTransfers.filter
              (fun t => t.group = (stF.groups[i]'hi).groupIdx),
            t.amount * t.chi (some r) := by
  let grp := stF.groups[i]'hi
  let label := globalLabel stF A
  let σ := grp.memberSign a
  have hgrp : grp ∈ stF.groups := List.getElem_mem hi
  have hwf := hstF.groups_wf grp hgrp
  have hc := hwf.cells_wf
  have hbound := tracked_piece_boundary_mem_grid hP hstF hrs hdone hqpts hgrp hr
  rw [realizeProfile_of_mem_group hstF hgrp ha]
  change (groupValuation grp.cells σ).val (A r) = _
  rw [(hcef.1.1 r).val_eq_sum_ownedCells hc.isGrid hbound (groupValuation grp.cells σ)]
  change (∑ cIdx ∈ ownedCells grp.grid (A r),
    (groupValuation grp.cells σ).val (cell grp.grid cIdx)) = _
  have hd_nn : ∀ cIdx : Fin (numCells grp.grid),
      0 ≤ groupDensity grp.cells grp.grid σ cIdx := by
    intro cIdx
    have hr_lt : cIdx.1 < grp.cells.length := hc.r_lt_length cIdx
    simp only [groupDensity, hr_lt, ↓reduceDIte, GroupCell.density]
    exact (cell_density_pos (hc.getElem_len_pos cIdx.1 hr_lt)
      (ratioBound_nonneg n stF.stepCount)
      (ratioBound_lt_one_div_four n hstF.stepCount_le_Q)
      (hwf.bal_ratio_le _ (List.getElem_mem hr_lt))
      (grp.abs_memberSign_le_one a)).le
  have hcell_val : ∀ cIdx : Fin (numCells grp.grid),
      (groupValuation grp.cells σ).val (cell grp.grid cIdx) =
        cellLen grp.grid cIdx + σ * (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).bal := by
    intro cIdx
    have hr_lt : cIdx.1 < grp.cells.length := hc.r_lt_length cIdx
    rw [groupValuation_eq_piecewiseConst hc σ]
    change (piecewiseConstValuation grp.grid hc.isGrid
        (groupDensity grp.cells grp.grid σ)).val (cell grp.grid cIdx) = _
    rw [piecewiseConstValuation_val_cell grp.grid hc.isGrid _ hd_nn cIdx]
    simp only [groupDensity, hr_lt, ↓reduceDIte]
    have hcl : cellLen grp.grid cIdx = (grp.cells[cIdx.1]'hr_lt).len := hc.cellLen_eq cIdx
    rw [hcl, GroupCell.density_mul_len (hc.getElem_len_pos cIdx.1 hr_lt) σ, GroupCell.signedVal]
  simp_rw [hcell_val]
  have hvol_sum :
      (∑ cIdx ∈ ownedCells grp.grid (A r), cellLen grp.grid cIdx) = volume.real (A r) :=
    ((hcef.1.1 r).volume_real_eq_sum_ownedCells hc.isGrid hbound).symm
  rw [Finset.sum_add_distrib, hvol_sum, ← Finset.mul_sum]
  congr 2
  let ind_r : ℕ → ℝ := fun nm => if label nm = some r then 1 else 0
  have hbal_owned :
      (∑ cIdx ∈ ownedCells grp.grid (A r), (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).bal) =
      (grp.cells.map (fun c => ind_r c.name * c.bal)).sum := by
    have hsum_univ :
        (∑ cIdx ∈ ownedCells grp.grid (A r), (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).bal) =
        ∑ cIdx : Fin (numCells grp.grid),
          ind_r (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).name *
            (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).bal := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ ownedCells grp.grid (A r))]
      have hfilt : Finset.univ.filter (· ∈ ownedCells grp.grid (A r)) =
          ownedCells grp.grid (A r) := by ext x; simp
      rw [hfilt]
      have hzero :
          (∑ cIdx ∈ Finset.univ.filter (· ∉ ownedCells grp.grid (A r)),
            ind_r (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).name *
              (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).bal) = 0 := by
        refine Finset.sum_eq_zero fun cIdx hcIdx => ?_
        have hnot : cIdx ∉ ownedCells grp.grid (A r) := (Finset.mem_filter.mp hcIdx).2
        have hlab_ne :
            label (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).name ≠ some r :=
          fun h => hnot ((globalLabel_cell_eq_some_iff_mem_ownedCells
            hP hstF hrs hdone hcef hqpts hi cIdx (hc.r_lt_length cIdx) hr).mp h)
        simp [ind_r, hlab_ne]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun cIdx hcIdx => ?_
      have hlab_eq :
          label (grp.cells[cIdx.1]'(hc.r_lt_length cIdx)).name = some r :=
        (globalLabel_cell_eq_some_iff_mem_ownedCells
          hP hstF hrs hdone hcef hqpts hi cIdx (hc.r_lt_length cIdx) hr).mpr hcIdx
      simp [ind_r, hlab_eq]
    rw [hsum_univ]
    let e : Fin (numCells grp.grid) ≃ Fin grp.cells.length := finCongr hc.numCells_eq
    have heq := Equiv.sum_comp e (fun j : Fin grp.cells.length =>
      ind_r (grp.cells[j.1]'j.2).name * (grp.cells[j.1]'j.2).bal)
    exact heq.trans (sum_fin_eq_list_map_sum grp.cells (fun c => ind_r c.name * c.bal))
  rw [hbal_owned, hwf.bal_linear ind_r]
  have hmap_chi :
      grp.transfers.map (fun τ => (ind_r τ.recip - ind_r τ.donor) * τ.amount) =
      (grp.transfers.map (toGlobalTransfer label)).map (fun t => t.amount * t.chi (some r)) := by
    rw [List.map_map]
    refine List.map_congr_left fun τ _ => ?_
    dsimp only [Function.comp_apply, ind_r, toGlobalTransfer, GlobalTransfer.chi]
    by_cases hrec : label τ.recip = some r <;> by_cases hdon : label τ.donor = some r
    · simp [hrec, hdon]
    · have hdon' : some r ≠ label τ.donor := fun h => hdon h.symm
      simp [hrec, hdon, hdon']
    · have hrec' : some r ≠ label τ.recip := fun h => hrec h.symm
      simp [hrec, hrec', hdon]
    · have hrec' : some r ≠ label τ.recip := fun h => hrec h.symm
      have hdon' : some r ≠ label τ.donor := fun h => hdon h.symm
      simp [hrec, hrec', hdon, hdon']
  rw [hmap_chi,
      list_map_sum_eq_toFinset_sum _ (group_transfers_map_toGlobal_nodup hstF label hgrp)]
  have htoFinset_eq :
      (grp.transfers.map (toGlobalTransfer label)).toFinset =
        (mkGlobalTransferSystem hstF label).transfers.filter
          (fun t => t.group = grp.groupIdx) := by
    ext t
    simp only [mkGlobalTransferSystem, List.mem_toFinset, List.mem_map, Finset.mem_filter,
      hstF.group_transfers_eq_filter grp hgrp, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨τ, ⟨hτ, hgrp_eq⟩, rfl⟩
      exact ⟨⟨τ, hτ, rfl⟩, hgrp_eq⟩
    · rintro ⟨⟨τ, hτ, rfl⟩, hgrp_eq⟩
      exact ⟨τ, ⟨hτ, hgrp_eq⟩, rfl⟩
  rw [htoFinset_eq]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro t ht
    obtain ⟨htE, htG⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨(mkGlobalTransferSystem hstF label).effectiveTransfers_subset htE, htG⟩
  · intro t ht hnotE
    obtain ⟨htTr, htG⟩ := Finset.mem_filter.mp ht
    have hnot_eff : ¬ (t.rPlus ≠ t.rMinus) := by
      intro heff
      apply hnotE
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨htTr, decide_eq_true heff⟩, htG⟩
    push Not at hnot_eff
    have hchi0 : t.chi (some r) = 0 := by simp [GlobalTransfer.chi, hnot_eff]
    rw [hchi0, mul_zero]

private noncomputable def mkSignedGroupAllocation {n : ℕ} (hn : 10 ≤ n) {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {stF : AdvState n} (hstF : stF.WF)
    (hgroups_len : stF.groups.length = k n)
    {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P (realizeProfile stF) rs)
    (hdone : P.step rs = .done A)
    (hcef : IsCompleteEnvyFree (realizeProfile stF) A)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile stF) rs i ⊆ stF.buyerPoints i) :
    SignedGroupAllocation n
      (mkGlobalTransferSystem hstF (globalLabel stF A)).effectiveTransfers := by
  let label := globalLabel stF A
  let sys := mkGlobalTransferSystem hstF label
  have h6k : 6 * k n ≤ stF.uniformBuyers.card := hstF.six_mul_k_le_uniformBuyers_card
  have hk_pos : 1 ≤ k n := k_pos hn
  have hU_ne : stF.uniformBuyers.Nonempty := Finset.card_pos.mp (by omega)
  have hunif : ∀ u ∈ stF.uniformBuyers, realizeProfile stF u = uniformValuation :=
    fun _ hu => realizeProfile_uniformBuyers hstF hu
  let L_ex := exists_uniform_length hcef hU_ne hunif
  let L := L_ex.choose
  have hL_spec := L_ex.choose_spec
  let defBuyer : Fin n := ⟨0, by omega⟩
  let p1_fn : ℕ → Fin n := fun g =>
    if h : 1 ≤ g ∧ g - 1 < stF.groups.length then (stF.groups[g - 1]'h.2).p1 else defBuyer
  let p2_fn : ℕ → Fin n := fun g =>
    if h : 1 ≤ g ∧ g - 1 < stF.groups.length then (stF.groups[g - 1]'h.2).p2 else defBuyer
  let m1_fn : ℕ → Fin n := fun g =>
    if h : 1 ≤ g ∧ g - 1 < stF.groups.length then (stF.groups[g - 1]'h.2).m1 else defBuyer
  let m2_fn : ℕ → Fin n := fun g =>
    if h : 1 ≤ g ∧ g - 1 < stF.groups.length then (stF.groups[g - 1]'h.2).m2 else defBuyer
  have hp1_eq : ∀ (g : ℕ) (hg1 : 1 ≤ g) (hglt : g - 1 < stF.groups.length),
      p1_fn g = (stF.groups[g - 1]'hglt).p1 := fun g hg1 hglt => by simp [p1_fn, hg1, hglt]
  have hp2_eq : ∀ (g : ℕ) (hg1 : 1 ≤ g) (hglt : g - 1 < stF.groups.length),
      p2_fn g = (stF.groups[g - 1]'hglt).p2 := fun g hg1 hglt => by simp [p2_fn, hg1, hglt]
  have hm1_eq : ∀ (g : ℕ) (hg1 : 1 ≤ g) (hglt : g - 1 < stF.groups.length),
      m1_fn g = (stF.groups[g - 1]'hglt).m1 := fun g hg1 hglt => by simp [m1_fn, hg1, hglt]
  have hm2_eq : ∀ (g : ℕ) (hg1 : 1 ≤ g) (hglt : g - 1 < stF.groups.length),
      m2_fn g = (stF.groups[g - 1]'hglt).m2 := fun g hg1 hglt => by simp [m2_fn, hg1, hglt]
  have hsigned_eq : ∀ (g : ℕ) (hg1 : 1 ≤ g) (hglt : g - 1 < stF.groups.length),
      ({p1_fn g, p2_fn g, m1_fn g, m2_fn g} : Finset (Fin n)) =
        (stF.groups[g - 1]'hglt).signedMembers := by
    intro g hg1 hglt
    rw [hp1_eq g hg1 hglt, hp2_eq g hg1 hglt, hm1_eq g hg1 hglt, hm2_eq g hg1 hglt]
    rfl
  refine
    { pieceLen := fun a => volume.real (A a)
      L := L
      pieceLen_bounds := fun a => ⟨measureReal_nonneg, hL_spec.2.1 a⟩
      shortfall_eq := hL_spec.2.2.2
      U := stF.uniformBuyers
      U_card := h6k
      U_pieceLen := fun u hu => (hL_spec.1 u hu).1
      p1 := p1_fn
      p2 := p2_fn
      m1 := m1_fn
      m2 := m2_fn
      group_nodup := by
        intro g hg
        obtain ⟨hg1, hgk⟩ := Finset.mem_Icc.mp hg
        have hglt : g - 1 < stF.groups.length := by rw [hgroups_len]; omega
        rw [hp1_eq g hg1 hglt, hp2_eq g hg1 hglt, hm1_eq g hg1 hglt, hm2_eq g hg1 hglt]
        let grp := stF.groups[g - 1]'hglt
        have hnd := (hstF.groups_wf grp (List.getElem_mem hglt)).members_nodup
        have hsub : [grp.p1, grp.p2, grp.m1, grp.m2].Sublist grp.memberList := by
          simp [GroupState.memberList]
        exact hsub.nodup hnd
      disjoint_U := by
        intro g hg
        obtain ⟨hg1, hgk⟩ := Finset.mem_Icc.mp hg
        have hglt : g - 1 < stF.groups.length := by rw [hgroups_len]; omega
        rw [hsigned_eq g hg1 hglt, Finset.disjoint_left]
        intro a ha hu
        let grp := stF.groups[g - 1]'hglt
        have hgrp : grp ∈ stF.groups := List.getElem_mem hglt
        have ha_mem : a ∈ grp.members := by
          simp only [GroupState.signedMembers, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact grp.p1_mem_members
          · exact grp.p2_mem_members
          · exact grp.m1_mem_members
          · exact grp.m2_mem_members
        rcases Finset.mem_union.mp hu with hunsel | hobs
        · exact Finset.disjoint_left.mp (hstF.unselected_disjoint grp hgrp) hunsel ha_mem
        · rw [List.mem_toFinset, List.mem_map] at hobs
          obtain ⟨grp', hgrp', rfl⟩ := hobs
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hgrp'
          by_cases hjeq : j = g - 1
          · subst hjeq
            have hnd := (hstF.groups_wf grp hgrp).members_nodup
            simp only [GroupState.memberList, List.nodup_cons, List.mem_cons,
              List.not_mem_nil, or_false, not_or] at hnd
            simp only [GroupState.signedMembers, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with heq | heq | heq | heq
            · exact hnd.1.2.2.2 heq.symm
            · exact hnd.2.1.2.2 heq.symm
            · exact hnd.2.2.1.2 heq.symm
            · exact hnd.2.2.2.1 heq.symm
          · exact Finset.disjoint_left.mp (hstF.groups_disjoint j (g - 1) hj hglt hjeq)
              (stF.groups[j]'hj).obs_mem_members ha_mem
      disjoint_groups := by
        intro g₁ hg₁ g₂ hg₂ hne
        obtain ⟨hg₁1, _⟩ := Finset.mem_Icc.mp hg₁
        obtain ⟨hg₂1, _⟩ := Finset.mem_Icc.mp hg₂
        have hlt₁ : g₁ - 1 < stF.groups.length := by
          rw [hgroups_len]; have := (Finset.mem_Icc.mp hg₁).2; omega
        have hlt₂ : g₂ - 1 < stF.groups.length := by
          rw [hgroups_len]; have := (Finset.mem_Icc.mp hg₂).2; omega
        rw [hsigned_eq g₁ hg₁1 hlt₁, hsigned_eq g₂ hg₂1 hlt₂]
        have hsub : ∀ grp : GroupState n, grp.signedMembers ⊆ grp.members := by
          intro grp x hx
          simp only [GroupState.signedMembers, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact grp.p1_mem_members
          · exact grp.p2_mem_members
          · exact grp.m1_mem_members
          · exact grp.m2_mem_members
        exact (hstF.groups_disjoint (g₁ - 1) (g₂ - 1) hlt₁ hlt₂ (by omega)).mono
          (hsub _) (hsub _)
      cover_univ := by
        ext a
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ,
          iff_true]
        rcases hstF.buyers_cover a with hunsel | ⟨grp, hgrp, hmem⟩
        · exact Or.inl (hstF.unselected_subset_uniformBuyers hunsel)
        · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hgrp
          simp only [GroupState.members, GroupState.memberList, List.mem_toFinset,
            List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl
          · right
            refine ⟨idx + 1, ⟨by omega, by omega⟩, ?_⟩
            rw [hsigned_eq (idx + 1) (by omega) (by simpa using hidx)]
            simp [GroupState.signedMembers]
          · right
            refine ⟨idx + 1, ⟨by omega, by omega⟩, ?_⟩
            rw [hsigned_eq (idx + 1) (by omega) (by simpa using hidx)]
            simp [GroupState.signedMembers]
          · right
            refine ⟨idx + 1, ⟨by omega, by omega⟩, ?_⟩
            rw [hsigned_eq (idx + 1) (by omega) (by simpa using hidx)]
            simp [GroupState.signedMembers]
          · right
            refine ⟨idx + 1, ⟨by omega, by omega⟩, ?_⟩
            rw [hsigned_eq (idx + 1) (by omega) (by simpa using hidx)]
            simp [GroupState.signedMembers]
          · exact Or.inl (hstF.obs_mem_uniformBuyers (List.getElem_mem hidx))
      rPlus_mem := by
        intro t ht r hrPlus
        have ht_tr : t ∈ sys.transfers := sys.effectiveTransfers_subset ht
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht_tr)
        obtain ⟨hg1, hgk⟩ := hstF.transfer_group_lt_k hτ
        have hglt : τ.group - 1 < stF.groups.length := by rw [hgroups_len]; omega
        let grp := stF.groups[τ.group - 1]'hglt
        have hgrp : grp ∈ stF.groups := List.getElem_mem hglt
        have hgrp_idx : grp.groupIdx = τ.group := by
          dsimp only [grp]; rw [hstF.groups_idx (τ.group - 1) hglt]; omega
        have hτ_grp : τ ∈ grp.transfers := by
          rw [hstF.group_transfers_eq_filter grp hgrp, List.mem_filter]
          exact ⟨hτ, decide_eq_true hgrp_idx.symm⟩
        have hrec_mem : τ.recip ∈ grp.cells.map GroupCell.name :=
          ((hstF.groups_wf grp hgrp).transfers_names_persist τ hτ_grp).2.2.2
        dsimp only [toGlobalTransfer] at hrPlus ⊢
        rw [hsigned_eq τ.group hg1 hglt]
        exact globalLabel_mem_tracked_of_name_mem hP hstF hrs hdone hcef hqpts
          hglt hrec_mem hrPlus
      rMinus_mem := by
        intro t ht r hrMinus
        have ht_tr : t ∈ sys.transfers := sys.effectiveTransfers_subset ht
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht_tr)
        obtain ⟨hg1, hgk⟩ := hstF.transfer_group_lt_k hτ
        have hglt : τ.group - 1 < stF.groups.length := by rw [hgroups_len]; omega
        let grp := stF.groups[τ.group - 1]'hglt
        have hgrp : grp ∈ stF.groups := List.getElem_mem hglt
        have hgrp_idx : grp.groupIdx = τ.group := by
          dsimp only [grp]; rw [hstF.groups_idx (τ.group - 1) hglt]; omega
        have hτ_grp : τ ∈ grp.transfers := by
          rw [hstF.group_transfers_eq_filter grp hgrp, List.mem_filter]
          exact ⟨hτ, decide_eq_true hgrp_idx.symm⟩
        have hdon_mem : τ.donor ∈ grp.cells.map GroupCell.name :=
          ((hstF.groups_wf grp hgrp).transfers_names_persist τ hτ_grp).2.2.1
        dsimp only [toGlobalTransfer] at hrMinus ⊢
        rw [hsigned_eq τ.group hg1 hglt]
        exact globalLabel_mem_tracked_of_name_mem hP hstF hrs hdone hcef hqpts
          hglt hdon_mem hrMinus
      val := fun a b => (realizeProfile stF a).val (A b)
      envyFree := fun a b => hcef.2.2 a b
      twin_pos := by
        intro g hg b
        obtain ⟨hg1, hgk⟩ := Finset.mem_Icc.mp hg
        have hglt : g - 1 < stF.groups.length := by rw [hgroups_len]; omega
        rw [hp1_eq g hg1 hglt, hp2_eq g hg1 hglt,
            realizeProfile_p1_eq_p2 hstF (List.getElem_mem hglt)]
      twin_neg := by
        intro g hg b
        obtain ⟨hg1, hgk⟩ := Finset.mem_Icc.mp hg
        have hglt : g - 1 < stF.groups.length := by rw [hgroups_len]; omega
        rw [hm1_eq g hg1 hglt, hm2_eq g hg1 hglt,
            realizeProfile_m1_eq_m2 hstF (List.getElem_mem hglt)]
      val_pos_eq := by
        intro g hg a ha r hr
        obtain ⟨hg1, hgk⟩ := Finset.mem_Icc.mp hg
        have hglt : g - 1 < stF.groups.length := by rw [hgroups_len]; omega
        rw [hsigned_eq g hg1 hglt] at hr
        rw [hp1_eq g hg1 hglt, hp2_eq g hg1 hglt] at ha
        let grp := stF.groups[g - 1]'hglt
        have hgrp_idx : (stF.groups[g - 1]'hglt).groupIdx = g := by
          rw [hstF.groups_idx (g - 1) hglt]; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · have hv := group_member_val_eq hP hstF hrs hdone hcef hqpts hglt
            grp.p1_mem_members hr
          rw [(stF.groups[g - 1]'hglt).memberSign_p1, hgrp_idx, one_mul] at hv
          exact hv
        · have hv := group_member_val_eq hP hstF hrs hdone hcef hqpts hglt
            grp.p2_mem_members hr
          rw [(stF.groups[g - 1]'hglt).memberSign_p2, hgrp_idx, one_mul] at hv
          exact hv
      val_neg_eq := by
        intro g hg a ha r hr
        obtain ⟨hg1, hgk⟩ := Finset.mem_Icc.mp hg
        have hglt : g - 1 < stF.groups.length := by rw [hgroups_len]; omega
        rw [hsigned_eq g hg1 hglt] at hr
        rw [hm1_eq g hg1 hglt, hm2_eq g hg1 hglt] at ha
        let grp := stF.groups[g - 1]'hglt
        have hgrp_idx : (stF.groups[g - 1]'hglt).groupIdx = g := by
          rw [hstF.groups_idx (g - 1) hglt]; omega
        have hnd := (hstF.groups_wf grp (List.getElem_mem hglt)).members_nodup
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · have hv := group_member_val_eq hP hstF hrs hdone hcef hqpts hglt
            grp.m1_mem_members hr
          rw [GroupState.memberSign_m1_of_nodup hnd, hgrp_idx] at hv
          linarith
        · have hv := group_member_val_eq hP hstF hrs hdone hcef hqpts hglt
            grp.m2_mem_members hr
          rw [GroupState.memberSign_m2_of_nodup hnd, hgrp_idx] at hv
          linarith }

/-! ### 4. Constructing `GroupGridWitness` for Each Selected Group `1 ≤ g ≤ k n` -/

private lemma finalColorLen_map_toGroupSplit {n : ℕ} (label : ℕ → Option (Fin n))
    (colLen : Option (Fin n) → ℝ) (trs : List TransferRecord) (target : Option (Fin n)) :
    finalColorLen label colLen (trs.map toGroupSplit) target =
      colLen target +
        (trs.map (fun τ =>
          ((if label τ.recip = target then (1 : ℝ) else 0) -
           (if label τ.donor = target then (1 : ℝ) else 0)) * τ.newLen)).sum := by
  induction trs generalizing colLen with
  | nil => simp [finalColorLen]
  | cons τ rest ih =>
      have hfold :
          finalColorLen label colLen ((τ :: rest).map toGroupSplit) target =
            finalColorLen label ((toGroupSplit τ).stepColorLen label colLen)
              (rest.map toGroupSplit) target := rfl
      rw [hfold, ih, List.map_cons, List.sum_cons]
      dsimp only [GroupSplit.stepColorLen, GroupSplit.chi, toGroupSplit]
      have hchi_eq :
          ((if target = label τ.recip then (1 : ℝ) else 0) -
           (if target = label τ.donor then (1 : ℝ) else 0)) =
          ((if label τ.recip = target then (1 : ℝ) else 0) -
           (if label τ.donor = target then (1 : ℝ) else 0)) := by
        by_cases hr : label τ.recip = target <;> by_cases hd : label τ.donor = target
        · simp [hr, hd]
        · have hd' : target ≠ label τ.donor := fun h => hd h.symm
          simp [hr, hd, hd']
        · have hr' : target ≠ label τ.recip := fun h => hr h.symm
          simp [hr, hr', hd]
        · have hr' : target ≠ label τ.recip := fun h => hr h.symm
          have hd' : target ≠ label τ.donor := fun h => hd h.symm
          simp [hr, hr', hd, hd']
      rw [hchi_eq]
      ring

private lemma effectiveSplits_map_toGroupSplit {n : ℕ} (label : ℕ → Option (Fin n))
    (trs : List TransferRecord) :
    effectiveSplits label (trs.map toGroupSplit) =
      (trs.filter (fun τ => decide (label τ.recip ≠ label τ.donor))).map toGroupSplit := by
  induction trs with
  | nil => rfl
  | cons τ rest ih =>
      unfold effectiveSplits at ih ⊢
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      by_cases h : label τ.recip ≠ label τ.donor
      · have h1 : decide (label (toGroupSplit τ).recip ≠ label (toGroupSplit τ).donor) = true :=
          decide_eq_true h
        have h2 : decide (label τ.recip ≠ label τ.donor) = true := decide_eq_true h
        rw [h1, h2]
        simp only [↓reduceIte, List.map_cons, ih]
      · have h1 : decide (label (toGroupSplit τ).recip ≠ label (toGroupSplit τ).donor) = false :=
          decide_eq_false h
        have h2 : decide (label τ.recip ≠ label τ.donor) = false := decide_eq_false h
        rw [h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte, ih]

private noncomputable def mkGroupGridWitness {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {stF : AdvState n} (hstF : stF.WF)
    (hgroups_len : stF.groups.length = k n)
    {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P (realizeProfile stF) rs)
    (hdone : P.step rs = .done A)
    (hcef : IsCompleteEnvyFree (realizeProfile stF) A)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile stF) rs i ⊆ stF.buyerPoints i)
    {L : ℝ} (hU_len : ∀ u ∈ stF.uniformBuyers, volume.real (A u) = L)
    {g : ℕ} (hg : g ∈ Finset.Icc 1 (k n)) :
    GroupGridWitness n stF.uniformBuyers L
      (mkGlobalTransferSystem hstF (globalLabel stF A)).effectiveTransfers
      (stF.blockGrid (g - 1)) g := by
  obtain ⟨hg1, hgk⟩ := Finset.mem_Icc.mp hg
  have hglt : g - 1 < stF.groups.length := by rw [hgroups_len]; omega
  let grp := stF.groups[g - 1]'hglt
  have hgrp : grp ∈ stF.groups := List.getElem_mem hglt
  have hwf := hstF.groups_wf grp hgrp
  have hgrp_idx : grp.groupIdx = g := by
    dsimp only [grp]; rw [hstF.groups_idx (g - 1) hglt]; omega
  have hic := hwf.initCells_wf
  let label := globalLabel stF A
  let ptsG := cellPtsList grp.initCells
  have hlenG : ptsG.length = grp.initCells.length + 1 := cellPtsList_length grp.initCells
  have hptsG_finset : ptsG.toFinset = grp.initGrid := by
    change cellGrid grp.initCells = grp.initGrid
    exact hwf.initCells_grid
  let initCol : Fin grp.initCells.length → Option (Fin n) :=
    fun idx => label (grp.initCells[idx.1]'idx.2).name
  let splits := grp.transfers.map toGroupSplit
  let effTrs := grp.transfers.filter (fun τ => decide (label τ.recip ≠ label τ.donor))
  have heff_len : (effectiveSplits label splits).length = effTrs.length := by
    dsimp only [splits, effTrs]
    rw [effectiveSplits_map_toGroupSplit, List.length_map]
  refine
    { m := grp.initCells.length
      hm := hic.length_pos
      ptsG := ptsG
      hlenG := hlenG
      hG_sorted := hic.cellPtsList_sortedLT.pairwise
      hG_zero := hic.cellPtsList_zero
      hG_one := hic.cellPtsList_last
      h0P := (hstF.blockGrid_isGrid (g - 1)).zero_mem
      h1P := (hstF.blockGrid_isGrid (g - 1)).one_mem
      hP_sub := by
        rw [hptsG_finset, ← hgrp_idx]
        exact hwf.blockGrid_prev_subset_initGrid
      hP_diff := by
        rw [hptsG_finset, ← hgrp_idx]
        exact hwf.initGrid_sdiff_card_le
      initCol := initCol
      label := label
      splits := splits
      hsplits_len := by
        dsimp only [splits]
        rw [List.length_map, hstF.group_transfers_eq_filter grp hgrp]
        exact (List.length_filter_le _ _).trans
          (hstF.transfers_length_le.trans hstF.stepCount_le_Q)
      hnewLen_nn := by
        intro s hs
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hs
        rw [hstF.group_transfers_eq_filter grp hgrp] at hτ
        have hτ_all : τ ∈ stF.transfers := (List.mem_filter.mp hτ).1
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ_all
        exact (hstF.transfers_spec idx hidx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.le
      hfinal_U := by
        intro u hu
        dsimp only [splits]
        rw [finalColorLen_map_toGroupSplit]
        let ind_u : ℕ → ℝ := fun nm => if label nm = some u then 1 else 0
        have hinit_eq :
            initColorLen ptsG hlenG initCol (some u) =
              (grp.initCells.map (fun c => ind_u c.name * c.len)).sum := by
          unfold initColorLen
          have hsum_univ :
              (∑ idx : Fin grp.initCells.length with initCol idx = some u,
                (ptsG[idx.1 + 1]'(by omega) - ptsG[idx.1]'(by omega))) =
              ∑ idx : Fin grp.initCells.length,
                ind_u (grp.initCells[idx.1]'idx.2).name * (grp.initCells[idx.1]'idx.2).len := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun idx : Fin grp.initCells.length => initCol idx = some u)]
            have hzero :
                (∑ idx ∈ Finset.univ.filter
                  (fun idx : Fin grp.initCells.length => ¬ initCol idx = some u),
                  ind_u (grp.initCells[idx.1]'idx.2).name *
                    (grp.initCells[idx.1]'idx.2).len) = 0 := by
              refine Finset.sum_eq_zero fun idx hidx => ?_
              have hne : initCol idx ≠ some u := (Finset.mem_filter.mp hidx).2
              dsimp only [initCol] at hne
              dsimp only [ind_u]
              simp [hne]
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl fun idx hidx => ?_
            have heq_col : initCol idx = some u := (Finset.mem_filter.mp hidx).2
            have hleft : ptsG[idx.1]'(by omega) = (grp.initCells[idx.1]'idx.2).left :=
              hic.cellPtsList_get_left idx.1 idx.2
            have hright : ptsG[idx.1 + 1]'(by omega) = (grp.initCells[idx.1]'idx.2).right :=
              hic.cellPtsList_get_right idx.1 idx.2
            rw [hleft, hright]
            dsimp only [initCol] at heq_col
            simp [ind_u, heq_col, GroupCell.len]
          rw [hsum_univ]
          exact sum_fin_eq_list_map_sum grp.initCells (fun c => ind_u c.name * c.len)
        rw [hinit_eq]
        have hlen_lin := hwf.len_linear ind_u
        dsimp only [ind_u] at hlen_lin
        rw [← hlen_lin]
        have hu_tracked : u ∈ grp.signedMembers ∪ stF.uniformBuyers :=
          Finset.mem_union_right _ hu
        rw [← piece_volume_eq_group_cells_sum hP hstF hrs hdone hcef hqpts hglt hu_tracked]
        exact hU_len u hu
      toGlobal := fun idx =>
        toGlobalTransfer label (effTrs[idx.1]'(heff_len ▸ idx.2))
      toGlobal_inj := by
        intro idx₁ idx₂ heq
        have htime_eq :
            (effTrs[idx₁.1]'(heff_len ▸ idx₁.2)).time =
              (effTrs[idx₂.1]'(heff_len ▸ idx₂.2)).time :=
          congrArg GlobalTransfer.time heq
        have hsub : effTrs.Sublist stF.transfers := by
          dsimp only [effTrs]
          refine List.filter_sublist.trans ?_
          rw [hstF.group_transfers_eq_filter grp hgrp]
          exact List.filter_sublist
        have hnd : (effTrs.map TransferRecord.time).Nodup :=
          (hsub.map TransferRecord.time).nodup hstF.transfers_time_sorted.pairwise.nodup
        exact Fin.ext
          (list_idx_eq_of_map_nodup hnd (heff_len ▸ idx₁.2) (heff_len ▸ idx₂.2) htime_eq)
      toGlobal_mem := by
        intro idx
        let hidx : idx.1 < effTrs.length := heff_len ▸ idx.2
        have hmem_eff : effTrs[idx.1]'hidx ∈ effTrs := List.getElem_mem hidx
        obtain ⟨hmem_grp, hdec⟩ := List.mem_filter.mp hmem_eff
        have hmem_all : effTrs[idx.1]'hidx ∈ stF.transfers := by
          rw [hstF.group_transfers_eq_filter grp hgrp] at hmem_grp
          exact (List.mem_filter.mp hmem_grp).1
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact List.mem_toFinset.mpr (List.mem_map_of_mem hmem_all)
        · exact hdec
      toGlobal_group := by
        intro idx
        let hidx : idx.1 < effTrs.length := heff_len ▸ idx.2
        have hmem_eff : effTrs[idx.1]'hidx ∈ effTrs := List.getElem_mem hidx
        have hmem_grp : effTrs[idx.1]'hidx ∈ grp.transfers := (List.mem_filter.mp hmem_eff).1
        dsimp only [toGlobalTransfer]
        rw [(hwf.transfers_names_persist _ hmem_grp).1, hgrp_idx]
      toGlobal_newLen := by
        intro idx
        let hidx : idx.1 < effTrs.length := heff_len ▸ idx.2
        have hopt : (effectiveSplits label splits)[idx.1]? =
            (effTrs.map toGroupSplit)[idx.1]? :=
          congrArg (fun l => l[idx.1]?) (effectiveSplits_map_toGroupSplit label grp.transfers)
        rw [List.getElem?_eq_getElem idx.2,
            List.getElem?_eq_getElem (by rw [List.length_map]; exact hidx),
            Option.some.injEq, List.getElem_map] at hopt
        rw [hopt]
        exact le_rfl }

/-! ### 5. Theorem 2.1: Cubic Deterministic Lower Bound (`cubic_lower_bound_proof`) -/

/-- **Theorem 2.1** (Section 2, pp. 1, 6):
For every `n ≥ 10`, every correct deterministic Robertson–Webb protocol `P` for `n` buyers uses
strictly more than `⌊n / 10⌋^3 / 2` queries on some input profile and reachable halting transcript. -/
theorem cubic_lower_bound_proof {n : ℕ} (hn : 10 ≤ n) (P : RWProtocol n)
    (hP : IsCorrectProtocol P) :
    ∃ (V : Fin n → CakeValuation) (rs : List ℝ) (alloc : Fin n → Set ℝ),
      IsReachableTranscript P V rs ∧
      P.step rs = .done alloc ∧
      (((n / 10 : ℕ) : ℝ) ^ 3) / 2 < (rs.length : ℝ) := by
  rcases protocol_padded_run_dichotomy hn hP with
    ⟨V, rs, alloc, hrs, hdone, _hcef, hgt⟩ |
    ⟨stF, rs, A, hstF, _hscF, _hlen_le, hgroups_len, _hunsel_card, _hunif_card, _h6k,
     _hunif, _htr_bounds, _hlast_empty, hrs, hdone, hcef, hqpts, _hmem_grid⟩
  · exact ⟨V, rs, alloc, hrs, hdone, hgt⟩
  · exfalso
    let label := globalLabel stF A
    let sys := mkGlobalTransferSystem hstF label
    let alloc :=
      mkSignedGroupAllocation hn hP hstF hgroups_len hrs hdone hcef hqpts
    have hU_eq : alloc.U = stF.uniformBuyers := rfl
    have hU_len : ∀ u ∈ stF.uniformBuyers, volume.real (A u) = alloc.L :=
      fun u hu => alloc.U_pieceLen u hu
    refine section_2_4_contradiction hn sys alloc
      stF.blockGrid (fun i => gridShortfalls n (stF.blockGrid i))
      hstF.blockGrid_zero
      (fun g hg => hU_eq ▸ mkGroupGridWitness hP hstF hgroups_len hrs hdone hcef hqpts hU_len hg)
      ?_ ?_
    · intro i _hi1 _hik S
      have hlen_eq : (sortedGridPts (stF.blockGrid i)).length - 1 =
          numCells (stF.blockGrid i) := by
        rw [sortedGridPts_length]
        rfl
      let e : Fin ((sortedGridPts (stF.blockGrid i)).length - 1) ≃
          Fin (numCells (stF.blockGrid i)) := finCongr hlen_eq
      have hsum_eq :
          (∑ j ∈ S,
            ((sortedGridPts (stF.blockGrid i))[j.1 + 1]'(by omega) -
             (sortedGridPts (stF.blockGrid i))[j.1]'(by omega))) =
          ∑ r ∈ S.map e.toEmbedding, cellLen (stF.blockGrid i) r := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        rfl
      rw [hsum_eq]
      exact mul_sub_one_mem_gridShortfalls n (sum_cellLen_mem_gridLengths _ _)
    · intro i _hi1 _hik t ht htime
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ
      have hf := findTransferByTime?_apply hstF ⟨idx, hidx⟩
      have hs := hstF.transfers_spec idx hidx
      dsimp only [sys, mkGlobalTransferSystem, toGlobalTransfer] at htime ⊢
      rw [hf]
      dsimp only []
      rw [hs.2.2.2.2.2.2.2.2.2.2.1]
      exact gridShortfalls_mono n (hs.2.2.2.2.2.2.2.2.2.1 i htime)

end

end LeanCubic.LowerBound
