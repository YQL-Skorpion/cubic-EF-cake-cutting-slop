import CakeCutting.WIP.DetLB.GridReading
import CakeCutting.ShortfallDigit
import CakeCutting.LowerBoundChain

/-!
# Reading one digit in two ways (paper: §"Reading one digit in two ways")

* `Final.listing` — list the effective transfers by increasing position and stop at the first
  one whose group already occurred: transfers `τp`, `τq` of a group `i` at positions `p < q`, and
  every group has at most one effective transfer below `q`.
* `Final.exists_unused` — an unused position `f ∈ (p,q)` of group `i+1` (pigeonhole).
* `Final.grid_side` — Lemma `detlb:grid-digit` (before the final arithmetic): `L` is within
  `Q · 2 D B^{-f} / η` of a length of a union of cells of `P_i`.
* `Final.err_bound`, `Final.pair_facts` — eq. `detlb:one-large-transfer` and the pair analysis
  of Lemma `detlb:shortfall-digit` via `ShortfallDigit.PairData`.
* `Final.contra` — the contradiction (proof of Theorem `detlb:main`), via
  `LowerBoundChain.full_chain`.
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset Classical

namespace Par

variable {pr : Par} {n : ℕ} {F : St n} {A : Allocation n}

lemma TrOK.grpPos {τ : Tr} (h : pr.TrOK τ) : pr.GrpPos τ.grp τ.pos := h.2.2.2.2.2.2.2.1.1

lemma TrOK.coef {τ : Tr} (h : pr.TrOK τ) : pr.GoodCoef τ.pset τ.pos τ.coef :=
  h.2.2.2.2.2.2.2.2.2

/-- The listing of effective transfers by position. -/
theorem Final.listing (hF : pr.Final F A) :
    ∃ τp ∈ F.log, ∃ τq ∈ F.log, Eff A F τp ∧ Eff A F τq ∧ τp.grp = τq.grp ∧ τp.pos < τq.pos ∧
      ∀ τ ∈ F.log, ∀ τ' ∈ F.log, Eff A F τ → Eff A F τ' → τ.grp = τ'.grp →
        τ.pos < τq.pos → τ'.pos < τq.pos → τ = τ' := by
  let Rep : Tr → Prop := fun τ => τ ∈ F.log ∧ Eff A F τ ∧
    ∃ τ' ∈ F.log, Eff A F τ' ∧ τ'.grp = τ.grp ∧ τ'.pos < τ.pos
  have hex : ∃ q, ∃ τ, Rep τ ∧ τ.pos = q := by
    obtain ⟨τ1, h1, τ2, h2, e1, e2, hlt⟩ := hF.two_eff
    obtain ⟨h1, g1⟩ := mem_glog.mp h1
    obtain ⟨h2, g2⟩ := mem_glog.mp h2
    exact ⟨_, τ2, ⟨h2, e2, τ1, h1, e1, g1.trans g2.symm, hlt⟩, rfl⟩
  obtain ⟨τq, hRep, hqpos⟩ := Nat.find_spec hex
  have hmin : ∀ τ, Rep τ → Nat.find hex ≤ τ.pos := fun τ h => Nat.find_min' hex ⟨τ, h, rfl⟩
  obtain ⟨hq, effq, τp, hp, effp, hgrp, hlt⟩ := hRep
  refine ⟨τp, hp, τq, hq, effp, effq, hgrp, hlt, ?_⟩
  intro τ hτ τ' hτ' e e' hg h h'
  rw [hqpos] at h h'
  rcases lt_trichotomy τ.pos τ'.pos with hl | hl | hl
  · exact absurd (hmin τ' ⟨hτ', e', τ, hτ, e, hg, hl⟩) (by omega)
  · exact hF.pos_inj hτ hτ' hl
  · exact absurd (hmin τ ⟨hτ, e, τ', hτ', e', hg.symm, hl⟩) (by omega)

lemma Final.card_used (hF : pr.Final F A) : (used F).card ≤ pr.Q := by
  unfold used
  calc _ ≤ (F.log.map Tr.pos).length := List.toFinset_card_le _
    _ = F.log.length := List.length_map _
    _ ≤ pr.Q := hF.log_length

/-- An unused position of group `i+1` strictly between `p` and `q`. -/
theorem Final.exists_unused (hF : pr.Final F A) {τp τq : Tr} (hp : τp ∈ F.log) (hq : τq ∈ F.log)
    (hgrp : τp.grp = τq.grp) (hlt : τp.pos < τq.pos) (hik : τq.grp < pr.k) :
    ∃ f, τp.pos < f ∧ f < τq.pos ∧ pr.GrpPos (τq.grp + 1) f ∧ f ∉ used F := by
  set i := τq.grp
  set m := (pr.Q + 2) ^ (pr.k - (i + 1))
  have hM : (pr.Q + 2) ^ (pr.k - i) = (pr.Q + 2) * m := by
    rw [show pr.k - i = (pr.k - (i + 1)) + 1 by omega, pow_succ, mul_comm]
  have hpd : (pr.Q + 2) * m ∣ τp.pos := by
    rw [← hM, ← hgrp]; exact (hF.inv.log_ok τp hp).grpPos.2
  have hqd : (pr.Q + 2) * m ∣ τq.pos := by rw [← hM]; exact (hF.inv.log_ok τq hq).grpPos.2
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  have hgap : (pr.Q + 2) * m ≤ τq.pos - τp.pos :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub hqd hpd)
  set C := (Icc 1 (pr.Q + 1)).image (fun j => τp.pos + j * m)
  have hC : C.card = pr.Q + 1 := by
    rw [card_image_of_injective _ (fun j j' h =>
      Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h))]
    simp
  obtain ⟨f, hfC, hfu⟩ : ∃ f ∈ C, f ∉ used F := by
    by_contra h; push Not at h
    have := card_le_card (show C ⊆ used F from h)
    have := hF.card_used
    omega
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hfC
  obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
  have h1 : 1 * m ≤ j * m := Nat.mul_le_mul_right m hj1
  have h2 : j * m ≤ (pr.Q + 1) * m := Nat.mul_le_mul_right m hj2
  have h3 : (pr.Q + 1) * m + m = (pr.Q + 2) * m := by ring
  refine ⟨_, by omega, by omega, ⟨by omega, ?_⟩, hfu⟩
  exact Nat.dvd_add (dvd_trans (dvd_mul_left m _) hpd) (dvd_mul_left m j)

/-- Lemma `detlb:grid-digit`, grid part. -/
theorem Final.grid_side (hF : pr.Final F A) {L : ℝ} (hL : ∀ a, Unif F a → A.len a = L)
    {τq : Tr} (hq : τq ∈ F.log)
    (huniq : ∀ τ ∈ F.log, ∀ τ' ∈ F.log, Eff A F τ → Eff A F τ' → τ.grp = τ'.grp →
        τ.pos < τq.pos → τ'.pos < τq.pos → τ = τ')
    (hik : τq.grp < pr.k) {f : ℕ} (hfq : f < τq.pos) (hfpos : pr.GrpPos (τq.grp + 1) f)
    (hfu : f ∉ used F) :
    ∃ X ⊆ PsetOf F.pub τq.grp ×ˢ PsetOf F.pub τq.grp,
      |L - ∑ x ∈ X, (x.2 - x.1)| ≤ pr.Q * (2 * pr.D * pr.unit f / pr.η) := by
  have hg := hF.good
  have hz : 0 ≤ 2 * pr.D * pr.unit f / pr.η := by
    have := unit_pos hg f; have := hg.hη0; positivity
  have := hF.old_grid (g := τq.grp + 1) (by omega) (by omega) hL hz
    (if h : ∃ τ ∈ glog F (τq.grp + 1), Eff A F τ ∧ τ.pos < τq.pos then some (Classical.choose h)
      else none)
    (fun τ hτ he hne => by
      obtain ⟨hτlog, hτg⟩ := mem_glog.mp hτ
      rcases lt_trichotomy τ.pos τq.pos with h | h | h
      · exfalso; apply hne
        have hex : ∃ τ ∈ glog F (τq.grp + 1), Eff A F τ ∧ τ.pos < τq.pos := ⟨τ, hτ, he, h⟩
        rw [dite_eq_left hex]
        obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex
        obtain ⟨h1, h1g⟩ := mem_glog.mp h1
        rw [huniq τ hτlog _ h1 he h2 (hτg.trans h1g.symm) h h3]
      · have := hF.pos_inj hτlog hq h
        rw [this] at hτg; omega
      · obtain ⟨-, -, -, -, hs0, -, hj2, -, hmin, -⟩ := hF.inv.log_ok τ hτlog
        have hus : f ∉ τ.usedAt := fun h' => hfu (hF.inv.log_used τ hτlog h')
        have key := hmin f (by omega) (by rw [hτg]; exact hfpos) hus
        have hη5 := hg.η5
        have hη0 := hg.hη0
        rw [le_div_iff₀ hη0]
        have e1 : jlen τ * pr.η ≤ (1 + pr.η) * τ.s * pr.η := mul_le_mul_of_nonneg_right hj2 hη0.le
        have e2 : (1 + pr.η) * τ.s * pr.η ≤ 2 * (pr.η * τ.s) := by
          have h0 : 0 ≤ (1 - pr.η) * (τ.s * pr.η) := mul_nonneg (by linarith) (by positivity)
          linarith
        linarith)
  simpa using this

/-! ### The shortfall side (Lemma `detlb:shortfall-digit`) -/

/-- At most one effective transfer per group below position `q`. -/
def UniqBelow (A : Allocation n) (F : St n) (q : ℕ) : Prop :=
  ∀ τ ∈ F.log, ∀ τ' ∈ F.log, Eff A F τ → Eff A F τ' → τ.grp = τ'.grp →
    τ.pos < q → τ'.pos < q → τ = τ'

/-- `χ_τ(c)` as an integer. -/
noncomputable def chiZ (A : Allocation n) (F : St n) (c : Option (Fin n)) (τ : Tr) : ℤ :=
  (if glab A F τ.grp (dst τ) = c then 1 else 0) - (if glab A F τ.grp τ.src = c then 1 else 0)

lemma chiZ_cast (c : Option (Fin n)) (τ : Tr) : (chiZ A F c τ : ℝ) = chi A F c τ := by
  unfold chiZ chi ind; push_cast; split_ifs <;> simp

/-- The effective transfer `τ_g` of group `g` at a position `≤ p` (if any). -/
noncomputable def tg (A : Allocation n) (F : St n) (p g : ℕ) : Option Tr :=
  if h : ∃ τ ∈ glog F g, Eff A F τ ∧ τ.pos ≤ p then some (Classical.choose h) else none

lemma tg_spec {p g : ℕ} {τ : Tr} (h : tg A F p g = some τ) :
    τ ∈ glog F g ∧ Eff A F τ ∧ τ.pos ≤ p := by
  unfold tg at h
  split_ifs at h with hex
  · cases h; exact Classical.choose_spec hex

lemma tg_eq {p q : ℕ} (hU : UniqBelow A F q) (hpq : p < q) {g : ℕ} {τ : Tr} (hτ : τ ∈ glog F g)
    (he : Eff A F τ) (hp : τ.pos ≤ p) : tg A F p g = some τ := by
  have hex : ∃ τ ∈ glog F g, Eff A F τ ∧ τ.pos ≤ p := ⟨τ, hτ, he, hp⟩
  unfold tg; rw [dite_eq_left hex]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex
  congr 1
  obtain ⟨h1, g1⟩ := mem_glog.mp h1
  obtain ⟨hτl, gτ⟩ := mem_glog.mp hτ
  exact hU _ h1 _ hτl h2 he (g1.trans gτ.symm) (by omega) (by omega)

/-- `μ_g`: the amount of `τ_g` (or `0`). -/
noncomputable def mu (pr : Par) (A : Allocation n) (F : St n) (p g : ℕ) : ℝ :=
  (tg A F p g).elim 0 pr.h

/-- `χ_{τ_g}(c)` (or `0`). -/
noncomputable def chiG (A : Allocation n) (F : St n) (p g : ℕ) (c : Option (Fin n)) : ℤ :=
  (tg A F p g).elim 0 (chiZ A F c)

lemma chiG_pos {p g : ℕ} {c : Option (Fin n)} (h : 0 < chiG A F p g c) :
    ∃ τ, tg A F p g = some τ ∧ glab A F τ.grp (dst τ) = c := by
  unfold chiG at h
  cases ht : tg A F p g with
  | none => rw [ht] at h; simp at h
  | some τ =>
    rw [ht] at h; simp only [Option.elim, chiZ] at h
    refine ⟨τ, rfl, ?_⟩
    by_contra hc; rw [ite_eq_right hc] at h; split_ifs at h <;> omega

lemma chiG_neg {p g : ℕ} {c : Option (Fin n)} (h : chiG A F p g c < 0) :
    ∃ τ, tg A F p g = some τ ∧ glab A F τ.grp τ.src = c := by
  unfold chiG at h
  cases ht : tg A F p g with
  | none => rw [ht] at h; simp at h
  | some τ =>
    rw [ht] at h; simp only [Option.elim, chiZ] at h
    refine ⟨τ, rfl, ?_⟩
    by_contra hc; rw [ite_eq_right hc] at h; split_ifs at h <;> omega

lemma chiG_cases (p g : ℕ) (c : Option (Fin n)) :
    chiG A F p g c = -1 ∨ chiG A F p g c = 0 ∨ chiG A F p g c = 1 := by
  unfold chiG
  cases tg A F p g with
  | none => simp
  | some τ => simp only [Option.elim, chiZ]; split_ifs <;> simp

lemma h_nonneg (hg : pr.Good) (τ : Tr) : 0 ≤ pr.h τ := by
  unfold h; have := unit_pos hg τ.pos; positivity

lemma unit_anti (hg : pr.Good) {a b : ℕ} (hab : a ≤ b) : pr.unit b ≤ pr.unit a := by
  unfold unit
  have : (1 : ℝ) ≤ pr.B := by have := hg.B2; exact_mod_cast (by omega : 1 ≤ pr.B)
  exact zpow_le_zpow_right₀ this (by omega)

lemma Final.mu_nonneg (hF : pr.Final F A) (p g : ℕ) : 0 ≤ pr.mu A F p g := by
  unfold mu
  cases tg A F p g with
  | none => simp
  | some τ => exact h_nonneg hF.good τ

lemma Final.mu_ge (hF : pr.Final F A) {p g : ℕ} (hpos : 0 < pr.mu A F p g) :
    pr.unit p ≤ pr.mu A F p g := by
  unfold mu at hpos ⊢
  cases ht : tg A F p g with
  | none => rw [ht] at hpos; simp at hpos
  | some τ =>
    simp only [Option.elim]
    obtain ⟨hτ, -, hp⟩ := tg_spec ht
    have hc := (hF.inv.log_ok τ (mem_glog.mp hτ).1).coef
    have hc1 : (1 : ℝ) ≤ τ.coef := by exact_mod_cast hc.2.1
    have hu := unit_anti hF.good hp
    have := unit_pos hF.good τ.pos
    unfold h; nlinarith

/-- Geometric tail: transfers at positions `> p` have total amount `≤ D B^{-p}/(B-1)`. -/
theorem Final.tail (hF : pr.Final F A) (p : ℕ) :
    ∑ τ ∈ F.log.toFinset.filter (fun τ => p < τ.pos), pr.h τ ≤
      pr.D * pr.unit p / (pr.B - 1) := by
  have hg := hF.good
  set T := F.log.toFinset.filter (fun τ => p < τ.pos)
  have hT : ∀ τ ∈ T, τ ∈ F.log ∧ p < τ.pos := fun τ hτ => by
    simpa [T] using hτ
  have hB1 : (1 : ℝ) < pr.B := by have := hg.B2; exact_mod_cast (by omega : 1 < pr.B)
  have h1 : ∑ τ ∈ T, pr.h τ ≤ ∑ τ ∈ T, (pr.D : ℝ) * pr.unit τ.pos := by
    apply sum_le_sum; intro τ hτ
    have hc := (hF.inv.log_ok τ (hT τ hτ).1).coef
    unfold h; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc.2.2.1) (unit_pos hg _).le
  have h2 : ∑ τ ∈ T, (pr.D : ℝ) * pr.unit τ.pos =
      ∑ j ∈ T.image Tr.pos, (pr.D : ℝ) * pr.unit j := by
    rw [sum_image (fun τ hτ τ' hτ' h => hF.pos_inj (hT τ hτ).1 (hT τ' hτ').1 h)]
  set N := (T.image Tr.pos).sup id
  have h3 : T.image Tr.pos ⊆ Icc (p + 1) (p + N) := by
    intro j hj
    have hjN : j ≤ N := le_sup (f := id) hj
    obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨(hT τ hτ).2, by omega⟩
  have h4 : ∑ j ∈ T.image Tr.pos, (pr.D : ℝ) * pr.unit j ≤
      ∑ j ∈ Icc (p + 1) (p + N), (pr.D : ℝ) * pr.unit j :=
    sum_le_sum_of_subset_of_nonneg h3 (fun j _ _ => by have := unit_pos hg j; positivity)
  have h5 := LowerBoundDet.geom_tail hB1 (by positivity : (0 : ℝ) ≤ pr.D) p N
  unfold unit at h1 h2 h4 ⊢
  linarith

/-- Eq. `detlb:one-large-transfer`: apart from `τ_g`, the transfers of group `g` contribute at
most `t = D B^{-p}/(B-1)`. -/
theorem Final.err_bound (hF : pr.Final F A) {p q : ℕ} (hpq : p < q) (hU : UniqBelow A F q)
    (g : ℕ) (c : Option (Fin n)) :
    |((glog F g).map fun τ => pr.h τ * chi A F c τ).sum -
      pr.mu A F p g * (chiG A F p g c : ℝ)| ≤ pr.D * pr.unit p / (pr.B - 1) := by
  have hg := hF.good
  have hnd : (glog F g).Nodup := hF.log_nodup.filter _
  rw [← List.sum_toFinset _ hnd]
  set S := (glog F g).toFinset
  have key : ∀ T ⊆ S, (∀ τ ∈ T, tg A F p g ≠ some τ) →
      |∑ τ ∈ T, pr.h τ * chi A F c τ| ≤ pr.D * pr.unit p / (pr.B - 1) := by
    intro T hTS hTt
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hF.tail p))
    have hb : ∀ τ ∈ T, |pr.h τ * chi A F c τ| ≤ if p < τ.pos then pr.h τ else 0 := by
      intro τ hτ
      have hτg := List.mem_toFinset.mp (hTS hτ)
      have hh0 := h_nonneg hg τ
      by_cases he : Eff A F τ
      · by_cases hp' : τ.pos ≤ p
        · exact absurd (tg_eq hU hpq hτg he hp') (hTt τ hτ)
        · rw [ite_eq_left (by omega), abs_mul, abs_of_nonneg hh0]
          have := abs_chi_le (A := A) (F := F) τ c
          nlinarith
      · rw [chi_of_not_eff he, mul_zero, abs_zero]; split_ifs
        · exact hh0
        · exact le_rfl
    calc ∑ τ ∈ T, |pr.h τ * chi A F c τ| ≤ ∑ τ ∈ T, (if p < τ.pos then pr.h τ else 0) :=
          sum_le_sum hb
      _ = ∑ τ ∈ T.filter (fun τ => p < τ.pos), pr.h τ := (sum_filter _ _).symm
      _ ≤ ∑ τ ∈ F.log.toFinset.filter (fun τ => p < τ.pos), pr.h τ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro τ hτ
            simp only [mem_filter] at hτ ⊢
            exact ⟨List.mem_toFinset.mpr (mem_glog.mp (List.mem_toFinset.mp (hTS hτ.1))).1, hτ.2⟩
          · intro τ _ _; exact h_nonneg hg τ
  cases ht : tg A F p g with
  | none =>
    have e : pr.mu A F p g * (chiG A F p g c : ℝ) = 0 := by simp [mu, ht]
    rw [e, sub_zero]
    exact key S subset_rfl (fun τ _ h => by rw [ht] at h; simp at h)
  | some τ0 =>
    have hmem : τ0 ∈ S := List.mem_toFinset.mpr (tg_spec ht).1
    rw [← add_sum_erase S _ hmem]
    have e : pr.mu A F p g * (chiG A F p g c : ℝ) = pr.h τ0 * chi A F c τ0 := by
      simp only [mu, chiG, ht, Option.elim, chiZ_cast]
    rw [e, add_sub_cancel_left]
    refine key _ (erase_subset _ _) (fun τ hτ h => ?_)
    rw [ht] at h; cases h; simp at hτ

lemma sgn_cases (j : Fin 5) (hj : j.val < 4) : sgn j = 1 ∨ sgn j = -1 := by
  fin_cases j <;> simp [sgn] at hj ⊢

/-- The pair analysis of Lemma `detlb:shortfall-digit` for the agent `mem g j` and her partner,
via `ShortfallDigit.PairData`. -/
theorem Final.pair_facts (hF : pr.Final F A) {L : ℝ} (hL : ∀ a, Unif F a → A.len a = L)
    (hLle : ∀ a, A.len a ≤ L) {p q : ℕ} (hpq : p < q) (hU : UniqBelow A F q) {g : ℕ}
    (hg1 : 1 ≤ g) (hgk : g ≤ pr.k) (j : Fin 5) (hj : j.val < 4) :
    |(L - A.len (F.mem g j)) -
        (if 0 < sgn j * (chiG A F p g (some (F.mem g j)) : ℝ) then pr.mu A F p g else 0)| ≤
      2 * (pr.D * pr.unit p / (pr.B - 1)) ∧
    (0 < pr.mu A F p g → (∀ u ∈ unsel F, ¬ 0 < sgn j * (chiG A F p g (some u) : ℝ)) ∧
      ¬ sgn j * (chiG A F p g (some (F.mem g j)) : ℝ) < 0) := by
  have hg := hF.good
  have hI := hF.inv
  have ha := hF.role_mem' hg1 hgk j
  have hb := hF.role_mem' hg1 hgk (partner j)
  have haR : F.mem g j ∈ Rset F g := by
    simp only [Rset, mem_filter, mem_univ, true_and]; exact Or.inr ⟨j, hj, ha⟩
  have hbR : F.mem g (partner j) ∈ Rset F g := by
    simp only [Rset, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨partner j, partner_lt j hj, hb⟩
  have hab : F.mem g j ≠ F.mem g (partner j) := fun h =>
    partner_ne j hj (hI.mem_inj g hg1 (hF.nsel_le hgk) h).symm
  have hpe : profOf F (F.mem g j) = profOf F (F.mem g (partner j)) :=
    prof_eq_of_role ha hb (sgn_partner j).symm
  have hw := unit_pos hg p
  have hn1 : (1 : ℝ) ≤ pr.n := by
    have := hg.hn; have := hg.k1; exact_mod_cast (by omega : 1 ≤ pr.n)
  have hD1 : (1 : ℝ) ≤ pr.D := by exact_mod_cast hg.D1
  have hBt := hg.hBtail
  have hB0 : 0 < (pr.B : ℝ) - 1 := by nlinarith
  have ht0 : 0 ≤ pr.D * pr.unit p / (pr.B - 1) := by positivity
  have h2t : 2 * (pr.D * pr.unit p / (pr.B - 1)) < pr.unit p := by
    rw [← mul_div_assoc, div_lt_iff₀ hB0]
    have h16 : 2 * (pr.D : ℝ) ≤ 16 * pr.n * pr.D := by nlinarith
    have e1 := mul_le_mul_of_nonneg_left h16 hw.le
    have e2 := mul_lt_mul_of_pos_left hBt hw
    nlinarith
  have hσ := sgn_cases j hj
  have hσabs : |sgn j| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  let S : ShortfallDigit.PairData {x : Fin n // x ∈ Rset F g} :=
    { len := fun r => A.len r.1
      L := L
      U := (unsel F).subtype (· ∈ Rset F g)
      σ := sgn j
      μ := pr.mu A F p g
      t := pr.D * pr.unit p / (pr.B - 1)
      w := pr.unit p
      χ := fun r => chiG A F p g (some r.1)
      e := fun r => A.value (profOf F (F.mem g j)) r.1 -
        (A.len r.1 + sgn j * pr.mu A F p g * (chiG A F p g (some r.1) : ℝ))
      a1 := ⟨F.mem g j, haR⟩
      a2 := ⟨F.mem g (partner j), hbR⟩
      hU := by
        rw [card_subtype, filter_true_of_mem (fun u hu => by
          have : F.role u = none := by simpa [unsel] using hu
          simp [Rset, this])]
        have := hF.card_unsel5; have := hg.k1; omega
      len_U := fun u hu => hL u.1 (Or.inl (by simpa [unsel] using (mem_subtype.mp hu)))
      len_le := fun r => hLle r.1
      hσ := hσ
      hμ0 := hF.mu_nonneg p g
      hμw := hF.mu_ge
      ht := ht0
      h2t := h2t
      hχ := fun r => chiG_cases p g (some r.1)
      χ_card := by
        cases ht : tg A F p g with
        | none =>
          have : univ.filter (fun r : {x : Fin n // x ∈ Rset F g} =>
              chiG A F p g (some r.1) ≠ 0) = ∅ := by
            apply filter_eq_empty_iff.mpr; intro r _; simp [chiG, ht]
          rw [this]; simp
        | some τ =>
          have hsub : univ.filter (fun r : {x : Fin n // x ∈ Rset F g} =>
              chiG A F p g (some r.1) ≠ 0) ⊆
              univ.filter (fun r : {x : Fin n // x ∈ Rset F g} =>
                glab A F τ.grp (dst τ) = some r.1) ∪
              univ.filter (fun r : {x : Fin n // x ∈ Rset F g} =>
                glab A F τ.grp τ.src = some r.1) := by
            intro r hr
            simp only [mem_filter, mem_univ, true_and, mem_union] at hr ⊢
            simp only [chiG, ht, Option.elim, chiZ] at hr
            by_contra hc; push Not at hc
            rw [ite_eq_right hc.1, ite_eq_right hc.2] at hr; exact hr rfl
          have hone : ∀ o : Option (Fin n), (univ.filter (fun r : {x : Fin n // x ∈ Rset F g} =>
              o = some r.1)).card ≤ 1 := by
            intro o; rw [card_le_one]; intro r hr s hs
            simp only [mem_filter, mem_univ, true_and] at hr hs
            exact Subtype.ext (Option.some_injective _ (hr.symm.trans hs))
          exact (card_le_card hsub).trans ((card_union_le _ _).trans
            (by have := hone (glab A F τ.grp (dst τ)); have := hone (glab A F τ.grp τ.src); omega))
      he := fun r => by
        have hv := hF.value_transfer hg1 hgk ha r.2
        have hb' := hF.err_bound hpq hU g (some r.1)
        rw [hv]
        have e : A.len r.1 + sgn j * ((glog F g).map fun τ => pr.h τ * chi A F (some r.1) τ).sum -
            (A.len r.1 + sgn j * pr.mu A F p g * (chiG A F p g (some r.1) : ℝ)) =
            sgn j * (((glog F g).map fun τ => pr.h τ * chi A F (some r.1) τ).sum -
              pr.mu A F p g * (chiG A F p g (some r.1) : ℝ)) := by ring
        rw [e, abs_mul, hσabs, one_mul]; exact hb'
      ne12 := fun h => hab (congrArg Subtype.val h)
      onePos := fun r s hr hs => by
        rcases hσ with h1 | h1 <;> rw [h1] at hr hs
        · have hr' : 0 < chiG A F p g (some r.1) := by
            have : (0:ℝ) < (chiG A F p g (some r.1) : ℝ) := by linarith
            exact_mod_cast this
          have hs' : 0 < chiG A F p g (some s.1) := by
            have : (0:ℝ) < (chiG A F p g (some s.1) : ℝ) := by linarith
            exact_mod_cast this
          obtain ⟨τ, ht, h1⟩ := chiG_pos hr'
          obtain ⟨τ', ht', h2⟩ := chiG_pos hs'
          rw [ht] at ht'; cases ht'
          exact Subtype.ext (Option.some_injective _ (h1.symm.trans h2))
        · have hr' : chiG A F p g (some r.1) < 0 := by
            have : (chiG A F p g (some r.1) : ℝ) < 0 := by linarith
            exact_mod_cast this
          have hs' : chiG A F p g (some s.1) < 0 := by
            have : (chiG A F p g (some s.1) : ℝ) < 0 := by linarith
            exact_mod_cast this
          obtain ⟨τ, ht, h1⟩ := chiG_neg hr'
          obtain ⟨τ', ht', h2⟩ := chiG_neg hs'
          rw [ht] at ht'; cases ht'
          exact Subtype.ext (Option.some_injective _ (h1.symm.trans h2))
      ef1 := fun r => by
        have := hF.ef (F.mem g j) r.1
        simp only; linarith
      ef2 := fun r => by
        have := hF.ef (F.mem g (partner j)) r.1
        rw [← hpe] at this
        simp only; linarith }
  refine ⟨S.shortfall_le.1, fun hμ => ⟨fun u hu => ?_, (S.pair_not_neg hμ).1⟩⟩
  have hu' : F.role u = none := by simpa [unsel] using hu
  have huR : u ∈ Rset F g := by simp [Rset, hu']
  exact S.uniform_not_pos hμ ⟨u, huR⟩ (mem_subtype.mpr hu)

/-! ### The digit of the total shortfall and the contradiction -/

/-- `b_a` of Lemma `detlb:shortfall-digit`: `μ_g` if the paired agent `a` (group `g`) receives
the positive term of `τ_g`, else `0`. -/
noncomputable def bb (pr : Par) (A : Allocation n) (F : St n) (p : ℕ) (a : Fin n) : ℝ :=
  match F.role a with
  | none => 0
  | some (g, j) =>
    if j.val < 4 ∧ 0 < sgn j * (chiG A F p g (some a) : ℝ) then pr.mu A F p g else 0

lemma bb_none {p : ℕ} {a : Fin n} (h : F.role a = none) : pr.bb A F p a = 0 := by
  simp [bb, h]

lemma bb_some {p g : ℕ} {a : Fin n} {j : Fin 5} (h : F.role a = some (g, j)) :
    pr.bb A F p a =
      if j.val < 4 ∧ 0 < sgn j * (chiG A F p g (some a) : ℝ) then pr.mu A F p g else 0 := by
  simp only [bb, h]

lemma ite_pair_le {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
    (h1 : ¬ (P ∧ Q)) (h2 : ¬ (R ∧ S)) :
    (if P then (1 : ℤ) else 0) + (if Q then 1 else 0) + (if R then 1 else 0) +
      (if S then 1 else 0) ≤ 2 := by
  split_ifs <;> simp_all

lemma sgn0 : sgn 0 = 1 := by simp [sgn]
lemma sgn1 : sgn 1 = 1 := by simp [sgn]
lemma sgn2 : sgn 2 = -1 := by simp [sgn]
lemma sgn3 : sgn 3 = -1 := by simp [sgn]

/-- The positive term of `τ_i` goes to one or two paired agents of group `i`; the total of the
`b_a` is `s B^{-p}` with `s ≡ c` or `2c` modulo `B` (Lemma `detlb:shortfall-digit`, last part). -/
theorem Final.digit_sum (hF : pr.Final F A) {L : ℝ} (hL : ∀ a, Unif F a → A.len a = L)
    (hLle : ∀ a, A.len a ≤ L) {τp : Tr} {q : ℕ} (hp : τp ∈ F.log) (effp : Eff A F τp)
    (hlt : τp.pos < q) (hU : UniqBelow A F q) (hi1 : 1 ≤ τp.grp) (hik : τp.grp ≤ pr.k) :
    ∃ s : ℤ, (s % (pr.B : ℤ) = (τp.coef : ℤ) ∨ s % (pr.B : ℤ) = 2 * (τp.coef : ℤ)) ∧
      ∑ a, pr.bb A F τp.pos a = s * pr.unit τp.pos := by
  have hg := hF.good
  have hI := hF.inv
  set p := τp.pos
  set i := τp.grp
  set K := Icc 1 pr.k
  have hKk : ∀ g ∈ K, 1 ≤ g ∧ g ≤ pr.k := fun g hg => mem_Icc.mp hg
  -- (1) reindex over the selected agents
  have hinj : Set.InjOn (fun x : ℕ × Fin 5 => F.mem x.1 x.2) ↑(K ×ˢ (univ : Finset (Fin 5))) := by
    rintro ⟨g, j⟩ hx ⟨g', j'⟩ hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe] at hx hy
    have e1 := hF.role_mem' (hKk g hx.1).1 (hKk g hx.1).2 j
    have e2 := hF.role_mem' (hKk g' hy.1).1 (hKk g' hy.1).2 j'
    simp only at hxy
    rw [hxy, e2] at e1
    simp only [Option.some.injEq, Prod.mk.injEq] at e1
    rw [e1.1, e1.2]
  have h1 : ∑ a, pr.bb A F p a = ∑ g ∈ K, ∑ j : Fin 5, pr.bb A F p (F.mem g j) := by
    rw [← sum_product (f := fun x : ℕ × Fin 5 => pr.bb A F p (F.mem x.1 x.2)),
      ← sum_image hinj]
    symm
    apply sum_subset (subset_univ _)
    intro a _ ha
    cases hr : F.role a with
    | none => exact bb_none hr
    | some x =>
      obtain ⟨g, j⟩ := x
      obtain ⟨hg1, hgn, hm⟩ := (hI.role_mem a g j).mp hr
      exact absurd (mem_image.mpr ⟨(g, j), mem_product.mpr ⟨mem_Icc.mpr ⟨hg1, by
        rw [hF.nsel] at hgn; exact hgn⟩, mem_univ _⟩, hm⟩) ha
  -- (2)-(3) counts
  let cnt : ℕ → ℤ := fun g => ∑ j : Fin 5,
    if j.val < 4 ∧ 0 < sgn j * (chiG A F p g (some (F.mem g j)) : ℝ) then 1 else 0
  have h2 : ∀ g ∈ K, ∑ j : Fin 5, pr.bb A F p (F.mem g j) = (cnt g : ℝ) * pr.mu A F p g := by
    intro g hgK
    simp only [cnt]; push_cast; rw [sum_mul]
    apply sum_congr rfl; intro j _
    rw [bb_some (hF.role_mem' (hKk g hgK).1 (hKk g hgK).2 j)]
    split_ifs <;> simp
  -- (4) amounts as multiples of B^{-p}
  let sZ : ℕ → ℤ := fun g => (tg A F p g).elim 0 (fun τ => (τ.coef : ℤ) * (pr.B : ℤ) ^ (p - τ.pos))
  have hB0 : (0 : ℝ) < pr.B := by have := hg.B2; exact_mod_cast (by omega : 0 < pr.B)
  have h4 : ∀ g, pr.mu A F p g = (sZ g : ℝ) * pr.unit p := by
    intro g
    simp only [mu, sZ]
    cases ht : tg A F p g with
    | none => simp
    | some τ =>
      simp only [Option.elim]
      have hpp := (tg_spec ht).2.2
      unfold h; push_cast
      rw [unit_eq, unit_eq]
      have : (pr.B : ℝ) ^ p = (pr.B : ℝ) ^ (p - τ.pos) * (pr.B : ℝ) ^ τ.pos := by
        rw [← pow_add, Nat.sub_add_cancel hpp]
      rw [this]
      field_simp
  -- (5) the integer `s`
  refine ⟨∑ g ∈ K, cnt g * sZ g, ?_, ?_⟩
  swap
  · rw [h1, sum_congr rfl h2]; push_cast; rw [sum_mul]
    apply sum_congr rfl; intro g _; rw [h4]; ring
  -- (6) the digit
  have hiK : i ∈ K := mem_Icc.mpr ⟨hi1, hik⟩
  have hτpi : τp ∈ glog F i := mem_glog.mpr ⟨hp, rfl⟩
  have htgi : tg A F p i = some τp := tg_eq hU hlt hτpi effp le_rfl
  have hsZi : sZ i = τp.coef := by
    simp only [sZ, htgi, Option.elim]
    rw [show p - τp.pos = 0 from Nat.sub_self _, pow_zero, mul_one]
  have hdvd : ∀ g ∈ K.erase i, (pr.B : ℤ) ∣ cnt g * sZ g := by
    intro g hgK
    obtain ⟨hgi, -⟩ := mem_erase.mp hgK
    apply Dvd.dvd.mul_left
    simp only [sZ]
    cases ht : tg A F p g with
    | none => simp
    | some τ =>
      simp only [Option.elim]
      obtain ⟨hτg, -, hpp⟩ := tg_spec ht
      obtain ⟨hτl, hτgg⟩ := mem_glog.mp hτg
      have hne : τ.pos ≠ p := by
        intro he
        have := hF.pos_inj hτl hp he
        apply hgi; rw [← hτgg, this]
      apply Dvd.dvd.mul_left
      exact dvd_pow_self _ (by omega)
  obtain ⟨m, hm⟩ : (pr.B : ℤ) ∣ ∑ g ∈ K.erase i, cnt g * sZ g := dvd_sum hdvd
  rw [← add_sum_erase K _ hiK, hm, hsZi, Int.add_mul_emod_self_left]
  -- (7) `cnt i ∈ {1, 2}`
  have hcoef := (hI.log_ok τp hp).coef
  have hc1 : 1 ≤ τp.coef := hcoef.2.1
  have hcD : τp.coef ≤ pr.D := hcoef.2.2.1
  have hBD := hg.hB
  have hchi : ∀ c, chiG A F p i c = chiZ A F c τp := fun c => by simp [chiG, htgi]
  have hmem_inj := hI.mem_inj i hi1 (hF.nsel_le hik)
  have hle2 : cnt i ≤ 2 := by
    simp only [cnt]
    rw [Fin.sum_univ_five]
    have t4 : (if (4 : Fin 5).val < 4 ∧ 0 < sgn 4 * (chiG A F p i (some (F.mem i 4)) : ℝ)
        then (1 : ℤ) else 0) = 0 := by simp
    rw [t4]
    have pair01 : ¬ ((0 < sgn 0 * (chiG A F p i (some (F.mem i 0)) : ℝ)) ∧
        (0 < sgn 1 * (chiG A F p i (some (F.mem i 1)) : ℝ))) := by
      rintro ⟨ha, hb⟩
      rw [sgn0, one_mul] at ha; rw [sgn1, one_mul] at hb
      obtain ⟨τ, ht, e1⟩ := chiG_pos (by exact_mod_cast ha)
      obtain ⟨τ', ht', e2⟩ := chiG_pos (by exact_mod_cast hb)
      rw [ht] at ht'; cases ht'
      have := hmem_inj (Option.some_injective _ (e1.symm.trans e2))
      exact absurd this (by decide)
    have pair23 : ¬ ((0 < sgn 2 * (chiG A F p i (some (F.mem i 2)) : ℝ)) ∧
        (0 < sgn 3 * (chiG A F p i (some (F.mem i 3)) : ℝ))) := by
      rintro ⟨ha, hb⟩
      rw [sgn2] at ha; rw [sgn3] at hb
      have ha' : (chiG A F p i (some (F.mem i 2)) : ℝ) < 0 := by linarith
      have hb' : (chiG A F p i (some (F.mem i 3)) : ℝ) < 0 := by linarith
      obtain ⟨τ, ht, e1⟩ := chiG_neg (by exact_mod_cast ha')
      obtain ⟨τ', ht', e2⟩ := chiG_neg (by exact_mod_cast hb')
      rw [ht] at ht'; cases ht'
      have := hmem_inj (Option.some_injective _ (e1.symm.trans e2))
      exact absurd this (by decide)
    have v0 : (0 : Fin 5).val < 4 := by decide
    have v1 : (1 : Fin 5).val < 4 := by decide
    have v2 : (2 : Fin 5).val < 4 := by decide
    have v3 : (3 : Fin 5).val < 4 := by decide
    simp only [v0, v1, v2, v3, true_and, add_zero]
    exact ite_pair_le pair01 pair23
  have hge1 : 1 ≤ cnt i := by
    have hμ : 0 < pr.mu A F p i := by
      simp only [mu, htgi, Option.elim]
      unfold h; have := unit_pos hg τp.pos
      have : (1 : ℝ) ≤ τp.coef := by exact_mod_cast hc1
      positivity
    have hpf : ∀ j : Fin 5, j.val < 4 → _ := fun j hj =>
      (hF.pair_facts hL hLle hlt hU hi1 hik j hj).2 hμ
    obtain ⟨j', hj', hpos⟩ : ∃ j' : Fin 5, j'.val < 4 ∧
        0 < sgn j' * (chiG A F p i (some (F.mem i j')) : ℝ) := by
      have heff : glab A F i (dst τp) ≠ glab A F i τp.src := effp
      cases hd : glab A F i (dst τp) with
      | some r =>
        have hrR := (lab_mem A hd).1
        have hs : glab A F i τp.src ≠ some r := fun h => heff (hd.trans h.symm)
        have hχ : chiG A F p i (some r) = 1 := by
          rw [hchi]; unfold chiZ; rw [ite_eq_left hd, ite_eq_right hs]; norm_num
        simp only [Rset, mem_filter, mem_univ, true_and] at hrR
        rcases hrR with hr | ⟨j', hj', hr⟩
        · exfalso
          apply (hpf 0 (by decide)).1 r (by simp [unsel, hr])
          rw [hχ, sgn0]; norm_num
        · have hrm := ((hI.role_mem r i j').mp hr).2.2
          rw [← hrm] at hχ
          rcases sgn_cases j' hj' with hs1 | hs1
          · exact ⟨j', hj', by rw [hχ, hs1]; norm_num⟩
          · exfalso
            apply (hpf j' hj').2
            rw [hχ, hs1]; norm_num
      | none =>
        obtain ⟨r, hsr⟩ : ∃ r, glab A F i τp.src = some r := by
          cases hs : glab A F i τp.src with
          | none => rw [hd, hs] at heff; exact absurd rfl heff
          | some r => exact ⟨r, rfl⟩
        have hrR := (lab_mem A hsr).1
        have hχ : chiG A F p i (some r) = -1 := by
          rw [hchi]; unfold chiZ; rw [hd, ite_eq_left hsr]; simp
        simp only [Rset, mem_filter, mem_univ, true_and] at hrR
        rcases hrR with hr | ⟨j', hj', hr⟩
        · exfalso
          apply (hpf 2 (by decide)).1 r (by simp [unsel, hr])
          rw [hχ, sgn2]; norm_num
        · have hrm := ((hI.role_mem r i j').mp hr).2.2
          rw [← hrm] at hχ
          rcases sgn_cases j' hj' with hs1 | hs1
          · exfalso
            apply (hpf j' hj').2
            rw [hχ, hs1]; norm_num
          · exact ⟨j', hj', by rw [hχ, hs1]; norm_num⟩
    simp only [cnt]
    refine le_trans ?_ (single_le_sum (f := fun j : Fin 5 =>
      if j.val < 4 ∧ 0 < sgn j * (chiG A F p i (some (F.mem i j)) : ℝ) then (1 : ℤ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (mem_univ j'))
    simp only [hj', hpos, and_self, ite_true]; exact le_rfl
  have hcB : 2 * (τp.coef : ℤ) < pr.B := by exact_mod_cast (by omega : 2 * τp.coef < pr.B)
  have hc0 : (0 : ℤ) ≤ τp.coef := by positivity
  rcases (show cnt i = 1 ∨ cnt i = 2 by omega) with h | h <;> rw [h]
  · left; rw [one_mul]; exact Int.emod_eq_of_lt hc0 (by omega)
  · right; exact Int.emod_eq_of_lt (by omega) hcB

/-- The two readings of digit `p` of `nL - 1` contradict each other (proof of Theorem
`detlb:main`): no protocol output in the final situation is envy-free. -/
theorem Final.contra (hF : pr.Final F A) : False := by
  have hg := hF.good
  have hI := hF.inv
  obtain ⟨L, hL, hLle, -, -⟩ := hF.exists_L
  obtain ⟨τp, hp, τq, hq, effp, -, hgrp, hlt, hU⟩ := hF.listing
  have hik : τq.grp < pr.k := (hI.log_grp τq hq).2.2
  have hi1 : 1 ≤ τq.grp := (hI.log_grp τq hq).1
  obtain ⟨f, hpf, hfq, hfpos, hfu⟩ := hF.exists_unused hp hq hgrp hlt hik
  obtain ⟨X0, hX0, hX0L⟩ := hF.grid_side hL hq hU hik hfq hfpos hfu
  obtain ⟨s, hs, hSs⟩ := hF.digit_sum hL hLle hp effp hlt hU (by rw [hgrp]; exact hi1)
    (by rw [hgrp]; omega)
  set p := τp.pos
  set t := pr.D * pr.unit p / (pr.B - 1)
  have ht0 : 0 ≤ t := by
    have := unit_pos hg p
    have hBt := hg.hBtail
    have : (0 : ℝ) ≤ 16 * pr.n * pr.D := by positivity
    have : 0 < (pr.B : ℝ) - 1 := by linarith
    positivity
  -- per-agent shortfall bounds
  have hbb : ∀ a, |(L - A.len a) - pr.bb A F p a| ≤ 2 * t := by
    intro a
    cases hr : F.role a with
    | none =>
      rw [bb_none hr, hL a (Or.inl hr)]; simp; positivity
    | some x =>
      obtain ⟨g, j⟩ := x
      obtain ⟨hg1, hgn, hmem⟩ := (hI.role_mem a g j).mp hr
      rw [hF.nsel] at hgn
      rw [bb_some hr]
      by_cases hj : j.val < 4
      · subst hmem
        have := (hF.pair_facts hL hLle hlt hU hg1 hgn j hj).1
        simp only [hj, true_and]; exact this
      · have hj4 : j = 4 := by ext; simp; omega
        subst hj4
        rw [ite_eq_right (by simp), hL a (Or.inr ⟨g, hr⟩)]; simp; positivity
  have hsum := ShortfallDigit.PairData.sum_shortfall A.len (pr.bb A F p) L t hbb
  have hn' : ((Fintype.card (Fin n) : ℕ) : ℝ) = pr.n := by
    rw [Fintype.card_fin]; exact_mod_cast hF.hN
  have hX : ∑ a, (L - A.len a) = pr.n * L - 1 := by
    rw [sum_sub_distrib, sum_len, sum_const, card_univ, nsmul_eq_mul, hn']
  rw [hX, hn', hSs] at hsum
  -- the grid reading
  have hcoef := (hI.log_ok τp hp).coef
  have hpset : τp.pset = PsetOf F.pub τq.grp := by rw [hI.log_pset τp hp, hgrp]
  rw [hpset] at hcoef
  have hB0 : (0 : ℝ) < pr.B := by have := hg.B2; exact_mod_cast (by omega : 0 < pr.B)
  have hη0 := hg.hη0
  have hunit : pr.unit f ≤ pr.unit p / pr.B := by
    have h1 := unit_anti hg (show p + 1 ≤ f by omega)
    have h2 : pr.unit (p + 1) = pr.unit p / pr.B := by
      rw [unit_eq, unit_eq, pow_succ]; field_simp
    linarith
  have hLℓ : |L - ∑ x ∈ X0, (x.2 - x.1)| ≤
      pr.Q * (2 * pr.D * pr.unit p / (pr.η * pr.B)) := by
    refine hX0L.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [show 2 * (pr.D : ℝ) * pr.unit p / (pr.η * pr.B) = 2 * pr.D * (pr.unit p / pr.B) / pr.η by
      field_simp]
    apply div_le_div_of_nonneg_right _ hη0.le
    exact mul_le_mul_of_nonneg_left hunit (by positivity)
  have hn1 : 1 ≤ pr.n := by have := hg.hn; have := hg.k1; omega
  have hQ1 : 1 ≤ pr.Q := by rw [hg.hQ]; exact Nat.one_le_pow _ _ hg.k1
  have hη1 : pr.η ≤ 1 := by
    have := hg.hηQ
    have : (1 : ℝ) ≤ 4 ^ (pr.Q + 2) := one_le_pow₀ (by norm_num)
    nlinarith
  exact LowerBoundChain.full_chain pr.B p τp.coef pr.n pr.Q pr.D pr.η hn1 hQ1
    (by exact_mod_cast hg.D1) hη0 hη1 hg.hBbig hg.hBtail (pr.unit p) rfl hcoef.1 hcoef.2.1
    (by have := hcoef.2.2.1; have := hg.hB; omega) (pr.Pred (PsetOf F.pub τq.grp)) hcoef.2.2.2
    (pr.n * L - 1) s t le_rfl hs hsum (pr.n * ∑ x ∈ X0, (x.2 - x.1) - 1) L
    (∑ x ∈ X0, (x.2 - x.1)) (mem_image.mpr ⟨X0, mem_powerset.mpr hX0, rfl⟩) rfl rfl hLℓ

end Par

end CakeCutting.DetLB
