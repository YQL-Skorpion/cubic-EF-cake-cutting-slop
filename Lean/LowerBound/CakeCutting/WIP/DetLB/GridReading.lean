import CakeCutting.WIP.DetLB.Labels

/-!
# An old grid nearly predicts `L` (paper: Lemma `detlb:old-grid-length`)

* `Eff` — effective transfers (the final labels of their two cells differ).
* `Final.old_grid` — if all but at most one (`τe`) effective transfers of group `g` have
  `|J| ≤ z`, then `L` is within `Q z` of the length of a union of cells of `P_{g-1}` (stated with
  `X ⊆ P_{g-1} × P_{g-1}`, matching `Par.Pred`).  Proof: colors of initial cells with an endpoint
  outside `P_{g-1}` (at most `2k`, by `gp_new`) and the two colors of `τe` are bad; some unselected
  agent's color is not bad; follow its length along the chain (`lenC_chain`).
* `Final.two_eff` — group 1 has two effective transfers (paper: "Group 1 has two effective
  transfers"), since `L ∈ (0,1)` is not an integer.
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset Classical

lemma list_abs_sum_le {α : Type*} (l : List α) (f : α → ℝ) (z : ℝ) (h : ∀ x ∈ l, |f x| ≤ z) :
    |(l.map f).sum| ≤ l.length * z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    calc _ ≤ |f a| + |(l.map f).sum| := abs_add_le _ _
      _ ≤ _ := by linarith

lemma GGrid.WF.lo_inj {G : GGrid} (hG : G.WF) {i j : ℕ} (hi : i < G.N) (hj : j < G.N)
    (h : G.lo i = G.lo j) : i = j := by
  by_contra hne
  have := hG.bounds i hi; have := hG.bounds j hj
  rcases hG.disj i hi j hj hne with h' | h' <;> linarith

lemma GGrid.WF.hi_inj {G : GGrid} (hG : G.WF) {i j : ℕ} (hi : i < G.N) (hj : j < G.N)
    (h : G.hi i = G.hi j) : i = j := by
  by_contra hne
  have := hG.bounds i hi; have := hG.bounds j hj
  rcases hG.disj i hi j hj hne with h' | h' <;> linarith

/-- Cells with an endpoint outside `P`: at most two per point of `Y \ P`. -/
lemma card_badCells {G : GGrid} (hG : G.WF) (P Y : Finset ℝ)
    (hY : ∀ i < G.N, G.lo i ∈ Y ∧ G.hi i ∈ Y) :
    ((range G.N).filter (fun i => G.lo i ∉ P ∨ G.hi i ∉ P)).card ≤ 2 * (Y \ P).card := by
  set X := Y \ P
  have hsub : (range G.N).filter (fun i => G.lo i ∉ P ∨ G.hi i ∉ P) ⊆
      X.biUnion (fun x => (range G.N).filter (fun i => G.lo i = x) ∪
        (range G.N).filter (fun i => G.hi i = x)) := by
    intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨hi, hP⟩ := hi
    simp only [mem_biUnion, mem_union, mem_filter, mem_range, X, mem_sdiff]
    rcases hP with h | h
    · exact ⟨G.lo i, ⟨(hY i hi).1, h⟩, Or.inl ⟨hi, rfl⟩⟩
    · exact ⟨G.hi i, ⟨(hY i hi).2, h⟩, Or.inr ⟨hi, rfl⟩⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ x ∈ X, ((range G.N).filter (fun i => G.lo i = x) ∪
          (range G.N).filter (fun i => G.hi i = x)).card := card_biUnion_le
    _ ≤ ∑ _x ∈ X, 2 := by
        apply sum_le_sum; intro x _
        refine (card_union_le _ _).trans ?_
        have h1 : ((range G.N).filter (fun i => G.lo i = x)).card ≤ 1 := by
          rw [card_le_one]; intro i hi j hj
          simp only [mem_filter, mem_range] at hi hj
          exact hG.lo_inj hi.1 hj.1 (hi.2.trans hj.2.symm)
        have h2 : ((range G.N).filter (fun i => G.hi i = x)).card ≤ 1 := by
          rw [card_le_one]; intro i hi j hj
          simp only [mem_filter, mem_range] at hi hj
          exact hG.hi_inj hi.1 hj.1 (hi.2.trans hj.2.symm)
        omega
    _ = 2 * X.card := by rw [sum_const, smul_eq_mul, mul_comm]

namespace Par

variable {pr : Par} {n : ℕ} {F : St n} {A : Allocation n}

/-- An effective transfer: the final labels of its two cells differ. -/
def Eff (A : Allocation n) (F : St n) (τ : Tr) : Prop :=
  glab A F τ.grp (dst τ) ≠ glab A F τ.grp τ.src

lemma chi_of_not_eff {τ : Tr} (h : ¬ Eff A F τ) (c : Option (Fin n)) : chi A F c τ = 0 := by
  unfold Eff at h; push Not at h; unfold chi; rw [h]; ring

lemma abs_chi_le (τ : Tr) (c : Option (Fin n)) : |chi A F c τ| ≤ 1 := by
  unfold chi ind; split_ifs <;> norm_num

lemma mem_glog {g : ℕ} {τ : Tr} : τ ∈ glog F g ↔ τ ∈ F.log ∧ τ.grp = g := by
  unfold glog; simp

lemma Final.log_nodup (hF : pr.Final F A) : F.log.Nodup := List.Nodup.of_map _ hF.inv.log_nodup

lemma Final.pos_inj (hF : pr.Final F A) {τ τ' : Tr} (h : τ ∈ F.log) (h' : τ' ∈ F.log)
    (he : τ.pos = τ'.pos) : τ = τ' := List.inj_on_of_nodup_map hF.inv.log_nodup h h' he

lemma Final.log_length (hF : pr.Final F A) : F.log.length ≤ pr.Q :=
  hF.inv.log_len.trans hF.inv.cnt_le

lemma Final.glog_length (hF : pr.Final F A) (g : ℕ) : (glog F g).length ≤ pr.Q :=
  (List.length_filter_le _ _).trans hF.log_length

lemma Final.jlen_pos (hF : pr.Final F A) {τ : Tr} (hτ : τ ∈ F.log) : 0 < jlen τ := by
  obtain ⟨-, -, -, -, hs0, hj1, -⟩ := hF.inv.log_ok τ hτ
  have := hF.good.η5
  nlinarith

/-- Lemma `detlb:old-grid-length`. -/
theorem Final.old_grid (hF : pr.Final F A) {g : ℕ} (hg1 : 1 ≤ g) (hgk : g ≤ pr.k) {L : ℝ}
    (hL : ∀ a, Unif F a → A.len a = L) {z : ℝ} (hz : 0 ≤ z) (τe : Option Tr)
    (hshort : ∀ τ ∈ glog F g, Eff A F τ → some τ ≠ τe → jlen τ ≤ z) :
    ∃ X ⊆ PsetOf F.pub (g - 1) ×ˢ PsetOf F.pub (g - 1),
      |L - ∑ x ∈ X, (x.2 - x.1)| ≤ pr.Q * z := by
  have hI := hF.inv
  have hgn := hF.nsel_le hgk
  set P := PsetOf F.pub (g - 1)
  set G0 := F.init g
  have hwf0 : G0.WF := hI.init_wf g hg1 hgn
  set BC := (range G0.N).filter (fun i => G0.lo i ∉ P ∨ G0.hi i ∉ P)
  have hBC : BC.card ≤ 2 * pr.k := by
    have h1 : BC.card ≤ 2 * (F.gp g \ P).card := card_badCells hwf0 P (F.gp g) (hI.init_gp g hg1 hgn)
    have h2 : (F.gp g \ P).card ≤ pr.k := hI.gp_new g hg1 hgn
    omega
  obtain ⟨EC, hEC, hECmem⟩ : ∃ EC : Finset (Option (Fin n)), EC.card ≤ 2 ∧
      ∀ τ, τe = some τ → glab A F g (dst τ) ∈ EC ∧ glab A F g τ.src ∈ EC := by
    rcases τe with _ | τ
    · exact ⟨∅, by simp, fun τ h => by simp at h⟩
    · refine ⟨{glab A F g (dst τ), glab A F g τ.src},
        (card_insert_le _ _).trans (by simp), fun τ' h => ?_⟩
      simp only [Option.some.injEq] at h; subst h; simp
  set Bad := BC.image (glab A F g) ∪ EC
  have hBad : Bad.card < (unsel F).card := by
    have h1 : Bad.card ≤ (BC.image (glab A F g)).card + EC.card := card_union_le _ _
    have h2 : (BC.image (glab A F g)).card ≤ BC.card := card_image_le
    have h3 := hF.card_unsel5
    have h4 := hF.good.k1
    omega
  obtain ⟨u, hu, huB⟩ : ∃ u ∈ unsel F, some u ∉ Bad := by
    by_contra h
    push Not at h
    have hs : (unsel F).image some ⊆ Bad := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact h u hu
    have := card_le_card hs
    rw [card_image_of_injective _ (Option.some_injective _)] at this
    omega
  have hu' : F.role u = none := by simpa [unsel] using hu
  have huR : u ∈ Rset F g := by simp [Rset, hu']
  have hLu : A.len u = L := hL u (Or.inl hu')
  have hfin := hF.len_lab hg1 hgk huR
  have hchain := hF.lenC_chain hg1 hgk (some u)
  set S0 := (range G0.N).filter (fun i => glab A F g i = some u)
  have hS0 : ∀ i ∈ S0, i < G0.N := fun i hi => mem_range.mp (mem_filter.mp hi).1
  refine ⟨S0.image (fun i => (G0.lo i, G0.hi i)), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    simp only [S0, mem_filter, mem_range] at hi
    have : i ∉ BC := fun hbc => huB (mem_union_left _ (mem_image.mpr ⟨i, hbc, hi.2⟩))
    simp only [BC, mem_filter, mem_range, not_and, not_or, not_not] at this
    exact mem_product.mpr (this hi.1)
  · rw [sum_image (fun i hi j hj h => hwf0.lo_inj (hS0 i hi) (hS0 j hj) (Prod.ext_iff.mp h).1)]
    have e0 : ∑ i ∈ S0, (G0.hi i - G0.lo i) =
        ∑ i ∈ range G0.N, G0.len i * ind (glab A F g i) (some u) := by
      rw [sum_filter]; apply sum_congr rfl; intro i _; unfold ind GGrid.len; split_ifs <;> ring
    have e1 : L = ∑ i ∈ range (F.grid g).N, (F.grid g).len i * ind (glab A F g i) (some u) := by
      rw [← hLu, hfin]; apply sum_congr rfl; intro i _; unfold ind; split_ifs <;> ring
    simp only
    rw [e0, e1, hchain, add_sub_cancel_left]
    refine (list_abs_sum_le _ _ z (fun τ hτ => ?_)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hF.glog_length g) hz)
    obtain ⟨hτlog, hτg⟩ := mem_glog.mp hτ
    have hjl := hF.jlen_pos hτlog
    rw [abs_mul, abs_of_pos hjl]
    by_cases he : Eff A F τ
    · by_cases hx : some τ = τe
      · obtain ⟨hd, hs⟩ := hECmem τ hx.symm
        have hd' : glab A F g (dst τ) ≠ some u := fun h => huB (mem_union_right _ (h ▸ hd))
        have hs' : glab A F g τ.src ≠ some u := fun h => huB (mem_union_right _ (h ▸ hs))
        have : chi A F (some u) τ = 0 := by
          unfold chi ind; rw [hτg, ite_eq_right hd', ite_eq_right hs']; ring
        rw [this, abs_zero, mul_zero]; exact hz
      · have := abs_chi_le (A := A) (F := F) τ (some u)
        have := hshort τ hτ he hx
        nlinarith
    · rw [chi_of_not_eff he, abs_zero, mul_zero]; exact hz

/-- Group 1 has (at least) two effective transfers. -/
theorem Final.two_eff (hF : pr.Final F A) :
    ∃ τ1 ∈ glog F 1, ∃ τ2 ∈ glog F 1, Eff A F τ1 ∧ Eff A F τ2 ∧ τ1.pos < τ2.pos := by
  by_contra hcon
  push Not at hcon
  obtain ⟨L, hL, -, hL0, hL1⟩ := hF.exists_L
  have hk := hF.good.k1
  have huniq : ∀ τ1 ∈ glog F 1, ∀ τ2 ∈ glog F 1, Eff A F τ1 → Eff A F τ2 → τ1 = τ2 :=
    fun τ1 h1 τ2 h2 e1 e2 => hF.pos_inj (mem_glog.mp h1).1 (mem_glog.mp h2).1
      (le_antisymm (hcon τ2 h2 τ1 h1 e2 e1) (hcon τ1 h1 τ2 h2 e1 e2))
  obtain ⟨X, hX, hXL⟩ := hF.old_grid le_rfl hk hL le_rfl
    (if h : ∃ τ ∈ glog F 1, Eff A F τ then some (Classical.choose h) else none)
    (fun τ hτ he hne => by
      exfalso; apply hne
      have h : ∃ τ ∈ glog F 1, Eff A F τ := ⟨τ, hτ, he⟩
      rw [dite_eq_left h]
      obtain ⟨h1, h2⟩ := Classical.choose_spec h
      rw [huniq τ hτ _ h1 he h2])
  rw [mul_zero] at hXL
  have hLX : L = ∑ x ∈ X, (x.2 - x.1) := by
    have := abs_nonpos_iff.mp hXL; linarith
  have hP0 : PsetOf F.pub (1 - 1) = {0, 1} := by simp [PsetOf, hF.inv.pub0]
  rw [hP0] at hX
  have hint : ∑ x ∈ X, (x.2 - x.1) = ((∑ x ∈ X, (⌊x.2⌋ - ⌊x.1⌋) : ℤ) : ℝ) := by
    push_cast; apply sum_congr rfl; intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp (hX hx)
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  rw [hint] at hLX
  set m : ℤ := ∑ x ∈ X, (⌊x.2⌋ - ⌊x.1⌋)
  have h0 : (0 : ℤ) < m := by exact_mod_cast hLX ▸ hL0
  have h1 : m < 1 := by exact_mod_cast hLX ▸ hL1
  omega

end Par

end CakeCutting.DetLB
