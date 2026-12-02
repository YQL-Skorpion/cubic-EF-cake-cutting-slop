import CakeCutting.WIP.DetLB.Invariants

/-!
# Prefix steps, RW steps and finalization preserve the invariants and the answers

`Ext st st'` — every query point of every agent in `st` is still one in `st'`, with the same value
of the agent's cumulative function (paper: "splits preserve old cumulative values").
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset Classical

namespace Par

variable {pr : Par} {n : ℕ}

/-- Extension of states: query points kept, their values kept. -/
def Ext (st st' : St n) : Prop :=
  ∀ b, ∀ y ∈ st.qp b, y ∈ st'.qp b ∧ agentV st' b y = agentV st b y

lemma Ext.refl (st : St n) : Ext st st := fun _ _ hy => ⟨hy, rfl⟩

lemma Ext.trans {s1 s2 s3 : St n} (h12 : Ext s1 s2) (h23 : Ext s2 s3) : Ext s1 s3 := by
  intro b y hy
  obtain ⟨h1, h2⟩ := h12 b y hy
  obtain ⟨h3, h4⟩ := h23 b y h1
  exact ⟨h3, h4.trans h2⟩

lemma agentV_some {st : St n} {a : Fin n} {g : ℕ} {j : Fin 5} (h : st.role a = some (g, j)) :
    agentV st a = (st.grid g).Vσ (sgn j) := by
  funext x; unfold agentV; rw [h]

lemma agentV_none {st : St n} {a : Fin n} (h : st.role a = none) : agentV st a = clamp01 := by
  funext x; unfold agentV; rw [h]

lemma agentV_splitSt {st : St n} {A : ℝ} {L : ℕ} (hI : pr.InvP st A L) {g : ℕ} {τ : Tr}
    (hτ : pr.SplitOK st g A τ) (hg1 : 1 ≤ g) (hgn : g ≤ st.nsel) :
    ∀ b, ∀ y ∈ st.qp b, agentV (pr.splitSt st τ) b y = agentV st b y := by
  obtain ⟨hgrp, hbef, -, -, hok, -⟩ := hτ
  obtain ⟨hwfb, hsrc, hy1, hy2, -⟩ := hok
  rw [hbef] at hwfb hsrc hy1 hy2
  intro b y hy
  cases hr : st.role b with
  | none => rw [agentV_none hr, agentV_none (by simpa using hr)]
  | some p =>
    obtain ⟨g', j⟩ := p
    rw [agentV_some hr, agentV_some (by simpa using hr)]
    simp only [splitSt_grid, Function.update_apply, hgrp]
    split_ifs with he
    · subst he
      unfold after; rw [hbef]
      exact GGrid.cut_Vσ hwfb hsrc hy1 hy2 _ (hI.qp_gp b g' j hr y hy)
    · rfl

lemma agentV_endBlock {st : St n} {A : ℝ} {L : ℕ} (hI : pr.InvP st A L)
    (hsel : pr.SelOK st (pr.selFun st (st.nsel + 1))) :
    agentV (pr.endBlock st (st.nsel + 1)) = agentV st := by
  funext b x
  set g := st.nsel + 1
  obtain ⟨hG0wf, hG0bal, -, -⟩ := G0_spec hI (pr.selFun st g)
  unfold agentV
  rw [endBlock_role, endBlock_grid]
  simp only
  split_ifs with hj
  · have hnone : st.role b = none := by
      obtain ⟨j0, rfl⟩ := hj
      exact hsel.2.1 j0
    simp only [hnone, Function.update_self]
    unfold GGrid.Vσ; rw [Ψ_of_bal_zero hG0bal]; ring
  · cases hr : st.role b with
    | none => rfl
    | some p =>
      obtain ⟨g', j'⟩ := p
      simp only
      have := ((hI.role_mem b g' j').mp hr).2.1
      rw [Function.update_of_ne (by omega)]

/-- The answer property of a prefix query. -/
def PQAns (st : St n) (a : Fin n) : PQ → ℝ → Prop
  | .ev x, y => y = clamp01 x
  | .inv t, y => agentV st a y = clamp01 t

lemma Pset_card {st : St n} {A : ℝ} {L : ℕ} (hI : pr.InvP st A L) (g : ℕ) :
    (PsetOf st.pub g).card ≤ pr.Q + 2 := by
  unfold PsetOf
  calc _ ≤ (insert 1 (st.pub g).toFinset).card + 1 := card_insert_le _ _
    _ ≤ (st.pub g).toFinset.card + 1 + 1 := by gcongr; exact card_insert_le _ _
    _ ≤ (st.pub g).length + 2 := by have := List.toFinset_card_le (st.pub g); omega
    _ ≤ pr.Q + 2 := by have := hI.pub_len g; have := hI.cnt_le; omega

/-- The part of a prefix step before recording. -/
theorem pre_spec (hg : pr.Good) {st : St n} (hI : pr.Inv st) (hR : pr.RunInv st)
    (hc : st.cnt + 1 ≤ pr.Q) (a : Fin n) (q : PQ) :
    ∃ st1 y, pr.pstep st a q = (pr.maybeEnd (record st1 a y), y) ∧
      pr.InvP st1 (pr.acoef (st.cnt + 1)) (st.cnt + 1) ∧
      st1.cnt = st.cnt ∧ st1.nsel = st.nsel ∧ st1.role = st.role ∧ st1.qp = st.qp ∧
      st1.recent = st.recent ∧
      (∀ b, ∀ z ∈ st.qp b, agentV st1 b z = agentV st b z) ∧
      0 ≤ y ∧ y ≤ 1 ∧ (∀ g j, st1.role a = some (g, j) → (st1.grid g).IsGP y) ∧
      PQAns st1 a q y := by
  have hA := acoef_mono hg (Nat.le_succ st.cnt)
  have hI' : pr.InvP st (pr.acoef (st.cnt + 1)) (st.cnt + 1) := by
    have h := hI
    exact { h with
      ratio := fun g h1 h2 => (hI.ratio g h1 h2).mono hA (hI.wf g h1 h2)
      log_len := by have := hI.log_len; omega }
  cases hr : st.role a with
  | none =>
    refine ⟨st, match q with | .ev x => clamp01 x | .inv τ => clamp01 τ, ?_, hI', rfl, rfl,
      rfl, rfl, rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · cases q <;> simp only [pstep, hr]
    · cases q <;> exact (clamp01_mem _).1
    · cases q <;> exact (clamp01_mem _).2
    · intro g j h; rw [hr] at h; exact absurd h (by simp)
    · cases q with
      | ev x => rfl
      | inv t => simp only [PQAns]; rw [agentV_none hr]; unfold clamp01; simp [max_def, min_def]; split_ifs <;> linarith
  | some p =>
    obtain ⟨g, j⟩ := p
    obtain ⟨hg1, hgn, -⟩ := (hI.role_mem a g j).mp hr
    have hgk : g < pr.k := by
      have h1 := hR.nsel_eq
      have h2 := hg.hQ
      have : st.cnt / pr.k ^ 2 < pr.k := by
        rw [Nat.div_lt_iff_lt_mul (by have := hg.k1; positivity)]
        have : pr.k * pr.k ^ 2 = pr.k ^ 3 := by ring
        omega
      omega
    have hwf := hI.wf g hg1 hgn
    have hrat := hI.ratio g hg1 hgn
    have hA0 := acoef_nonneg hg st.cnt
    have hA4 : pr.acoef st.cnt < 1 / 4 := by have := acoef_lt hg hI.cnt_le; linarith
    have hP := Pset_card hI g
    have e4 : 4 * (pr.acoef st.cnt + pr.η) = pr.acoef (st.cnt + 1) := (acoef_succ _).symm
    have hsplit : ∀ τ, pr.SplitOK st g (pr.acoef st.cnt) τ →
        pr.InvP (pr.splitSt st τ) (pr.acoef (st.cnt + 1)) (st.cnt + 1) := by
      intro τ hτ
      rw [← e4]
      exact splitSt_invP hg hI hA0 hg1 hgn hgk hτ
    have hgrid_some : ∀ (st1 : St n), st1.role = st.role → ∀ g' j',
        st1.role a = some (g', j') → g' = g ∧ j' = j := by
      intro st1 h g' j' h'
      rw [h, hr] at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'
      exact ⟨h'.1.symm, h'.2.symm⟩
    cases q with
    | ev x =>
      obtain ⟨hy, hcase⟩ := groupStep_ev hg st g (sgn j) x hwf hA0 hA4 hrat hP
      set r := pr.groupStep st g (sgn j) (.ev x)
      have hpst : pr.pstep st a (.ev x) = (pr.maybeEnd (record r.1 a r.2), r.2) := by
        simp only [pstep, hr]; rfl
      rcases hcase with ⟨h1, h2⟩ | ⟨τ, h1, hτ, h2⟩
      · refine ⟨r.1, r.2, hpst, by rw [h1]; exact hI', by rw [h1], by rw [h1], by rw [h1],
          by rw [h1], by rw [h1], fun b z hz => by rw [h1], by rw [hy]; exact (clamp01_mem x).1,
          by rw [hy]; exact (clamp01_mem x).2, ?_, hy⟩
        intro g' j' h'
        obtain ⟨rfl, rfl⟩ := hgrid_some r.1 (by rw [h1]) g' j' h'
        rw [h1, hy]; exact h2
      · have hgrp := hτ.1
        refine ⟨r.1, r.2, hpst, by rw [h1]; exact hsplit τ hτ, by rw [h1]; rfl, by rw [h1]; rfl,
          by rw [h1]; rfl, by rw [h1]; rfl, by rw [h1]; rfl,
          fun b z hz => by rw [h1]; exact agentV_splitSt hI hτ hg1 hgn b z hz,
          by rw [hy]; exact (clamp01_mem x).1, by rw [hy]; exact (clamp01_mem x).2, ?_, hy⟩
        intro g' j' h'
        obtain ⟨rfl, rfl⟩ := hgrid_some r.1 (by rw [h1]; rfl) g' j' h'
        rw [h1, hy]; simp only [splitSt_grid]; rw [← hgrp, Function.update_self]; exact h2
    | inv t =>
      obtain ⟨⟨hy0, hy1⟩, hcase⟩ := groupStep_inv hg st g (sgn j) (abs_sgn_le j) t hwf hA0 hA4
        hrat hP
      set r := pr.groupStep st g (sgn j) (.inv t)
      have hpst : pr.pstep st a (.inv t) = (pr.maybeEnd (record r.1 a r.2), r.2) := by
        simp only [pstep, hr]; rfl
      rcases hcase with ⟨h1, h2, h3⟩ | ⟨τ, h1, hτ, hτy, h3⟩
      · refine ⟨r.1, r.2, hpst, by rw [h1]; exact hI', by rw [h1], by rw [h1], by rw [h1],
          by rw [h1], by rw [h1], fun b z hz => by rw [h1], hy0, hy1, ?_, ?_⟩
        · intro g' j' h'
          obtain ⟨rfl, rfl⟩ := hgrid_some r.1 (by rw [h1]) g' j' h'
          rw [h1]; exact h2
        · simp only [PQAns]; rw [h1, agentV_some hr]; exact h3
      · have hgrp := hτ.1
        have hok := hτ.2.2.2.2.1
        have hbef := hτ.2.1
        refine ⟨r.1, r.2, hpst, by rw [h1]; exact hsplit τ hτ, by rw [h1]; rfl, by rw [h1]; rfl,
          by rw [h1]; rfl, by rw [h1]; rfl, by rw [h1]; rfl,
          fun b z hz => by rw [h1]; exact agentV_splitSt hI hτ hg1 hgn b z hz, hy0, hy1, ?_, ?_⟩
        · intro g' j' h'
          obtain ⟨rfl, rfl⟩ := hgrid_some r.1 (by rw [h1]; rfl) g' j' h'
          rw [h1]; simp only [splitSt_grid]; rw [← hgrp, Function.update_self, ← hτy]
          obtain ⟨hwfb, hsrc, hya, hyb, -⟩ := hok
          unfold after
          exact GGrid.cut_GP_new hwfb hsrc hya hyb
        · simp only [PQAns]
          rw [h1, agentV_some (st := pr.splitSt st τ) (by simpa using hr)]
          simp only [splitSt_grid]; rw [← hgrp, Function.update_self]; exact h3

lemma sum_recent_record (st : St n) (a : Fin n) (y : ℝ) :
    ∑ b, ((record st a y).recent b).length = ∑ b, (st.recent b).length + 1 := by
  simp only [record_recent]
  have : (fun b => (Function.update st.recent a (y :: st.recent a) b).length) =
      Function.update (fun b => (st.recent b).length) a ((st.recent a).length + 1) := by
    funext b
    by_cases hb : b = a
    · subst hb; simp
    · simp [Function.update_of_ne hb]
  rw [this, sum_update_of_mem (mem_univ a), ← add_sum_erase _ _ (mem_univ a),
    sdiff_singleton_eq_erase]
  ring

/-- One prefix step. -/
theorem pstep_spec (hg : pr.Good) (hN : n = pr.n) {st : St n} (hI : pr.Inv st)
    (hR : pr.RunInv st) (hc : st.cnt + 1 ≤ pr.Q) (a : Fin n) (q : PQ) :
    pr.Inv (pr.pstep st a q).1 ∧ pr.RunInv (pr.pstep st a q).1 ∧
    (pr.pstep st a q).1.cnt = st.cnt + 1 ∧ Ext st (pr.pstep st a q).1 ∧
    (pr.pstep st a q).2 ∈ (pr.pstep st a q).1.qp a ∧
    0 ≤ (pr.pstep st a q).2 ∧ (pr.pstep st a q).2 ≤ 1 ∧
    PQAns (pr.pstep st a q).1 a q (pr.pstep st a q).2 := by
  obtain ⟨st1, y, he, hI1, hc1, hn1, hr1, hq1, hrec1, hv1, hy0, hy1, hgp, hans⟩ :=
    pre_spec hg hI hR hc a q
  rw [he]
  simp only
  set st2 := record st1 a y with hst2
  have hI2 : pr.InvP st2 (pr.acoef (st.cnt + 1)) (st.cnt + 1) :=
    record_invP hI1 a hy0 hy1 hgp (by rw [hc1]; exact hc)
  have hc2 : st2.cnt = st.cnt + 1 := by rw [hst2, record_cnt, hc1]
  have hI2' : pr.Inv st2 := by unfold Inv; rw [hc2]; exact hI2
  have hsum2 : ∑ b, (st2.recent b).length + st2.nsel * pr.k ^ 2 = st2.cnt := by
    rw [hst2, sum_recent_record, record_nsel, record_cnt, hn1, hc1, hrec1]
    have := hR.recent_sum; omega
  have hExt12 : Ext st st2 := by
    intro b z hz
    refine ⟨?_, ?_⟩
    · rw [hst2, record_qp, hq1]
      by_cases hb : b = a
      · subst hb; rw [Function.update_self]; exact List.mem_cons_of_mem _ hz
      · rw [Function.update_of_ne hb]; exact hz
    · rw [hst2, agentV_record]; exact hv1 b z hz
  have hy2 : y ∈ st2.qp a := by rw [hst2, record_qp, Function.update_self]; exact List.mem_cons_self
  have hans2 : PQAns st2 a q y := by
    cases q with
    | ev x => exact hans
    | inv t => simp only [PQAns] at hans ⊢; rw [hst2, agentV_record]; exact hans
  have hk2 : 0 < pr.k ^ 2 := by have := hg.k1; positivity
  unfold maybeEnd
  by_cases hd : pr.k ^ 2 ∣ st2.cnt ∧ st2.cnt ≤ pr.Q
  · rw [ite_eq_left hd]
    have hgeq : st2.cnt / pr.k ^ 2 = st2.nsel + 1 := by
      rw [hc2, Nat.succ_div_of_dvd (by rw [← hc2]; exact hd.1), record_nsel, hn1, hR.nsel_eq]
    rw [hgeq]
    have hsumle : ∑ b, (st2.recent b).length ≤ pr.k ^ 2 := by
      have h1 : (st2.nsel + 1) * pr.k ^ 2 = st2.cnt := by
        rw [← hgeq]; exact Nat.div_mul_cancel hd.1
      have := hsum2; nlinarith
    have hns : st2.nsel + 1 ≤ pr.k := by
      rw [← hgeq]
      have := hd.2; have := hg.hQ
      rw [Nat.div_le_iff_le_mul_add_pred hk2]
      have : pr.Q = pr.k * pr.k ^ 2 := by rw [hg.hQ]; ring
      nlinarith
    have hsel := selFun_spec hg hN hI2 hsumle hns (st2.nsel + 1)
    have hIE := endBlock_invP hg hN hI2 (acoef_nonneg hg _) hsumle hns
    refine ⟨?_, ⟨?_, ?_⟩, by rw [endBlock_cnt, hc2], ?_, by rw [endBlock_qp]; exact hy2, hy0, hy1,
      ?_⟩
    · unfold Inv; rw [endBlock_cnt, hc2]; exact hIE
    · rw [endBlock_nsel, endBlock_cnt]; exact hgeq.symm
    · rw [endBlock_recent, endBlock_nsel, endBlock_cnt]; simp
      rw [← hgeq]; exact Nat.div_mul_cancel hd.1
    · refine hExt12.trans ?_
      intro b z hz
      exact ⟨by rw [endBlock_qp]; exact hz, by rw [agentV_endBlock hI2 hsel]⟩
    · cases q with
      | ev x => exact hans2
      | inv t => simp only [PQAns] at hans2 ⊢; rw [agentV_endBlock hI2 hsel]; exact hans2
  · rw [ite_eq_right hd]
    refine ⟨hI2', ⟨?_, hsum2⟩, hc2, hExt12, hy2, hy0, hy1, hans2⟩
    rw [hc2, Nat.succ_div_of_not_dvd, record_nsel, hn1, hR.nsel_eq]
    intro hdv; apply hd; exact ⟨by rw [hc2]; exact hdv, by rw [hc2]; exact hc⟩

end Par

end CakeCutting.DetLB
