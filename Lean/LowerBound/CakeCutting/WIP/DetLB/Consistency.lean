import CakeCutting.WIP.DetLB.Run

/-!
# The adversary's transcript is realized (paper: "on that profile the protocol sees exactly the
constructed transcript")

* `rwStep_spec` — an RW query is answered legally for every strictly increasing valuation that
  agrees with the current cumulative function at the agent's query points.
* `finalize_spec`, `adv_inv` — invariants of the final state.
* `adv_run` — against any legal oracle of a profile agreeing with the final state, the protocol
  follows the adversary: same output (`fin`), or more than the budget (`exc`); query points of
  every agent lie in her final query-point list.
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset Classical

namespace Par

variable {pr : Par} {n : ℕ}

lemma agentV_clamp {st : St n} (hI : pr.Inv st) (a : Fin n) (x : ℝ) :
    agentV st a (clamp01 x) = agentV st a x := by
  cases hr : st.role a with
  | none => rw [agentV_none hr]; unfold clamp01; simp [max_def, min_def]; split_ifs <;> linarith
  | some p =>
    obtain ⟨g, j⟩ := p
    obtain ⟨hg1, hgn, -⟩ := (hI.role_mem a g j).mp hr
    have hwf := hI.wf g hg1 hgn
    rw [agentV_some hr]
    unfold GGrid.Vσ; rw [GGrid.Ψ_clamp hwf]
    congr 1; unfold clamp01; simp [max_def, min_def]; split_ifs <;> linarith

lemma agentV_mem (hg : pr.Good) {st : St n} (hI : pr.Inv st) (a : Fin n) (x : ℝ) :
    0 ≤ agentV st a x ∧ agentV st a x ≤ 1 := by
  rw [← agentV_clamp hI]
  obtain ⟨hx0, hx1⟩ := clamp01_mem x
  cases hr : st.role a with
  | none => rw [agentV_none hr, clamp01_of_mem hx0 hx1]; exact ⟨hx0, hx1⟩
  | some p =>
    obtain ⟨g, j⟩ := p
    obtain ⟨hg1, hgn, -⟩ := (hI.role_mem a g j).mp hr
    have hwf := hI.wf g hg1 hgn
    have hrat := hI.ratio g hg1 hgn
    have hA := acoef_lt hg hI.cnt_le
    have hA0 := acoef_nonneg hg st.cnt
    rw [agentV_some hr]
    have h1 := (GGrid.Vσ_band hwf hrat (abs_sgn_le j) le_rfl hx0 hx1).1
    have h2 := (GGrid.Vσ_band hwf hrat (abs_sgn_le j) hx0 hx1 le_rfl).1
    have e0 : (st.grid g).Vσ (sgn j) 0 = 0 := by
      unfold GGrid.Vσ; rw [GGrid.Ψ_zero hwf, clamp01_of_mem le_rfl zero_le_one]; ring
    have e1 : (st.grid g).Vσ (sgn j) 1 = 1 := by
      unfold GGrid.Vσ; rw [GGrid.Ψ_one hwf, clamp01_of_mem zero_le_one le_rfl]; ring
    rw [e0] at h1; rw [e1] at h2
    constructor <;> nlinarith

/-- One RW query. -/
theorem rwStep_spec (hg : pr.Good) (hN : n = pr.n) {st : St n} (hI : pr.Inv st)
    (hR : pr.RunInv st) (hc : st.cnt + 2 ≤ pr.Q) (a : Fin n) (q : Query) :
    pr.Inv (pr.rwStep st a q).2 ∧ pr.RunInv (pr.rwStep st a q).2 ∧
    (pr.rwStep st a q).2.cnt = st.cnt + 2 ∧ Ext st (pr.rwStep st a q).2 ∧
    qPoints q (pr.rwStep st a q).1 ⊆ {y | y ∈ (pr.rwStep st a q).2.qp a} ∧
    ∀ v : Valuation, v.StrictMonoOn01 →
      (∀ y ∈ (pr.rwStep st a q).2.qp a, v.V y = agentV (pr.rwStep st a q).2 a y) →
      LegalAnswer v q (pr.rwStep st a q).1 := by
  cases q with
  | eval x y =>
    obtain ⟨hI1, hR1, hc1, hE1, hy1, -, -, hans1⟩ := pstep_spec hg hN hI hR (by omega) a (.ev x)
    set s1 := (pr.pstep st a (.ev x)).1
    obtain ⟨hI2, hR2, hc2, hE2, hy2, -, -, hans2⟩ :=
      pstep_spec hg hN hI1 hR1 (by rw [hc1]; omega) a (.ev y)
    set s2 := (pr.pstep s1 a (.ev y)).1
    simp only [PQAns] at hans1 hans2
    have hxq : clamp01 x ∈ s2.qp a := (hE2 a _ (by rw [← hans1]; exact hy1)).1
    have hyq : clamp01 y ∈ s2.qp a := by rw [← hans2]; exact hy2
    have e : pr.rwStep st a (.eval x y) = (agentV s2 a y - agentV s2 a x, s2) := rfl
    rw [e]
    refine ⟨hI2, hR2, by rw [hc2, hc1], hE1.trans hE2, ?_, ?_⟩
    · intro z hz
      simp only [qPoints, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hxq
      · exact hyq
    · intro v _ hv
      simp only [LegalAnswer]
      rw [← v.V_clamp01 x, ← v.V_clamp01 y, hv _ hxq, hv _ hyq, agentV_clamp hI2,
        agentV_clamp hI2]
  | cut x α =>
    obtain ⟨hI1, hR1, hc1, hE1, hy1, -, -, hans1⟩ := pstep_spec hg hN hI hR (by omega) a (.ev x)
    set s1 := (pr.pstep st a (.ev x)).1
    set u := agentV s1 a x with hu
    set t := min (u + max α 0) 1 with ht
    obtain ⟨hI2, hR2, hc2, hE2, hy2, hy0, hy01, hans2⟩ :=
      pstep_spec hg hN hI1 hR1 (by rw [hc1]; omega) a (.inv t)
    set s2 := (pr.pstep s1 a (.inv t)).1
    set y := (pr.pstep s1 a (.inv t)).2
    simp only [PQAns] at hans1 hans2
    have hu01 := agentV_mem hg hI1 a x
    have ht01 : 0 ≤ t ∧ t ≤ 1 := ⟨le_min (by have := le_max_right α 0; linarith) zero_le_one,
      min_le_right _ _⟩
    rw [clamp01_of_mem ht01.1 ht01.2] at hans2
    have hxq : clamp01 x ∈ s2.qp a := (hE2 a _ (by rw [← hans1]; exact hy1)).1
    have hxv : agentV s2 a (clamp01 x) = u := by
      rw [(hE2 a _ (by rw [← hans1]; exact hy1)).2, agentV_clamp hI1]
    have e : pr.rwStep st a (.cut x α) = (y, s2) := rfl
    rw [e]
    refine ⟨hI2, hR2, by rw [hc2, hc1], hE1.trans hE2, ?_, ?_⟩
    · intro z hz
      simp only [qPoints, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hxq
      · exact hy2
    · intro v hmono hv
      have hvx : v.V x = u := by rw [← v.V_clamp01 x, hv _ hxq, hxv]
      have hvy : v.V y = t := by rw [hv _ hy2, hans2]
      obtain ⟨hcx0, hcx1⟩ := clamp01_mem x
      refine ⟨?_, hy01, by rw [hvy, hvx]⟩
      by_contra hlt
      push Not at hlt
      have := hmono ⟨hy0, hy01⟩ ⟨hcx0, hcx1⟩ hlt
      rw [hvy, v.V_clamp01, hvx] at this
      have : u ≤ t := le_min (by have := le_max_right α 0; linarith) hu01.2
      linarith

/-! ### Finalization -/

lemma foldl_endBlock_spec (hg : pr.Good) (hN : n = pr.n) : ∀ (m : ℕ) (st : St n), pr.Inv st →
    st.nsel + m = pr.k → ∑ b, (st.recent b).length ≤ pr.k ^ 2 →
    pr.Inv ((List.range' (st.nsel + 1) m).foldl pr.endBlock st) ∧
    ((List.range' (st.nsel + 1) m).foldl pr.endBlock st).nsel = pr.k ∧
    ((List.range' (st.nsel + 1) m).foldl pr.endBlock st).qp = st.qp ∧
    agentV ((List.range' (st.nsel + 1) m).foldl pr.endBlock st) = agentV st := by
  intro m
  induction m with
  | zero =>
    intro st hI hm _
    simp only [List.range'_zero, List.foldl_nil]
    exact ⟨hI, by omega, trivial, trivial⟩
  | succ m ih =>
    intro st hI hm hsum
    rw [List.range'_succ, List.foldl_cons]
    have hns : st.nsel + 1 ≤ pr.k := by omega
    have hsel := selFun_spec hg hN hI hsum hns (st.nsel + 1)
    have hIE : pr.Inv (pr.endBlock st (st.nsel + 1)) := by
      unfold Inv; rw [endBlock_cnt]
      exact endBlock_invP hg hN hI (acoef_nonneg hg _) hsum hns
    have hn' : (pr.endBlock st (st.nsel + 1)).nsel = st.nsel + 1 := endBlock_nsel _ _
    have h := ih (pr.endBlock st (st.nsel + 1)) hIE (by rw [hn']; omega)
      (by rw [endBlock_recent]; simp)
    rw [hn'] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2, by rw [h3, endBlock_qp], by rw [h4, agentV_endBlock hI hsel]⟩

lemma finalize_spec (hg : pr.Good) (hN : n = pr.n) {st : St n} (hI : pr.Inv st)
    (hR : pr.RunInv st) :
    pr.Inv (pr.finalize st) ∧ (pr.finalize st).nsel = pr.k ∧ Ext st (pr.finalize st) := by
  have hsum : ∑ b, (st.recent b).length ≤ pr.k ^ 2 := by
    have h1 := hR.recent_sum
    have h2 := hR.nsel_eq
    have hk : 0 < pr.k ^ 2 := by have := hg.k1; positivity
    have := Nat.div_add_mod st.cnt (pr.k ^ 2)
    have := Nat.mod_lt st.cnt hk
    rw [← h2] at *
    nlinarith
  obtain ⟨h1, h2, h3, h4⟩ := foldl_endBlock_spec hg hN (pr.k - st.nsel) st hI
    (by have := hI.nsel_le; omega) hsum
  refine ⟨h1, h2, fun b y hy => ⟨?_, ?_⟩⟩
  · unfold finalize; rw [h3]; exact hy
  · unfold finalize; rw [h4]

/-! ### The adversary -/

theorem adv_inv (hg : pr.Good) (hN : n = pr.n) (P : Protocol n) : ∀ st : St n, pr.Inv st →
    pr.RunInv st → pr.Inv (pr.adv P st).st ∧ Ext st (pr.adv P st).st ∧
      (∀ A F, pr.adv P st = .fin A F → F.nsel = pr.k) := by
  induction P with
  | output A =>
    intro st hI hR
    obtain ⟨h1, h2, h3⟩ := finalize_spec hg hN hI hR
    refine ⟨h1, h3, ?_⟩
    intro A' F h; simp only [adv, Res.fin.injEq] at h; rw [← h.2]; exact h2
  | query a q k ih =>
    intro st hI hR
    by_cases hc : st.cnt + 2 ≤ pr.Q
    · have e : pr.adv (.query a q k) st = pr.adv (k (pr.rwStep st a q).1) (pr.rwStep st a q).2 := by
        simp only [adv, ite_eq_left hc]
      rw [e]
      obtain ⟨hI', hR', -, hE', -⟩ := rwStep_spec hg hN hI hR hc a q
      obtain ⟨h1, h2, h3⟩ := ih _ _ hI' hR'
      exact ⟨h1, hE'.trans h2, h3⟩
    · have e : pr.adv (.query a q k) st = .exc st := by simp only [adv, ite_eq_right hc]
      rw [e]
      exact ⟨hI, Ext.refl st, fun A F h => by simp at h⟩

theorem adv_run (hg : pr.Good) (hN : n = pr.n) (P : Protocol n) : ∀ st : St n, pr.Inv st →
    pr.RunInv st → ∀ (v : Fin n → Valuation), (∀ b, (v b).StrictMonoOn01) →
    (∀ b, ∀ y ∈ (pr.adv P st).st.qp b, (v b).V y = agentV (pr.adv P st).st b y) →
    ∀ O : Oracle n, Legal v O →
    (∀ A F, pr.adv P st = .fin A F → P.run O = A ∧ ∀ b, QPin P O b {y | y ∈ F.qp b}) ∧
    (∀ F, pr.adv P st = .exc F → pr.Q < st.cnt + 2 * P.cost O) := by
  induction P with
  | output A =>
    intro st _ _ v _ _ O _
    refine ⟨fun A' F h => ?_, fun F h => by simp [adv] at h⟩
    simp only [adv, Res.fin.injEq] at h
    exact ⟨by rw [← h.1]; rfl, fun b => trivial⟩
  | query a q k ih =>
    intro st hI hR v hv hvF O hO
    by_cases hc : st.cnt + 2 ≤ pr.Q
    · have e : pr.adv (.query a q k) st = pr.adv (k (pr.rwStep st a q).1) (pr.rwStep st a q).2 := by
        simp only [adv, ite_eq_left hc]
      rw [e] at hvF ⊢
      obtain ⟨hI', hR', hc', -, hpts, hleg⟩ := rwStep_spec hg hN hI hR hc a q
      set st' := (pr.rwStep st a q).2
      set ans := (pr.rwStep st a q).1
      obtain ⟨-, hE, -⟩ := adv_inv hg hN (k ans) st' hI' hR'
      have hlegal : LegalAnswer (v a) q ans := by
        apply hleg (v a) (hv a)
        intro y hy
        rw [hvF a y (hE a y hy).1, (hE a y hy).2]
      have hOa : O a q = ans := legalAnswer_unique (hv a) (hO a q) hlegal
      obtain ⟨ih1, ih2⟩ := ih ans st' hI' hR' v hv hvF O hO
      refine ⟨fun A F h => ?_, fun F h => ?_⟩
      · obtain ⟨hrun, hqp⟩ := ih1 A F h
        refine ⟨by simp only [Protocol.run]; rw [hOa]; exact hrun, fun b => ⟨?_, ?_⟩⟩
        · intro hab; subst hab; rw [hOa]
          intro z hz
          have hz' := hpts hz
          have : (pr.adv (k ans) st').st = F := by rw [h]; rfl
          rw [← this]; exact (hE _ z hz').1
        · rw [hOa]; exact hqp b
      · have := ih2 F h
        simp only [Protocol.cost]; rw [hOa]
        rw [hc'] at this; omega
    · have e : pr.adv (.query a q k) st = .exc st := by simp only [adv, ite_eq_right hc]
      rw [e]
      refine ⟨fun A F h => by simp at h, fun F _ => ?_⟩
      simp only [Protocol.cost]; omega

end Par

end CakeCutting.DetLB
