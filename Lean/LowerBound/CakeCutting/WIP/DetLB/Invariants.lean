import Mathlib.Data.Finset.Sort
import CakeCutting.WIP.DetLB.Steps

/-!
# Invariants of the adversary

`InvP st A L` — reachable-state invariant with ratio bound `A` and log-length bound `L`;
`Inv st := InvP st (acoef cnt) cnt`.  `RunInv` — block bookkeeping during the run.
Preservation: `splitSt`, `record`, `endBlock`, hence `pstep`, `rwStep`, `finalize`.
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset Classical

namespace Par

variable (pr : Par) {n : ℕ}

/-- Ratio bound after `m` splits: `η Σ_{j=1}^m 4^j`. -/
noncomputable def acoef (m : ℕ) : ℝ := pr.η * (4 ^ (m + 1) - 4) / 3

/-- The log of a group is a chain of splits from `G0` to `G`. -/
def Chain : GGrid → List Tr → GGrid → Prop
  | G0, [], G => G0 = G
  | G0, τ :: l, G => τ.before = G0 ∧ Chain (pr.after τ) l G

/-- Reachable-state invariant (ratio bound `A`, log length bound `L`). -/
structure InvP (st : St n) (A : ℝ) (L : ℕ) : Prop where
  cnt_le : st.cnt ≤ pr.Q
  nsel_le : st.nsel ≤ pr.k
  role_mem : ∀ a g j, st.role a = some (g, j) ↔ (1 ≤ g ∧ g ≤ st.nsel ∧ st.mem g j = a)
  mem_inj : ∀ g, 1 ≤ g → g ≤ st.nsel → Function.Injective (st.mem g)
  wf : ∀ g, 1 ≤ g → g ≤ st.nsel → (st.grid g).WF
  ratio : ∀ g, 1 ≤ g → g ≤ st.nsel → (st.grid g).RatioLe A
  qp_mem : ∀ a, ∀ y ∈ st.qp a, 0 ≤ y ∧ y ≤ 1
  qp_gp : ∀ a g j, st.role a = some (g, j) → ∀ y ∈ st.qp a, (st.grid g).IsGP y
  qp_allp : ∀ a, ∀ y ∈ st.qp a, y ∈ st.allp
  recent_sub : ∀ a, ∀ y ∈ st.qp a, y ∈ st.pub st.nsel ∨ y ∈ st.recent a
  allp_len : st.allp.length = st.cnt
  pub_len : ∀ g, (st.pub g).length ≤ st.cnt
  init_wf : ∀ g, 1 ≤ g → g ≤ st.nsel → (st.init g).WF
  init_bal : ∀ g, 1 ≤ g → g ≤ st.nsel → ∀ i, (st.init g).bal i = 0
  init_gp : ∀ g, 1 ≤ g → g ≤ st.nsel → ∀ i < (st.init g).N,
    (st.init g).lo i ∈ st.gp g ∧ (st.init g).hi i ∈ st.gp g
  gp_new : ∀ g, 1 ≤ g → g ≤ st.nsel → (st.gp g \ PsetOf st.pub (g - 1)).card ≤ pr.k
  log_ok : ∀ τ ∈ st.log, pr.TrOK τ
  log_grp : ∀ τ ∈ st.log, 1 ≤ τ.grp ∧ τ.grp ≤ st.nsel ∧ τ.grp < pr.k
  log_used : ∀ τ ∈ st.log, τ.usedAt ⊆ used st
  log_pset : ∀ τ ∈ st.log, τ.pset = PsetOf st.pub τ.grp
  log_nodup : (st.log.map Tr.pos).Nodup
  log_len : st.log.length ≤ L
  chain : ∀ g, 1 ≤ g → g ≤ st.nsel →
    pr.Chain (st.init g) (st.log.filter (fun τ => τ.grp = g)) (st.grid g)
  pub0 : st.pub 0 = []

/-- The invariant of reachable states. -/
def Inv (st : St n) : Prop := pr.InvP st (pr.acoef st.cnt) st.cnt

/-- Block bookkeeping during the run. -/
structure RunInv (st : St n) : Prop where
  nsel_eq : st.nsel = st.cnt / pr.k ^ 2
  recent_sum : ∑ a, (st.recent a).length + st.nsel * pr.k ^ 2 = st.cnt

variable {pr}

/-! ### Basic lemmas -/

lemma acoef_zero : pr.acoef 0 = 0 := by unfold acoef; norm_num

lemma acoef_succ (m : ℕ) : pr.acoef (m + 1) = 4 * (pr.acoef m + pr.η) := by
  unfold acoef; rw [pow_succ]; ring

lemma acoef_nonneg (hg : pr.Good) (m : ℕ) : 0 ≤ pr.acoef m := by
  unfold acoef
  have : (4 : ℝ) ≤ 4 ^ (m + 1) := by
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have := hg.hη0
  apply div_nonneg _ (by norm_num); nlinarith

lemma acoef_mono (hg : pr.Good) {m m' : ℕ} (h : m ≤ m') : pr.acoef m ≤ pr.acoef m' := by
  unfold acoef
  have : (4 : ℝ) ^ (m + 1) ≤ 4 ^ (m' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have := hg.hη0
  apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith

/-- `acoef Q < min(1,…)/12`: precisely `acoef Q * 12 < 1` and `acoef Q * 12 ≤ η 4^{Q+2}`. -/
lemma acoef_Q_bound (hg : pr.Good) : pr.acoef pr.Q * 12 < pr.η * 4 ^ (pr.Q + 2) := by
  unfold acoef
  have := hg.hη0
  rw [pow_succ 4 (pr.Q + 1)]
  nlinarith

lemma acoef_lt (hg : pr.Good) {m : ℕ} (hm : m ≤ pr.Q) : pr.acoef m < 1 / 12 := by
  have h1 := acoef_mono hg hm
  have h2 := acoef_Q_bound hg
  have h3 := hg.hηQ
  linarith

lemma chain_append {G0 G : GGrid} {l : List Tr} {τ : Tr} :
    pr.Chain G0 (l ++ [τ]) G ↔ pr.Chain G0 l τ.before ∧ pr.after τ = G := by
  induction l generalizing G0 with
  | nil => simp only [List.nil_append, Chain]; constructor <;> (intro h; exact ⟨h.1.symm, h.2⟩)
  | cons σ l ih =>
    simp only [List.cons_append, Chain]
    rw [ih]; tauto

lemma used_splitSt (st : St n) (τ : Tr) : used (pr.splitSt st τ) = insert τ.pos (used st) := by
  unfold used splitSt; simp [List.toFinset_append]

/-! ### Grids built by insertion -/

open GGrid in
lemma insertPt_spec {G : GGrid} (hG : G.WF) (hb : ∀ i, G.bal i = 0) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (S : Set ℝ) (hS : ∀ i < G.N, G.lo i ∈ S ∧ G.hi i ∈ S) (hyS : y ∈ S) :
    (insertPt G y).WF ∧ (∀ i, (insertPt G y).bal i = 0) ∧ (insertPt G y).IsGP y ∧
    (∀ z, G.IsGP z → (insertPt G y).IsGP z) ∧
    (∀ i < (insertPt G y).N, (insertPt G y).lo i ∈ S ∧ (insertPt G y).hi i ∈ S) := by
  unfold insertPt
  by_cases hy : ∃ i, i < G.N ∧ G.lo i < y ∧ y < G.hi i
  · rw [dite_eq_left hy]
    obtain ⟨hi, hlo, hhi⟩ := Classical.choose_spec hy
    set i := Classical.choose hy
    have hiN : i ≠ G.N := hi.ne
    refine ⟨cut_WF hG hi hlo hhi, fun j => ?_, cut_GP_new hG hi hlo hhi,
      fun z hz => cut_GP hi hlo hhi hz, fun j hj => ?_⟩
    · by_cases hjN : j = G.N
      · subst hjN; rw [cut_bal_new]
      · by_cases hji : j = i
        · subst hji; rw [cut_bal_old hiN, hb]; ring
        · rw [cut_bal_ne hjN hji, hb]
    · rcases cut_cases (i := i) hj with h | h | ⟨h1, h2, h3⟩
      · subst h; rw [cut_lo_new, cut_hi_new]; simp only [ite_true]; exact ⟨hyS, (hS i hi).2⟩
      · rw [h, cut_lo_old hiN, cut_hi_old hiN]; simp only [ite_true]
        exact ⟨(hS i hi).1, hyS⟩
      · rw [cut_lo_ne h1 h2, cut_hi_ne h1 h2]; exact hS j h3
  · rw [dite_eq_right hy]
    exact ⟨hG, hb, isGP_of_not_inside hy0 hy1 hy, fun z hz => hz, hS⟩

lemma insertAll_spec {G : GGrid} (hG : G.WF) (hb : ∀ i, G.bal i = 0) (l : List ℝ)
    (hl : ∀ y ∈ l, 0 ≤ y ∧ y ≤ 1) (S : Set ℝ) (hS : ∀ i < G.N, G.lo i ∈ S ∧ G.hi i ∈ S)
    (hlS : ∀ y ∈ l, y ∈ S) :
    (insertAll G l).WF ∧ (∀ i, (insertAll G l).bal i = 0) ∧ (∀ y ∈ l, (insertAll G l).IsGP y) ∧
    (∀ z, G.IsGP z → (insertAll G l).IsGP z) ∧
    (∀ i < (insertAll G l).N, (insertAll G l).lo i ∈ S ∧ (insertAll G l).hi i ∈ S) := by
  induction l generalizing G with
  | nil => exact ⟨hG, hb, by simp, fun z hz => hz, hS⟩
  | cons y l ih =>
    have hy := hl y (by simp)
    obtain ⟨h1, h2, h3, h4, h5⟩ := insertPt_spec hG hb hy.1 hy.2 S hS (hlS y (by simp))
    have e : insertAll G (y :: l) = insertAll (insertPt G y) l := rfl
    rw [e]
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih h1 h2 (fun z hz => hl z (by simp [hz])) h5
      (fun z hz => hlS z (by simp [hz]))
    refine ⟨i1, i2, fun z hz => ?_, fun z hz => i4 z (h4 z hz), i5⟩
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact i4 _ h3
    · exact i3 z hz

lemma Ψ_of_bal_zero {G : GGrid} (hb : ∀ i, G.bal i = 0) (x : ℝ) : G.Ψ x = 0 := by
  unfold GGrid.Ψ; apply sum_eq_zero; intro i _; rw [hb]; ring

lemma ratio_of_bal_zero {G : GGrid} (hb : ∀ i, G.bal i = 0) {A : ℝ} (hA : 0 ≤ A) (hG : G.WF) :
    G.RatioLe A := by
  intro i hi; rw [hb, abs_zero]; exact mul_nonneg hA (hG.len_pos hi).le

/-! ### Counting agents -/

lemma card_sel {st : St n} {A : ℝ} {L : ℕ} (hI : pr.InvP st A L) :
    (univ.filter (fun a => st.role a ≠ none)).card = 5 * st.nsel := by
  have : univ.filter (fun a => st.role a ≠ none) =
      (Icc 1 st.nsel ×ˢ (univ : Finset (Fin 5))).image (fun p => st.mem p.1 p.2) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_product, mem_Icc, Prod.exists]
    constructor
    · intro h
      obtain ⟨⟨g, j⟩, hgj⟩ := Option.ne_none_iff_exists'.mp h
      obtain ⟨h1, h2, h3⟩ := (hI.role_mem a g j).mp hgj
      exact ⟨g, j, ⟨⟨h1, h2⟩, trivial⟩, h3⟩
    · rintro ⟨g, j, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      rw [(hI.role_mem _ g j).mpr ⟨h1, h2, rfl⟩]; simp
  rw [this, card_image_of_injOn]
  · simp [card_product]; ring
  · rintro ⟨g, j⟩ hp ⟨g', j'⟩ hp' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_Icc] at hp hp'
    simp only at heq
    have e1 := (hI.role_mem (st.mem g j) g j).mpr ⟨hp.1.1, hp.1.2, rfl⟩
    have e2 := (hI.role_mem (st.mem g j) g' j').mpr ⟨hp'.1.1, hp'.1.2, heq.symm⟩
    rw [e1] at e2
    simp only [Option.some.injEq, Prod.mk.injEq] at e2
    rw [e2.1, e2.2]

lemma card_unsel {st : St n} {A : ℝ} {L : ℕ} (hI : pr.InvP st A L) :
    (univ.filter (fun a => st.role a = none)).card + 5 * st.nsel = n := by
  rw [← card_sel hI]
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun a => st.role a = none)
  simpa using this

lemma exists_selOK (hg : pr.Good) (hN : n = pr.n) {st : St n} {A : ℝ} {L : ℕ}
    (hI : pr.InvP st A L)
    (hsum : ∑ a, (st.recent a).length ≤ pr.k ^ 2) (hns : st.nsel + 1 ≤ pr.k) :
    ∃ f, pr.SelOK st f := by
  set E := univ.filter (fun a => st.role a = none)
  have hE : 5 * pr.k ≤ E.card := by
    have h1 : E.card + 5 * st.nsel = n := card_unsel hI
    have := hg.hn; subst hN; omega
  have hq : ∑ a ∈ E, (st.recent a).length ≤ pr.k ^ 2 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)) hsum
  obtain ⟨S, hSE, hS5, hSq⟩ := LowerBoundDet.five_least_queried E (fun a => (st.recent a).length)
    pr.k hg.k1 hE hq
  refine ⟨fun j => S.orderEmbOfFin hS5 j, (S.orderEmbOfFin hS5).injective, fun j => ?_, ?_⟩
  · have := hSE (S.orderEmbOfFin_mem hS5 j)
    simpa [E] using this
  · rw [← image_orderEmbOfFin_univ S hS5] at hSq
    rwa [sum_image (fun x _ y _ h => (S.orderEmbOfFin hS5).injective h)] at hSq

lemma selFun_spec (hg : pr.Good) (hN : n = pr.n) {st : St n} {A : ℝ} {L : ℕ}
    (hI : pr.InvP st A L)
    (hsum : ∑ a, (st.recent a).length ≤ pr.k ^ 2) (hns : st.nsel + 1 ≤ pr.k) (g : ℕ) :
    pr.SelOK st (pr.selFun st g) := by
  have hex := exists_selOK hg hN hI hsum hns
  unfold selFun; rw [dite_eq_left hex]; exact Classical.choose_spec hex

/-! ### Field lemmas -/

section Fields
variable (st : St n) (τ : Tr)
@[simp] lemma splitSt_cnt : (pr.splitSt st τ).cnt = st.cnt := rfl
@[simp] lemma splitSt_nsel : (pr.splitSt st τ).nsel = st.nsel := rfl
@[simp] lemma splitSt_role : (pr.splitSt st τ).role = st.role := rfl
@[simp] lemma splitSt_mem : (pr.splitSt st τ).mem = st.mem := rfl
@[simp] lemma splitSt_qp : (pr.splitSt st τ).qp = st.qp := rfl
@[simp] lemma splitSt_recent : (pr.splitSt st τ).recent = st.recent := rfl
@[simp] lemma splitSt_allp : (pr.splitSt st τ).allp = st.allp := rfl
@[simp] lemma splitSt_pub : (pr.splitSt st τ).pub = st.pub := rfl
@[simp] lemma splitSt_init : (pr.splitSt st τ).init = st.init := rfl
@[simp] lemma splitSt_gp : (pr.splitSt st τ).gp = st.gp := rfl
@[simp] lemma splitSt_grid :
    (pr.splitSt st τ).grid = Function.update st.grid τ.grp (pr.after τ) := rfl
@[simp] lemma splitSt_log : (pr.splitSt st τ).log = st.log ++ [τ] := rfl
end Fields

/-! ### Splits preserve the invariant -/

lemma splitSt_invP (hg : pr.Good) {st : St n} {A : ℝ} {L : ℕ} (hI : pr.InvP st A L)
    (hA0 : 0 ≤ A) {g : ℕ} (hg1 : 1 ≤ g) (hgn : g ≤ st.nsel) (hgk : g < pr.k) {τ : Tr}
    (hτ : pr.SplitOK st g A τ) : pr.InvP (pr.splitSt st τ) (4 * (A + pr.η)) (L + 1) := by
  obtain ⟨hgrp, hbef, husedAt, hpset, hok, hrat⟩ := hτ
  have hok' := hok
  obtain ⟨hwfb, hsrc, hy1, hy2, -, -, -, ⟨-, hposu, -⟩, -⟩ := hok'
  rw [hbef] at hwfb hsrc hy1 hy2
  rw [husedAt] at hposu
  have hwfa : (pr.after τ).WF := by
    unfold after; rw [hbef]; exact GGrid.cut_WF hwfb hsrc hy1 hy2
  have hupd : ∀ g', Function.update st.grid τ.grp (pr.after τ) g' =
      if g' = g then pr.after τ else st.grid g' := by
    intro g'; rw [Function.update_apply, hgrp]
  have hAη : A ≤ 4 * (A + pr.η) := by have := hg.hη0; linarith
  constructor
  · exact hI.cnt_le
  · exact hI.nsel_le
  · exact hI.role_mem
  · exact hI.mem_inj
  · intro g' h1 h2; simp only [splitSt_grid, hupd]; split_ifs
    · exact hwfa
    · exact hI.wf g' h1 h2
  · intro g' h1 h2; simp only [splitSt_grid, hupd]; split_ifs
    · exact hrat
    · exact (hI.ratio g' h1 h2).mono hAη (hI.wf g' h1 h2)
  · exact hI.qp_mem
  · intro a g' j hr y hy
    simp only [splitSt_grid, hupd, splitSt_role, splitSt_qp] at hr hy ⊢
    split_ifs with he
    · subst he
      unfold after; rw [hbef]
      exact GGrid.cut_GP hsrc hy1 hy2 (hI.qp_gp a g' j hr y hy)
    · exact hI.qp_gp a g' j hr y hy
  · exact hI.qp_allp
  · exact hI.recent_sub
  · exact hI.allp_len
  · exact hI.pub_len
  · exact hI.init_wf
  · exact hI.init_bal
  · exact hI.init_gp
  · exact hI.gp_new
  · intro σ hσ
    simp only [splitSt_log, List.mem_append, List.mem_singleton] at hσ
    rcases hσ with hσ | rfl
    · exact hI.log_ok σ hσ
    · exact hok
  · intro σ hσ
    simp only [splitSt_log, List.mem_append, List.mem_singleton] at hσ
    rcases hσ with hσ | rfl
    · exact hI.log_grp σ hσ
    · rw [hgrp]; exact ⟨hg1, hgn, hgk⟩
  · intro σ hσ
    rw [used_splitSt]
    simp only [splitSt_log, List.mem_append, List.mem_singleton] at hσ
    rcases hσ with hσ | rfl
    · exact (hI.log_used σ hσ).trans (subset_insert _ _)
    · rw [husedAt]; exact subset_insert _ _
  · intro σ hσ
    simp only [splitSt_log, List.mem_append, List.mem_singleton] at hσ
    rcases hσ with hσ | rfl
    · exact hI.log_pset σ hσ
    · rw [hpset, hgrp]; rfl
  · simp only [splitSt_log, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨hI.log_nodup, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro hab; subst hab
    exact hposu (by unfold used; simpa using ha)
  · simp only [splitSt_log, List.length_append, List.length_singleton]
    have := hI.log_len; omega
  · intro g' h1 h2
    simp only [splitSt_log, splitSt_grid, splitSt_init, hupd, List.filter_append]
    by_cases he : g' = g
    · subst he
      rw [ite_eq_left rfl]
      have : List.filter (fun σ => decide (σ.grp = g')) [τ] = [τ] := by
        simp [hgrp]
      rw [this, chain_append, hbef]
      exact ⟨hI.chain g' h1 h2, rfl⟩
    · rw [ite_eq_right he]
      have : List.filter (fun σ => decide (σ.grp = g')) [τ] = [] := by
        simp [hgrp, Ne.symm he]
      rw [this, List.append_nil]
      exact hI.chain g' h1 h2
  · exact hI.pub0

/-! ### Recording a query point -/

section RecFields
variable (st : St n) (a : Fin n) (y : ℝ)
@[simp] lemma record_cnt : (record st a y).cnt = st.cnt + 1 := rfl
@[simp] lemma record_nsel : (record st a y).nsel = st.nsel := rfl
@[simp] lemma record_role : (record st a y).role = st.role := rfl
@[simp] lemma record_mem : (record st a y).mem = st.mem := rfl
@[simp] lemma record_qp : (record st a y).qp = Function.update st.qp a (y :: st.qp a) := rfl
@[simp] lemma record_recent :
    (record st a y).recent = Function.update st.recent a (y :: st.recent a) := rfl
@[simp] lemma record_allp : (record st a y).allp = y :: st.allp := rfl
@[simp] lemma record_pub : (record st a y).pub = st.pub := rfl
@[simp] lemma record_grid : (record st a y).grid = st.grid := rfl
@[simp] lemma record_init : (record st a y).init = st.init := rfl
@[simp] lemma record_gp : (record st a y).gp = st.gp := rfl
@[simp] lemma record_log : (record st a y).log = st.log := rfl
end RecFields

lemma used_record (st : St n) (a : Fin n) (y : ℝ) : used (record st a y) = used st := rfl

lemma record_invP {st : St n} {A : ℝ} {L : ℕ} (hI : pr.InvP st A L) (a : Fin n) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hgp : ∀ g j, st.role a = some (g, j) → (st.grid g).IsGP y)
    (hc : st.cnt + 1 ≤ pr.Q) : pr.InvP (record st a y) A L := by
  have mem_upd : ∀ b z, z ∈ Function.update st.qp a (y :: st.qp a) b → z = y ∧ b = a ∨ z ∈ st.qp b := by
    intro b z hz
    by_cases hb : b = a
    · subst hb; rw [Function.update_self] at hz
      simp only [List.mem_cons] at hz
      rcases hz with h | h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr h
    · rw [Function.update_of_ne hb] at hz; exact Or.inr hz
  constructor
  · exact hc
  · exact hI.nsel_le
  · exact hI.role_mem
  · exact hI.mem_inj
  · exact hI.wf
  · exact hI.ratio
  · intro b z hz
    rcases mem_upd b z hz with ⟨rfl, -⟩ | h
    · exact ⟨hy0, hy1⟩
    · exact hI.qp_mem b z h
  · intro b g j hr z hz
    rcases mem_upd b z hz with ⟨rfl, rfl⟩ | h
    · exact hgp g j hr
    · exact hI.qp_gp b g j hr z h
  · intro b z hz
    rcases mem_upd b z hz with ⟨rfl, -⟩ | h
    · simp
    · simp [hI.qp_allp b z h]
  · intro b z hz
    simp only [record_pub, record_nsel, record_recent]
    rcases mem_upd b z hz with ⟨rfl, rfl⟩ | h
    · right; simp
    · rcases hI.recent_sub b z h with h' | h'
      · left; exact h'
      · right
        by_cases hb : b = a
        · subst hb; simp [h']
        · rw [Function.update_of_ne hb]; exact h'
  · simp [hI.allp_len]
  · intro g; have := hI.pub_len g; simp; omega
  · exact hI.init_wf
  · exact hI.init_bal
  · exact hI.init_gp
  · exact hI.gp_new
  · exact hI.log_ok
  · exact hI.log_grp
  · exact hI.log_used
  · exact hI.log_pset
  · exact hI.log_nodup
  · exact hI.log_len
  · exact hI.chain
  · exact hI.pub0

lemma agentV_record (st : St n) (a : Fin n) (y : ℝ) : agentV (record st a y) = agentV st := rfl

/-! ### End of a block -/

section EBFields
variable (st : St n) (g : ℕ)
lemma endBlock_cnt : (pr.endBlock st g).cnt = st.cnt := rfl
lemma endBlock_nsel : (pr.endBlock st g).nsel = g := rfl
lemma endBlock_role : (pr.endBlock st g).role = fun a =>
    if hj : ∃ j, pr.selFun st g j = a then some (g, Classical.choose hj) else st.role a := rfl
lemma endBlock_mem : (pr.endBlock st g).mem = Function.update st.mem g (pr.selFun st g) := rfl
lemma endBlock_qp : (pr.endBlock st g).qp = st.qp := rfl
lemma endBlock_recent : (pr.endBlock st g).recent = fun _ => [] := rfl
lemma endBlock_allp : (pr.endBlock st g).allp = st.allp := rfl
lemma endBlock_pub : (pr.endBlock st g).pub = Function.update st.pub g st.allp := rfl
lemma endBlock_grid : (pr.endBlock st g).grid =
    Function.update st.grid g (insertAll GGrid.triv (selPts st (pr.selFun st g))) := rfl
lemma endBlock_init : (pr.endBlock st g).init =
    Function.update st.init g (insertAll GGrid.triv (selPts st (pr.selFun st g))) := rfl
lemma endBlock_gp : (pr.endBlock st g).gp = Function.update st.gp g
    (insert 0 (insert 1 (selPts st (pr.selFun st g)).toFinset)) := rfl
lemma endBlock_log : (pr.endBlock st g).log = st.log := rfl
end EBFields

lemma PsetOf_update_ne (pub : ℕ → List ℝ) {g g' : ℕ} (v : List ℝ) (h : g' ≠ g) :
    PsetOf (Function.update pub g v) g' = PsetOf pub g' := by
  unfold PsetOf; rw [Function.update_of_ne h]

lemma used_endBlock (st : St n) (g : ℕ) : used (pr.endBlock st g) = used st := rfl

lemma mem_selPts {st : St n} {f : Fin 5 → Fin n} {y : ℝ} :
    y ∈ selPts st f ↔ ∃ j, y ∈ st.qp (f j) := by
  unfold selPts; simp

/-- Facts about the new group grid. -/
lemma G0_spec {st : St n} {A : ℝ} {L : ℕ} (hI : pr.InvP st A L) (f : Fin 5 → Fin n) :
    let G0 := insertAll GGrid.triv (selPts st f)
    G0.WF ∧ (∀ i, G0.bal i = 0) ∧ (∀ y ∈ selPts st f, G0.IsGP y) ∧
    (∀ i < G0.N, G0.lo i ∈ (insert 0 (insert 1 (selPts st f).toFinset) : Finset ℝ) ∧
      G0.hi i ∈ (insert 0 (insert 1 (selPts st f).toFinset) : Finset ℝ)) := by
  intro G0
  have hl : ∀ y ∈ selPts st f, 0 ≤ y ∧ y ≤ 1 := by
    intro y hy; obtain ⟨j, hj⟩ := mem_selPts.mp hy; exact hI.qp_mem _ y hj
  obtain ⟨h1, h2, h3, -, h5⟩ := insertAll_spec GGrid.triv_WF (fun _ => rfl) (selPts st f) hl
    (↑(insert 0 (insert 1 (selPts st f).toFinset) : Finset ℝ))
    (by intro i hi; simp [GGrid.triv])
    (by intro y hy; simp [hy])
  exact ⟨h1, h2, h3, fun i hi => by simpa using h5 i hi⟩

lemma endBlock_invP (hg : pr.Good) (hN : n = pr.n) {st : St n} {A : ℝ} {L : ℕ}
    (hI : pr.InvP st A L) (hA0 : 0 ≤ A)
    (hsum : ∑ a, (st.recent a).length ≤ pr.k ^ 2) (hns : st.nsel + 1 ≤ pr.k) :
    pr.InvP (pr.endBlock st (st.nsel + 1)) A L := by
  set g := st.nsel + 1 with hgdef
  have hsel := selFun_spec hg hN hI hsum hns g
  set f := pr.selFun st g with hfdef
  obtain ⟨hfinj, hfnone, hfsum⟩ := hsel
  obtain ⟨hG0wf, hG0bal, hG0gp, hG0end⟩ := G0_spec hI f
  set G0 := insertAll GGrid.triv (selPts st f)
  have hrole_f : ∀ j0, (pr.endBlock st g).role (f j0) = some (g, j0) := by
    intro j0
    rw [endBlock_role]
    simp only
    have hj : ∃ j, f j = f j0 := ⟨j0, rfl⟩
    rw [dite_eq_left hj]
    congr
    exact hfinj (Classical.choose_spec hj)
  have hrole_nf : ∀ a, (¬ ∃ j, f j = a) → (pr.endBlock st g).role a = st.role a := by
    intro a ha; rw [endBlock_role]; simp only; rw [dite_eq_right ha]
  have hold : ∀ a g' j, st.role a = some (g', j) → g' ≤ st.nsel ∧ ¬ ∃ j, f j = a := by
    intro a g' j h
    refine ⟨((hI.role_mem a g' j).mp h).2.1, ?_⟩
    rintro ⟨j0, rfl⟩; rw [hfnone j0] at h; exact absurd h (by simp)
  have upd_ne : ∀ {β : Type} (F : ℕ → β) (v : β) (g' : ℕ), g' ≤ st.nsel →
      Function.update F g v g' = F g' := by
    intro β F v g' h; rw [Function.update_of_ne (by omega)]
  constructor
  · exact hI.cnt_le
  · rw [endBlock_nsel]; exact hns
  · intro a g' j
    rw [endBlock_nsel, endBlock_mem]
    by_cases ha : ∃ j0, f j0 = a
    · obtain ⟨j0, rfl⟩ := ha
      rw [hrole_f]
      constructor
      · intro h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by omega, le_rfl, by rw [Function.update_self]⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hg' : g' = g
        · subst hg'; rw [Function.update_self] at h3
          rw [hfinj h3]
        · rw [Function.update_of_ne hg'] at h3
          have := (hI.role_mem (f j0) g' j).mpr ⟨h1, by omega, h3⟩
          rw [hfnone j0] at this; exact absurd this (by simp)
    · rw [hrole_nf a ha]
      constructor
      · intro h
        obtain ⟨h1, h2, h3⟩ := (hI.role_mem a g' j).mp h
        exact ⟨h1, by omega, by rw [upd_ne _ _ _ h2]; exact h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hg' : g' = g
        · subst hg'; rw [Function.update_self] at h3; exact absurd ⟨j, h3⟩ ha
        · rw [Function.update_of_ne hg'] at h3
          exact (hI.role_mem a g' j).mpr ⟨h1, by omega, h3⟩
  · intro g' h1 h2
    rw [endBlock_mem]
    by_cases hg' : g' = g
    · subst hg'; rw [Function.update_self]; exact hfinj
    · rw [Function.update_of_ne hg']; rw [endBlock_nsel] at h2
      exact hI.mem_inj g' h1 (by omega)
  · intro g' h1 h2
    rw [endBlock_grid]
    by_cases hg' : g' = g
    · subst hg'; rw [Function.update_self]; exact hG0wf
    · rw [Function.update_of_ne hg']; rw [endBlock_nsel] at h2
      exact hI.wf g' h1 (by omega)
  · intro g' h1 h2
    rw [endBlock_grid]
    by_cases hg' : g' = g
    · subst hg'; rw [Function.update_self]; exact ratio_of_bal_zero hG0bal hA0 hG0wf
    · rw [Function.update_of_ne hg']; rw [endBlock_nsel] at h2
      exact hI.ratio g' h1 (by omega)
  · exact hI.qp_mem
  · intro a g' j hr y hy
    rw [endBlock_qp] at hy
    rw [endBlock_grid]
    by_cases ha : ∃ j0, f j0 = a
    · obtain ⟨j0, rfl⟩ := ha
      rw [hrole_f] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [Function.update_self]
      exact hG0gp y (mem_selPts.mpr ⟨j0, hy⟩)
    · rw [hrole_nf a ha] at hr
      have := (hold a g' j hr).1
      rw [upd_ne _ _ _ this]
      exact hI.qp_gp a g' j hr y hy
  · exact hI.qp_allp
  · intro a y hy
    rw [endBlock_qp] at hy
    left; rw [endBlock_pub, endBlock_nsel, Function.update_self]
    exact hI.qp_allp a y hy
  · exact hI.allp_len
  · intro g'
    rw [endBlock_pub, endBlock_cnt]
    by_cases hg' : g' = g
    · subst hg'; rw [Function.update_self, hI.allp_len]
    · rw [Function.update_of_ne hg']; exact hI.pub_len g'
  · intro g' h1 h2
    rw [endBlock_init]
    by_cases hg' : g' = g
    · subst hg'; rw [Function.update_self]; exact hG0wf
    · rw [Function.update_of_ne hg']; rw [endBlock_nsel] at h2
      exact hI.init_wf g' h1 (by omega)
  · intro g' h1 h2
    rw [endBlock_init]
    by_cases hg' : g' = g
    · subst hg'; rw [Function.update_self]; exact hG0bal
    · rw [Function.update_of_ne hg']; rw [endBlock_nsel] at h2
      exact hI.init_bal g' h1 (by omega)
  · intro g' h1 h2
    rw [endBlock_init, endBlock_gp]
    by_cases hg' : g' = g
    · subst hg'; simp only [Function.update_self]; exact hG0end
    · rw [Function.update_of_ne hg', Function.update_of_ne hg']; rw [endBlock_nsel] at h2
      exact hI.init_gp g' h1 (by omega)
  · intro g' h1 h2
    rw [endBlock_gp, endBlock_pub]
    rw [endBlock_nsel] at h2
    by_cases hg' : g' = g
    · subst hg'
      rw [Function.update_self, PsetOf_update_ne _ _ (by omega)]
      simp only [hgdef, Nat.add_sub_cancel]
      set R := (List.finRange 5).flatMap (fun j => st.recent (f j))
      have hsub : insert 0 (insert 1 (selPts st f).toFinset) \ PsetOf st.pub st.nsel ⊆
          R.toFinset := by
        intro x hx
        simp only [mem_sdiff, mem_insert, List.mem_toFinset, PsetOf] at hx
        obtain ⟨h1', h2'⟩ := hx
        push Not at h2'
        rcases h1' with h | h | h
        · exact absurd h h2'.1
        · exact absurd h h2'.2.1
        · obtain ⟨j, hj⟩ := mem_selPts.mp h
          rcases hI.recent_sub _ x hj with h' | h'
          · exact absurd h' h2'.2.2
          · simp only [R, List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and]
            exact ⟨j, h'⟩
      calc _ ≤ R.toFinset.card := card_le_card hsub
        _ ≤ R.length := List.toFinset_card_le R
        _ = ∑ j, (st.recent (f j)).length := by
          simp only [R, List.length_flatMap]
          rw [Fin.sum_univ_def]
        _ ≤ pr.k := hfsum
    · rw [Function.update_of_ne hg', PsetOf_update_ne _ _ (by omega)]
      exact hI.gp_new g' h1 (by omega)
  · exact hI.log_ok
  · intro τ hτ
    have := hI.log_grp τ hτ
    rw [endBlock_nsel]; exact ⟨this.1, by omega, this.2.2⟩
  · exact hI.log_used
  · intro τ hτ
    rw [endBlock_pub, PsetOf_update_ne _ _ (by have := hI.log_grp τ hτ; omega)]
    exact hI.log_pset τ hτ
  · exact hI.log_nodup
  · exact hI.log_len
  · intro g' h1 h2
    rw [endBlock_init, endBlock_grid, endBlock_log]
    rw [endBlock_nsel] at h2
    by_cases hg' : g' = g
    · rw [hg', Function.update_self, Function.update_self]
      have : st.log.filter (fun τ => decide (τ.grp = g)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro τ hτ; have := hI.log_grp τ hτ; simp; omega
      rw [this]; rfl
    · rw [Function.update_of_ne hg', Function.update_of_ne hg']
      exact hI.chain g' h1 (by omega)
  · rw [endBlock_pub, Function.update_of_ne (by omega)]; exact hI.pub0

end Par

end CakeCutting.DetLB
