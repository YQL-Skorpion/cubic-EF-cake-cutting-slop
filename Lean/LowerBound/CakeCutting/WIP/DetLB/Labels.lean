import CakeCutting.WIP.DetLB.Realize
import CakeCutting.WIP.DetLB.Certify
import CakeCutting.Domination

/-!
# Labeled cells and the transfer-valuation identity (paper: §"Reading one digit in two ways",
paragraph "Labeled cells", eq. `detlb:transfer-valuation`)

Generic part (an allocation `A` and a well-formed group grid `G`):
* `cellOwn A G i r` — the length of grid cell `i` inside the share of `r`;
  `len_eq_cellOwn`, `sum_cellOwn`, `shareVal_Vσ`, `shareVal_Ψ`.
* `Pure` — cell `i` is entirely inside, or disjoint from, the share of `r`; `pure_of_const`,
  `const_of_fab` turn the conclusion of `certify` into purity.
* `lab A G R i` — the label of cell `i` among the agents `R` (or `none` = `*`);
  `len_eq_lab` (length identity), `shareVal_Ψ_lab`.
* `chain_sum` — along a chain of splits, weighted balance sums and weighted length sums change by
  `h (w dst - w src)` and `jlen (w dst - w src)` per split.

Final-state part (`Final pr F A`: reachable final state `F`, envy-free output `A`, and boundary
certification as a hypothesis):
* `exists_L` — the common length `L ∈ (0,1)` of uniform shares (Lemma `detlb:uniform-shares`).
* `pure_group` — the cells of each group grid are pure for the group's paired agents and all
  unselected agents.
* `value_transfer` — eq. `detlb:transfer-valuation`;  `lenC_chain` — the color-length identity
  used by Lemma `detlb:old-grid-length`.
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset Classical

section Generic

variable {n : ℕ} (A : Allocation n)

lemma sum_shareVal (f : ℝ → ℝ) : ∑ j, shareVal A f j = f 1 - f 0 := by
  unfold shareVal
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [fin_telescope (fun c => f (A.pts c)), A.last, A.first]

lemma shareVal_nonneg {f : ℝ → ℝ} (hf : Monotone f) (j : Fin n) : 0 ≤ shareVal A f j := by
  unfold shareVal
  apply sum_nonneg; intro c _; split_ifs
  · exact sub_nonneg.mpr (hf (A.mono (Fin.castSucc_le_succ c)))
  · exact le_rfl

lemma len_eq_shareVal (j : Fin n) : A.len j = shareVal A clamp01 j := rfl

lemma len_nonneg (j : Fin n) : 0 ≤ A.len j := shareVal_nonneg A Valuation.uniform.mono j

lemma sum_len : ∑ j, A.len j = 1 := by
  simp only [len_eq_shareVal]
  rw [sum_shareVal, clamp01_of_mem zero_le_one le_rfl, clamp01_of_mem le_rfl zero_le_one]; ring

/-- Length of grid cell `i` inside the share of `r`. -/
def cellOwn (G : GGrid) (i : ℕ) (r : Fin n) : ℝ := shareVal A (ov (G.lo i) (G.hi i)) r

lemma cellOwn_nonneg (G : GGrid) (i : ℕ) (r : Fin n) : 0 ≤ cellOwn A G i r :=
  shareVal_nonneg A ov_mono r

lemma sum_cellOwn {G : GGrid} (hG : G.WF) {i : ℕ} (hi : i < G.N) :
    ∑ r, cellOwn A G i r = G.len i := by
  unfold cellOwn; rw [sum_shareVal]
  have := hG.bounds i hi
  rw [ov_of_ge this.2.1.le this.2.2, ov_of_le this.2.1.le this.1]; unfold GGrid.len; ring

lemma len_eq_cellOwn {G : GGrid} (hG : G.WF) (r : Fin n) :
    A.len r = ∑ i ∈ range G.N, cellOwn A G i r := by
  have e : (clamp01 : ℝ → ℝ) = fun x => ∑ i ∈ range G.N, ov (G.lo i) (G.hi i) x := by
    funext x; exact (hG.cover x).symm
  rw [len_eq_shareVal, e, shareVal_sum]; rfl

lemma shareVal_Ψ (G : GGrid) (r : Fin n) :
    shareVal A G.Ψ r = ∑ i ∈ range G.N, G.bal i / G.len i * cellOwn A G i r := by
  have e : G.Ψ = fun x => ∑ i ∈ range G.N,
      (fun i x => G.bal i / G.len i * ov (G.lo i) (G.hi i) x) i x := rfl
  rw [e, shareVal_sum]
  apply sum_congr rfl; intro i _; exact shareVal_smul A _ _ r

lemma shareVal_Vσ (G : GGrid) (σ : ℝ) (r : Fin n) :
    shareVal A (G.Vσ σ) r = A.len r + σ * shareVal A G.Ψ r := by
  have e : G.Vσ σ = fun x => clamp01 x + (fun x => σ * G.Ψ x) x := rfl
  rw [e, shareVal_add, shareVal_smul]; rfl

/-- Cell `i` is entirely inside, or disjoint from, the share of `r`. -/
def Pure (G : GGrid) (i : ℕ) (r : Fin n) : Prop :=
  cellOwn A G i r = 0 ∨ cellOwn A G i r = G.len i

lemma pure_of_const {G : GGrid} (hG : G.WF) {i : ℕ} (hi : i < G.N) (r : Fin n)
    (h : ∀ c c', 0 < ovd A (G.lo i) (G.hi i) c → 0 < ovd A (G.lo i) (G.hi i) c' →
      (A.owner c = r ↔ A.owner c' = r)) : Pure A G i r := by
  have hb := hG.bounds i hi
  unfold Pure cellOwn; rw [shareVal_ov]
  by_cases hex : ∃ c0, 0 < ovd A (G.lo i) (G.hi i) c0 ∧ A.owner c0 = r
  · obtain ⟨c0, hc0, ho0⟩ := hex
    right
    have hs : ∑ c, ovd A (G.lo i) (G.hi i) c = G.len i := sum_ovd A hb.1 hb.2.1.le hb.2.2
    rw [← hs]
    apply sum_congr rfl; intro c _
    split_ifs with hc
    · rfl
    · rcases (ovd_nonneg A (G.lo i) (G.hi i) c).lt_or_eq with h' | h'
      · exact absurd ((h c0 c hc0 h').mp ho0) hc
      · exact h'
  · left
    apply sum_eq_zero; intro c _
    split_ifs with hc
    · rcases (ovd_nonneg A (G.lo i) (G.hi i) c).lt_or_eq with h' | h'
      · exact absurd ⟨c, h', hc⟩ hex
      · exact h'.symm
    · rfl

lemma owner_iff_of_fab {a b : Fin n} (hab : a ≠ b) (c : Fin A.m) :
    (A.owner c = b ↔ fab A a b c = 1) ∧ (A.owner c = a ↔ fab A a b c = -1) := by
  unfold fab
  by_cases h1 : A.owner c = b
  · have h2 : A.owner c ≠ a := fun h => hab (h.symm.trans h1)
    rw [ite_eq_left h1, ite_eq_right h2]; norm_num; exact ⟨h1, h2⟩
  · by_cases h2 : A.owner c = a
    · rw [ite_eq_right h1, ite_eq_left h2]; norm_num; exact ⟨h1, h2⟩
    · rw [ite_eq_right h1, ite_eq_right h2]; norm_num; exact ⟨h1, h2⟩

lemma const_of_fab {a b : Fin n} (hab : a ≠ b) {Pc : Fin A.m → Prop}
    (h : ∀ c c', Pc c → Pc c' → fab A a b c = fab A a b c') :
    ∀ r, (r = a ∨ r = b) → ∀ c c', Pc c → Pc c' → (A.owner c = r ↔ A.owner c' = r) := by
  rintro r (rfl | rfl) c c' hc hc'
  · rw [(owner_iff_of_fab A hab c).2, (owner_iff_of_fab A hab c').2, h c c' hc hc']
  · rw [(owner_iff_of_fab A hab c).1, (owner_iff_of_fab A hab c').1, h c c' hc hc']

lemma cellOwn_unique {G : GGrid} (hG : G.WF) {i : ℕ} (hi : i < G.N) {r r' : Fin n}
    (h : cellOwn A G i r = G.len i) (h' : cellOwn A G i r' = G.len i) : r = r' := by
  by_contra hne
  have hpos := hG.len_pos hi
  have hs := sum_cellOwn A hG hi
  have : cellOwn A G i r + cellOwn A G i r' ≤ ∑ x, cellOwn A G i x := by
    rw [← sum_pair hne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => cellOwn_nonneg A G i x)
  linarith

/-- The label of cell `i` among the agents `R` (`none` = `*`). -/
noncomputable def lab (G : GGrid) (R : Finset (Fin n)) (i : ℕ) : Option (Fin n) :=
  if h : ∃ r ∈ R, cellOwn A G i r = G.len i then some (Classical.choose h) else none

lemma lab_mem {G : GGrid} {R : Finset (Fin n)} {i : ℕ} {r : Fin n} (h : lab A G R i = some r) :
    r ∈ R ∧ cellOwn A G i r = G.len i := by
  unfold lab at h
  split_ifs at h with hex
  · cases h; exact Classical.choose_spec hex

lemma cellOwn_eq_lab {G : GGrid} (hG : G.WF) {R : Finset (Fin n)} {i : ℕ} (hi : i < G.N)
    (hpure : ∀ r ∈ R, Pure A G i r) {r : Fin n} (hr : r ∈ R) :
    cellOwn A G i r = if lab A G R i = some r then G.len i else 0 := by
  rcases hpure r hr with h0 | h1
  · rw [h0]; split_ifs with hl
    · have := (lab_mem A hl).2; rw [h0] at this; exact this
    · rfl
  · rw [h1]
    have hex : ∃ r ∈ R, cellOwn A G i r = G.len i := ⟨r, hr, h1⟩
    have hl : lab A G R i = some (Classical.choose hex) := by unfold lab; rw [dite_eq_left hex]
    have := (Classical.choose_spec hex).2
    rw [ite_eq_left (by rw [hl, cellOwn_unique A hG hi this h1])]

/-- Length identity: the share of a labeled agent is the union of its cells. -/
lemma len_eq_lab {G : GGrid} (hG : G.WF) {R : Finset (Fin n)}
    (hpure : ∀ i < G.N, ∀ r ∈ R, Pure A G i r) {r : Fin n} (hr : r ∈ R) :
    A.len r = ∑ i ∈ range G.N, if lab A G R i = some r then G.len i else 0 := by
  rw [len_eq_cellOwn A hG]; apply sum_congr rfl; intro i hi
  exact cellOwn_eq_lab A hG (mem_range.mp hi) (hpure i (mem_range.mp hi)) hr

lemma shareVal_Ψ_lab {G : GGrid} (hG : G.WF) {R : Finset (Fin n)}
    (hpure : ∀ i < G.N, ∀ r ∈ R, Pure A G i r) {r : Fin n} (hr : r ∈ R) :
    shareVal A G.Ψ r = ∑ i ∈ range G.N, if lab A G R i = some r then G.bal i else 0 := by
  rw [shareVal_Ψ]; apply sum_congr rfl; intro i hi
  have hi' := mem_range.mp hi
  rw [cellOwn_eq_lab A hG hi' (hpure i hi') hr]; split_ifs
  · field_simp [(hG.len_pos hi').ne']
  · ring

end Generic

/-! ### Chains of splits -/

section ChainSums

lemma cut_bal_sum {G : GGrid} {i : ℕ} (hi : i < G.N) (y : ℝ) (right : Bool) (h : ℝ)
    (w : ℕ → ℝ) :
    ∑ j ∈ range (G.cut i y right h).N, (G.cut i y right h).bal j * w j =
      ∑ j ∈ range G.N, G.bal j * w j + h * (w G.N - w i) := by
  rw [GGrid.cut_N, GGrid.cut_sum hi, ← sum_erase_add _ _ (mem_range.mpr hi)]
  rw [GGrid.cut_bal_new, GGrid.cut_bal_old hi.ne]
  have : ∑ j ∈ (range G.N).erase i, (G.cut i y right h).bal j * w j =
      ∑ j ∈ (range G.N).erase i, G.bal j * w j := by
    apply sum_congr rfl; intro j hj
    obtain ⟨hji, hj⟩ := mem_erase.mp hj
    rw [GGrid.cut_bal_ne (mem_range.mp hj).ne hji]
  rw [this]; ring

lemma cut_len_sum {G : GGrid} {i : ℕ} (hi : i < G.N) (y : ℝ) (right : Bool) (h : ℝ)
    (w : ℕ → ℝ) :
    ∑ j ∈ range (G.cut i y right h).N, (G.cut i y right h).len j * w j =
      ∑ j ∈ range G.N, G.len j * w j +
        (if right then G.hi i - y else y - G.lo i) * (w G.N - w i) := by
  rw [GGrid.cut_N, GGrid.cut_sum hi, ← sum_erase_add _ _ (mem_range.mpr hi)]
  have e1 : (G.cut i y right h).len G.N = if right then G.hi i - y else y - G.lo i := by
    unfold GGrid.len; rw [GGrid.cut_lo_new, GGrid.cut_hi_new]; cases right <;> simp
  have e2 : (G.cut i y right h).len i = G.len i - (if right then G.hi i - y else y - G.lo i) := by
    unfold GGrid.len; rw [GGrid.cut_lo_old hi.ne, GGrid.cut_hi_old hi.ne]
    cases right <;> simp
  rw [e1, e2]
  have : ∑ j ∈ (range G.N).erase i, (G.cut i y right h).len j * w j =
      ∑ j ∈ (range G.N).erase i, G.len j * w j := by
    apply sum_congr rfl; intro j hj
    obtain ⟨hji, hj⟩ := mem_erase.mp hj
    unfold GGrid.len
    rw [GGrid.cut_lo_ne (mem_range.mp hj).ne hji, GGrid.cut_hi_ne (mem_range.mp hj).ne hji]
  rw [this]; ring

namespace Par

variable {pr : Par}

/-- Weighted balance and length sums along a chain of splits. -/
theorem chain_sum (w : ℕ → ℝ) : ∀ (l : List Tr) (G0 G : GGrid), pr.Chain G0 l G →
    (∀ τ ∈ l, pr.TrOK τ) →
    (∑ i ∈ range G.N, G.bal i * w i = ∑ i ∈ range G0.N, G0.bal i * w i +
        (l.map fun τ => pr.h τ * (w (dst τ) - w τ.src)).sum) ∧
    (∑ i ∈ range G.N, G.len i * w i = ∑ i ∈ range G0.N, G0.len i * w i +
        (l.map fun τ => jlen τ * (w (dst τ) - w τ.src)).sum) := by
  intro l
  induction l with
  | nil =>
    intro G0 G h _
    simp only [Chain] at h; subst h; simp
  | cons τ l ih =>
    intro G0 G h hok
    obtain ⟨hb, hc⟩ := h
    obtain ⟨-, hsrc, -⟩ := hok τ (by simp)
    obtain ⟨ih1, ih2⟩ := ih _ _ hc (fun σ hσ => hok σ (by simp [hσ]))
    have e1 := cut_bal_sum hsrc τ.y τ.right (pr.h τ) w
    have e2 := cut_len_sum hsrc τ.y τ.right (pr.h τ) w
    have ha : pr.after τ = τ.before.cut τ.src τ.y τ.right (pr.h τ) := rfl
    rw [← ha, hb] at e1 e2
    simp only [List.map_cons, List.sum_cons]
    constructor
    · rw [ih1, e1]; unfold dst; rw [hb]; ring
    · rw [ih2, e2]; unfold dst jlen; rw [hb]; ring

end Par

end ChainSums

/-! ### The final state -/

namespace Par

/-- The final situation: reachable final state `F` (all groups selected), envy-free output `A`
on the realized profile, and boundary certification (Lemma `detlb:boundary-certification`) for
the run that produced `A`. -/
structure Final {n : ℕ} (pr : Par) (F : St n) (A : Allocation n) : Prop where
  good : pr.Good
  hN : n = pr.n
  inv : pr.Inv F
  nsel : F.nsel = pr.k
  ef : EnvyFree (profOf F) A
  cert : ∀ a b : Fin n, A.value (profOf F a) b = A.value (profOf F a) a →
    ∀ x₁ x₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 1 → (∀ t ∈ F.qp a, t ≤ x₁ ∨ x₂ ≤ t) →
    ∀ c c' : Fin A.m, 0 < ovd A x₁ x₂ c → 0 < ovd A x₁ x₂ c' → fab A a b c = fab A a b c'

variable {pr : Par} {n : ℕ}

/-- Unselected agents. -/
def unsel (F : St n) : Finset (Fin n) := univ.filter (fun a => F.role a = none)

/-- Uniform agents: unselected agents and observers. -/
def Unif (F : St n) (a : Fin n) : Prop := F.role a = none ∨ ∃ g, F.role a = some (g, 4)

/-- The agents labeling the cells of group `g`: its four paired agents and the unselected
agents. -/
def Rset (F : St n) (g : ℕ) : Finset (Fin n) :=
  univ.filter (fun a => F.role a = none ∨ ∃ j : Fin 5, j.val < 4 ∧ F.role a = some (g, j))

/-- Labels of the cells of group `g`. -/
noncomputable def glab (A : Allocation n) (F : St n) (g : ℕ) : ℕ → Option (Fin n) :=
  lab A (F.grid g) (Rset F g)

/-- Indicator of a color. -/
noncomputable def ind (o c : Option (Fin n)) : ℝ := if o = c then 1 else 0

/-- `χ_τ(c)`: `+1` if the new cell has final color `c`, `-1` if the source cell has. -/
noncomputable def chi (A : Allocation n) (F : St n) (c : Option (Fin n)) (τ : Tr) : ℝ :=
  ind (glab A F τ.grp (dst τ)) c - ind (glab A F τ.grp τ.src) c

/-- The log of group `g`. -/
def glog (F : St n) (g : ℕ) : List Tr := F.log.filter (fun τ => τ.grp = g)

def partner (j : Fin 5) : Fin 5 := ![1, 0, 3, 2, 4] j

lemma sgn_partner (j : Fin 5) : sgn (partner j) = sgn j := by
  fin_cases j <;> simp [partner, sgn]

lemma partner_ne (j : Fin 5) (hj : j.val < 4) : partner j ≠ j := by
  fin_cases j <;> simp [partner] at *

lemma partner_lt (j : Fin 5) (hj : j.val < 4) : (partner j).val < 4 := by
  fin_cases j <;> simp [partner] at *

lemma sgn_four : sgn 4 = 0 := by unfold sgn; norm_num

variable {F : St n} {A : Allocation n}

lemma Final.nsel_le (hF : pr.Final F A) {g : ℕ} (hg : g ≤ pr.k) : g ≤ F.nsel := by
  rw [hF.nsel]; exact hg

lemma Final.role_mem' (hF : pr.Final F A) {g : ℕ} (hg1 : 1 ≤ g) (hgk : g ≤ pr.k) (j : Fin 5) :
    F.role (F.mem g j) = some (g, j) :=
  (hF.inv.role_mem _ g j).mpr ⟨hg1, hF.nsel_le hgk, rfl⟩

lemma Final.value_eq (hF : pr.Final F A) (a j : Fin n) :
    A.value (profOf F a) j = shareVal A (agentV F a) j := by
  rw [value_eq_shareVal, profOf_V hF.good hF.inv]

lemma Final.value_unif (hF : pr.Final F A) {a : Fin n} (ha : Unif F a) (j : Fin n) :
    A.value (profOf F a) j = A.len j := by
  rw [hF.value_eq, len_eq_shareVal]
  rcases ha with h | ⟨g, h⟩
  · rw [agentV_none h]
  · rw [agentV_some h]
    congr 1; funext x; unfold GGrid.Vσ; rw [sgn_four]; ring

lemma Final.card_unsel5 (hF : pr.Final F A) : 5 * pr.k ≤ (unsel F).card := by
  have h1 := Par.card_unsel hF.inv
  have h2 := hF.good.hn
  rw [hF.nsel] at h1
  have h3 := hF.hN
  unfold unsel; omega

/-- The common length `L` of uniform shares (Lemma `detlb:uniform-shares`). -/
theorem Final.exists_L (hF : pr.Final F A) :
    ∃ L : ℝ, (∀ a, Unif F a → A.len a = L) ∧ (∀ a, A.len a ≤ L) ∧ 0 < L ∧ L < 1 := by
  set U := univ.filter (Unif F)
  have hsub : unsel F ⊆ U := by
    intro a ha; simp only [unsel, mem_filter, mem_univ, true_and] at ha
    simp only [U, mem_filter, mem_univ, true_and]; exact Or.inl ha
  have hk := hF.good.k1
  have hU5 : 5 ≤ U.card := le_trans (by omega) ((hF.card_unsel5).trans (card_le_card hsub))
  have hUne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨L, hL1, hL2, hL3, hL4⟩ := Domination.uniform_shares A.len (len_nonneg A) (sum_len A) U
    hUne (fun u hu a => by
      have hu' : Unif F u := by simpa [U] using hu
      have := hF.ef u a
      rwa [hF.value_unif hu', hF.value_unif hu'] at this)
  refine ⟨L, fun a ha => hL1 a (by simpa [U] using ha), hL2, ?_, ?_⟩
  · have : (0 : ℝ) < 1 / (Fintype.card (Fin n) : ℝ) := by
      have : 0 < n := by have := hF.good.hn; rw [hF.hN]; omega
      simp only [Fintype.card_fin]; positivity
    linarith
  · have : (1 : ℝ) / U.card < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < U.card)
    linarith

lemma prof_eq_of_role {a b : Fin n} {g : ℕ} {j j' : Fin 5}
    (ha : F.role a = some (g, j)) (hb : F.role b = some (g, j')) (hs : sgn j = sgn j') :
    profOf F a = profOf F b := by
  unfold profOf; rw [agentV_some ha, agentV_some hb, hs]

/-- Purity of the cells of group `g` for the agents of `Rset F g` (boundary certification with a
partner, or with the observer for unselected agents). -/
theorem Final.pure_group (hF : pr.Final F A) {g : ℕ} (hg1 : 1 ≤ g) (hgk : g ≤ pr.k) {i : ℕ}
    (hi : i < (F.grid g).N) {r : Fin n} (hr : r ∈ Rset F g) : Pure A (F.grid g) i r := by
  have hI := hF.inv
  have hgn := hF.nsel_le hgk
  have hwf := hI.wf g hg1 hgn
  have hb := hwf.bounds i hi
  have hfree : ∀ a j, F.role a = some (g, j) → ∀ t ∈ F.qp a,
      t ≤ (F.grid g).lo i ∨ (F.grid g).hi i ≤ t :=
    fun a j ha t ht => (hI.qp_gp a g j ha t ht).2.2 i hi
  obtain ⟨L, hL, -, -, -⟩ := hF.exists_L
  simp only [Rset, mem_filter, mem_univ, true_and] at hr
  rcases hr with hr | ⟨j, hj, hr⟩
  · have ho := hF.role_mem' hg1 hgk 4
    generalize F.mem g 4 = o at ho
    have hor : o ≠ r := by intro h; rw [h, hr] at ho; exact absurd ho (by simp)
    have htie : A.value (profOf F o) r = A.value (profOf F o) o := by
      have hou : Unif F o := Or.inr ⟨g, ho⟩
      rw [hF.value_unif hou, hF.value_unif hou, hL r (Or.inl hr), hL o hou]
    have hc := hF.cert o r htie _ _ hb.1 hb.2.1.le hb.2.2 (hfree o 4 ho)
    exact pure_of_const A hwf hi r (const_of_fab A hor hc r (Or.inr rfl))
  · have hb' := hF.role_mem' hg1 hgk (partner j)
    generalize F.mem g (partner j) = b at hb'
    have hrb : r ≠ b := by
      intro h; rw [h, hb'] at hr
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hr
      exact partner_ne j hj hr
    have hpe := prof_eq_of_role hb' hr (sgn_partner j)
    have htie : A.value (profOf F r) b = A.value (profOf F r) r := by
      apply le_antisymm (hF.ef r b)
      have := hF.ef b r; rwa [hpe] at this
    have hc := hF.cert r b htie _ _ hb.1 hb.2.1.le hb.2.2 (hfree r j hr)
    exact pure_of_const A hwf hi r (const_of_fab A hrb hc r (Or.inl rfl))

/-- Length identity for group `g`. -/
theorem Final.len_lab (hF : pr.Final F A) {g : ℕ} (hg1 : 1 ≤ g) (hgk : g ≤ pr.k) {r : Fin n}
    (hr : r ∈ Rset F g) :
    A.len r = ∑ i ∈ range (F.grid g).N, if glab A F g i = some r then (F.grid g).len i else 0 :=
  len_eq_lab A (hF.inv.wf g hg1 (hF.nsel_le hgk))
    (fun _ hi _ hr => hF.pure_group hg1 hgk hi hr) hr

/-- Eq. `detlb:transfer-valuation`: a member `a` (sign `sgn j`) of group `g` values the share of
`r ∈ Rset F g` at `|A_r| + σ Σ_τ h_τ χ_τ(r)`, the sum over the transfers of group `g`. -/
theorem Final.value_transfer (hF : pr.Final F A) {g : ℕ} (hg1 : 1 ≤ g) (hgk : g ≤ pr.k)
    {a : Fin n} {j : Fin 5} (ha : F.role a = some (g, j)) {r : Fin n} (hr : r ∈ Rset F g) :
    A.value (profOf F a) r =
      A.len r + sgn j * ((glog F g).map fun τ => pr.h τ * chi A F (some r) τ).sum := by
  have hI := hF.inv
  have hgn := hF.nsel_le hgk
  have hwf := hI.wf g hg1 hgn
  rw [hF.value_eq, agentV_some ha, shareVal_Vσ,
    shareVal_Ψ_lab A hwf (fun _ hi _ hr => hF.pure_group hg1 hgk hi hr) hr]
  congr 2
  have hok : ∀ τ ∈ glog F g, pr.TrOK τ := fun τ hτ => hI.log_ok τ (List.mem_of_mem_filter hτ)
  obtain ⟨h1, -⟩ := chain_sum (pr := pr) (fun i => ind (glab A F g i) (some r)) _ _ _
    (hI.chain g hg1 hgn) hok
  have e0 : ∑ i ∈ range (F.init g).N, (F.init g).bal i * ind (glab A F g i) (some r) = 0 := by
    apply sum_eq_zero; intro i _; rw [hI.init_bal g hg1 hgn]; ring
  have e1 : ∑ i ∈ range (F.grid g).N,
      (if lab A (F.grid g) (Rset F g) i = some r then (F.grid g).bal i else 0) =
      ∑ i ∈ range (F.grid g).N, (F.grid g).bal i * ind (glab A F g i) (some r) := by
    apply sum_congr rfl; intro i _; unfold ind glab; split_ifs <;> ring
  rw [e1, h1, e0, zero_add]
  congr 1
  apply List.map_congr_left
  intro τ hτ
  have hg : τ.grp = g := by simpa using (List.mem_filter.mp hτ).2
  unfold chi; rw [hg]

/-- Color lengths along the chain of group `g` (used for Lemma `detlb:old-grid-length`). -/
theorem Final.lenC_chain (hF : pr.Final F A) {g : ℕ} (hg1 : 1 ≤ g) (hgk : g ≤ pr.k)
    (c : Option (Fin n)) :
    ∑ i ∈ range (F.grid g).N, (F.grid g).len i * ind (glab A F g i) c =
      ∑ i ∈ range (F.init g).N, (F.init g).len i * ind (glab A F g i) c +
        ((glog F g).map fun τ => jlen τ * chi A F c τ).sum := by
  have hI := hF.inv
  have hgn := hF.nsel_le hgk
  have hok : ∀ τ ∈ glog F g, pr.TrOK τ := fun τ hτ => hI.log_ok τ (List.mem_of_mem_filter hτ)
  obtain ⟨-, h2⟩ := chain_sum (pr := pr) (fun i => ind (glab A F g i) c) _ _ _
    (hI.chain g hg1 hgn) hok
  rw [h2]
  congr 2
  apply List.map_congr_left
  intro τ hτ
  have hg : τ.grp = g := by simpa using (List.mem_filter.mp hτ).2
  unfold chi; rw [hg]

end Par

end CakeCutting.DetLB
