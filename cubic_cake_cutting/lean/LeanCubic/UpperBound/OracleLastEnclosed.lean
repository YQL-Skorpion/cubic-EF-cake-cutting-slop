import LeanCubic.UpperBound.ProtocolDriver
import LeanCubic.UpperBound.TrialToolkit

/-!
# The enclosed last scale (Lemma C.5 at an enclosed entrance)

This module gives a self-contained `RWTree` protocol, with a verified return, for an enclosed call
at the last scale `j = H + 1` (`H = GlobalComplexity.levelsH K`) of *Optimal Query Complexity of
Exact Envy-Free Cake Cutting* (Appendix C.4, Lemma C.5, enclosed entrance mode, together with the
class readings of Appendix D and Section 3.2(c)).

## The setting

An enclosing level-`H` trial hands us a working slot `W` of the cake, a buyer-class partition
`cls : Fin k → Fin numCls` with representatives `clsRep`, and a modeled score table `A_mod` in units
of a reference buyer `ref` (the reader supplied by the preceding private depot). Buyers in one class
share one normalized measure on new cake, namely that of their class representative, their
*incoming reader*. They keep individual scores for old holdings. A title is *monochromatic* if all
its open readers lie in one class, and an open edge is *active* if its title is not monochromatic.

## The protocol (`runEnclosedLast`)

1. Each class representative reads `W` once (`numCls ≤ k` queries).
2. At the last scale the reference measures all new cake. We take an optimal matching `M` of
   `A_mod`, its minimum supporting subsidies, and an equal share of the surplus, and the reference
   cuts `W` into consecutive grants of exactly these reference values (`k - 1` cut queries, as in
   `LastScale.plain_slot_completion`). This is an exact modeled allocation.
3. We verify it in the incoming measures. A monochromatic title needs one incoming reading, by the
   representative of its class, and an active edge needs one reading by the incoming reader of its
   buyer (Lemma C.5, cost paragraph, and `LastScale.enclosed_entrance_cost`).
4. If some open edge shows an incoming normalized share that differs from the modeled share by at
   least `discGap k = (1000k)^{-18000}`, we return that grant as a concrete discrepancy slot between
   the incoming reader and the reference. Otherwise we return the completed slot, whose incoming
   rows are favorites up to `2 (1000k)^{-18000} vW`.

## Main results

* `EnclosedLastInput`, `EnclosedLastInput.Hyp`: the inputs and the entrance hypotheses.
* `EnclosedLastOutcome`, `EnclosedLastOutcome.Valid`: the four returns that the enclosing level-`H`
  loop handles (completed slot, continued slot with a certified `PhaseLeafEvent`, graph split, and a
  measured discrepancy), and `EnclosedLastOutcome.Charged`, their query charges.
* `runEnclosedLast_spec`: the protocol is a valid `RWTree.Spec` with the explicit query count
  `enclosedQueryCount = numCls + (k - 1) + #monochromatic titles + #active edges`.
* `enclosedQueryCount_le_trialW` and `runEnclosedLast_specDep`: above the population cutoff, with at
  most `601 A_H` active edges, the count is at most `trialW C_w_lastEnclosed K (H + 1)`.
* `slotCompleted_shortfall_of_agree`, `slotCompleted_shortfall_le_eps_g` and
  `exists_disagreeing_grant`: how the enclosing audit uses a completed slot. If every buyer agrees
  with its incoming reader up to `τ` on the grants, its true row shortfall is at most
  `(2 (1000k)^{-18000} + 2τ) vW`, which is at most `ε_g vW` for `τ ≤ ε_g / 4`. Otherwise a grant is
  a concrete disagreement slot inside `W`.
* `shortfall_of_entrance_modes`: both entrance tolerances of the enclosing loop,
  `u_{H+1} vW` and `(a_{H+1} / k) vW`, give the entrance hypothesis.

## Which returns occur

`decideReturn_cases` shows that this protocol returns only a completed slot or a discrepancy. A
completed slot is required to be an exact favorite in the modeled measure and a favorite up to
`2 (1000k)^{-18000} vW` in the incoming measures, and the enclosing audit absorbs that error inside
`ε_g`. Under this guarantee a sub-threshold disagreement never has to be turned into a lead, so the
payment returns of Lemma C.5 (a funded exchange halving a degree, ordinary placements, private-price
deletions, and the graph split after pruning) are not needed here. They stay in
`EnclosedLastOutcome` with their validity conditions, for a protocol that must complete exactly in
the incoming measures. Note also that a discrepancy is returned whenever two incoming readers
differ by `(1000k)^{-18000}` on a grant, in particular whenever two classes have measurably different
measures there.
-/

namespace LeanCubic.UpperBound.OracleLastEnclosed

open LeanCubic.UpperBound
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Constants -/

/-- Exponent of the discrepancy threshold returned to the enclosing Section F.5 audit. -/
def c_disc : ℕ := 18000

/-- The discrepancy threshold `(1000k)^{-18000}` between two normalized shares. It is irreducible,
so that elaboration never unfolds the large power. -/
@[irreducible] noncomputable def discGap (k : ℕ) : ℝ := ((1000 * (k : ℝ)) ^ c_disc)⁻¹

lemma discGap_pos {k : ℕ} (hk : 1 ≤ k) : 0 < discGap k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold discGap
  positivity

/-- The entrance shortfall tolerance `(1000k)^{-3}` under which the last-scale subsidies fit into the
working slot (`LastScale.cube_mul_tau0_le`). Both entrance modes of the spec satisfy it
(`u_cont_tol_le_entranceTol`, `a_tol_div_le_entranceTol`). -/
noncomputable def entranceTol (k : ℕ) : ℝ := 1 / (1000 * (k : ℝ)) ^ 3

/-! ## Part 2: Cutting the working slot into consecutive grants -/

/-- Cut the slot `S` into consecutive grants for the titles of `ls`, in order, in the measure of the
reference reader `r`. Each title but the last receives the prefix of value `tgt l` (the cut point is
clamped to `S`), and the last title receives the rest. -/
noncomputable def cutSlotsList {n k : ℕ} (r : Fin n) (tgt : Fin k → ℝ) :
    CakeSlot → List (Fin k) → RWTree n (Fin k → CakeSlot)
  | S, [] => .pure (fun _ => S)
  | S, [_] => .pure (fun _ => S)
  | S, l :: l₂ :: ls => .cut r S.leftEnd (tgt l) (fun y =>
      (cutSlotsList r tgt (S.suffixAt y) (l₂ :: ls)).map
        (fun f => Function.update f l (S.prefixAt y)))

/-- What `cutSlotsList` produces on the slot `S` for the titles `ls`: each title of `ls` receives a
piece of `S` worth its target to the reader, different titles of `ls` receive disjoint pieces, and
the pieces cover `S`. -/
def CutPost {n k : ℕ} (V : Fin n → CakeValuation) (r : Fin n) (tgt : Fin k → ℝ)
    (ls : List (Fin k)) (S : CakeSlot) (f : Fin k → CakeSlot) : Prop :=
  (∀ l ∈ ls, (V r).val (f l).toSet = tgt l ∧ (f l).toSet ⊆ S.toSet) ∧
  (∀ l₁ ∈ ls, ∀ l₂ ∈ ls, l₁ ≠ l₂ → Disjoint (f l₁).toSet (f l₂).toSet) ∧
  (∀ x ∈ S.toSet, ∃ l ∈ ls, x ∈ (f l).toSet)

lemma val_slot_eq_val_Icc (v : CakeValuation) (S : CakeSlot) :
    v.val S.toSet = v.val (Set.Icc S.leftEnd S.rightEnd) :=
  val_Ioc_eq_val_Icc v S.hLe

lemma val_prefixAt_add_suffixAt (v : CakeValuation) (S : CakeSlot) (y : ℝ) :
    v.val (S.prefixAt y).toSet + v.val (S.suffixAt y).toSet = v.val S.toSet := by
  rw [← S.prefixAt_union_suffixAt y,
    v.val_union_disjoint (S.disjoint_prefixAt_suffixAt y) (S.suffixAt y).measurableSet]

/-- The prefix cut at a reply of a cut query of target `t ≤ v(S)` from the left end of `S` is worth
exactly `t`. -/
lemma val_prefixAt_of_cut (v : CakeValuation) (S : CakeSlot) {y t : ℝ}
    (hy : S.leftEnd ≤ y) (hval : v.val (Set.Icc S.leftEnd y) = t) (ht : t ≤ v.val S.toSet) :
    v.val (S.prefixAt y).toSet = t := by
  by_cases hyr : y ≤ S.rightEnd
  · have hc : S.clamp y = y := S.clamp_eq_of_mem hy hyr
    change v.val (Set.Ioc S.leftEnd (S.clamp y)) = t
    rw [hc, val_Ioc_eq_val_Icc v hy, hval]
  · have hc : S.clamp y = S.rightEnd := by
      unfold CakeSlot.clamp
      rw [min_eq_right (le_of_lt (not_le.mp hyr)), max_eq_right S.hLe]
    have hP : (S.prefixAt y).toSet = S.toSet := by
      change Set.Ioc S.leftEnd (S.clamp y) = Set.Ioc S.leftEnd S.rightEnd
      rw [hc]
    rw [hP]
    apply le_antisymm _ ht
    rw [← hval]
    exact v.val_mono (Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc le_rfl (le_of_lt (not_le.mp hyr))))

lemma sum_map_nonneg_of_nonneg {k : ℕ} {tgt : Fin k → ℝ} (htgt : ∀ l, 0 ≤ tgt l)
    (ls : List (Fin k)) : 0 ≤ (ls.map tgt).sum :=
  List.sum_nonneg (fun a ha => by
    obtain ⟨l', _, rfl⟩ := List.mem_map.mp ha
    exact htgt l')

/-- `cutSlotsList` is a valid Robertson–Webb subroutine that uses `|ls| - 1` cut queries and divides
`S` into the prescribed grants, whenever the targets are nonnegative and add up to the reader's
value of `S`. -/
theorem cutSlotsList_spec {n k : ℕ} (V : Fin n → CakeValuation) (r : Fin n) (tgt : Fin k → ℝ)
    (htgt : ∀ l, 0 ≤ tgt l) :
    ∀ (ls : List (Fin k)) (S : CakeSlot), ls ≠ [] → ls.Nodup →
      (ls.map tgt).sum = (V r).val S.toSet →
      RWTree.Spec V (CutPost V r tgt ls S) (ls.length - 1) (cutSlotsList r tgt S ls)
  | [], _, hne, _, _ => absurd rfl hne
  | [l], S, _, _, hsum => by
      refine RWTree.Spec.pure ⟨?_, ?_, ?_⟩
      · intro l' hl'
        rw [List.mem_singleton] at hl'
        subst hl'
        exact ⟨by simpa using hsum.symm, le_rfl⟩
      · intro l₁ h₁ l₂ h₂ h12
        rw [List.mem_singleton] at h₁ h₂
        exact absurd (h₁.trans h₂.symm) h12
      · intro x hx
        exact ⟨l, List.mem_singleton_self l, hx⟩
  | l :: l₂ :: ls, S, _, hnd, hsum => by
      have hnd' : (l₂ :: ls).Nodup := hnd.of_cons
      have hl_notin : l ∉ l₂ :: ls := (List.nodup_cons.mp hnd).1
      have hrest_nonneg := sum_map_nonneg_of_nonneg htgt (l₂ :: ls)
      have hsum' : tgt l + ((l₂ :: ls).map tgt).sum = (V r).val S.toSet := by
        rw [← hsum]; simp
      have hle_slot : tgt l ≤ (V r).val S.toSet := by linarith
      have hslot_le : (V r).val S.toSet ≤ (V r).val (Set.Icc S.leftEnd 1) := by
        rw [val_slot_eq_val_Icc]
        exact (V r).val_mono (Set.Icc_subset_Icc le_rfl S.hRight)
      have hlen : (l :: l₂ :: ls).length - 1 = ((l₂ :: ls).length - 1) + 1 := by simp
      rw [hlen]
      refine RWTree.Spec.cut S.hLeft (S.hLe.trans S.hRight) (htgt l) (hle_slot.trans hslot_le) ?_
      intro y hy hy1 hval
      have hP := val_prefixAt_of_cut (V r) S hy hval hle_slot
      have hPT := val_prefixAt_add_suffixAt (V r) S y
      have hrest : ((l₂ :: ls).map tgt).sum = (V r).val (S.suffixAt y).toSet := by linarith
      have hsub := cutSlotsList_spec V r tgt htgt (l₂ :: ls) (S.suffixAt y)
        (List.cons_ne_nil _ _) hnd' hrest
      refine RWTree.Spec.map hsub ?_
      rintro f ⟨hf1, hf2, hf3⟩
      have hupd_ne : ∀ l', l' ≠ l → Function.update f l (S.prefixAt y) l' = f l' :=
        fun l' h => Function.update_of_ne h _ _
      have hupd_eq : Function.update f l (S.prefixAt y) l = S.prefixAt y :=
        Function.update_self _ _ _
      have hne_of_mem : ∀ l', l' ∈ l₂ :: ls → l' ≠ l := fun l' h h' => hl_notin (h' ▸ h)
      have hdisj_first : ∀ l' ∈ l₂ :: ls, Disjoint (S.prefixAt y).toSet (f l').toSet :=
        fun l' h => Set.disjoint_of_subset_right (hf1 l' h).2 (S.disjoint_prefixAt_suffixAt y)
      refine ⟨?_, ?_, ?_⟩
      · intro l' hl'
        rcases List.mem_cons.mp hl' with rfl | h'
        · rw [hupd_eq]
          exact ⟨hP, S.prefixAt_subset y⟩
        · rw [hupd_ne l' (hne_of_mem l' h')]
          exact ⟨(hf1 l' h').1, (hf1 l' h').2.trans (S.suffixAt_subset y)⟩
      · intro l₁ h₁ l₂' h₂ h12
        rcases List.mem_cons.mp h₁ with rfl | h₁'
        · rcases List.mem_cons.mp h₂ with rfl | h₂'
          · exact absurd rfl h12
          · rw [hupd_eq, hupd_ne l₂' (hne_of_mem l₂' h₂')]
            exact hdisj_first l₂' h₂'
        · rcases List.mem_cons.mp h₂ with rfl | h₂'
          · rw [hupd_eq, hupd_ne l₁ (hne_of_mem l₁ h₁')]
            exact (hdisj_first l₁ h₁').symm
          · rw [hupd_ne l₁ (hne_of_mem l₁ h₁'), hupd_ne l₂' (hne_of_mem l₂' h₂')]
            exact hf2 l₁ h₁' l₂' h₂' h12
      · intro x hx
        rw [← S.prefixAt_union_suffixAt y] at hx
        rcases hx with hxP | hxT
        · exact ⟨l, List.mem_cons_self, by rw [hupd_eq]; exact hxP⟩
        · obtain ⟨l', hl', hxl'⟩ := hf3 x hxT
          exact ⟨l', List.mem_cons_of_mem _ hl', by rw [hupd_ne l' (hne_of_mem l' hl')]; exact hxl'⟩

/-- The grants of all `k` titles, cut in title order. -/
noncomputable def cutGrantSlots {n k : ℕ} (r : Fin n) (tgt : Fin k → ℝ) (W : CakeSlot) :
    RWTree n (Fin k → CakeSlot) :=
  cutSlotsList r tgt W (List.finRange k)

/-- The grants partition the slot. -/
def IsGrantPartition {k : ℕ} (W : CakeSlot) (g : Fin k → CakeSlot) : Prop :=
  (∀ b, (g b).toSet ⊆ W.toSet) ∧
  (Pairwise fun b₁ b₂ : Fin k => Disjoint (g b₁).toSet (g b₂).toSet) ∧
  (⋃ b, (g b).toSet) = W.toSet

theorem cutGrantSlots_spec {n k : ℕ} (V : Fin n → CakeValuation) (r : Fin n) (tgt : Fin k → ℝ)
    (W : CakeSlot) (hk : 1 ≤ k) (htgt : ∀ l, 0 ≤ tgt l)
    (hsum : ∑ l, tgt l = (V r).val W.toSet) :
    RWTree.Spec V (fun g => IsGrantPartition W g ∧ ∀ l, (V r).val (g l).toSet = tgt l)
      (k - 1) (cutGrantSlots r tgt W) := by
  have hne : List.finRange k ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_finRange] at this
    simp at this
    omega
  have hsum' : ((List.finRange k).map tgt).sum = (V r).val W.toSet := by
    rw [← Fin.sum_univ_def, hsum]
  have hspec := cutSlotsList_spec V r tgt htgt (List.finRange k) W hne (List.nodup_finRange k) hsum'
  rw [List.length_finRange] at hspec
  refine hspec.mono_post ?_
  rintro g ⟨h1, h2, h3⟩
  refine ⟨⟨fun b => (h1 b (List.mem_finRange b)).2, fun b₁ b₂ h12 =>
    h2 b₁ (List.mem_finRange b₁) b₂ (List.mem_finRange b₂) h12, ?_⟩,
    fun l => (h1 l (List.mem_finRange l)).1⟩
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun b => (h1 b (List.mem_finRange b)).2
  · intro x hx
    obtain ⟨l, _, hxl⟩ := h3 x hx
    exact Set.mem_iUnion.mpr ⟨l, hxl⟩

/-! ## Part 3: Inputs, entrance hypotheses, and the four returns -/

/-- The data that an enclosing level-`H` trial hands to its last-scale child on a working slot. -/
structure EnclosedLastInput (n K k : ℕ) where
  /-- The participating buyers. -/
  buyers : Fin k ↪ Fin n
  /-- Embedding of the buyers into the enclosing phase frame. -/
  inPB : Fin k ↪ Fin K
  /-- Embedding of the titles into the enclosing phase frame. -/
  inPT : Fin k ↪ Fin K
  /-- The open comparison graph. -/
  G : BipOpenGraph (Fin k) (Fin k)
  /-- The entrance matching. -/
  M₀ : Fin k ≃ Fin k
  /-- Number of retained buyer classes of the enclosing level. -/
  numCls : ℕ
  /-- The class of each buyer. -/
  cls : Fin k → Fin numCls
  /-- The representative (incoming reader) of each class. -/
  clsRep : Fin numCls → Fin k
  /-- The reference buyer, whose measure models all new cake. -/
  ref : Fin k
  /-- The working slot. -/
  W_slot : CakeSlot
  /-- The recorded reference value of the working slot. -/
  vW : ℝ
  /-- The modeled scores of old holdings, in unnormalized reference units. -/
  A_mod : Fin k → Fin k → ℝ

namespace EnclosedLastInput

variable {n K k : ℕ} (inp : EnclosedLastInput n K k)

/-- The incoming reader of buyer `a`: the representative of its class. -/
def rep (a : Fin k) : Fin k := inp.clsRep (inp.cls a)

/-- A title is monochromatic if all its open readers lie in one class. -/
def IsMonoTitle (l : Fin k) : Prop :=
  ∃ c : Fin inp.numCls, ∀ x ∈ inp.G.readers l, inp.cls x = c

instance instDecidableIsMonoTitle : DecidablePred inp.IsMonoTitle := fun l => by
  unfold IsMonoTitle
  infer_instance

/-- The monochromatic titles. Each needs one incoming reading. -/
def monoTitles : Finset (Fin k) :=
  Finset.univ.filter inp.IsMonoTitle

/-- The active edges: open edges whose title is not monochromatic. Each needs one incoming
reading. -/
def activeEdges : Finset (Fin k × Fin k) :=
  inp.G.edges.filter (fun e => ¬ inp.IsMonoTitle e.2)

/-- The incoming reader of a monochromatic title: the representative of its class. -/
noncomputable def monoReader (l : Fin k) : Fin k :=
  if h : inp.IsMonoTitle l then inp.clsRep (Classical.choose h) else inp.ref

/-- An optimal matching of the modeled table (the entrance matching if `G` has no perfect
matching). -/
noncomputable def optMatching : Fin k ≃ Fin k :=
  if h : inp.G.perfectMatchings.Nonempty then
    Classical.choose (inp.G.exists_max_matching h inp.A_mod)
  else inp.M₀

/-- The minimum supporting subsidies of the optimal matching. -/
noncomputable def subsidy : Fin k → ℝ :=
  inp.G.minSubsidy inp.A_mod inp.optMatching

/-- The reference value of the grant of title `l`: its subsidy plus an equal share of the
surplus (`LastScale.slotGrant`). -/
noncomputable def grantTarget (l : Fin k) : ℝ :=
  LastScale.slotGrant k inp.vW inp.subsidy l

/-- The number of queries of `runEnclosedLast`: class normalizers, the reference's cuts, one reading
per monochromatic title, and one reading per active edge. -/
def enclosedQueryCount : ℕ :=
  inp.numCls + (k - 1) + inp.monoTitles.card + inp.activeEdges.card

/-- Buyer `x`'s normalized share `v_x(S) / v_x(W)` of a set `S`. -/
noncomputable def share (V : Fin n → CakeValuation) (x : Fin k) (S : Set ℝ) : ℝ :=
  (V (inp.buyers x)).val S / (V (inp.buyers x)).val inp.W_slot.toSet

/-- The incoming value of `S` for buyer `a` in reference units: `vW` times the share of `a`'s
incoming reader. -/
noncomputable def inVal (V : Fin n → CakeValuation) (a : Fin k) (S : Set ℝ) : ℝ :=
  inp.vW * inp.share V (inp.rep a) S

/-- The modeled value of `S`: the reference's value. -/
noncomputable def refVal (V : Fin n → CakeValuation) (S : Set ℝ) : ℝ :=
  (V (inp.buyers inp.ref)).val S

/-- The entrance hypotheses of an enclosed last-scale call. The protocol does not need `G` to be
elementary or the other buyers' values of `W` to be positive. -/
structure Hyp (V : Fin n → CakeValuation) : Prop where
  /-- At least one buyer. -/
  one_le_k : 1 ≤ k
  /-- The entrance matching is a perfect matching of `G`. -/
  matching : inp.G.IsPerfectMatching inp.M₀
  /-- Each representative lies in its class. -/
  clsRep_spec : ∀ c, inp.cls (inp.clsRep c) = c
  /-- The recorded reference value of `W` is correct. -/
  vW_eq : (V (inp.buyers inp.ref)).val inp.W_slot.toSet = inp.vW
  /-- The reference values `W` positively. -/
  vW_pos : 0 < inp.vW
  /-- The entrance shortfall fits (`shortfall_of_entrance_modes`). -/
  shortfall : ∀ a, inp.G.rowShortfall inp.A_mod inp.M₀ a ≤ entranceTol k * inp.vW

end EnclosedLastInput

/-- The four returns of an enclosed last-scale call. -/
inductive EnclosedLastOutcome (k : ℕ)
  /-- The working slot is completed: `grants` partition it and `M_fin` is the matching. -/
  | slotCompleted (grants : Fin k → CakeSlot) (M_fin : Fin k ≃ Fin k)
  /-- A payment deletes `G.edges \ G'.edges` and leaves the positive tail `tailSlot`. -/
  | slotContinued (grants : Fin k → CakeSlot) (tailSlot : CakeSlot)
      (G' : BipOpenGraph (Fin k) (Fin k)) (M' : Fin k ≃ Fin k)
  /-- A payment leaves a nonelementary surviving graph `G_div` on the remainder `remSlot`. -/
  | graphSplit (grants : Fin k → CakeSlot) (remSlot : CakeSlot)
      (G_div : BipOpenGraph (Fin k) (Fin k)) (M_div : Fin k ≃ Fin k)
  /-- Buyers `i₁` and `i₂` disagree by `gap` on the normalized share of `D_slot ⊆ W`. -/
  | discrepancy (D_slot : CakeSlot) (i₁ i₂ : Fin k) (gap : ℝ)

/-- The semantic validity of each return of an enclosed last-scale call on input `inp`. Modeled
values are the reference's values, and incoming values are the shares of each buyer's incoming
reader, in reference units. -/
def EnclosedLastOutcome.Valid {n K k : ℕ} (V : Fin n → CakeValuation)
    (inp : EnclosedLastInput n K k) : EnclosedLastOutcome k → Prop
  | .slotCompleted grants M_fin =>
      IsGrantPartition inp.W_slot grants ∧
      inp.G.IsPerfectMatching M_fin ∧
      (∀ a b, (a, b) ∈ inp.G.edges →
        inp.A_mod a b + inp.refVal V (grants b).toSet ≤
          inp.A_mod a (M_fin a) + inp.refVal V (grants (M_fin a)).toSet) ∧
      (∀ a b, (a, b) ∈ inp.G.edges →
        inp.A_mod a b + inp.inVal V a (grants b).toSet ≤
          inp.A_mod a (M_fin a) + inp.inVal V a (grants (M_fin a)).toSet +
            2 * discGap k * inp.vW)
  | .slotContinued grants tailSlot G' M' =>
      (∀ b, (grants b).toSet ⊆ inp.W_slot.toSet) ∧
      (Pairwise fun b₁ b₂ : Fin k => Disjoint (grants b₁).toSet (grants b₂).toSet) ∧
      (∀ b, Disjoint (grants b).toSet tailSlot.toSet) ∧
      (⋃ b, (grants b).toSet) ∪ tailSlot.toSet = inp.W_slot.toSet ∧
      0 < inp.refVal V tailSlot.toSet ∧
      G'.edges ⊆ inp.G.edges ∧
      G'.numEdges < inp.G.numEdges ∧
      G'.IsPerfectMatching M' ∧
      (∀ a, G'.rowShortfall (fun a' b' => inp.A_mod a' b' + inp.refVal V (grants b').toSet) M' a ≤
        eps_g_tol TrialToolkit.TK.T_trial k * inp.refVal V tailSlot.toSet) ∧
      (∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∉ G'.edges →
        12 * inp.inVal V a tailSlot.toSet <
          (inp.A_mod a (M' a) + inp.inVal V a (grants (M' a)).toSet) -
            (inp.A_mod a b + inp.inVal V a (grants b).toSet)) ∧
      PhaseLeafEvent TrialToolkit.TK.c_ord_trial TrialToolkit.TK.c_sp_trial inp.inPB inp.inPT
        inp.G G' (GlobalComplexity.levelsH K + 1)
  | .graphSplit grants remSlot G_div M_div =>
      (∀ b, (grants b).toSet ⊆ inp.W_slot.toSet) ∧
      (Pairwise fun b₁ b₂ : Fin k => Disjoint (grants b₁).toSet (grants b₂).toSet) ∧
      (∀ b, Disjoint (grants b).toSet remSlot.toSet) ∧
      (⋃ b, (grants b).toSet) ∪ remSlot.toSet = inp.W_slot.toSet ∧
      G_div.edges ⊆ inp.G.edges ∧
      ¬ G_div.IsElementary ∧
      G_div.IsPerfectMatching M_div ∧
      (∀ a, G_div.rowShortfall (fun a' b' => inp.A_mod a' b' + inp.refVal V (grants b').toSet)
        M_div a ≤ eps_g_tol TrialToolkit.TK.T_trial k * inp.refVal V remSlot.toSet) ∧
      (∀ a b, (a, b) ∈ inp.G.edges → (a, b) ∉ G_div.edges →
        ∃ w, (a, w) ∈ G_div.edges ∧
          12 * inp.inVal V a remSlot.toSet ≤
            (inp.A_mod a w + inp.inVal V a (grants w).toSet) -
              (inp.A_mod a b + inp.inVal V a (grants b).toSet))
  | .discrepancy D_slot i₁ i₂ gap =>
      D_slot.toSet ⊆ inp.W_slot.toSet ∧
      gap = |inp.share V i₁ D_slot.toSet - inp.share V i₂ D_slot.toSet| ∧
      discGap k ≤ gap

/-- The query charge of each return: a graph split is charged as a division (`w_1`), every other
return at the last level `w_{H+1}`. -/
def EnclosedLastOutcome.Charged {k : ℕ} (C_w : ℝ) (K : ℕ) :
    EnclosedLastOutcome k → ℕ → Prop
  | .graphSplit _ _ _ _, m => (m : ℝ) ≤ GlobalComplexity.trialW C_w K 1
  | _, m => (m : ℝ) ≤ GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1)

/-! ## Part 4: The protocol -/

namespace EnclosedLastInput

variable {n K k : ℕ} (inp : EnclosedLastInput n K k)

/-- Read a slot in one buyer's measure (`1` query). -/
noncomputable def evalSlot (i : Fin n) (S : CakeSlot) : RWTree n ℝ :=
  RWTree.askEval i S.leftEnd S.rightEnd

/-- Each class representative reads the working slot. -/
noncomputable def readNormalizers : RWTree n (Fin inp.numCls → ℝ) :=
  runFin inp.numCls (fun c => evalSlot (inp.buyers (inp.clsRep c)) inp.W_slot)

/-- One incoming reading per monochromatic title. -/
noncomputable def readMono (g : Fin k → CakeSlot) : RWTree n (Fin k → ℝ) :=
  runFin k (fun l =>
    if inp.IsMonoTitle l then evalSlot (inp.buyers (inp.monoReader l)) (g l) else .pure 0)

/-- One incoming reading per active edge. -/
noncomputable def readActive (g : Fin k → CakeSlot) : RWTree n (Fin k → Fin k → ℝ) :=
  runFin k (fun a => runFin k (fun l =>
    if (a, l) ∈ inp.activeEdges then evalSlot (inp.buyers (inp.rep a)) (g l) else .pure 0))

/-- The recorded incoming reading of the grant of `l` for buyer `a`. -/
noncomputable def readTable (mono : Fin k → ℝ) (act : Fin k → Fin k → ℝ) (a l : Fin k) : ℝ :=
  if inp.IsMonoTitle l then mono l else act a l

/-- The recorded difference between the incoming and the modeled normalized share of the grant of
`l` for buyer `a`. -/
noncomputable def shareGap (w : Fin inp.numCls → ℝ) (mono : Fin k → ℝ)
    (act : Fin k → Fin k → ℝ) (a l : Fin k) : ℝ :=
  inp.readTable mono act a l / w (inp.cls a) - inp.grantTarget l / inp.vW

open scoped Classical in
/-- The decision on the recorded readings: a discrepancy on the first open edge whose shares differ
by at least `discGap k`, and the completed slot otherwise. -/
noncomputable def decideReturn (w : Fin inp.numCls → ℝ) (g : Fin k → CakeSlot)
    (mono : Fin k → ℝ) (act : Fin k → Fin k → ℝ) : EnclosedLastOutcome k :=
  if h : ∃ e ∈ inp.G.edges, discGap k ≤ |inp.shareGap w mono act e.1 e.2| then
    .discrepancy (g (Classical.choose h).2) (inp.rep (Classical.choose h).1) inp.ref
      |inp.shareGap w mono act (Classical.choose h).1 (Classical.choose h).2|
  else .slotCompleted g inp.optMatching

end EnclosedLastInput

open EnclosedLastInput in
/-- **The enclosed last-scale protocol.** Read the class normalizers, cut the modeled grants in the
reference measure, read each monochromatic title once and each active edge once in the incoming
measures, and decide. -/
noncomputable def runEnclosedLast {n K k : ℕ} (inp : EnclosedLastInput n K k) :
    RWTree n (EnclosedLastOutcome k) :=
  inp.readNormalizers.bind fun w =>
    (cutGrantSlots (inp.buyers inp.ref) inp.grantTarget inp.W_slot).bind fun g =>
      (inp.readMono g).bind fun mono =>
        (inp.readActive g).bind fun act =>
          .pure (inp.decideReturn w g mono act)

/-! ## Part 5: The verified return -/

lemma sum_sum_ite_mem_eq_card {k : ℕ} (S : Finset (Fin k × Fin k)) :
    ∑ a : Fin k, ∑ l : Fin k, (if (a, l) ∈ S then 1 else 0) = S.card := by
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
    (f := fun a l => if (a, l) ∈ S then 1 else 0)]
  simp only [Prod.mk.eta, Finset.univ_product_univ]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]

namespace EnclosedLastInput

variable {n K k : ℕ} (inp : EnclosedLastInput n K k)

lemma evalSlot_spec (V : Fin n → CakeValuation) (i : Fin n) (S : CakeSlot) :
    RWTree.Spec V (fun x => x = (V i).val S.toSet) 1 (evalSlot i S) :=
  (RWTree.Spec.askEval i S.hLeft S.hLe S.hRight).mono_post
    (fun _ hx => hx.trans (val_slot_eq_val_Icc _ S).symm)

lemma readNormalizers_spec (V : Fin n → CakeValuation) :
    RWTree.Spec V (fun w => ∀ c, w c = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet)
      inp.numCls inp.readNormalizers := by
  have h := spec_runFin (V := V) inp.numCls
    (fun c x => x = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet) (fun _ => 1)
    (fun c => evalSlot (inp.buyers (inp.clsRep c)) inp.W_slot)
    (fun c => evalSlot_spec V _ _)
  have hsum : ∑ _c : Fin inp.numCls, (1 : ℕ) = inp.numCls := by simp
  rw [hsum] at h
  exact h

lemma readMono_spec (V : Fin n → CakeValuation) (g : Fin k → CakeSlot) :
    RWTree.Spec V (fun mono => ∀ l, inp.IsMonoTitle l →
        mono l = (V (inp.buyers (inp.monoReader l))).val (g l).toSet)
      inp.monoTitles.card (inp.readMono g) := by
  have h := spec_runFin (V := V) k
    (fun l x => inp.IsMonoTitle l → x = (V (inp.buyers (inp.monoReader l))).val (g l).toSet)
    (fun l => if inp.IsMonoTitle l then 1 else 0)
    (fun l => if inp.IsMonoTitle l then evalSlot (inp.buyers (inp.monoReader l)) (g l)
      else .pure 0)
    (fun l => by
      by_cases hl : inp.IsMonoTitle l
      · simp only [hl, ↓reduceIte]
        exact (evalSlot_spec V _ _).mono_post (fun _ hx _ => hx)
      · simp only [hl, ↓reduceIte]
        exact .pure (fun h' => h'.elim))
  have hsum : ∑ l : Fin k, (if inp.IsMonoTitle l then 1 else 0) = inp.monoTitles.card :=
    (Finset.card_filter _ _).symm
  rw [hsum] at h
  exact h

lemma readActive_spec (V : Fin n → CakeValuation) (g : Fin k → CakeSlot) :
    RWTree.Spec V (fun act => ∀ a l, (a, l) ∈ inp.activeEdges →
        act a l = (V (inp.buyers (inp.rep a))).val (g l).toSet)
      inp.activeEdges.card (inp.readActive g) := by
  have hrow : ∀ a : Fin k, RWTree.Spec V
      (fun row : Fin k → ℝ => ∀ l, (a, l) ∈ inp.activeEdges →
        row l = (V (inp.buyers (inp.rep a))).val (g l).toSet)
      (∑ l : Fin k, if (a, l) ∈ inp.activeEdges then 1 else 0)
      (runFin k (fun l =>
        if (a, l) ∈ inp.activeEdges then evalSlot (inp.buyers (inp.rep a)) (g l) else .pure 0)) :=
    fun a => spec_runFin (V := V) k
      (fun l x => (a, l) ∈ inp.activeEdges → x = (V (inp.buyers (inp.rep a))).val (g l).toSet)
      (fun l => if (a, l) ∈ inp.activeEdges then 1 else 0)
      (fun l => if (a, l) ∈ inp.activeEdges then evalSlot (inp.buyers (inp.rep a)) (g l)
        else .pure 0)
      (fun l => by
        by_cases hl : (a, l) ∈ inp.activeEdges
        · simp only [hl, ↓reduceIte]
          exact (evalSlot_spec V _ _).mono_post (fun _ hx _ => hx)
        · simp only [hl, ↓reduceIte]
          exact .pure (fun h' => h'.elim))
  have h := spec_runFin (V := V) k _ _ _ hrow
  rw [sum_sum_ite_mem_eq_card] at h
  exact h

lemma perfectMatchings_nonempty (h : inp.G.IsPerfectMatching inp.M₀) :
    inp.G.perfectMatchings.Nonempty :=
  ⟨inp.M₀, BipOpenGraph.mem_perfectMatchings.mpr h⟩

lemma optMatching_spec (h : inp.G.IsPerfectMatching inp.M₀) :
    inp.optMatching ∈ inp.G.perfectMatchings ∧
      BipOpenGraph.matchingScore inp.A_mod inp.optMatching =
        inp.G.maxMatchingScore (inp.perfectMatchings_nonempty h) inp.A_mod := by
  have hne := inp.perfectMatchings_nonempty h
  unfold optMatching
  rw [dite_eq_left hne]
  exact Classical.choose_spec (inp.G.exists_max_matching hne inp.A_mod)

lemma optMatching_isPerfectMatching (h : inp.G.IsPerfectMatching inp.M₀) :
    inp.G.IsPerfectMatching inp.optMatching :=
  BipOpenGraph.mem_perfectMatchings.mp (inp.optMatching_spec h).1

lemma subsidy_supporting (h : inp.G.IsPerfectMatching inp.M₀) :
    inp.G.IsSupportingSubsidy inp.A_mod inp.optMatching inp.subsidy :=
  inp.G.isSupportingSubsidy_minSubsidy (inp.perfectMatchings_nonempty h) inp.A_mod
    (inp.optMatching_spec h).1 (inp.optMatching_spec h).2

lemma entranceTol_nonneg (k : ℕ) : 0 ≤ entranceTol k := by
  unfold entranceTol; positivity

/-- The subsidies fit into the working slot: they total at most `k³ (1000k)^{-3} vW ≤ vW`. -/
lemma sum_subsidy_le (hk : 1 ≤ k) (h : inp.G.IsPerfectMatching inp.M₀) (hvW : 0 ≤ inp.vW)
    (hshort : ∀ a, inp.G.rowShortfall inp.A_mod inp.M₀ a ≤ entranceTol k * inp.vW) :
    ∑ l, inp.subsidy l ≤ inp.vW := by
  have hcube := inp.G.sum_minSubsidy_le_cube_mul (inp.perfectMatchings_nonempty h) inp.A_mod
    (BipOpenGraph.mem_perfectMatchings.mpr h) (inp.optMatching_spec h).1
    (inp.optMatching_spec h).2 (by simpa using hk)
    (mul_nonneg (entranceTol_nonneg k) hvW) hshort
  rw [Fintype.card_fin] at hcube
  have h1 := LastScale.cube_mul_tau0_le hk (le_refl 3)
  unfold subsidy
  calc ∑ l, inp.G.minSubsidy inp.A_mod inp.optMatching l
      ≤ (k : ℝ) ^ 3 * (entranceTol k * inp.vW) := hcube
    _ = ((k : ℝ) ^ 3 * (1 / (1000 * (k : ℝ)) ^ 3)) * inp.vW := by unfold entranceTol; ring
    _ ≤ (1 / 1000 ^ 3) * inp.vW := mul_le_mul_of_nonneg_right h1 hvW
    _ ≤ inp.vW := by nlinarith

/-- The grant targets: nonnegative, total `vW`, and the optimal matching is an exact modeled
favorite (`LastScale.slotGrant_properties`). -/
lemma grantTarget_props (hk : 1 ≤ k) (h : inp.G.IsPerfectMatching inp.M₀) (hvW : 0 ≤ inp.vW)
    (hshort : ∀ a, inp.G.rowShortfall inp.A_mod inp.M₀ a ≤ entranceTol k * inp.vW) :
    (∀ l, 0 ≤ inp.grantTarget l) ∧ (∑ l, inp.grantTarget l = inp.vW) ∧
      (∀ i l, (i, l) ∈ inp.G.edges →
        inp.A_mod i l + inp.grantTarget l ≤
          inp.A_mod i (inp.optMatching i) + inp.grantTarget (inp.optMatching i)) := by
  obtain ⟨h1, h2, h3, -⟩ := LastScale.slotGrant_properties (G := inp.G) (Fintype.card_fin k) hk
    (inp.subsidy_supporting h) (inp.sum_subsidy_le hk h hvW hshort)
  exact ⟨h1, h2, h3⟩

lemma monoReader_eq {a l : Fin k} (hal : (a, l) ∈ inp.G.edges) (hl : inp.IsMonoTitle l) :
    inp.monoReader l = inp.rep a := by
  unfold monoReader rep
  rw [dite_eq_left hl, Classical.choose_spec hl a (BipOpenGraph.mem_readers.mpr hal)]

/-- On an open edge the recorded reading is the incoming reader's value of the grant. -/
lemma readTable_eq (V : Fin n → CakeValuation) {g : Fin k → CakeSlot} {mono : Fin k → ℝ}
    {act : Fin k → Fin k → ℝ}
    (hmono : ∀ l, inp.IsMonoTitle l →
      mono l = (V (inp.buyers (inp.monoReader l))).val (g l).toSet)
    (hact : ∀ a l, (a, l) ∈ inp.activeEdges →
      act a l = (V (inp.buyers (inp.rep a))).val (g l).toSet)
    {a l : Fin k} (hal : (a, l) ∈ inp.G.edges) :
    inp.readTable mono act a l = (V (inp.buyers (inp.rep a))).val (g l).toSet := by
  unfold readTable
  by_cases hl : inp.IsMonoTitle l
  · rw [ite_eq_left hl, hmono l hl, inp.monoReader_eq hal hl]
  · rw [ite_eq_right hl]
    exact hact a l (Finset.mem_filter.mpr ⟨hal, hl⟩)

/-- On an open edge the recorded share gap is the difference between the incoming reader's and the
reference's normalized shares of the grant. -/
lemma shareGap_eq (V : Fin n → CakeValuation) (h : inp.Hyp V) {w : Fin inp.numCls → ℝ}
    {g : Fin k → CakeSlot} {mono : Fin k → ℝ} {act : Fin k → Fin k → ℝ}
    (hw : ∀ c, w c = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet)
    (hg : ∀ l, (V (inp.buyers inp.ref)).val (g l).toSet = inp.grantTarget l)
    (hmono : ∀ l, inp.IsMonoTitle l →
      mono l = (V (inp.buyers (inp.monoReader l))).val (g l).toSet)
    (hact : ∀ a l, (a, l) ∈ inp.activeEdges →
      act a l = (V (inp.buyers (inp.rep a))).val (g l).toSet)
    {a l : Fin k} (hal : (a, l) ∈ inp.G.edges) :
    inp.shareGap w mono act a l =
      inp.share V (inp.rep a) (g l).toSet - inp.share V inp.ref (g l).toSet := by
  unfold shareGap share
  rw [inp.readTable_eq V hmono hact hal, hw, hg, h.vW_eq]
  rfl

lemma share_ref_eq (V : Fin n → CakeValuation) (h : inp.Hyp V) {g : Fin k → CakeSlot}
    (hg : ∀ l, (V (inp.buyers inp.ref)).val (g l).toSet = inp.grantTarget l) (l : Fin k) :
    inp.share V inp.ref (g l).toSet = inp.grantTarget l / inp.vW := by
  unfold share
  rw [hg, h.vW_eq]

/-- **The decision is a valid return.** A flagged open edge gives a discrepancy slot of gap at least
`discGap k`. Otherwise every open edge has incoming share within `discGap k` of the modeled share,
so the modeled favorite is an incoming favorite up to `2 discGap k · vW`. -/
theorem decideReturn_valid (V : Fin n → CakeValuation) (h : inp.Hyp V)
    {w : Fin inp.numCls → ℝ} {g : Fin k → CakeSlot} {mono : Fin k → ℝ}
    {act : Fin k → Fin k → ℝ}
    (hw : ∀ c, w c = (V (inp.buyers (inp.clsRep c))).val inp.W_slot.toSet)
    (hg : IsGrantPartition inp.W_slot g ∧
      ∀ l, (V (inp.buyers inp.ref)).val (g l).toSet = inp.grantTarget l)
    (hmono : ∀ l, inp.IsMonoTitle l →
      mono l = (V (inp.buyers (inp.monoReader l))).val (g l).toSet)
    (hact : ∀ a l, (a, l) ∈ inp.activeEdges →
      act a l = (V (inp.buyers (inp.rep a))).val (g l).toSet) :
    EnclosedLastOutcome.Valid V inp (inp.decideReturn w g mono act) := by
  have hvWpos : 0 < inp.vW := h.vW_pos
  have hgap := fun {a l : Fin k} (hal : (a, l) ∈ inp.G.edges) =>
    inp.shareGap_eq V h hw hg.2 hmono hact hal
  unfold decideReturn
  split_ifs with hex
  · obtain ⟨he, hge⟩ := Classical.choose_spec hex
    have he' : ((Classical.choose hex).1, (Classical.choose hex).2) ∈ inp.G.edges := he
    refine ⟨hg.1.1 _, ?_, hge⟩
    rw [hgap he']
  · have hex : ∀ e ∈ inp.G.edges, |inp.shareGap w mono act e.1 e.2| < discGap k :=
      fun e he => lt_of_not_ge (fun hle => hex ⟨e, he, hle⟩)
    obtain ⟨-, -, hfav⟩ := inp.grantTarget_props h.one_le_k h.matching hvWpos.le h.shortfall
    have hM := inp.optMatching_isPerfectMatching h.matching
    -- The incoming value of a grant is its modeled value plus `vW` times the recorded gap.
    have hin : ∀ a b, (a, b) ∈ inp.G.edges →
        inp.inVal V a (g b).toSet = inp.grantTarget b + inp.vW * inp.shareGap w mono act a b := by
      intro a b hab
      unfold inVal
      rw [hgap hab, inp.share_ref_eq V h hg.2 b]
      field_simp
      ring
    refine ⟨hg.1, hM, ?_, ?_⟩
    · intro a b hab
      simp only [refVal, hg.2]
      exact hfav a b hab
    · intro a b hab
      have haM : (a, inp.optMatching a) ∈ inp.G.edges := hM a
      rw [hin a b hab, hin a _ haM]
      have h1 := hfav a b hab
      have hb' : |inp.shareGap w mono act a b| < discGap k := hex (a, b) hab
      have hM'' : |inp.shareGap w mono act a (inp.optMatching a)| < discGap k :=
        hex (a, inp.optMatching a) haM
      have hb := abs_lt.mp hb'
      have hM' := abs_lt.mp hM''
      have h2 : inp.vW * inp.shareGap w mono act a b ≤
          inp.vW * inp.shareGap w mono act a (inp.optMatching a) + 2 * discGap k * inp.vW := by
        nlinarith
      linarith

end EnclosedLastInput

/-- **The enclosed last-scale protocol is a valid Robertson–Webb subroutine** with the explicit
query count `numCls + (k - 1) + #monochromatic titles + #active edges`, and every return is valid. -/
theorem runEnclosedLast_spec {n K k : ℕ} (V : Fin n → CakeValuation)
    (inp : EnclosedLastInput n K k) (h : inp.Hyp V) :
    RWTree.Spec V (EnclosedLastOutcome.Valid V inp) inp.enclosedQueryCount
      (runEnclosedLast inp) := by
  have hvWpos : 0 < inp.vW := h.vW_pos
  obtain ⟨hg0, hgsum, -⟩ := inp.grantTarget_props h.one_le_k h.matching hvWpos.le h.shortfall
  have hcut := cutGrantSlots_spec V (inp.buyers inp.ref) inp.grantTarget inp.W_slot h.one_le_k
    hg0 (by rw [hgsum, h.vW_eq])
  have hfull := (inp.readNormalizers_spec V).bind fun w hw =>
    hcut.bind fun g hg =>
      (inp.readMono_spec V g).bind fun mono hmono =>
        (inp.readActive_spec V g).bind fun act hact =>
          RWTree.Spec.pure (q := 0) (inp.decideReturn_valid V h hw hg hmono hact)
  refine hfull.mono_budget ?_
  unfold EnclosedLastInput.enclosedQueryCount
  omega

/-- Every return of `decideReturn` is a completed slot or a discrepancy: the verification never
needs the payment returns at this level (see the module docstring). -/
lemma EnclosedLastInput.decideReturn_cases {n K k : ℕ} (inp : EnclosedLastInput n K k)
    (w : Fin inp.numCls → ℝ) (g : Fin k → CakeSlot) (mono : Fin k → ℝ)
    (act : Fin k → Fin k → ℝ) :
    inp.decideReturn w g mono act = .slotCompleted g inp.optMatching ∨
      ∃ D i₁ gap, inp.decideReturn w g mono act = .discrepancy D i₁ inp.ref gap := by
  unfold EnclosedLastInput.decideReturn
  split_ifs
  · exact Or.inr ⟨_, _, _, rfl⟩
  · exact Or.inl rfl

/-! ## Part 6: The query budget at the last level -/

/-- The weight constant of the enclosed last scale. -/
noncomputable def C_w_lastEnclosed : ℝ := 604

lemma C_w_lastEnclosed_pos : 0 < C_w_lastEnclosed := by
  unfold C_w_lastEnclosed; norm_num

namespace EnclosedLastInput

variable {n K k : ℕ} (inp : EnclosedLastInput n K k)

/-- There are at most `k` classes, since the representatives are distinct. -/
lemma numCls_le (hcls : ∀ c, inp.cls (inp.clsRep c) = c) : inp.numCls ≤ k := by
  have hinj : Function.Injective inp.clsRep := fun c₁ c₂ h12 => by
    rw [← hcls c₁, ← hcls c₂, h12]
  simpa using Fintype.card_le_of_injective _ hinj

lemma monoTitles_card_le : inp.monoTitles.card ≤ k := by
  unfold monoTitles
  calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by simp

lemma enclosedQueryCount_le (hcls : ∀ c, inp.cls (inp.clsRep c) = c) :
    inp.enclosedQueryCount ≤ 3 * k + inp.activeEdges.card := by
  have h1 := inp.numCls_le hcls
  have h2 := inp.monoTitles_card_le
  unfold enclosedQueryCount
  omega

/-- The count in the form of Lemma C.5's cost paragraph with `C_enc = 3`:
`O(e_act + K (d_H + 1) + K m_H + K ⌈log(1000k)⌉)`. -/
lemma enclosedQueryCount_le_paperForm (hcls : ∀ c, inp.cls (inp.clsRep c) = c) (hkK : k ≤ K) :
    inp.enclosedQueryCount ≤ 3 * (inp.activeEdges.card +
      K * (GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K) + 1) +
      K * GlobalComplexity.stockM K (GlobalComplexity.levelsH K) +
      K * ⌈Real.log (1000 * (k : ℝ))⌉₊) := by
  have h := inp.enclosedQueryCount_le hcls
  have hK : k ≤ K * (GlobalComplexity.cutoffD K (GlobalComplexity.levelsH K) + 1) :=
    hkK.trans (Nat.le_mul_of_pos_right K (Nat.succ_pos _))
  have h0 : 0 ≤ K * GlobalComplexity.stockM K (GlobalComplexity.levelsH K) +
      K * ⌈Real.log (1000 * (k : ℝ))⌉₊ := Nat.zero_le _
  omega

end EnclosedLastInput

lemma scaleT_levelsH_le_of_large {K : ℕ} (hK : K_0_cutoff TrialToolkit.TK.C_star_trial ≤ K) :
    GlobalComplexity.scaleT (GlobalComplexity.levelsH K) ≤ K :=
  scaleT_levelsH_le_of_cutoff (TrialToolkit.TK.cutoff_25600_le_K_0_trial.trans hK)

/-- **The enclosed last scale fits the last-level weight.** Above the population cutoff, with
`k ≤ K` and at most `601 A_H` active edges, the query count is at most
`w_{H+1} = C_w_lastEnclosed K² / 128^{3H}`: the `3k ≤ 3K` class, cut and title readings fit since
`128^{3H} ≤ 128^{5H} = T_H ≤ K`, and the active readings fit since `A_H = K² / T_H ≤ K² / 128^{3H}`. -/
theorem enclosedQueryCount_le_trialW {n K k : ℕ} (inp : EnclosedLastInput n K k)
    (hcls : ∀ c, inp.cls (inp.clsRep c) = c) (hkK : k ≤ K)
    (hK : K_0_cutoff TrialToolkit.TK.C_star_trial ≤ K)
    (hactive : (inp.activeEdges.card : ℝ) ≤
      601 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) :
    (inp.enclosedQueryCount : ℝ) ≤
      GlobalComplexity.trialW C_w_lastEnclosed K (GlobalComplexity.levelsH K + 1) := by
  set H := GlobalComplexity.levelsH K with hH
  have hTK := scaleT_levelsH_le_of_large hK
  rw [← hH] at hTK
  have hcount : (inp.enclosedQueryCount : ℝ) ≤ 3 * (k : ℝ) + (inp.activeEdges.card : ℝ) := by
    exact_mod_cast inp.enclosedQueryCount_le hcls
  have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
  set P : ℝ := (128 : ℝ) ^ (3 * H) with hP
  set T : ℝ := (GlobalComplexity.scaleT H : ℝ) with hT
  have hPpos : 0 < P := by positivity
  have hTeq : T = (128 : ℝ) ^ (5 * H) := by
    rw [hT]; unfold GlobalComplexity.scaleT; push_cast; ring
  have hPT : P ≤ T := by
    rw [hTeq, hP]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hTKr : T ≤ K := by rw [hT]; exact_mod_cast hTK
  have hPK : P ≤ K := hPT.trans hTKr
  have hW : GlobalComplexity.trialW C_w_lastEnclosed K (H + 1) = 604 * (K : ℝ) ^ 2 / P := by
    unfold GlobalComplexity.trialW C_w_lastEnclosed
    rw [hP, Nat.add_sub_cancel]
  have hA : GlobalComplexity.budgetA K H = (K : ℝ) ^ 2 / T := rfl
  rw [hW]
  rw [hA] at hactive
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 : 601 * ((K : ℝ) ^ 2 / T) ≤ 601 * ((K : ℝ) ^ 2 / P) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hPpos hPT) (by norm_num)
  have h2 : 3 * (K : ℝ) ≤ 3 * ((K : ℝ) ^ 2 / P) := by
    have : (K : ℝ) ≤ (K : ℝ) ^ 2 / P := by
      rw [le_div_iff₀ hPpos, sq]
      exact mul_le_mul_of_nonneg_left hPK hK0
    linarith
  have h3 : 604 * (K : ℝ) ^ 2 / P = 3 * ((K : ℝ) ^ 2 / P) + 601 * ((K : ℝ) ^ 2 / P) := by ring
  rw [h3]
  linarith

/-- **The enclosed last scale with its charge.** Every return is valid, and the number of queries
along every run is at most the explicit count and fits the charge of the return (`w_{H+1}`, or
`w_1` for a graph split). -/
theorem runEnclosedLast_specDep {n K k : ℕ} (V : Fin n → CakeValuation)
    (inp : EnclosedLastInput n K k) (h : inp.Hyp V) {C_w : ℝ} (hCw : C_w_lastEnclosed ≤ C_w)
    (hkK : k ≤ K) (hK : K_0_cutoff TrialToolkit.TK.C_star_trial ≤ K)
    (hactive : (inp.activeEdges.card : ℝ) ≤
      601 * GlobalComplexity.budgetA K (GlobalComplexity.levelsH K)) :
    SpecDep V (fun out m => EnclosedLastOutcome.Valid V inp out ∧
        EnclosedLastOutcome.Charged C_w K out m ∧ m ≤ inp.enclosedQueryCount)
      (runEnclosedLast inp) := by
  have hbud := enclosedQueryCount_le_trialW inp h.clsRep_spec hkK hK hactive
  have hCw0 : 0 ≤ C_w := C_w_lastEnclosed_pos.le.trans hCw
  have hmono : GlobalComplexity.trialW C_w_lastEnclosed K (GlobalComplexity.levelsH K + 1) ≤
      GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1) := by
    unfold GlobalComplexity.trialW
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCw (by positivity))
      (by positivity)
  have hone := GlobalComplexity.trialW_le_trialW_one hCw0 K (GlobalComplexity.levelsH K + 1)
  refine (SpecDep.of_spec (runEnclosedLast_spec V inp h)).mono ?_
  rintro out m ⟨hv, hm⟩
  have hm' : (m : ℝ) ≤ GlobalComplexity.trialW C_w K (GlobalComplexity.levelsH K + 1) :=
    ((Nat.cast_le.mpr hm).trans hbud).trans hmono
  refine ⟨hv, ?_, hm⟩
  cases out with
  | graphSplit => exact hm'.trans hone
  | slotCompleted => exact hm'
  | slotContinued => exact hm'
  | discrepancy => exact hm'

/-! ## Part 7: How the enclosing audit uses a completed slot -/

namespace EnclosedLastInput

variable {n K k : ℕ} (inp : EnclosedLastInput n K k)

/-- If buyer `a` agrees with its incoming reader up to `τ` on every grant, the completed slot gives
`a` an open favorite in its own measure up to `(2 discGap k + 2τ) vW`. -/
theorem slotCompleted_row_le_of_agree (V : Fin n → CakeValuation) {g : Fin k → CakeSlot}
    {M : Fin k ≃ Fin k} (hv : EnclosedLastOutcome.Valid V inp (.slotCompleted g M))
    (hvW : 0 ≤ inp.vW) {a : Fin k} {τ : ℝ}
    (hagree : ∀ l, |inp.share V a (g l).toSet - inp.share V (inp.rep a) (g l).toSet| ≤ τ)
    {b : Fin k} (hab : (a, b) ∈ inp.G.edges) :
    inp.A_mod a b + inp.vW * inp.share V a (g b).toSet ≤
      inp.A_mod a (M a) + inp.vW * inp.share V a (g (M a)).toSet +
        (2 * discGap k + 2 * τ) * inp.vW := by
  have hin := hv.2.2.2 a b hab
  unfold inVal at hin
  have hb := (abs_le.mp (hagree b)).2
  have hM := (abs_le.mp (hagree (M a))).1
  have e1 : inp.vW * inp.share V a (g b).toSet ≤
      inp.vW * inp.share V (inp.rep a) (g b).toSet + inp.vW * τ := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hvW
  have e2 : inp.vW * inp.share V (inp.rep a) (g (M a)).toSet ≤
      inp.vW * inp.share V a (g (M a)).toSet + inp.vW * τ := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hvW
  nlinarith

/-- **Agreement gives a small true shortfall.** If buyer `a` agrees with its incoming reader up to
`τ` on every grant, its row shortfall in its own measure is at most `(2 discGap k + 2τ) vW`. -/
theorem slotCompleted_shortfall_of_agree (V : Fin n → CakeValuation) {g : Fin k → CakeSlot}
    {M : Fin k ≃ Fin k} (hv : EnclosedLastOutcome.Valid V inp (.slotCompleted g M))
    (hvW : 0 ≤ inp.vW) {a : Fin k} {τ : ℝ}
    (hagree : ∀ l, |inp.share V a (g l).toSet - inp.share V (inp.rep a) (g l).toSet| ≤ τ) :
    inp.G.rowShortfall (fun a' l => inp.A_mod a' l + inp.vW * inp.share V a' (g l).toSet) M a ≤
      (2 * discGap k + 2 * τ) * inp.vW := by
  have hne : (inp.G.neighbors a).Nonempty :=
    ⟨M a, BipOpenGraph.mem_neighbors.mpr (hv.2.1 a)⟩
  unfold BipOpenGraph.rowShortfall
  rw [dite_eq_left hne]
  refine Finset.sup'_le hne _ fun l hl => ?_
  have := inp.slotCompleted_row_le_of_agree V hv hvW hagree (BipOpenGraph.mem_neighbors.mp hl)
  linarith

/-- The returned discrepancy threshold is far below the single-level error allowance:
`2 (1000k)^{-18000} ≤ ε_g / 2` with `ε_g = (1000k)^{-35} / (100k)`. -/
lemma two_discGap_le_half_eps_g {k : ℕ} (hk : 1 ≤ k) :
    2 * discGap k ≤ eps_g_tol TrialToolkit.TK.T_trial k / 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set N : ℝ := 1000 * (k : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; linarith
  have hNpos : 0 < N := by linarith
  have h400 : 400 * (k : ℝ) * N ^ 35 ≤ N ^ 36 := by
    have h4 : 400 * (k : ℝ) ≤ N := by rw [hN]; linarith
    calc 400 * (k : ℝ) * N ^ 35 = N ^ 35 * (400 * (k : ℝ)) := by ring
      _ ≤ N ^ 35 * N := mul_le_mul_of_nonneg_left h4 (pow_nonneg hNpos.le 35)
      _ = N ^ 36 := by rw [← pow_succ]
  have hEq : eps_g_tol TrialToolkit.TK.T_trial k / 2 = 1 / (200 * (k : ℝ) * N ^ 35) := by
    unfold eps_g_tol tau_0_tol N_prec TrialToolkit.TK.T_trial
    rw [← hN, inv_pow]
    field_simp
    ring
  have hpow : N ^ 36 ≤ N ^ c_disc := pow_le_pow_right₀ hN1 (by unfold c_disc; norm_num)
  have hD : 2 * discGap k = 2 / N ^ c_disc := by
    unfold discGap; rw [← hN, div_eq_mul_inv]
  rw [hEq, hD, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **The completed slot at the audit tolerance.** If buyer `a` agrees with its incoming reader up
to `ε_g / 4` on every grant, its true row shortfall is at most `ε_g vW`. -/
theorem slotCompleted_shortfall_le_eps_g (V : Fin n → CakeValuation) (hk : 1 ≤ k)
    {g : Fin k → CakeSlot} {M : Fin k ≃ Fin k}
    (hv : EnclosedLastOutcome.Valid V inp (.slotCompleted g M)) (hvW : 0 ≤ inp.vW) {a : Fin k}
    (hagree : ∀ l, |inp.share V a (g l).toSet - inp.share V (inp.rep a) (g l).toSet| ≤
      eps_g_tol TrialToolkit.TK.T_trial k / 4) :
    inp.G.rowShortfall (fun a' l => inp.A_mod a' l + inp.vW * inp.share V a' (g l).toSet) M a ≤
      eps_g_tol TrialToolkit.TK.T_trial k * inp.vW := by
  refine (inp.slotCompleted_shortfall_of_agree V hv hvW hagree).trans ?_
  have h := two_discGap_le_half_eps_g hk
  exact mul_le_mul_of_nonneg_right (by linarith) hvW

/-- **A large true shortfall exhibits a disagreement slot.** If buyer `a`'s true row shortfall on a
completed slot exceeds `(2 discGap k + 2τ) vW`, some grant, a concrete slot inside `W`, separates
`a` from its incoming reader by more than `τ`. -/
theorem exists_disagreeing_grant (V : Fin n → CakeValuation) {g : Fin k → CakeSlot}
    {M : Fin k ≃ Fin k} (hv : EnclosedLastOutcome.Valid V inp (.slotCompleted g M))
    (hvW : 0 ≤ inp.vW) {a : Fin k} {τ : ℝ}
    (hbig : (2 * discGap k + 2 * τ) * inp.vW <
      inp.G.rowShortfall (fun a' l => inp.A_mod a' l + inp.vW * inp.share V a' (g l).toSet) M a) :
    ∃ l, (g l).toSet ⊆ inp.W_slot.toSet ∧
      τ < |inp.share V a (g l).toSet - inp.share V (inp.rep a) (g l).toSet| := by
  by_contra hcon
  have hagree : ∀ l, |inp.share V a (g l).toSet - inp.share V (inp.rep a) (g l).toSet| ≤ τ :=
    fun l => le_of_not_gt (fun hlt => hcon ⟨l, hv.1.1 l, hlt⟩)
  exact absurd (inp.slotCompleted_shortfall_of_agree V hv hvW hagree) (not_le.mpr hbig)

end EnclosedLastInput

/-! ## Part 8: The two entrance modes -/

/-- A continuation entrance at depth `H + 1` has tolerance `u_{H+1} = ε_g ≤ (1000k)^{-3}`. -/
lemma u_cont_tol_le_entranceTol (K : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    u_cont_tol TrialToolkit.TK.T_trial K k (GlobalComplexity.levelsH K + 1) ≤ entranceTol k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hH : H_levels K + 2 - (GlobalComplexity.levelsH K + 1) = 1 := by
    change H_levels K + 2 - (H_levels K + 1) = 1
    omega
  unfold u_cont_tol
  rw [hH]
  unfold eps_g_tol tau_0_tol N_prec entranceTol TrialToolkit.TK.T_trial
  set N : ℝ := 1000 * (k : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; linarith
  have hinv : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hinv0 : 0 ≤ N⁻¹ := inv_nonneg.mpr (by linarith)
  have h35 : N⁻¹ ^ 35 ≤ N⁻¹ ^ 3 := pow_le_pow_of_le_one hinv0 hinv (by norm_num)
  have hdiv : N⁻¹ ^ 35 / (100 * (k : ℝ)) ≤ N⁻¹ ^ 35 :=
    div_le_self (pow_nonneg hinv0 35) (by linarith)
  rw [Nat.cast_one, one_mul, one_div, ← inv_pow]
  exact hdiv.trans h35

/-- A division-type entrance has tolerance `a_{H+1} / k ≤ (1000k)^{-3}`. -/
lemma a_tol_div_le_entranceTol (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    a_tol TrialToolkit.TK.A_trial k j / k ≤ entranceTol k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold a_tol N_prec entranceTol TrialToolkit.TK.A_trial
  set N : ℝ := 1000 * (k : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; linarith
  have hinv : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hinv0 : 0 ≤ N⁻¹ := inv_nonneg.mpr (by linarith)
  have h8 : (8 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h20 : N⁻¹ ^ 20 ≤ N⁻¹ ^ 3 := pow_le_pow_of_le_one hinv0 hinv (by norm_num)
  have hprod : (8 : ℝ)⁻¹ ^ j * N⁻¹ ^ 20 ≤ N⁻¹ ^ 3 :=
    (mul_le_of_le_one_left (pow_nonneg hinv0 20) h8).trans h20
  have hdiv : (8 : ℝ)⁻¹ ^ j * N⁻¹ ^ 20 / k ≤ (8 : ℝ)⁻¹ ^ j * N⁻¹ ^ 20 :=
    div_le_self (by positivity) hk1
  rw [one_div, ← inv_pow]
  exact hdiv.trans hprod

/-- Either entrance mode of the enclosing loop gives the entrance hypothesis `Hyp.shortfall`. -/
lemma shortfall_of_entrance_modes {n K k : ℕ} (inp : EnclosedLastInput n K k) (hk : 1 ≤ k)
    (hvW : 0 ≤ inp.vW)
    (h : ∀ a, inp.G.rowShortfall inp.A_mod inp.M₀ a ≤
        u_cont_tol TrialToolkit.TK.T_trial K k (GlobalComplexity.levelsH K + 1) * inp.vW ∨
      inp.G.rowShortfall inp.A_mod inp.M₀ a ≤
        (a_tol TrialToolkit.TK.A_trial k (GlobalComplexity.levelsH K + 1) / k) * inp.vW) :
    ∀ a, inp.G.rowShortfall inp.A_mod inp.M₀ a ≤ entranceTol k * inp.vW := by
  intro a
  rcases h a with h1 | h1
  · exact h1.trans (mul_le_mul_of_nonneg_right (u_cont_tol_le_entranceTol K hk) hvW)
  · exact h1.trans (mul_le_mul_of_nonneg_right (a_tol_div_le_entranceTol _ hk) hvW)

end LeanCubic.UpperBound.OracleLastEnclosed
