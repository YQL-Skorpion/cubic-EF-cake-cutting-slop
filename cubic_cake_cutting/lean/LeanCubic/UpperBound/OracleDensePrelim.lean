import LeanCubic.UpperBound.OracleDenseTypes

/-!
# The preliminary stage of a dense level-`j` call

A dense call at level `1 ≤ j ≤ H` first prepares its two layouts (Sections F.2 and G.1).
`runDensePrelim` does this on the working slot `W` of an `EnclosedLevelInput`.

1. Every row reads `W`. This puts the fixed table in entrance-bank units, where an optimal
   matching `M` has supporting subsidies `p` of total at most `k^3 τ_0` (Section A.1).
2. The reference buyer cuts `W` into the two working slots `W_0, W_1`, the anchor host, the two
   payment shells and the base region. It then cuts each shell into `k` consecutive grants and the
   base region into `k` bases. We shift the base targets by the subsidies, so that in either
   layout every title holds the same reference value plus its subsidy (Section G.1).
3. Each piece is tested in its audience against its reference value. A failed test is a
   discrepancy on the intact slot, which we return at once.
4. Otherwise we designate the child's readers. Rows linked by a retained heavy component at
   `(d_j, θ_j)`, or by a common incoming reader, share one reader, and every title of a retained
   component becomes private. A heavy title of a retained component is the child's depot.

The main result is `runDensePrelim_spec`. The stage asks at most `22 k + 6 |activeEdges|`
queries, which fits `(30/64) levelWorkBudget C_w K j` for `C_w ≥ C_w_prelim`.

The stage does not yet prepare stock pairs or preliminary placements (Appendices C and E), and
it has no early payment exits (Lemma D.1, pruning). Its reserve is empty, which is the
equal-stock case of Section F.2.
-/

namespace LeanCubic.UpperBound.OracleDensePrelim

open LeanCubic.UpperBound
open LeanCubic.UpperBound.TrialToolkit
open LeanCubic.UpperBound.OracleDenseTypes
open Set MeasureTheory
open scoped BigOperators

/-! ## Part 1: Constants -/

/-- Reference mass `F = N^{-3}` of a working slot, of the anchor host and of a payment shell. -/
noncomputable def Fm (k : ℕ) : ℝ := (N_prec k)⁻¹ ^ 3

/-- Tolerance of an entrance test. A failed test is a discrepancy of gap `N^{-c_disc}`.
It is irreducible, so that unification never expands the power `N^{-18000}`. -/
@[irreducible] noncomputable def δt (k : ℕ) : ℝ := (N_prec k)⁻¹ ^ c_disc

lemma δt_eq (k : ℕ) : δt k = (N_prec k)⁻¹ ^ c_disc := by unfold δt; rfl

/-- Constant of the query bound: `(30/64) C_w_prelim = 3750` covers `3628 A_{j-1}` queries. -/
noncomputable def C_w_prelim : ℝ := 8000

lemma C_w_prelim_pos : 0 < C_w_prelim := by unfold C_w_prelim; norm_num

section Constants

variable {k : ℕ}

lemma N_prec_ge (hk : 1 ≤ k) : (1000 : ℝ) ≤ N_prec k := by
  unfold N_prec
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma inv_N_pos (hk : 1 ≤ k) : 0 < (N_prec k)⁻¹ :=
  inv_pos.mpr (lt_of_lt_of_le (by norm_num) (N_prec_ge hk))

lemma inv_N_le (hk : 1 ≤ k) : (N_prec k)⁻¹ ≤ 1 / 1000 := by
  rw [one_div]
  exact inv_anti₀ (by norm_num) (N_prec_ge hk)

lemma Fm_pos (hk : 1 ≤ k) : 0 < Fm k := pow_pos (inv_N_pos hk) 3

lemma inv_N_pow_pos (hk : 1 ≤ k) (m : ℕ) : 0 < (N_prec k)⁻¹ ^ m := pow_pos (inv_N_pos hk) m

lemma inv_N_pow_lt_pow (hk : 1 ≤ k) {a b : ℕ} (hab : a < b) :
    (N_prec k)⁻¹ ^ b < (N_prec k)⁻¹ ^ a :=
  pow_lt_pow_right_of_lt_one₀ (inv_N_pos hk)
    (lt_of_le_of_lt (inv_N_le hk) (by norm_num)) hab

-- Applying a lemma at the literal exponent `c_disc = 18000` makes unification expand the power,
-- so we abstract the exponent first.
lemma δt_pos (hk : 1 ≤ k) : 0 < δt k := by
  rw [δt_eq]
  generalize c_disc = m
  exact inv_N_pow_pos hk m

lemma δt_lt_Fm (hk : 1 ≤ k) : δt k < Fm k := by
  rw [δt_eq]
  have h3 : 3 < c_disc := by unfold c_disc; norm_num
  unfold Fm
  generalize c_disc = m at h3 ⊢
  exact inv_N_pow_lt_pow hk h3

/-- `k F ≤ 10^{-9}`, so a few working slots are a tiny part of the bank. -/
lemma k_mul_Fm_le (hk : 1 ≤ k) : (k : ℝ) * Fm k ≤ 1 / 10 ^ 9 := by
  unfold Fm N_prec
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [inv_pow, mul_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hk1 2]

lemma Fm_le (hk : 1 ≤ k) : Fm k ≤ 1 / 10 ^ 9 := by
  have h := k_mul_Fm_le hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [Fm_pos hk]

/-- The subsidy budget `k^3 τ_0` is at most `10^{-9}`. -/
lemma cube_mul_tau_0_le (hk : 1 ≤ k) : (k : ℝ) ^ 3 * tau_0_tol TK.T_trial k ≤ 1 / 10 ^ 9 := by
  have hτ : tau_0_tol TK.T_trial k ≤ Fm k := by
    unfold tau_0_tol Fm TK.T_trial
    exact pow_le_pow_of_le_one (inv_N_pos hk).le
      (le_trans (inv_N_le hk) (by norm_num)) (by norm_num)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (k : ℝ) ^ 3 * Fm k = 1 / 10 ^ 9 := by
    unfold Fm N_prec
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  calc (k : ℝ) ^ 3 * tau_0_tol TK.T_trial k ≤ (k : ℝ) ^ 3 * Fm k :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
    _ = 1 / 10 ^ 9 := hk3

end Constants

/-! ## Part 2: Entrance tests -/

/-- One entrance test: the reader of row `row` reads `slot` and the working slot. The normalized
value must lie within `δt k` of the reference fraction `frac`. -/
structure Test (k : ℕ) where
  row : Fin k
  slot : CakeSlot
  frac : ℝ

variable {n K k : ℕ}

/-- Run the tests in order, and stop at the first one that fails. Two queries per test. -/
noncomputable def runTests (inp : EnclosedLevelInput n K k) : List (Test k) → RWTree n (Option (Test k))
  | [] => .pure none
  | t :: ts =>
      .eval (inp.reader t.row) t.slot.leftEnd t.slot.rightEnd fun vS =>
        .eval (inp.reader t.row) inp.W_slot.leftEnd inp.W_slot.rightEnd fun vW =>
          if δt k < |vS / vW - t.frac| then .pure (some t) else runTests inp ts

/-- The test fails in the true measures. -/
def TestFails (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (t : Test k) : Prop :=
  δt k < |inp.mval V t.row t.slot.toSet / inp.mval V t.row inp.W_slot.toSet - t.frac|

/-- What the test run reports. -/
def TestsResult (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (ts : List (Test k)) :
    Option (Test k) → Prop
  | some t => t ∈ ts ∧ TestFails V inp t
  | none => ∀ t ∈ ts, ¬ TestFails V inp t

lemma mval_slot_eq (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) (a : Fin k)
    (S : CakeSlot) :
    inp.mval V a S.toSet = (V (inp.reader a)).val (Set.Icc S.leftEnd S.rightEnd) :=
  LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ S.hLe

theorem runTests_spec (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k) :
    ∀ ts : List (Test k),
      SpecDep V (fun res q => q ≤ 2 * ts.length ∧ TestsResult V inp ts res) (runTests inp ts)
  | [] => .pure ⟨le_rfl, fun _ h => nomatch h⟩
  | t :: ts => by
      refine .eval t.slot.hLeft t.slot.hLe t.slot.hRight ?_
      refine .eval inp.W_slot.hLeft inp.W_slot.hLe inp.W_slot.hRight ?_
      rw [← mval_slot_eq, ← mval_slot_eq]
      split_ifs with hfail
      · exact .pure ⟨by simp, List.mem_cons_self, hfail⟩
      · refine (runTests_spec V inp ts).mono fun res q ⟨hq, hres⟩ => ⟨?_, ?_⟩
        · simp only [List.length_cons]; omega
        · cases res with
          | none =>
              intro t' ht'
              rcases List.mem_cons.mp ht' with rfl | hmem
              · exact hfail
              · exact hres t' hmem
          | some t' => exact ⟨List.mem_cons_of_mem _ hres.1, hres.2⟩

/-! ## Part 3: A partition given by an idempotent root map -/

section RootPartition

variable (root : Fin k → Fin k)

/-- The roots, i.e. the representatives of the classes. -/
noncomputable def rootImg : Finset (Fin k) := Finset.univ.image root

/-- The class of `a` is the index of its root. -/
noncomputable def rootCls (a : Fin k) : Fin (rootImg root).card :=
  (rootImg root).equivFin ⟨root a, Finset.mem_image_of_mem root (Finset.mem_univ a)⟩

/-- The representative of a class. -/
noncomputable def rootRep (c : Fin (rootImg root).card) : Fin k :=
  ((rootImg root).equivFin.symm c).1

lemma rootRep_rootCls (a : Fin k) : rootRep root (rootCls root a) = root a := by
  simp [rootRep, rootCls]

lemma root_rootRep (hidem : ∀ a, root (root a) = root a) (c : Fin (rootImg root).card) :
    root (rootRep root c) = rootRep root c := by
  have hmem := ((rootImg root).equivFin.symm c).2
  obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hmem
  simp only [rootRep]
  rw [← hy, hidem]

lemma rootCls_rootRep (hidem : ∀ a, root (root a) = root a) (c : Fin (rootImg root).card) :
    rootCls root (rootRep root c) = c := by
  have h := root_rootRep root hidem c
  simp only [rootCls]
  have : (⟨root (rootRep root c), Finset.mem_image_of_mem root (Finset.mem_univ _)⟩ :
      {x // x ∈ rootImg root}) = (rootImg root).equivFin.symm c := by
    apply Subtype.ext
    simp only
    rw [h]
    rfl
  rw [this, Equiv.apply_symm_apply]

lemma rootCls_eq_iff {a b : Fin k} : rootCls root a = rootCls root b ↔ root a = root b := by
  constructor
  · intro h
    have := congrArg (rootRep root) h
    rwa [rootRep_rootCls, rootRep_rootCls] at this
  · intro h
    simp only [rootCls, h]

end RootPartition

/-! ## Part 4: Counting incidences -/

section Counting

variable {G : BipOpenGraph (Fin k) (Fin k)}

/-- The edges of a set at one title are no more than the title's degree. -/
lemma card_fiber_title_le {S : Finset (Fin k × Fin k)} (hS : S ⊆ G.edges) (b : Fin k) :
    (S.filter fun e => e.2 = b).card ≤ G.titleDeg b := by
  unfold BipOpenGraph.titleDeg
  refine Finset.card_le_card_of_injOn (fun e => e.1) ?_ ?_
  · intro e he
    have he' := Finset.mem_filter.mp he
    simp only [Finset.mem_coe, BipOpenGraph.mem_readers]
    have : e = (e.1, b) := Prod.ext rfl he'.2
    rw [← this]
    exact hS he'.1
  · intro e₁ he₁ e₂ he₂ h
    have h₁ := (Finset.mem_filter.mp he₁).2
    have h₂ := (Finset.mem_filter.mp he₂).2
    exact Prod.ext h (h₁.trans h₂.symm)

/-- A set containing every edge at `b` has at least the degree of `b` edges at `b`. -/
lemma card_readers_le_fiber {S : Finset (Fin k × Fin k)} {b : Fin k}
    (hS : ∀ i, (i, b) ∈ G.edges → (i, b) ∈ S) :
    (G.readers b).card ≤ (S.filter fun e => e.2 = b).card := by
  refine Finset.card_le_card_of_injOn (fun i => (i, b)) ?_ ?_
  · intro i hi
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hS i (BipOpenGraph.mem_readers.mp (Finset.mem_coe.mp hi)), rfl⟩)
  · intro i₁ _ i₂ _ h
    exact (Prod.mk.inj h).1

/-- The heavy edges of a set at one buyer are no more than the buyer's heavy degree. -/
lemma card_fiber_buyer_le {S : Finset (Fin k × Fin k)} {d : ℕ}
    (hS : ∀ e ∈ S, e ∈ G.edges ∧ d ≤ G.titleDeg e.2) (a : Fin k) :
    (S.filter fun e => e.1 = a).card ≤ GlobalComplexity.heavyDeg G d a := by
  unfold GlobalComplexity.heavyDeg
  refine Finset.card_le_card_of_injOn (fun e => e.2) ?_ ?_
  · intro e he
    have he' := Finset.mem_filter.mp he
    simp only [Finset.mem_coe, GlobalComplexity.mem_heavyNbrs]
    have : e = (a, e.2) := Prod.ext he'.2 rfl
    rw [← this]
    exact hS e he'.1
  · intro e₁ he₁ e₂ he₂ h
    have h₁ := (Finset.mem_filter.mp he₁).2
    have h₂ := (Finset.mem_filter.mp he₂).2
    exact Prod.ext (h₁.trans h₂.symm) h

/-- Edges at light titles number at most `k d`. -/
lemma card_light_le (d : ℕ) :
    (G.edges.filter fun e => G.titleDeg e.2 < d).card ≤ k * d := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e => e.2) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  calc ∑ b ∈ Finset.univ, ((G.edges.filter fun e => G.titleDeg e.2 < d).filter
        fun e => e.2 = b).card
      ≤ ∑ _b ∈ (Finset.univ : Finset (Fin k)), d := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hb : G.titleDeg b < d
        · exact (card_fiber_title_le (Finset.filter_subset _ _) b).trans hb.le
        · have : ((G.edges.filter fun e => G.titleDeg e.2 < d).filter
              fun e => e.2 = b) = ∅ := by
            ext e
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro h he
            rw [he] at h
            exact hb h.2
          rw [this, Finset.card_empty]
          exact Nat.zero_le _
    _ = k * d := by simp

/-- Heavy edges whose buyers have at most `θ` heavy neighbors number at most `k θ`. -/
lemma card_bounded_heavy_le {S : Finset (Fin k × Fin k)} {d θ : ℕ}
    (hS : ∀ e ∈ S, e ∈ G.edges ∧ d ≤ G.titleDeg e.2 ∧ GlobalComplexity.heavyDeg G d e.1 ≤ θ) :
    S.card ≤ k * θ := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e => e.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  calc ∑ a ∈ Finset.univ, (S.filter fun e => e.1 = a).card
      ≤ ∑ _a ∈ (Finset.univ : Finset (Fin k)), θ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rcases (S.filter fun e => e.1 = a).eq_empty_or_nonempty with h0 | ⟨e, he⟩
        · rw [h0, Finset.card_empty]; exact Nat.zero_le _
        · have he' := Finset.mem_filter.mp he
          have hθ := (hS e he'.1).2.2
          rw [he'.2] at hθ
          exact (card_fiber_buyer_le (fun e he => ⟨(hS e he).1, (hS e he).2.1⟩) a).trans hθ
    _ = k * θ := by simp

end Counting

/-! ## Part 5: The child's readers, reference buyer and depot -/

section Readers

variable (inp : EnclosedLevelInput n K k)

/-- Heavy cutoff `d_j` of this call. -/
def dLev : ℕ := GlobalComplexity.cutoffD K inp.j

/-- Retention threshold `θ_j = ⌊100 K / T_j⌋` of this call. -/
def θLev : ℕ := 100 * K / GlobalComplexity.scaleT inp.j

/-- Buyer `a` lies in a retained heavy component at level `j`. -/
def InRetained (a : Fin k) : Prop :=
  GlobalComplexity.IsRetainedComp inp.G (dLev inp) (θLev inp) (Sum.inl a)

/-- Two rows are linked if they share an incoming reader, or if they lie in one retained heavy
component. Linked rows share a reader in the child. -/
def Link (a b : Fin k) : Prop :=
  inp.cls a = inp.cls b ∨
    (InRetained inp a ∧
      (GlobalComplexity.heavyGraph inp.G (dLev inp)).Reachable (Sum.inl a) (Sum.inl b))

/-- The graph of links on the rows. -/
def linkGraph : SimpleGraph (Fin k) := SimpleGraph.fromRel (Link inp)

lemma reachable_of_link {a b : Fin k} (h : Link inp a b) : (linkGraph inp).Reachable a b := by
  by_cases hab : a = b
  · subst hab; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ a b).mpr ⟨hab, Or.inl h⟩)

open Classical in
/-- Incoming representatives linked to `a`. -/
noncomputable def repsReach (a : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun r => inp.clsRep (inp.cls r) = r ∧ (linkGraph inp).Reachable a r

open Classical in
/-- The child's reader of row `a`: the least incoming representative linked to `a`. -/
noncomputable def root (a : Fin k) : Fin k :=
  if h : (repsReach inp a).Nonempty then (repsReach inp a).min' h else a

variable {inp}

lemma mem_repsReach {a r : Fin k} :
    r ∈ repsReach inp a ↔ inp.clsRep (inp.cls r) = r ∧ (linkGraph inp).Reachable a r := by
  classical
  simp [repsReach]

lemma rep_mem_repsReach (hrep : ∀ c, inp.cls (inp.clsRep c) = c) (a : Fin k) :
    inp.clsRep (inp.cls a) ∈ repsReach inp a :=
  mem_repsReach.mpr ⟨by rw [hrep], reachable_of_link inp (Or.inl (hrep _).symm)⟩

lemma repsReach_eq {a b : Fin k} (h : (linkGraph inp).Reachable a b) :
    repsReach inp a = repsReach inp b := by
  ext r
  rw [mem_repsReach, mem_repsReach]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h.symm.trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h.trans h2⟩⟩

lemma root_eq_min' (hrep : ∀ c, inp.cls (inp.clsRep c) = c) (a : Fin k) :
    root inp a = (repsReach inp a).min' ⟨_, rep_mem_repsReach hrep a⟩ := by
  unfold root
  exact dite_eq_left _

lemma root_mem (hrep : ∀ c, inp.cls (inp.clsRep c) = c) (a : Fin k) :
    root inp a ∈ repsReach inp a := by
  rw [root_eq_min' hrep]
  exact Finset.min'_mem _ _

lemma root_isRep (hrep : ∀ c, inp.cls (inp.clsRep c) = c) (a : Fin k) :
    inp.clsRep (inp.cls (root inp a)) = root inp a :=
  (mem_repsReach.mp (root_mem hrep a)).1

lemma root_reach (hrep : ∀ c, inp.cls (inp.clsRep c) = c) (a : Fin k) :
    (linkGraph inp).Reachable a (root inp a) :=
  (mem_repsReach.mp (root_mem hrep a)).2

lemma root_eq_of_reach (hrep : ∀ c, inp.cls (inp.clsRep c) = c) {a b : Fin k}
    (h : (linkGraph inp).Reachable a b) : root inp a = root inp b := by
  rw [root_eq_min' hrep a, root_eq_min' hrep b]
  congr 1
  exact repsReach_eq h

lemma root_root (hrep : ∀ c, inp.cls (inp.clsRep c) = c) (a : Fin k) :
    root inp (root inp a) = root inp a :=
  (root_eq_of_reach hrep (root_reach hrep a)).symm

/-- All open readers of a heavy title in a retained component share the child's reader. -/
lemma root_eq_of_retained_title (hrep : ∀ c, inp.cls (inp.clsRep c) = c) {a b l : Fin k}
    (ha : (a, l) ∈ inp.G.edges) (hb : (b, l) ∈ inp.G.edges)
    (hheavy : dLev inp ≤ inp.G.titleDeg l)
    (hret : GlobalComplexity.IsRetainedComp inp.G (dLev inp) (θLev inp) (Sum.inr l)) :
    root inp a = root inp b := by
  have hal : (GlobalComplexity.heavyGraph inp.G (dLev inp)).Adj (Sum.inl a) (Sum.inr l) :=
    GlobalComplexity.heavyGraph_adj_inl_inr.mpr ⟨ha, hheavy⟩
  have hbl : (GlobalComplexity.heavyGraph inp.G (dLev inp)).Adj (Sum.inl b) (Sum.inr l) :=
    GlobalComplexity.heavyGraph_adj_inl_inr.mpr ⟨hb, hheavy⟩
  have hretA : InRetained inp a :=
    (GlobalComplexity.isRetainedComp_iff_of_reachable hal.reachable).mpr hret
  exact root_eq_of_reach hrep
    (reachable_of_link inp (Or.inr ⟨hretA, hal.reachable.trans hbl.reachable.symm⟩))

variable (inp)

open Classical in
/-- A buyer with more than `θ_j` heavy neighbors. Its component is retained (Section 3.3). -/
noncomputable def heavyBuyer : Fin k :=
  if h : ∃ i, θLev inp < GlobalComplexity.heavyDeg inp.G (dLev inp) i then h.choose else inp.r_ref

open Classical in
/-- The child's depot: a heavy title of the heavy buyer's retained component (Section E.2). -/
noncomputable def childDepot : Fin k :=
  if h : (GlobalComplexity.heavyNbrs inp.G (dLev inp) (heavyBuyer inp)).Nonempty then h.choose
  else inp.depot

/-- The child's reference buyer, which reads the depot's class. -/
noncomputable def childRef : Fin k := root inp (heavyBuyer inp)

variable {inp}

lemma kd_le (hkK : k ≤ K) : ((k * dLev inp : ℕ) : ℝ) ≤ GlobalComplexity.budgetA K inp.j := by
  unfold dLev GlobalComplexity.cutoffD GlobalComplexity.budgetA
  have hd : ((K / GlobalComplexity.scaleT inp.j : ℕ) : ℝ) ≤ (K : ℝ) / GlobalComplexity.scaleT inp.j :=
    Nat.cast_div_le
  have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
  push_cast
  calc (k : ℝ) * ((K / GlobalComplexity.scaleT inp.j : ℕ) : ℝ)
      ≤ (K : ℝ) * ((K : ℝ) / GlobalComplexity.scaleT inp.j) :=
        mul_le_mul hkK' hd (by positivity) (by positivity)
    _ = (K : ℝ) ^ 2 / GlobalComplexity.scaleT inp.j := by ring

lemma kθ_le (hkK : k ≤ K) :
    ((k * θLev inp : ℕ) : ℝ) ≤ 100 * GlobalComplexity.budgetA K inp.j := by
  unfold θLev GlobalComplexity.budgetA
  have hd : ((100 * K / GlobalComplexity.scaleT inp.j : ℕ) : ℝ) ≤
      ((100 * K : ℕ) : ℝ) / GlobalComplexity.scaleT inp.j := Nat.cast_div_le
  have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
  push_cast at hd ⊢
  calc (k : ℝ) * ((100 * K / GlobalComplexity.scaleT inp.j : ℕ) : ℝ)
      ≤ (K : ℝ) * (100 * (K : ℝ) / GlobalComplexity.scaleT inp.j) :=
        mul_le_mul hkK' hd (by positivity) (by positivity)
    _ = 100 * ((K : ℝ) ^ 2 / GlobalComplexity.scaleT inp.j) := by ring

/-- With more than `500 A_j` edges some buyer has more than `θ_j` heavy neighbors. -/
lemma exists_heavyBuyer {V : Fin n → CakeValuation} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    ∃ i, θLev inp < GlobalComplexity.heavyDeg inp.G (dLev inp) i := by
  by_contra hno
  push Not at hno
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := inp.G.edges) (fun e => inp.G.titleDeg e.2 < dLev inp)
  have h1 := card_light_le (G := inp.G) (dLev inp)
  have h2 : (inp.G.edges.filter fun e => ¬ inp.G.titleDeg e.2 < dLev inp).card ≤
      k * θLev inp := by
    refine card_bounded_heavy_le (G := inp.G) (d := dLev inp) fun e he => ?_
    have he' := Finset.mem_filter.mp he
    exact ⟨he'.1, le_of_not_gt he'.2, hno e.1⟩
  have hcard : inp.G.numEdges ≤ k * dLev inp + k * θLev inp := by
    unfold BipOpenGraph.numEdges; omega
  have hcardR : (inp.G.numEdges : ℝ) ≤ ((k * dLev inp : ℕ) : ℝ) + ((k * θLev inp : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hA0 : 0 ≤ GlobalComplexity.budgetA K inp.j := by
    unfold GlobalComplexity.budgetA; positivity
  have := hinp.dense hdense
  linarith [kd_le (inp := inp) hinp.k_le, kθ_le (inp := inp) hinp.k_le]

lemma heavyBuyer_spec {V : Fin n → CakeValuation} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    θLev inp < GlobalComplexity.heavyDeg inp.G (dLev inp) (heavyBuyer inp) := by
  have h := exists_heavyBuyer hinp hdense
  unfold heavyBuyer
  rw [dite_eq_left h]
  exact h.choose_spec

lemma childDepot_spec {V : Fin n → CakeValuation} {j₀ : ℕ} (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    (heavyBuyer inp, childDepot inp) ∈ inp.G.edges ∧ dLev inp ≤ inp.G.titleDeg (childDepot inp) := by
  have hpos := heavyBuyer_spec hinp hdense
  have hne : (GlobalComplexity.heavyNbrs inp.G (dLev inp) (heavyBuyer inp)).Nonempty := by
    rw [← Finset.card_pos]
    exact lt_of_le_of_lt (Nat.zero_le _) hpos
  have h := hne.choose_spec
  unfold childDepot
  rw [dite_eq_left hne]
  exact GlobalComplexity.mem_heavyNbrs.mp h

end Readers

/-! ## Part 6: The query tree -/

section Tree

variable (inp : EnclosedLevelInput n K k)

/-- The reference buyer, who cuts the working slot. -/
def refBuyer : Fin n := inp.buyers inp.r_ref

/-- Each row reads the working slot. -/
noncomputable def readW : RWTree n (Fin k → ℝ) :=
  runFin k fun a => .eval (inp.reader a) inp.W_slot.leftEnd inp.W_slot.rightEnd .pure

/-- Row-normalized fixed table `A_mod a b / σ_a(W)`. -/
noncomputable def normTable (sv : Fin k → ℝ) (a b : Fin k) : ℝ := inp.A_mod a b / sv a

open Classical in
/-- An optimal matching of the normalized table, which the subsidies support (Section A.1). -/
noncomputable def optMatch (A : Fin k → Fin k → ℝ) : Fin k ≃ Fin k :=
  if h : inp.G.perfectMatchings.Nonempty then (inp.G.exists_max_matching h A).choose else inp.M₀

/-- Reference fractions of the six top pieces `W_0, W_1, H, T_0, T_1` and the base region. -/
noncomputable def topFrac (k : ℕ) : Fin 6 → ℝ := ![Fm k, Fm k, Fm k, Fm k, Fm k, 1 - 5 * Fm k]

/-- Base fraction of title `b`: an equal share, shifted by the subsidy, minus the three parked
slots at the depot (Section G.1). -/
noncomputable def baseFrac (p : Fin k → ℝ) (b : Fin k) : ℝ :=
  (1 - 2 * Fm k - ∑ l, p l) / k + p b - (if b = inp.depot then 3 * Fm k else 0)

/-- Index of the working slot of layout `a` among the top pieces. -/
def wIdx (a : Fin 2) : Fin 6 := ![0, 1] a

/-- Index of the payment shell of layout `a` among the top pieces. -/
def tIdx (a : Fin 2) : Fin 6 := ![3, 4] a

/-- The pieces at title `b` in layout `a`: its base and its shell grant, and at the depot also
the other layout's working slot and shell and the anchor host, parked whole (Section F.2). -/
def placed (top : Fin 6 → CakeSlot) (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot)
    (a : Fin 2) (b : Fin k) : List CakeSlot :=
  [base b, sg a b] ++ (if b = inp.depot then [top (wIdx a.rev), top (tIdx a.rev), top 2] else [])

/-- Every row tests the five special pieces. -/
noncomputable def specialTests (top : Fin 6 → CakeSlot) : List (Test k) :=
  (List.finRange k).flatMap fun a =>
    ([0, 1, 2, 3, 4] : List (Fin 6)).map fun i => ⟨a, top i, Fm k⟩

/-- Incoming representatives of the open readers of title `b`. One for a private title. -/
noncomputable def readerReps (b : Fin k) : Finset (Fin k) :=
  (inp.G.readers b).image fun a => inp.clsRep (inp.cls a)

/-- Each title's audience tests its base and its two shell grants. -/
noncomputable def titleTests (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot)
    (p : Fin k → ℝ) : List (Test k) :=
  (List.finRange k).flatMap fun b =>
    (readerReps inp b).toList.flatMap fun r =>
      [⟨r, base b, baseFrac inp p b⟩, ⟨r, sg 0 b, Fm k / k⟩, ⟨r, sg 1 b, Fm k / k⟩]

/-- Child table: the subsidized deficit from the matched title, in the child reader's units. -/
noncomputable def childTable (sv : Fin k → ℝ) (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (p : Fin k → ℝ) (a b : Fin k) : ℝ :=
  sv (root inp a) * ((A a b + p b) - (A a (M a) + p (M a)))

/-- Entrance of the level-`(j + 1)` child on the working slot `Wa`. -/
noncomputable def childInput (sv : Fin k → ℝ) (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (p : Fin k → ℝ) (Wa : CakeSlot) (vWa : ℝ) : EnclosedLevelInput n K k where
  j := inp.j + 1
  buyers := inp.buyers
  inPB := inp.inPB
  inPT := inp.inPT
  G := inp.G
  M₀ := M
  W_slot := Wa
  r_ref := childRef inp
  vW := vWa
  depot := childDepot inp
  numCls := (rootImg (root inp)).card
  cls := rootCls (root inp)
  clsRep := rootRep (root inp)
  c0_bound := fun a => ∑ b, if (a, b) ∈ inp.G.edges then -(childTable inp sv A M p a b) else 0
  A_mod := childTable inp sv A M p

/-- The state handed to the loop. The reserve is empty and the price errors are zero. -/
noncomputable def mkState (top : Fin 6 → CakeSlot) (sg : Fin 2 → Fin k → CakeSlot)
    (base : Fin k → CakeSlot) (sv : Fin k → ℝ) (A : Fin k → Fin k → ℝ) (M : Fin k ≃ Fin k)
    (p : Fin k → ℝ) (vWs : Fin 2 → ℝ) : DensePrelimState n K k where
  layout := fun a =>
    { placed := placed inp top sg base a
      shellGrants := sg a
      reserve := []
      child := childInput inp sv A M p (top (wIdx a)) (vWs a) }
  anchorHost := top 2
  bErr := fun _ => 0
  c0 := fun _ => 0

/-- The child's reference buyer reads both working slots. -/
noncomputable def readChildVW (top : Fin 6 → CakeSlot) : RWTree n (Fin 2 → ℝ) :=
  runFin 2 fun a =>
    .eval (inp.buyers (childRef inp)) (top (wIdx a)).leftEnd (top (wIdx a)).rightEnd .pure

/-- The preliminary stage of a dense level-`j` call (Sections F.2 and G.1). -/
noncomputable def runDensePrelim : RWTree n (PrelimOutcome n K k) :=
  if hk : 1 ≤ k then
    (readW inp).bind fun sv =>
      (TK.cutConsecutiveSubslots (refBuyer inp) 6 (by norm_num) inp.W_slot
          (fun i => topFrac k i * inp.vW)).bind fun top =>
        (TK.cutConsecutiveSubslots (refBuyer inp) k hk (top 3)
            (fun _ => Fm k / k * inp.vW)).bind fun sg0 =>
          (TK.cutConsecutiveSubslots (refBuyer inp) k hk (top 4)
              (fun _ => Fm k / k * inp.vW)).bind fun sg1 =>
            (TK.cutConsecutiveSubslots (refBuyer inp) k hk (top 5)
                (fun b => baseFrac inp
                  (inp.G.minSubsidy (normTable inp sv) (optMatch inp (normTable inp sv))) b *
                    inp.vW)).bind fun base =>
              (runTests inp (specialTests top ++
                  titleTests inp ![sg0, sg1] base
                    (inp.G.minSubsidy (normTable inp sv) (optMatch inp (normTable inp sv))))).bind
                fun res =>
                  match res with
                  | some t => .pure (.done (.discrepancy t.slot t.row inp.r_ref))
                  | none =>
                      (readChildVW inp top).map fun vWs =>
                        .ready (mkState inp top ![sg0, sg1] base sv (normTable inp sv)
                          (optMatch inp (normTable inp sv))
                          (inp.G.minSubsidy (normTable inp sv) (optMatch inp (normTable inp sv)))
                          vWs)
  else .pure (.done (.completed (fun _ => []) (Equiv.refl _)))

end Tree

/-! ## Part 7: Specifications of the readings and the cuts -/

section ReadSpecs

variable (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)

theorem readW_spec :
    SpecDep V (fun sv q => (∀ a, sv a = inp.mval V a inp.W_slot.toSet) ∧ q ≤ k) (readW inp) := by
  have h := spec_runFin (V := V) k (fun a v => v = inp.mval V a inp.W_slot.toSet) (fun _ => 1)
    (fun a => .eval (inp.reader a) inp.W_slot.leftEnd inp.W_slot.rightEnd .pure)
    (fun a => .eval inp.W_slot.hLeft inp.W_slot.hLe inp.W_slot.hRight
      (.pure (mval_slot_eq V inp a inp.W_slot).symm))
  refine (SpecDep.of_spec h).mono fun sv q ⟨h1, h2⟩ => ⟨h1, ?_⟩
  simpa using h2

theorem readChildVW_spec (top : Fin 6 → CakeSlot) :
    SpecDep V (fun vWs q => (∀ a, vWs a =
      (V (inp.buyers (childRef inp))).val (top (wIdx a)).toSet) ∧ q ≤ 2) (readChildVW inp top) := by
  have h := spec_runFin (V := V) 2
    (fun a v => v = (V (inp.buyers (childRef inp))).val (top (wIdx a)).toSet) (fun _ => 1)
    (fun a => .eval (inp.buyers (childRef inp)) (top (wIdx a)).leftEnd (top (wIdx a)).rightEnd .pure)
    (fun a => .eval (top (wIdx a)).hLeft (top (wIdx a)).hLe (top (wIdx a)).hRight
      (.pure (LeanCubic.UpperBound.val_Ioc_eq_val_Icc _ (top (wIdx a)).hLe).symm))
  refine (SpecDep.of_spec h).mono fun vWs q ⟨h1, h2⟩ => ⟨h1, ?_⟩
  simpa using h2

/-- Consecutive cuts by the reference buyer, as a `SpecDep`. -/
theorem cut_spec (m : ℕ) (hm : 1 ≤ m) (S : CakeSlot) (q : Fin m → ℝ) (hq : ∀ t, 0 ≤ q t)
    (hsum : ∑ t, q t = (V (refBuyer inp)).val S.toSet) :
    SpecDep V (fun out c =>
        (IsConsecutiveShellPartition hm S out ∧ (⋃ t, (out t).toSet) = S.toSet ∧
          ∀ t, (V (refBuyer inp)).val (out t).toSet = q t) ∧ c ≤ m - 1)
      (TK.cutConsecutiveSubslots (refBuyer inp) m hm S q) :=
  SpecDep.of_spec (TK.cutConsecutiveSubslots_spec V (refBuyer inp) m hm S q hq hsum)

end ReadSpecs

/-! ## Part 8: Arithmetic of the targets -/

section Targets

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma topFrac_nonneg (hk : 1 ≤ k) (i : Fin 6) : 0 ≤ topFrac k i := by
  have hF := Fm_pos hk
  have hF' := Fm_le hk
  fin_cases i <;> simp [topFrac] <;> linarith

lemma sum_topFrac (k : ℕ) : ∑ i, topFrac k i = 1 := by
  simp [topFrac, Fin.sum_univ_succ]
  ring

lemma topFrac_lt_five {i : Fin 6} (hi : i ≠ 5) : topFrac k i = Fm k := by
  fin_cases i <;> simp_all [topFrac]

lemma sum_baseFrac (hk : 1 ≤ k) (p : Fin k → ℝ) : ∑ b, baseFrac inp p b = 1 - 5 * Fm k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (by linarith)
  simp only [baseFrac, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  field_simp
  ring

/-- The rows' normalized entrance shortfall is at most `τ_0`. -/
lemma rowShortfall_normTable_le (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (a : Fin k) :
    inp.G.rowShortfall (normTable inp sv) inp.M₀ a ≤ tau_0_tol TK.T_trial k := by
  have hs : 0 < sv a := by rw [hsv]; exact hinp.mval_pos a
  have hτ : 0 ≤ tau_0_tol TK.T_trial k := by
    unfold tau_0_tol; exact pow_nonneg (inv_nonneg.mpr (by unfold N_prec; positivity)) _
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · refine Finset.sup'_le _ _ fun l hl => ?_
    have h1 := inp.G.sub_le_rowShortfall inp.A_mod inp.M₀ (BipOpenGraph.mem_neighbors.mp hl)
    have h2 := hinp.entrance_shortfall a
    simp only [normTable]
    rw [← sub_div, div_le_iff₀ hs, hsv]
    rw [hsv] at hs
    linarith
  · exact hτ

lemma perfectMatchings_nonempty (hinp : inp.Valid j₀ V) : inp.G.perfectMatchings.Nonempty :=
  ⟨inp.M₀, BipOpenGraph.mem_perfectMatchings.mpr hinp.matching⟩

lemma optMatch_spec (hinp : inp.Valid j₀ V) (A : Fin k → Fin k → ℝ) :
    optMatch inp A ∈ inp.G.perfectMatchings ∧
      BipOpenGraph.matchingScore A (optMatch inp A) =
        inp.G.maxMatchingScore (perfectMatchings_nonempty hinp) A := by
  have hne := perfectMatchings_nonempty hinp
  unfold optMatch
  rw [dite_eq_left hne]
  exact (inp.G.exists_max_matching hne A).choose_spec

/-- The subsidies support the optimal matching and total at most `10^{-9}` (Section A.1). -/
lemma subsidy_facts (hinp : inp.Valid j₀ V) {sv : Fin k → ℝ}
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) :
    let A := normTable inp sv
    let M := optMatch inp A
    inp.G.IsSupportingSubsidy A M (inp.G.minSubsidy A M) ∧
      ∑ l, inp.G.minSubsidy A M l ≤ 1 / 10 ^ 9 := by
  intro A M
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  obtain ⟨hmem, hopt⟩ := optMatch_spec hinp A
  refine ⟨BipOpenGraph.isSupportingSubsidy_minSubsidy _ A hmem hopt, ?_⟩
  have hτ : 0 ≤ tau_0_tol TK.T_trial k := by
    unfold tau_0_tol; exact pow_nonneg (inv_nonneg.mpr (by unfold N_prec; positivity)) _
  have h := BipOpenGraph.sum_minSubsidy_le_cube_mul (perfectMatchings_nonempty hinp) A
    (BipOpenGraph.mem_perfectMatchings.mpr hinp.matching) hmem hopt
    (by rw [Fintype.card_fin]; exact hk1) hτ (rowShortfall_normTable_le hinp hsv)
  rw [Fintype.card_fin] at h
  exact h.trans (cube_mul_tau_0_le hk1)

lemma baseFrac_nonneg (hk : 1 ≤ k) {p : Fin k → ℝ} (hp : ∀ l, 0 ≤ p l)
    (hP : ∑ l, p l ≤ 1 / 10 ^ 9) (b : Fin k) : 0 ≤ baseFrac inp p b := by
  have hkF := k_mul_Fm_le hk
  have hF := Fm_le hk
  have hF0 := (Fm_pos hk).le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hshare : 3 * Fm k ≤ (1 - 2 * Fm k - ∑ l, p l) / k := by
    rw [le_div_iff₀ hk0]
    nlinarith
  unfold baseFrac
  have := hp b
  split_ifs <;> linarith

end Targets

/-! ## Part 9: The two layouts partition the working slot -/

section Layout

variable {inp : EnclosedLevelInput n K k} {top : Fin 6 → CakeSlot}
  {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}

/-- What the three rounds of consecutive cuts give. -/
structure CutFacts (inp : EnclosedLevelInput n K k) (top : Fin 6 → CakeSlot)
    (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) : Prop where
  topD : Pairwise fun i j : Fin 6 => Disjoint (top i).toSet (top j).toSet
  topU : ⋃ i, (top i).toSet = inp.W_slot.toSet
  sgT : ∀ a t, (sg a t).toSet ⊆ (top (tIdx a)).toSet
  sgD : ∀ a, Pairwise fun t t' : Fin k => Disjoint (sg a t).toSet (sg a t').toSet
  sgU : ∀ a, ⋃ t, (sg a t).toSet = (top (tIdx a)).toSet
  baseT : ∀ t, (base t).toSet ⊆ (top 5).toSet
  baseD : Pairwise fun t t' : Fin k => Disjoint (base t).toSet (base t').toSet
  baseU : ⋃ t, (base t).toSet = (top 5).toSet

lemma CutFacts.top_sub (h : CutFacts inp top sg base) (i : Fin 6) :
    (top i).toSet ⊆ inp.W_slot.toSet := by
  rw [← h.topU]; exact Set.subset_iUnion (fun i => (top i).toSet) i

lemma CutFacts.disj (h : CutFacts inp top sg base) {i j : Fin 6} (hij : i ≠ j) {X Y : Set ℝ}
    (hX : X ⊆ (top i).toSet) (hY : Y ⊆ (top j).toSet) : Disjoint X Y :=
  (h.topD hij).mono hX hY

/-- The three slots parked at the depot in layout `a`. -/
def extraSet (top : Fin 6 → CakeSlot) (a : Fin 2) : Set ℝ :=
  (top (wIdx a.rev)).toSet ∪ ((top (tIdx a.rev)).toSet ∪ (top 2).toSet)

lemma slotListSet_placed (a : Fin 2) (b : Fin k) :
    TK.slotListSet (placed inp top sg base a b) =
      (base b).toSet ∪ ((sg a b).toSet ∪ (if b = inp.depot then extraSet top a else ∅)) := by
  unfold placed extraSet
  split_ifs <;>
    simp only [List.cons_append, List.nil_append, TK.slotListSet_cons, TK.slotListSet_nil,
      Set.union_empty]

lemma six_cases (a : Fin 2) (i : Fin 6) :
    i = wIdx a ∨ i = tIdx a ∨ i = 5 ∨ i = wIdx a.rev ∨ i = tIdx a.rev ∨ i = 2 := by
  fin_cases a <;> fin_cases i <;> decide

/-- Close `Disjoint X Y` for two pieces lying in distinct top pieces or distinct sub-pieces. -/
local syntax "disj_tac " term : tactic
local macro_rules
  | `(tactic| disj_tac $h) => `(tactic| first
      | exact ($h).disj (by decide) (($h).baseT _) (($h).sgT _ _)
      | exact ($h).disj (by decide) (($h).sgT _ _) (($h).baseT _)
      | exact ($h).disj (by decide) (($h).baseT _) subset_rfl
      | exact ($h).disj (by decide) subset_rfl (($h).baseT _)
      | exact ($h).disj (by decide) (($h).sgT _ _) subset_rfl
      | exact ($h).disj (by decide) subset_rfl (($h).sgT _ _)
      | exact ($h).disj (by decide) subset_rfl subset_rfl
      | exact ($h).baseD (by assumption)
      | exact ($h).sgD _ (by assumption)
      | exact Set.disjoint_empty _
      | exact Set.empty_disjoint _)

lemma placed_pairwise (h : CutFacts inp top sg base) (a : Fin 2) (b : Fin k) :
    (placed inp top sg base a b).Pairwise fun S T => Disjoint S.toSet T.toSet := by
  unfold placed
  fin_cases a <;> split_ifs <;>
    simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true] <;>
    (repeat' constructor) <;> disj_tac h

lemma placed_disj (h : CutFacts inp top sg base) (a : Fin 2) {b₁ b₂ : Fin k} (hne : b₁ ≠ b₂) :
    Disjoint (TK.slotListSet (placed inp top sg base a b₁))
      (TK.slotListSet (placed inp top sg base a b₂)) := by
  rw [slotListSet_placed, slotListSet_placed]
  unfold extraSet
  fin_cases a <;> split_ifs with h₁ h₂ h₂ <;>
    first
    | exact absurd (h₁.trans h₂.symm) hne
    | (simp only [Set.disjoint_union_left, Set.disjoint_union_right]
       repeat' constructor
       all_goals disj_tac h)

lemma placed_rest_disj (h : CutFacts inp top sg base) (a : Fin 2) (b : Fin k) :
    Disjoint (TK.slotListSet (placed inp top sg base a b)) (TK.slotListSet [top (wIdx a)]) := by
  rw [slotListSet_placed, TK.slotListSet_singleton]
  unfold extraSet
  fin_cases a <;> split_ifs <;>
    (simp only [Set.disjoint_union_left]
     repeat' constructor
     all_goals disj_tac h)

lemma placed_cover (h : CutFacts inp top sg base) (a : Fin 2) :
    (⋃ b, TK.slotListSet (placed inp top sg base a b)) ∪ TK.slotListSet [top (wIdx a)] =
      inp.W_slot.toSet := by
  apply Set.Subset.antisymm
  · refine Set.union_subset (Set.iUnion_subset fun b => ?_) ?_
    · rw [slotListSet_placed]
      refine Set.union_subset ((h.baseT b).trans (h.top_sub 5))
        (Set.union_subset ((h.sgT a b).trans (h.top_sub _)) ?_)
      split_ifs
      · exact Set.union_subset (h.top_sub _) (Set.union_subset (h.top_sub _) (h.top_sub _))
      · exact Set.empty_subset _
    · rw [TK.slotListSet_singleton]; exact h.top_sub _
  · intro x hx
    rw [← h.topU, Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    have hdep : ∀ y ∈ extraSet top a, y ∈
        (⋃ b, TK.slotListSet (placed inp top sg base a b)) ∪ TK.slotListSet [top (wIdx a)] := by
      intro y hy
      refine Or.inl (Set.mem_iUnion.mpr ⟨inp.depot, ?_⟩)
      rw [slotListSet_placed, ite_eq_left rfl]
      exact Or.inr (Or.inr hy)
    rcases six_cases a i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (by rw [TK.slotListSet_singleton]; exact hi)
    · rw [← h.sgU a, Set.mem_iUnion] at hi
      obtain ⟨t, ht⟩ := hi
      refine Or.inl (Set.mem_iUnion.mpr ⟨t, ?_⟩)
      rw [slotListSet_placed]
      exact Or.inr (Or.inl ht)
    · rw [← h.baseU, Set.mem_iUnion] at hi
      obtain ⟨t, ht⟩ := hi
      refine Or.inl (Set.mem_iUnion.mpr ⟨t, ?_⟩)
      rw [slotListSet_placed]
      exact Or.inl ht
    · exact hdep x (Or.inl hi)
    · exact hdep x (Or.inr (Or.inl hi))
    · exact hdep x (Or.inr (Or.inr hi))

/-- In each layout the placed pieces and the working slot partition `W`. -/
theorem layout_slotCover (h : CutFacts inp top sg base) (a : Fin 2) :
    SlotCover inp.W_slot (placed inp top sg base a) [top (wIdx a)] where
  grants_pw := placed_pairwise h a
  rest_pw := List.pairwise_singleton _ _
  grants_disj := fun _ _ hne => placed_disj h a hne
  grants_rest_disj := placed_rest_disj h a
  cover := placed_cover h a

end Layout

/-! ## Part 10: The child entrances are valid -/

section ChildValid

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}
  {sv : Fin k → ℝ} {A : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} {p : Fin k → ℝ}

lemma child_reader (Wa : CakeSlot) (vWa : ℝ) (b : Fin k) :
    (childInput inp sv A M p Wa vWa).reader b = inp.buyers (root inp b) := by
  simp only [EnclosedLevelInput.reader, childInput, rootRep_rootCls]

lemma child_mval (hrep : ∀ c, inp.cls (inp.clsRep c) = c) (Wa : CakeSlot) (vWa : ℝ) (b : Fin k)
    (S : Set ℝ) :
    (childInput inp sv A M p Wa vWa).mval V b S = inp.mval V (root inp b) S := by
  show (V ((childInput inp sv A M p Wa vWa).reader b)).val S = (V (inp.reader (root inp b))).val S
  rw [child_reader]
  simp only [EnclosedLevelInput.reader, root_isRep hrep]

lemma childTable_nonpos (hinp : inp.Valid j₀ V) (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hsupp : inp.G.IsSupportingSubsidy A M p) {a b : Fin k} (hab : (a, b) ∈ inp.G.edges) :
    childTable inp sv A M p a b ≤ 0 := by
  have hs : 0 ≤ sv (root inp a) := by rw [hsv]; exact (hinp.mval_pos _).le
  have hle := hsupp.2 a b hab
  unfold childTable
  exact mul_nonpos_iff.mpr (Or.inl ⟨hs, by linarith⟩)

lemma childTable_match (a : Fin k) : childTable inp sv A M p a (M a) = 0 := by
  simp [childTable]

lemma child_shortfall_nonpos (hinp : inp.Valid j₀ V)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet) (hsupp : inp.G.IsSupportingSubsidy A M p)
    (a : Fin k) : inp.G.rowShortfall (childTable inp sv A M p) M a ≤ 0 := by
  unfold BipOpenGraph.rowShortfall
  split_ifs with hne
  · refine Finset.sup'_le _ _ fun l hl => ?_
    rw [childTable_match]
    have := childTable_nonpos hinp hsv hsupp (BipOpenGraph.mem_neighbors.mp hl)
    linarith
  · exact le_rfl

lemma budgetA_succ_le (K j : ℕ) :
    GlobalComplexity.budgetA K (j + 1) ≤ GlobalComplexity.budgetA K j := by
  unfold GlobalComplexity.budgetA
  rw [GlobalComplexity.scaleT_succ]
  have hT : (1 : ℝ) ≤ GlobalComplexity.scaleT j := by exact_mod_cast GlobalComplexity.one_le_scaleT j
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast
  nlinarith

/-- Every title of a retained heavy component is private in the child, so the child's public
incidences are light or lie at a buyer with at most `θ_j` heavy neighbors. -/
lemma child_audience (hinp : inp.Valid j₀ V) (Wa : CakeSlot) (vWa : ℝ) :
    ((childInput inp sv A M p Wa vWa).activeEdges.card : ℝ) ≤
      C_aud * GlobalComplexity.budgetA K (inp.j + 1 - 1) := by
  classical
  have hrep := hinp.rep_cls
  set L := inp.G.edges.filter fun e => inp.G.titleDeg e.2 < dLev inp
  set U := inp.G.edges.filter fun e =>
    dLev inp ≤ inp.G.titleDeg e.2 ∧ GlobalComplexity.heavyDeg inp.G (dLev inp) e.1 ≤ θLev inp
  have hsub : (childInput inp sv A M p Wa vWa).activeEdges ⊆ L ∪ U := by
    intro e he
    unfold EnclosedLevelInput.activeEdges at he
    have he' := Finset.mem_filter.mp he
    have hG : e ∈ inp.G.edges := he'.1
    rw [Finset.mem_union]
    by_cases hlight : inp.G.titleDeg e.2 < dLev inp
    · exact Or.inl (Finset.mem_filter.mpr ⟨hG, hlight⟩)
    · have hheavy : dLev inp ≤ inp.G.titleDeg e.2 := le_of_not_gt hlight
      refine Or.inr (Finset.mem_filter.mpr ⟨hG, hheavy, ?_⟩)
      have hnot : ¬ GlobalComplexity.IsRetainedComp inp.G (dLev inp) (θLev inp) (Sum.inr e.2) := by
        intro hret
        apply he'.2
        intro a b ha hb
        exact (rootCls_eq_iff (root inp)).mpr (root_eq_of_retained_title hrep ha hb hheavy hret)
      exact GlobalComplexity.heavyDeg_le_of_not_isRetainedComp hG hheavy hnot
  have hL : L.card ≤ k * dLev inp := card_light_le (G := inp.G) (dLev inp)
  have hU : U.card ≤ k * θLev inp := card_bounded_heavy_le (G := inp.G) (d := dLev inp)
    fun e he => Finset.mem_filter.mp he |>.elim fun h1 h2 => ⟨h1, h2.1, h2.2⟩
  have hcard : (childInput inp sv A M p Wa vWa).activeEdges.card ≤
      k * dLev inp + k * θLev inp :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hcardR : ((childInput inp sv A M p Wa vWa).activeEdges.card : ℝ) ≤
      ((k * dLev inp : ℕ) : ℝ) + ((k * θLev inp : ℕ) : ℝ) := by exact_mod_cast hcard
  have hA0 : 0 ≤ GlobalComplexity.budgetA K inp.j := by
    unfold GlobalComplexity.budgetA; positivity
  rw [Nat.add_sub_cancel]
  unfold C_aud
  linarith [kd_le (inp := inp) hinp.k_le, kθ_le (inp := inp) hinp.k_le]

/-- The child entrance on a slot `Wa` is valid when every incoming representative values `Wa`
positively and the subsidies support the child's matching. -/
theorem childInput_valid (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    (hsupp : inp.G.IsSupportingSubsidy A M p) (hM : inp.G.IsPerfectMatching M)
    {Wa : CakeSlot} (hposW : ∀ r, inp.clsRep (inp.cls r) = r → 0 < inp.mval V r Wa.toSet)
    {vWa : ℝ} (hvWa : vWa = (V (inp.buyers (childRef inp))).val Wa.toSet) :
    (childInput inp sv A M p Wa vWa).Valid j₀ V := by
  have hrep := hinp.rep_cls
  have hidem : ∀ a, root inp (root inp a) = root inp a := root_root hrep
  have hrefRep : inp.clsRep (inp.cls (childRef inp)) = childRef inp := root_isRep hrep _
  have hrefPos : 0 < (V (inp.buyers (childRef inp))).val Wa.toSet := by
    have h := hposW _ hrefRep
    simp only [EnclosedLevelInput.mval, EnclosedLevelInput.reader, hrefRep] at h
    exact h
  have hmvalPos : ∀ b, 0 < (childInput inp sv A M p Wa vWa).mval V b Wa.toSet := by
    intro b
    rw [child_mval hrep]
    exact hposW _ (root_isRep hrep b)
  refine
    { K_cutoff := hinp.K_cutoff
      K_lt := hinp.K_lt
      k_le := hinp.k_le
      j₀_pos := hinp.j₀_pos
      j₀_le := hinp.j₀_le.trans (Nat.le_succ _)
      j_le := by simp only [childInput]; omega
      dense := fun _ => lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (budgetA_succ_le K inp.j) (by norm_num)) (hinp.dense hdense)
      elementary := hinp.elementary
      matching := hM
      rep_cls := rootCls_rootRep (root inp) hidem
      ref_rep := by
        simp only [childInput, childRef, rootRep_rootCls]
        exact hidem _
      vW_pos := by simp only [childInput]; rw [hvWa]; exact hrefPos
      vW_eq := by simp only [childInput]; exact hvWa
      mval_pos := hmvalPos
      c0_nonneg := fun a =>
        show 0 ≤ ∑ b, (if (a, b) ∈ inp.G.edges then -(childTable inp sv A M p a b) else 0) from
        Finset.sum_nonneg fun b _ => by
          split_ifs with hab
          · exact neg_nonneg.mpr (childTable_nonpos hinp hsv hsupp hab)
          · exact le_rfl
      c0_deficit := fun a b hab => by
        show childTable inp sv A M p a (M a) - childTable inp sv A M p a b ≤
          ∑ b, (if (a, b) ∈ inp.G.edges then -(childTable inp sv A M p a b) else 0)
        rw [childTable_match, zero_sub]
        have h := Finset.single_le_sum (f := fun b => if (a, b) ∈ inp.G.edges then
            -(childTable inp sv A M p a b) else 0)
          (fun b _ => by
            split_ifs with hab'
            · exact neg_nonneg.mpr (childTable_nonpos hinp hsv hsupp hab')
            · exact le_rfl) (Finset.mem_univ b)
        exact (le_of_eq (ite_eq_left hab).symm).trans h
      entrance_shortfall := fun a => by
        show inp.G.rowShortfall (childTable inp sv A M p) M a ≤
          tau_0_tol TK.T_trial k * (childInput inp sv A M p Wa vWa).mval V a Wa.toSet
        have h1 := child_shortfall_nonpos hinp hsv hsupp a
        have h2 : 0 ≤ tau_0_tol TK.T_trial k *
            (childInput inp sv A M p Wa vWa).mval V a Wa.toSet :=
          mul_nonneg (by unfold tau_0_tol; exact pow_nonneg (inv_nonneg.mpr
            (by unfold N_prec; positivity)) _) (hmvalPos a).le
        exact h1.trans h2
      root_identity := fun hj => by
        simp only [childInput] at hj
        have := hinp.j₀_le
        omega
      depot_private := fun _ => by
        obtain ⟨hedge, hheavy⟩ := childDepot_spec hinp hdense
        have hret : GlobalComplexity.IsRetainedComp inp.G (dLev inp) (θLev inp)
            (Sum.inr (childDepot inp)) :=
          ⟨heavyBuyer inp,
            (GlobalComplexity.heavyGraph_adj_inr_inl.mpr ⟨hedge, hheavy⟩).reachable,
            heavyBuyer_spec hinp hdense⟩
        refine ⟨fun b hb => ?_, ?_⟩
        · simp only [childInput, childRef]
          rw [rootCls_eq_iff, hidem]
          exact root_eq_of_retained_title hrep hb hedge hheavy hret
        · simp only [childInput, Nat.add_sub_cancel]
          exact hheavy
      audience := child_audience hinp Wa vWa }

end ChildValid

/-! ## Part 11: The state, the discrepancy exit and the query count -/

section Assembly

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k} {j₀ : ℕ}

lemma rootRep_isRep (hrep : ∀ c, inp.cls (inp.clsRep c) = c) (c : Fin (rootImg (root inp)).card) :
    inp.clsRep (inp.cls (rootRep (root inp) c)) = rootRep (root inp) c := by
  obtain ⟨y, -, hy⟩ := Finset.mem_image.mp ((rootImg (root inp)).equivFin.symm c).2
  have : rootRep (root inp) c = root inp y := hy.symm
  rw [this]
  exact root_isRep hrep y

/-- The state built from passing tests is a valid hand-off to the loop. -/
theorem mkState_valid (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K)
    {sv : Fin k → ℝ} (hsv : ∀ a, sv a = inp.mval V a inp.W_slot.toSet)
    {A : Fin k → Fin k → ℝ} {M : Fin k ≃ Fin k} {p : Fin k → ℝ}
    (hsupp : inp.G.IsSupportingSubsidy A M p) (hM : inp.G.IsPerfectMatching M)
    {top : Fin 6 → CakeSlot} {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    (h : CutFacts inp top sg base)
    (hposW : ∀ (a : Fin 2) r, inp.clsRep (inp.cls r) = r → 0 < inp.mval V r (top (wIdx a)).toSet)
    {vWs : Fin 2 → ℝ}
    (hvWs : ∀ a, vWs a = (V (inp.buyers (childRef inp))).val (top (wIdx a)).toSet) :
    (mkState inp top sg base sv A M p vWs).Valid j₀ V inp where
  dense_level := hdense
  child_j := fun _ => rfl
  child_frame := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  child_valid := fun a => childInput_valid hinp hdense hsv hsupp hM (hposW a) (hvWs a)
  child_reps := fun _ c => rootRep_isRep hinp.rep_cls c
  cover := fun a => layout_slotCover h a
  slots_disjoint := h.topD (by decide)
  other_whole := fun a => ⟨inp.depot, by
    show top (wIdx a) ∈ placed inp top sg base a.rev inp.depot
    simp [placed, Fin.rev_rev]⟩
  shell_placed := fun a b => by
    show sg a b ∈ placed inp top sg base a b
    simp [placed]
  anchor_whole := fun a => ⟨inp.depot, by
    show top 2 ∈ placed inp top sg base a inp.depot
    simp [placed]⟩
  bErr_nonneg := fun _ => le_rfl
  reserve_le_c0 := fun _ i => by
    show inp.mval V i (TK.slotListSet []) ≤ 0
    rw [TK.slotListSet_nil]
    simp [EnclosedLevelInput.mval]

/-- A failed test is a discrepancy on the intact working slot. -/
theorem discrepancy_sem {C_w : ℝ} (hinp : inp.Valid j₀ V) {t : Test k}
    (hsub : t.slot.toSet ⊆ inp.W_slot.toSet)
    (hval : (V (refBuyer inp)).val t.slot.toSet = t.frac * inp.vW)
    (hfail : TestFails V inp t) :
    (EnclosedLevelOutcome.discrepancy t.slot t.row inp.r_ref).Sem C_w V inp := by
  refine ⟨hsub, ?_⟩
  have href : ∀ S : Set ℝ, inp.mval V inp.r_ref S = (V (refBuyer inp)).val S := by
    intro S
    simp only [EnclosedLevelInput.mval, EnclosedLevelInput.reader, hinp.ref_rep, refBuyer]
  have hvW : (V (refBuyer inp)).val inp.W_slot.toSet = inp.vW := hinp.vW_eq.symm
  rw [href, href, hval, hvW, mul_div_assoc, div_self hinp.vW_pos.ne', mul_one, ← δt_eq]
  exact hfail.le

/-- A row that passes its test on a special piece values that piece positively. -/
lemma pos_of_pass (hinp : inp.Valid j₀ V) {S : CakeSlot} {r : Fin k}
    (hpass : ¬ TestFails V inp ⟨r, S, Fm k⟩) : 0 < inp.mval V r S.toSet := by
  have hk1 : 1 ≤ k := by have := hinp.two_le_k; omega
  by_contra hle
  have h0 : inp.mval V r S.toSet = 0 :=
    le_antisymm (not_lt.mp hle) ((V (inp.reader r)).val_nonneg _)
  apply hpass
  unfold TestFails
  simp only
  rw [h0, zero_div, zero_sub, abs_neg, abs_of_pos (Fm_pos hk1)]
  exact δt_lt_Fm hk1

lemma mem_specialTests (top : Fin 6 → CakeSlot) (r : Fin k) (a : Fin 2) :
    (⟨r, top (wIdx a), Fm k⟩ : Test k) ∈ specialTests top := by
  refine List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_map.mpr ⟨wIdx a, ?_, rfl⟩⟩
  fin_cases a <;> decide

lemma length_specialTests (top : Fin 6 → CakeSlot) : (specialTests (k := k) top).length = 5 * k := by
  simp [specialTests, List.length_flatMap, mul_comm]

lemma length_titleTests (sg : Fin 2 → Fin k → CakeSlot) (base : Fin k → CakeSlot) (p : Fin k → ℝ) :
    (titleTests inp sg base p).length = 3 * ∑ b, (readerReps inp b).card := by
  simp only [titleTests, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, Finset.length_toList, smul_eq_mul]
  rw [← Fin.sum_univ_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- At most `k + |activeEdges|` reader readings per piece slot: one at a private title, and at
most the degree at a public one. -/
lemma sum_readerReps_le : ∑ b, (readerReps inp b).card ≤ k + inp.activeEdges.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e => e.2) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  have hper : ∀ b : Fin k, (readerReps inp b).card ≤
      1 + (inp.activeEdges.filter fun e => e.2 = b).card := by
    intro b
    by_cases hpriv : inp.IsPrivateTitle b
    · have : (readerReps inp b).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hy
        rw [hpriv a a' (BipOpenGraph.mem_readers.mp ha) (BipOpenGraph.mem_readers.mp ha')]
      omega
    · have h1 : (readerReps inp b).card ≤ (inp.G.readers b).card := Finset.card_image_le
      have h2 := card_readers_le_fiber (G := inp.G) (S := inp.activeEdges) (b := b)
        (fun i hi => by
          unfold EnclosedLevelInput.activeEdges
          exact Finset.mem_filter.mpr ⟨hi, hpriv⟩)
      omega
  calc ∑ b, (readerReps inp b).card
      ≤ ∑ b, (1 + (inp.activeEdges.filter fun e => e.2 = b).card) := Finset.sum_le_sum fun b _ => hper b
    _ = k + ∑ b ∈ Finset.univ, (inp.activeEdges.filter fun e => e.2 = b).card := by
        rw [Finset.sum_add_distrib]; simp

/-- The incidence budget `A_{j-1}` is at least `K`. -/
lemma K_le_budgetA (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    (K : ℝ) ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
  have h25 : 25600 ^ 50 ≤ K := le_trans (le_max_left _ _) hinp.K_cutoff
  have hTH := scaleT_levelsH_le_of_cutoff h25
  have hT : GlobalComplexity.scaleT (inp.j - 1) ≤ K :=
    le_trans (T_scale_mono (by omega)) hTH
  have hTpos : (0 : ℝ) < GlobalComplexity.scaleT (inp.j - 1) := by
    exact_mod_cast GlobalComplexity.scaleT_pos _
  have hTR : (GlobalComplexity.scaleT (inp.j - 1) : ℝ) ≤ K := by exact_mod_cast hT
  have hK0 : (0 : ℝ) ≤ K := by positivity
  unfold GlobalComplexity.budgetA
  rw [le_div_iff₀ hTpos]
  nlinarith

/-- The stage's query count fits `(30/64)` of the level budget. -/
theorem prelim_queries_le {C_w : ℝ} (hCw : C_w_prelim ≤ C_w) (hinp : inp.Valid j₀ V)
    (hdense : inp.j ≤ GlobalComplexity.levelsH K) {q : ℕ}
    (hq : q ≤ 22 * k + 6 * inp.activeEdges.card) :
    (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j := by
  have hKA := K_le_budgetA hinp hdense
  have haud := hinp.audience
  unfold C_aud at haud
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hinp.k_le
  have hqR : (q : ℝ) ≤ 22 * (k : ℝ) + 6 * (inp.activeEdges.card : ℝ) := by exact_mod_cast hq
  have hA0 : 0 ≤ GlobalComplexity.budgetA K (inp.j - 1) := by
    unfold GlobalComplexity.budgetA; positivity
  have hpow : (1 : ℝ) ≤ (128 : ℝ) ^ (inp.j - 1) := one_le_pow₀ (by norm_num)
  have hCw' : (8000 : ℝ) ≤ C_w := by unfold C_w_prelim at hCw; exact hCw
  rw [levelWorkBudget_eq_budgetA]
  have h1 : 8000 * GlobalComplexity.budgetA K (inp.j - 1) ≤
      C_w * (128 : ℝ) ^ (inp.j - 1) * GlobalComplexity.budgetA K (inp.j - 1) := by
    have : (8000 : ℝ) ≤ C_w * (128 : ℝ) ^ (inp.j - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  nlinarith

end Assembly

/-! ## Part 12: The specification -/

section Main

variable {V : Fin n → CakeValuation} {inp : EnclosedLevelInput n K k}

lemma sum_shell (hk : 1 ≤ k) (x : ℝ) : ∑ _t : Fin k, Fm k / k * x = Fm k * x := by
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hk)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Every test compares a sub-slot of `W` with its exact reference fraction. -/
lemma tests_ok {top : Fin 6 → CakeSlot} {sg : Fin 2 → Fin k → CakeSlot} {base : Fin k → CakeSlot}
    {p : Fin k → ℝ} (h : CutFacts inp top sg base)
    (htopV : ∀ i, (V (refBuyer inp)).val (top i).toSet = topFrac k i * inp.vW)
    (hsgV : ∀ a t, (V (refBuyer inp)).val (sg a t).toSet = Fm k / k * inp.vW)
    (hbV : ∀ b, (V (refBuyer inp)).val (base b).toSet = baseFrac inp p b * inp.vW)
    {t : Test k} (ht : t ∈ specialTests top ++ titleTests inp sg base p) :
    t.slot.toSet ⊆ inp.W_slot.toSet ∧ (V (refBuyer inp)).val t.slot.toSet = t.frac * inp.vW := by
  rcases List.mem_append.mp ht with hs | ht'
  · obtain ⟨a, -, hm⟩ := List.mem_flatMap.mp hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have hi5 : i ≠ 5 := by
      rintro rfl
      exact absurd hi (by decide)
    exact ⟨h.top_sub i, by rw [htopV i, topFrac_lt_five hi5]⟩
  · obtain ⟨b, -, hm⟩ := List.mem_flatMap.mp ht'
    obtain ⟨r, -, hm'⟩ := List.mem_flatMap.mp hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl | rfl
    · exact ⟨(h.baseT b).trans (h.top_sub 5), hbV b⟩
    · exact ⟨(h.sgT 0 b).trans (h.top_sub _), hsgV 0 b⟩
    · exact ⟨(h.sgT 1 b).trans (h.top_sub _), hsgV 1 b⟩

/-- **The preliminary stage.** For a valid dense entrance, `runDensePrelim` returns either a
discrepancy on the intact working slot or two valid layouts, and it asks at most
`(30/64) levelWorkBudget C_w K j` queries. -/
theorem runDensePrelim_spec {j₀ : ℕ} {C_w : ℝ} (hCw : C_w_prelim ≤ C_w)
    (V : Fin n → CakeValuation) (inp : EnclosedLevelInput n K k)
    (hinp : inp.Valid j₀ V) (hdense : inp.j ≤ GlobalComplexity.levelsH K) :
    SpecDep V
      (fun out q =>
        (q : ℝ) ≤ (30 / 64 : ℝ) * levelWorkBudget C_w K inp.j ∧
        out.Valid C_w j₀ V inp)
      (runDensePrelim inp) := by
  have hk2 := hinp.two_le_k
  have hk1 : 1 ≤ k := by omega
  have hvW0 := hinp.vW_pos
  have hsumR := sum_readerReps_le (inp := inp)
  unfold runDensePrelim
  rw [dite_eq_left hk1]
  refine (readW_spec V inp).bind fun sv q₁ ⟨hsv, hq₁⟩ => ?_
  obtain ⟨hsupp, hP⟩ := subsidy_facts hinp hsv
  have hp0 : ∀ l, 0 ≤ inp.G.minSubsidy (normTable inp sv) (optMatch inp (normTable inp sv)) l :=
    fun l => inp.G.minSubsidy_nonneg _ _ l
  have hM := BipOpenGraph.mem_perfectMatchings.mp (optMatch_spec hinp (normTable inp sv)).1
  have hshell0 : ∀ _t : Fin k, 0 ≤ Fm k / k * inp.vW := fun _ =>
    mul_nonneg (div_nonneg (Fm_pos hk1).le (Nat.cast_nonneg k)) hvW0.le
  refine (cut_spec V inp 6 (by norm_num) inp.W_slot (fun i => topFrac k i * inp.vW)
    (fun i => mul_nonneg (topFrac_nonneg hk1 i) hvW0.le) ?_).bind
    fun top q₂ ⟨⟨htopP, htopU, htopV⟩, hq₂⟩ => ?_
  · rw [← Finset.sum_mul, sum_topFrac, one_mul]
    exact hinp.vW_eq
  refine (cut_spec V inp k hk1 (top 3) (fun _ => Fm k / k * inp.vW) hshell0 ?_).bind
    fun sg0 q₃ ⟨⟨h0P, h0U, h0V⟩, hq₃⟩ => ?_
  · rw [htopV 3, topFrac_lt_five (by decide), sum_shell hk1]
  refine (cut_spec V inp k hk1 (top 4) (fun _ => Fm k / k * inp.vW) hshell0 ?_).bind
    fun sg1 q₄ ⟨⟨h1P, h1U, h1V⟩, hq₄⟩ => ?_
  · rw [htopV 4, topFrac_lt_five (by decide), sum_shell hk1]
  refine (cut_spec V inp k hk1 (top 5)
    (fun b => baseFrac inp (inp.G.minSubsidy (normTable inp sv)
      (optMatch inp (normTable inp sv))) b * inp.vW)
    (fun b => mul_nonneg (baseFrac_nonneg hk1 hp0 hP b) hvW0.le) ?_).bind
    fun base q₅ ⟨⟨hbP, hbU, hbV⟩, hq₅⟩ => ?_
  · rw [← Finset.sum_mul, sum_baseFrac hk1, htopV 5]
    simp [topFrac]
  have hcut : CutFacts inp top ![sg0, sg1] base :=
    { topD := htopP.pairwise_disjoint
      topU := htopU
      sgT := fun a t => by
        fin_cases a
        · exact h0P.subset_shell t
        · exact h1P.subset_shell t
      sgD := fun a => by
        fin_cases a
        · exact h0P.pairwise_disjoint
        · exact h1P.pairwise_disjoint
      sgU := fun a => by
        fin_cases a
        · exact h0U
        · exact h1U
      baseT := hbP.subset_shell
      baseD := hbP.pairwise_disjoint
      baseU := hbU }
  have hsgV : ∀ a t, (V (refBuyer inp)).val ((![sg0, sg1] : Fin 2 → Fin k → CakeSlot) a t).toSet =
      Fm k / k * inp.vW := by
    intro a t
    fin_cases a
    · exact h0V t
    · exact h1V t
  have hlen : (specialTests top ++ titleTests inp ![sg0, sg1] base
      (inp.G.minSubsidy (normTable inp sv) (optMatch inp (normTable inp sv)))).length =
      5 * k + 3 * ∑ b, (readerReps inp b).card := by
    rw [List.length_append, length_specialTests, length_titleTests]
  refine (runTests_spec V inp _).bind fun res q₆ ⟨hq₆, hres⟩ => ?_
  cases res with
  | some t =>
      obtain ⟨hmem, hfail⟩ := hres
      obtain ⟨hsub, hval⟩ := tests_ok hcut htopV hsgV hbV hmem
      refine .pure ⟨prelim_queries_le hCw hinp hdense (by omega), ?_⟩
      exact discrepancy_sem (C_w := C_w) hinp hsub hval hfail
  | none =>
      have hposW : ∀ (a : Fin 2) r, inp.clsRep (inp.cls r) = r →
          0 < inp.mval V r (top (wIdx a)).toSet := fun a r _ =>
        pos_of_pass hinp (hres _ (List.mem_append_left _ (mem_specialTests top r a)))
      refine (readChildVW_spec V inp top).map fun vWs q₇ ⟨hvWs, hq₇⟩ => ⟨?_, ?_⟩
      · exact prelim_queries_le hCw hinp hdense (by omega)
      · exact mkState_valid hinp hdense hsv hsupp hM hcut hposW hvWs

end Main

end LeanCubic.UpperBound.OracleDensePrelim
