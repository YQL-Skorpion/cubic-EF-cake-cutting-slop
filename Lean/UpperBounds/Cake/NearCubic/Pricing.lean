import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Numerical pricing and withdrawal arguments from Sections 4.1–4.2 of the
near-cubic manuscript. No oracle or protocol implementation is assumed here. -/

namespace Cake.NearCubic.Pricing

open scoped BigOperators

/-- Once the two lists have been aligned by reference length, a total
excess forces one individual discrepancy. Their lengths need not be equal
in the buyer's measure. -/
theorem aligned_discrepancy {α : Type*} [Fintype α] [Nonempty α]
    (left right : α → ℝ) {excess N : ℝ} (hN : 0 < N)
    (hsize : (Fintype.card α : ℝ) ≤ 4 * N)
    (hexcess : 0 < excess) (hsum : excess ≤ ∑ j, (right j - left j)) :
    ∃ j, excess / (4 * N) ≤ right j - left j := by
  classical
  by_contra! h
  have hstrict : (∑ j, (right j - left j)) < ∑ _ : α, excess / (4 * N) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => h j)
  have bound : (Fintype.card α : ℝ) * (excess / (4 * N)) ≤ excess := by
    calc
      _ ≤ (4 * N) * (excess / (4 * N)) :=
        mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = excess := by field_simp
  simpa using (not_lt_of_ge (hsum.trans <| le_refl _)) (by
    calc
      (∑ j, (right j - left j)) < ∑ _ : α, excess / (4 * N) := hstrict
      _ = (Fintype.card α : ℝ) * (excess / (4 * N)) := by simp
      _ ≤ excess := bound)

/-- Copying the common reference length into a different private parent
can cost at most half the discrepancy. -/
theorem comparison_with_spare {a b spare gap : ℝ} (h : gap ≤ b - a) :
    gap / 2 ≤ |b - spare| ∨ gap / 2 ≤ |a - spare| := by
  by_contra! hbad
  have h₁ := le_abs_self (b - spare)
  have h₂ := neg_abs_le (a - spare)
  linarith [hbad.1, hbad.2]

/-- Recorded cost offsets may be truncated for an unmapped alternative. The
truncation only strengthens the excess on the right list in Lemma 9. -/
theorem clipping_preserves_witness {listL listR gap trueOffset cap : ℝ}
    (h : listL - listR = gap - (trueOffset - min cap trueOffset)) :
    -gap ≤ listR - listL := by
  linarith [min_le_right cap trueOffset]

/-- Total over *occurrences*, so a template prefix appearing several times
is counted separately. -/
def listMass {σ : Type*} (v : σ → ℝ) : List σ → ℝ
  | [] => 0
  | a :: l => v a + listMass v l

private theorem listMass_nonnegative {σ : Type*} {v : σ → ℝ} (hv : ∀ x, 0 ≤ v x)
    (l : List σ) : 0 ≤ listMass v l := by
  induction l with
  | nil => rfl
  | cons x xs h => exact add_nonneg (hv _) h

/-- Align the reference lengths of two lists. Each step consumes an entire
occurrence on at least one side, possibly leaving a zero-reference remainder
of positive buyer value. The empty mate explicitly handles such plateaus. -/
theorem list_alignment_bound {σ : Type*} (ref value : σ → ℝ) (empty : σ)
    (hr : ∀ x, 0 ≤ ref x) (hv : ∀ x, 0 ≤ value x)
    (h₀r : ref empty = 0) (h₀v : value empty = 0)
    (cut : ∀ x t, 0 ≤ t → t ≤ ref x → ∃ a b,
      ref a = t ∧ ref a + ref b = ref x ∧ value a + value b = value x)
    {err : ℝ} (he : 0 ≤ err)
    (close : ∀ x y, ref x = ref y → value y ≤ value x + err)
    (L R : List σ) (room : listMass ref R ≤ listMass ref L) :
    listMass value R ≤ listMass value L + (L.length + R.length : ℕ) * err := by
  suffices aux : ∀ n : ℕ, ∀ L R : List σ, L.length + R.length ≤ n →
      listMass ref R ≤ listMass ref L →
      listMass value R ≤ listMass value L + (n : ℝ) * err by
    exact aux _ L R le_rfl room
  intro n
  induction n with
  | zero =>
    intro L R size _
    have hL : L = [] := List.length_eq_zero_iff.mp (by omega)
    have hR : R = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hL,hR,listMass]
  | succ n ih =>
    intro L R size room
    cases R with
    | nil =>
      simpa [listMass] using add_nonneg (listMass_nonnegative hv L)
        (mul_nonneg (Nat.cast_nonneg (n+1)) he)
    | cons b bs =>
      cases L with
      | nil =>
        simp only [listMass] at room ⊢
        have rempos := listMass_nonnegative hr bs
        have zero : ref b = 0 := by linarith [hr b]
        have near := close empty b (h₀r.trans zero.symm)
        have small : ([] : List σ).length + bs.length ≤ n := by
          simp only [List.length_nil, List.length_cons] at size ⊢; omega
        have bound := ih [] bs small (by simp [listMass]; linarith)
        simp only [listMass] at bound
        rw [Nat.cast_succ]; linarith [h₀v]
      | cons a as =>
        simp only [List.length_cons] at size
        simp only [listMass] at room ⊢
        by_cases hab : ref a ≤ ref b
        · obtain ⟨x,y,hx,hrxy,hvxy⟩ := cut b (ref a) (hr a) hab
          have small : as.length + (y :: bs).length ≤ n := by
            simp only [List.length_cons]; omega
          have bound := ih as (y :: bs) small (by simp only [listMass]; linarith)
          simp only [listMass] at bound
          rw [Nat.cast_succ]; linarith [close a x hx.symm]
        · obtain ⟨x,y,hx,hrxy,hvxy⟩ := cut a (ref b) (hr b) (le_of_not_ge hab)
          have small : (y :: as).length + bs.length ≤ n := by
            simp only [List.length_cons]; omega
          have bound := ih (y :: as) bs small (by simp only [listMass]; linarith)
          simp only [listMass] at bound
          rw [Nat.cast_succ]; linarith [close x b hx]

/-- The actual list of paired pieces queried by the witness algorithm. The
choice of a legal split function is arbitrary; its second result is the
remainder of the same occurrence. The fuel is initialized to the combined
number of occurrences. -/
noncomputable def alignPairs {σ : Type*} (ref : σ → ℝ) (empty : σ)
    (splitAt : σ → ℝ → σ × σ) : ℕ → List σ → List σ → List (σ × σ)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, [], b :: bs => (empty,b) :: alignPairs ref empty splitAt n [] bs
  | n + 1, a :: as, b :: bs =>
    if ref a ≤ ref b then
      let cuts := splitAt b (ref a)
      (a,cuts.1) :: alignPairs ref empty splitAt n as (cuts.2 :: bs)
    else
      let cuts := splitAt a (ref b)
      (cuts.1,b) :: alignPairs ref empty splitAt n (cuts.2 :: as) bs

/-- Correctness and linear cost of the alignment for *every* legal sequence
of cuts. Equal but zero-reference pairs explicitly remain in the ledger. -/
theorem alignPairs_spec {σ : Type*} (ref v : σ → ℝ) (empty : σ)
    (splitAt : σ → ℝ → σ × σ) (hr : ∀ x, 0 ≤ ref x) (hv : ∀ x, 0 ≤ v x)
    (h₀r : ref empty = 0) (h₀v : v empty = 0)
    (cut : ∀ x t, 0 ≤ t → t ≤ ref x →
      ref (splitAt x t).1 = t ∧ ref (splitAt x t).1 + ref (splitAt x t).2 = ref x ∧
      v (splitAt x t).1 + v (splitAt x t).2 = v x) :
    ∀ fuel L R, List.length L + List.length R ≤ fuel → listMass ref R ≤ listMass ref L →
      let pairs := alignPairs ref empty splitAt fuel L R
      pairs.length ≤ fuel ∧ (∀ x ∈ pairs, ref x.1 = ref x.2) ∧
        listMass v R - listMass v L ≤ listMass (fun x : σ × σ => v x.2 - v x.1) pairs := by
  intro n
  induction n with
  | zero =>
    intro L R size _
    have hL : L = [] := List.length_eq_zero_iff.mp (by omega)
    have hR : R = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hL,hR,listMass,alignPairs]
  | succ n ih =>
    intro L R size room
    cases R with
    | nil =>
      simp [listMass,alignPairs,listMass_nonnegative hv L]
    | cons b bs =>
      cases L with
      | nil =>
        have pos := listMass_nonnegative hr bs
        simp only [listMass] at room
        have zero : ref b = 0 := by linarith [hr b]
        have small : ([] : List σ).length + bs.length ≤ n := by
          simp only [List.length_nil, List.length_cons] at size ⊢; omega
        obtain ⟨sz,eq,mass⟩ := ih [] bs small (by simp [listMass]; linarith)
        simp only [alignPairs, List.length_cons, List.forall_mem_cons, listMass,
          h₀r, zero, h₀v, sub_zero, true_and] at *
        exact ⟨by omega,eq,by linarith⟩
      | cons a as =>
        simp only [List.length_cons] at size
        simp only [listMass] at room
        by_cases hab : ref a ≤ ref b
        · obtain ⟨hx,hrxy,hvxy⟩ := cut b (ref a) (hr a) hab
          have small : as.length + ((splitAt b (ref a)).2 :: bs).length ≤ n := by
            simp only [List.length_cons]; omega
          obtain ⟨sz,eq,mass⟩ := ih as ((splitAt b (ref a)).2 :: bs) small
            (by simp only [listMass]; linarith)
          simp only [alignPairs, if_pos hab, List.length_cons, List.forall_mem_cons, listMass,
            hx, true_and] at *
          exact ⟨by omega,eq,by linarith⟩
        · obtain ⟨hx,hrxy,hvxy⟩ := cut a (ref b) (hr b) (le_of_not_ge hab)
          have small : ((splitAt a (ref b)).2 :: as).length + bs.length ≤ n := by
            simp only [List.length_cons]; omega
          obtain ⟨sz,eq,mass⟩ := ih ((splitAt a (ref b)).2 :: as) bs small
            (by simp only [listMass]; linarith)
          simp only [alignPairs, if_neg hab, List.length_cons, List.forall_mem_cons, listMass,
            hx, true_and] at *
          exact ⟨by omega,eq,by linarith⟩

/-- A chart interval retains its original parent even after splitting. -/
structure PrivateInterval (P : Type*) where
  parent : P
  lo : ℝ
  hi : ℝ
  nonneg : 0 ≤ lo
  ordered : lo ≤ hi
  bounded : hi ≤ 1

def privateValue {P : Type*} (v : P → ℝ → ℝ) (I : PrivateInterval P) : ℝ :=
  v I.parent I.hi - v I.parent I.lo

/-- The splitting operation used by the alignment bound exists for continuous
nondecreasing chart cumulatives. No positive density or unique cut is needed. -/
theorem private_cut {P : Type*} (r v : P → ℝ → ℝ)
    (cont : ∀ p, Continuous (r p)) (I : PrivateInterval P) (t : ℝ)
    (ht : 0 ≤ t) (fits : t ≤ privateValue r I) :
    ∃ a b : PrivateInterval P, privateValue r a = t ∧
      privateValue r a + privateValue r b = privateValue r I ∧
      privateValue v a + privateValue v b = privateValue v I := by
  have range : r I.parent I.lo + t ∈ Set.Icc (r I.parent I.lo) (r I.parent I.hi) := by
    simp only [Set.mem_Icc]
    unfold privateValue at fits
    constructor <;> linarith
  obtain ⟨x, hx, hval⟩ := intermediate_value_Icc I.ordered (cont I.parent).continuousOn range
  refine ⟨⟨I.parent, I.lo, x, I.nonneg, hx.1, hx.2.trans I.bounded⟩,
    ⟨I.parent, x, I.hi, I.nonneg.trans hx.1, hx.2, I.bounded⟩, ?_⟩
  simp only [privateValue]
  exact ⟨by linarith, by ring, by ring⟩

/-- Physical equal-reference witness extracted from the two lists of Lemma 9.
The interval type is restricted to the cap that fits the spare, so the witness
cannot stray to a long interval or to a different portion of the cake. -/
theorem private_list_witness {P : Type*} [Nonempty P] (r v : P → ℝ → ℝ)
    (cont : ∀ p, Continuous (r p)) (mr : ∀ p, Monotone (r p)) (mv : ∀ p, Monotone (v p))
    {cap N excess : ℝ} (hc : 0 ≤ cap) (hN : 0 < N) (he : 0 < excess)
    (L R : List {I : PrivateInterval P // privateValue r I ≤ cap})
    (room : listMass (fun I => privateValue r I.val) R ≤ listMass (fun I => privateValue r I.val) L)
    (cost : (L.length + R.length : ℕ) < (4 * N : ℝ))
    (ex : excess ≤ listMass (fun I => privateValue v I.val) R -
                    listMass (fun I => privateValue v I.val) L)
    (spare : ∀ (I : PrivateInterval P), privateValue r I ≤ cap →
      ∃ J : PrivateInterval P, I.parent ≠ J.parent ∧ privateValue r I = privateValue r J) :
    ∃ A B : PrivateInterval P, A.parent ≠ B.parent ∧
      privateValue r A = privateValue r B ∧ excess / (8*N) ≤ |privateValue v A - privateValue v B| := by
  classical
  let stock := {I : PrivateInterval P // privateValue r I ≤ cap}
  let length (x : stock) := privateValue r x.val
  let val (x : stock) := privateValue v x.val
  let e : PrivateInterval P := ⟨Classical.choice ‹Nonempty P›, 0, 0, le_rfl, le_rfl, zero_le_one⟩
  let empty : stock := ⟨e, by simpa [privateValue,e] using hc⟩
  have nonneg (w : P → ℝ → ℝ) (hw : ∀ p, Monotone (w p)) (I : PrivateInterval P) :
      0 ≤ privateValue w I := sub_nonneg.mpr (hw I.parent I.ordered)
  have split (I : stock) (t : ℝ) (ht : 0 ≤ t) (hfit : t ≤ length I) :
      ∃ a b : stock, length a = t ∧ length a + length b = length I ∧ val a + val b = val I := by
    obtain ⟨a,b,ha,hab,habv⟩ := private_cut r v cont I.val t ht hfit
    have bounda : privateValue r a ≤ cap := ha ▸ (hfit.trans I.property)
    have boundb : privateValue r b ≤ cap := by linarith [I.property, nonneg r mr a]
    exact ⟨⟨a,bounda⟩,⟨b,boundb⟩,ha,hab,habv⟩
  have findPair : ∃ a b : stock, length a = length b ∧ excess/(4*N) < val b - val a := by
    by_contra! bad
    have bound := list_alignment_bound length val empty (fun x => nonneg r mr x.val)
      (fun x => nonneg v mv x.val) (by simp [length,empty,privateValue,e])
      (by simp [val,empty,privateValue,e]) split (by positivity : 0 ≤ excess/(4*N))
      (fun a b hab => by linarith [bad a b hab]) L R room
    have less := mul_lt_mul_of_pos_right cost (by positivity : 0 < excess/(4*N))
    have exactFee : 4*N*(excess/(4*N)) = excess := by field_simp
    change excess ≤ listMass val R - listMass val L at ex
    linarith
  obtain ⟨a,b,hab,large⟩ := findPair
  change privateValue r a.val = privateValue r b.val at hab
  change excess/(4*N) < privateValue v b.val - privateValue v a.val at large
  have half : (excess/(4*N))/2 = excess/(8*N) := by ring
  by_cases hsame : a.val.parent = b.val.parent
  · obtain ⟨s, other, hs⟩ := spare a.val a.property
    rcases comparison_with_spare (spare := privateValue v s) large.le with h | h
    · exact ⟨b.val,s,hsame ▸ other,hab.symm.trans hs,half ▸ h⟩
    · exact ⟨a.val,s,other,hs,half ▸ h⟩
  · refine ⟨a.val,b.val,hsame,hab,?_⟩
    have absbound := neg_abs_le (privateValue v a.val - privateValue v b.val)
    have positive : 0 < excess/(4*N) := by positivity
    rw [← half]; linarith

/-- Upper half of (P6), handling the active and inactive rows separately. -/
theorem witness_scale_upper {D B C A K t : ℝ} (hB : 0 < B) (hK : 0 < K)
    (ht : 0 ≤ t) (hsmall : t * K ≤ 1) (hC : C ≤ B) (hA : A ≤ B)
    (hfund : D ≤ t * C ∨ K * D ≤ A) : D / B ≤ 1 / K := by
  apply (div_le_div_iff₀ hB hK).mpr
  rcases hfund with h | h
  · calc
      D * K ≤ (t * B) * K :=
        mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hC ht)) hK.le
      _ = B * (t * K) := by ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hsmall hB.le
      _ = 1 * B := by ring
  · linarith

/-- The latest-marking active row in (P5) sees each of the k withdrawals
at most as large as her anchor. Her own discrepancy therefore survives in
the enlarged bank at the lower scale of (P6). -/
theorem pivot_scale_lower {α : Type*} [Fintype α] (w : α → ℝ)
    {D C K t : ℝ} (ht : 0 < t) (hD : 0 ≤ D)
    (hB : 0 < C + ∑ j, w j) (hpivot : t * C < D)
    (hw : ∀ j, w j ≤ K * D) (htK : (Fintype.card α : ℝ) * K * t ≤ 1) :
    t / 2 ≤ D / (C + ∑ j, w j) := by
  have hsum : (∑ j, w j) ≤ (Fintype.card α : ℝ) * (K * D) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hw j)
  have bound : t * (∑ j, w j) ≤ D := by
    calc
      _ ≤ t * ((Fintype.card α : ℝ) * (K * D)) := mul_le_mul_of_nonneg_left hsum ht.le
      _ = ((Fintype.card α : ℝ) * K * t) * D := by ring
      _ ≤ 1 * D := mul_le_mul_of_nonneg_right htK hD
      _ = D := one_mul _
  apply (le_div_iff₀ hB).mpr
  linarith

/-- Each column of the withdrawal profile agrees with the anchor at some
positive row. Small column oscillations give small within-row oscillations
without assuming that all buyers entered the withdrawal race. -/
theorem equal_witnesses_give_flat_rows {ι L : Type*} (r : ι → L → ℝ)
    (anchor : L) {d : ℝ} (osc : ∀ i h j, |r i j - r h j| ≤ d)
    (witness : ∀ j, ∃ h, r h j = r h anchor) (i : ι) (j : L) :
    |r i j - r i anchor| ≤ 2 * d := by
  obtain ⟨h, hh⟩ := witness j
  calc
    |r i j - r i anchor| = |(r i j - r h j) + (r h anchor - r i anchor)| := by rw [hh]; ring_nf
    _ ≤ |r i j - r h j| + |r h anchor - r i anchor| := abs_add_le _ _
    _ ≤ d + d := add_le_add (osc _ _ _) (osc _ _ _)
    _ = 2 * d := by ring

/-- Sum of the supporting credits is bounded by summing one zero-credit
holder's k support comparisons in the normalized remainder table. -/
theorem price_bill_at_zero_holder {α : Type*} [Fintype α]
    (p r f : α → ℝ) (a : α) {ε : ℝ} (hzero : p a = 0)
    (hr : ∀ j, 0 ≤ r j) (hrow : ∑ j, r j = 1) (hf : ∀ j, |f j| ≤ ε)
    (hsup : ∀ j, f j - r j + p j ≤ f a - r a + p a) :
    (∑ j, p j) ≤ 1 + 2 * (Fintype.card α : ℝ) * ε := by
  have each (j : α) : p j ≤ r j + 2 * ε := by
    have high := (abs_le.mp (hf a)).2
    have low := (abs_le.mp (hf j)).1
    linarith [hsup j, hr a]
  calc
    (∑ j, p j) ≤ ∑ j, (r j + 2 * ε) := Finset.sum_le_sum (fun j _ => each j)
    _ = 1 + 2 * (Fintype.card α : ℝ) * ε := by
      rw [Finset.sum_add_distrib, hrow]
      simp
      ring

/-- Quantitative price rigidity in the nearly spent branch of Proposition 10.
A low-utility row sees every withdrawal fraction close to the support price. -/
theorem low_utility_price_rigidity {α : Type*} [Fintype α] [Nonempty α]
    (p r f : α → ℝ) (j : α) {lam ε u : ℝ} (hlam : 0 ≤ lam) (hε : ε ≤ lam)
    (hrow : ∑ a, r a = 1) (hbill : 1 - lam ≤ ∑ a, p a)
    (hf : ∀ a, -ε ≤ f a) (hu : u ≤ lam + ε)
    (hsup : ∀ a, f a - r a + p a ≤ u) :
    |r j - p j| ≤ 4 * (Fintype.card α : ℝ) * lam := by
  classical
  have cn : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have coordinate (a : α) : p a - r a ≤ 3 * lam := by linarith [hf a, hsup a]
  have sz : ((Finset.univ.erase j).card : ℝ) ≤ Fintype.card α := by
    exact_mod_cast Finset.card_le_card (Finset.erase_subset j Finset.univ)
  have tail : (∑ a ∈ Finset.univ.erase j, (p a - r a)) ≤ (Fintype.card α : ℝ) * (3 * lam) := by
    calc
      _ ≤ ∑ _a ∈ Finset.univ.erase j, (3 * lam) :=
        Finset.sum_le_sum (fun a _ => coordinate a)
      _ = ((Finset.univ.erase j).card : ℝ) * (3 * lam) := by simp
      _ ≤ (Fintype.card α : ℝ) * (3 * lam) := mul_le_mul_of_nonneg_right sz (by positivity)
  have base : -lam ≤ (∑ a, (p a - r a)) := by rw [Finset.sum_sub_distrib, hrow]; linarith
  have er := Finset.sum_erase_add (s := Finset.univ) (fun a => p a - r a) (Finset.mem_univ j)
  have hprod := mul_le_mul_of_nonneg_right cn hlam
  rw [abs_le]
  constructor <;> nlinarith [coordinate j]


/-- A componentwise least supporting price cannot keep every holder of a
positive-price set strictly above every outside alternative. This is the
missing small-utility holder inside the set P in Proposition 10. -/
theorem least_support_has_low_holder {α : Type*} [Fintype α]
    (S : Finset α) (hS : S.Nonempty) (v : α → α → ℝ) (p : α → ℝ)
    {lam threshold : ℝ} (hlam : 0 < lam) (hp : ∀ j, 0 ≤ p j)
    (hfloor : ∀ j ∈ S, lam ≤ p j)
    (hout : ∀ i, ∀ j ∉ S, v i j + p j ≤ threshold)
    (support : ∀ i j, v i j + p j ≤ v i i + p i)
    (least : ∀ p' : α → ℝ, (∀ j, 0 ≤ p' j) →
      (∀ i j, v i j + p' j ≤ v i i + p' i) → ∀ j, p j ≤ p' j) :
    ∃ i ∈ S, v i i + p i ≤ threshold := by
  classical
  by_contra! high
  obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (fun i => v i i + p i) hS
  let d := min lam ((v i₀ i₀ + p i₀ - threshold) / 2)
  have dpos : 0 < d := lt_min hlam (by linarith [high i₀ hi₀])
  have dprice : d ≤ lam := min_le_left _ _
  have dgap : d ≤ (v i₀ i₀ + p i₀ - threshold) / 2 := min_le_right _ _
  let p' (j : α) := if j ∈ S then p j - d else p j
  have nonneg (j : α) : 0 ≤ p' j := by
    by_cases hj : j ∈ S
    · simp only [p', if_pos hj]; linarith [hfloor j hj]
    · simpa [p', hj] using hp j
  have supp' (i j : α) : v i j + p' j ≤ v i i + p' i := by
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [p', if_pos hi, if_pos hj]; linarith [support i j]
      · simp only [p', if_pos hi, if_neg hj]; linarith [hout i j hj, hmin i hi]
    · by_cases hj : j ∈ S
      · simp only [p', if_neg hi, if_pos hj]; linarith [support i j]
      · simpa [p', hi, hj] using support i j
  have counter := least p' nonneg supp' i₀
  simp only [p', if_pos hi₀] at counter
  linarith

/-- The three blocks of scores have zero sum after the common offset is
added. Here h and l are their positive population counts. -/
theorem score_budget {h l k q c : ℝ} (hl : 0 < l) (hk : 0 < k) :
    h * (q-c) + l * (-(h/l)*q) + k * (h*c/k) = 0 := by
  field_simp
  ring

/-- The high score beats both remaining alternatives by the threshold gap. -/
theorem high_score_margin {q c gap ratio : ℝ} (hc : 0 ≤ c)
    (hg : 0 ≤ gap) (hr : 0 ≤ ratio) (hq : c + gap ≤ q) :
    max 0 (-ratio * q) + gap ≤ q - c := by
  have hq' : 0 ≤ q := by linarith
  rw [max_eq_left (by nlinarith [mul_nonneg hr hq'] : -ratio * q ≤ 0)]
  linarith

/-- Low rows either receive their preferred low score, or their statistic
is so close to zero that the wrong low score has small cost. -/
theorem low_score_guarantees {q c gap ratio err own : ℝ} (hr : 0 ≤ ratio)
    (he : 0 ≤ err) (hq : q ≤ c - gap)
    (hown : own = 0 ∨ own = -ratio*q)
    (hchoice : own = max 0 (-ratio*q) ∨ |q| ≤ err) :
    max 0 (-ratio*q) - ratio*err ≤ own ∧ gap - ratio*err ≤ own - (q-c) := by
  have z : 0 ≤ max 0 (-ratio * q) := le_max_left _ _
  have hreg : max 0 (-ratio*q) - ratio*err ≤ own := by
    rcases hchoice with h | h
    · linarith [mul_nonneg hr he]
    · have hh := abs_le.mp h
      have a := mul_le_mul_of_nonneg_left hh.1 hr
      have b := mul_le_mul_of_nonneg_left hh.2 hr
      rcases hown with hown | hown <;> rcases le_total 0 (-ratio*q) with h | h
      all_goals first | rw [max_eq_right h] | rw [max_eq_left h]
      all_goals linarith [mul_nonneg hr he]
  exact ⟨hreg, by linarith⟩

end Cake.NearCubic.Pricing
