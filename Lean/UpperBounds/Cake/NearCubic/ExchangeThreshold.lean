import Cake.NearCubic.ExchangeSlots

/-! The finite bottleneck characterization of the marked prefix in §3.
Positive targets may have arbitrary legal representatives on a plateau. -/
namespace Cake.NearCubic.Slots
open Finset
noncomputable section
open Classical

variable {S I : Type*} [Fintype S] [DecidableEq S]

/-- The largest bottleneck over a collection of nonempty matchings is attained
by an edge of one matching. Every other matching has a bottleneck no larger. -/
private theorem maximal_bottleneck {E : Type*} (F : Finset (Finset E))
    (hn : F.Nonempty) (ne : ∀ P ∈ F, P.Nonempty) (w : E → ℝ) :
    ∃ P ∈ F, ∃ e ∈ P, (∀ f ∈ P, w e ≤ w f) ∧ ∀ Q ∈ F, ∃ f ∈ Q, w f ≤ w e := by
  classical
  have chooseMin (P : Finset E) (hp : P ∈ F) : ∃ e ∈ P, ∀ f ∈ P, w e ≤ w f :=
    exists_min_image P w (ne P hp)
  let bot (P : Finset E) : ℝ := if h : P ∈ F then w (chooseMin P h).choose else 0
  obtain ⟨P,hp,top⟩ := exists_max_image F bot hn
  refine ⟨P,hp,(chooseMin P hp).choose,(chooseMin P hp).choose_spec.1,
    (chooseMin P hp).choose_spec.2,?_⟩
  intro Q hq
  exact ⟨(chooseMin Q hq).choose,(chooseMin Q hq).choose_spec.1,by simpa [bot,hq,hp] using top Q hq⟩

/-- At a legal positive-target mark selected from the finite row lists, a
weak matching of size `r` exists and every strict matching has size less than
`r`. Zero-value plateaus cause no ambiguity. -/
theorem marked_threshold [Fintype I] (d : I → S → S → ℝ) (q : ℝ) (hq : 0 < q)
    (b : I → ℝ → ℝ) (mon : ∀ i, Monotone (b i)) (mark : I → S → S → ℝ)
    (rep : ∀ i s t, 0 < d i s t → q * b i (mark i s t) = d i s t)
    {r : ℕ} (hr : 0 < r)
    (start : ∃ P, Pairing (fun s t => ∃ i, 0 < d i s t) P ∧ r ≤ P.card) :
    ∃ x : ℝ, (∃ i s t, 0 < d i s t ∧ x = mark i s t) ∧
      (∃ Q, Pairing (Weak d (fun i => b i x) q) Q ∧ r ≤ Q.card) ∧
      ∀ Q, Pairing (Strict d (fun i => b i x) q) Q → Q.card < r := by
  classical
  let active (e : S × S) := ∃ i, 0 < d i e.1 e.2
  let rows (e : S × S) := univ.filter fun i => 0 < d i e.1 e.2
  have ex (e : S × S) (h : active e) : ∃ i ∈ rows e, ∀ h ∈ rows e, mark h e.1 e.2 ≤ mark i e.1 e.2 := by
    obtain ⟨i,hi⟩ := h
    exact exists_max_image _ _ ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let last (e : S × S) := if h : active e then mark (ex e h).choose e.1 e.2 else 0
  let F := univ.filter fun P : Finset (S × S) => Pairing (fun s t => active (s,t)) P ∧ r ≤ P.card
  have non : F.Nonempty := by obtain ⟨P,hP⟩ := start; exact ⟨P,mem_filter.mpr ⟨mem_univ _,hP⟩⟩
  have live {P : Finset (S × S)} (hP : P ∈ F) {e : S × S} (he : e ∈ P) : active e :=
    ((mem_filter.mp hP).2.1.1 e he).2
  obtain ⟨P,hP,e,he,bottom,top⟩ := maximal_bottleneck F non
    (fun P hP => card_pos.mp (hr.trans_le (mem_filter.mp hP).2.2)) last
  let x := last e
  have liveE := live hP he
  have positive {e : S × S} (h : active e) : 0 < d (ex e h).choose e.1 e.2 :=
    (mem_filter.mp (ex e h).choose_spec.1).2
  refine ⟨x,⟨(ex e liveE).choose,e.1,e.2,positive liveE,by simp [x,last,liveE]⟩,?_,?_⟩
  · refine ⟨P,⟨?_,(mem_filter.mp hP).2.1.2⟩,(mem_filter.mp hP).2.2⟩
    intro f hf
    have activeF := live hP hf
    let i := (ex f activeF).choose
    have hh : x ≤ mark i f.1 f.2 := by simpa [x,last,activeF] using bottom f hf
    refine ⟨((mem_filter.mp hP).2.1.1 f hf).1,i,positive activeF,?_⟩
    exact (mul_le_mul_of_nonneg_left (mon i hh) hq.le).trans_eq (rep _ _ _ (positive activeF))
  · intro Q hQ
    by_contra! large
    have eligible : Q ∈ F := mem_filter.mpr ⟨mem_univ _,
      hQ.mono (by rintro s t ⟨i,pos,_⟩; exact ⟨i,pos⟩),large⟩
    obtain ⟨f,hf,hf'⟩ := top Q eligible
    have activeF := live eligible hf
    obtain ⟨i,pos,gt⟩ := (hQ.1 f hf).2
    have le := (ex f activeF).choose_spec.2 i (mem_filter.mpr ⟨mem_univ _,pos⟩)
    have posle : mark i f.1 f.2 ≤ x := le.trans (by simpa [last,activeF,x] using hf')
    have bad := mul_le_mul_of_nonneg_left (mon i posle) hq.le
    rw [rep _ _ _ pos] at bad
    linarith

/-- A large weak matching leaves `k` intact witnesses outside the strict
cover. Its surviving endpoints and the subsequent private stock lie in the
same low-diameter pool. In the other branch the witnesses may lie outside
the private pool, but the two sets of occupied slots remain disjoint. -/
theorem comparable_or_fine (d : I → S → S → ℝ) (b : I → ℝ) (q η : ℝ)
    (nq : ∀ i, 0 ≤ q*b i) (nη : ∀ i, 0 ≤ η*b i) (diag : ∀ i s, d i s s = 0)
    {k r : ℕ} (kr : k ≤ r) {P Q : Finset (S × S)} (thin : Maximum (Strict d b q) P)
    (small : P.card < r) (wide : Pairing (Weak d b q) Q) (large : r ≤ Q.card) :
    (∃ (D : Finset S) (A : Finset (S × S)), D.card ≤ 2*r ∧ A.card = k ∧
      Pairing (Weak d b η) A ∧ Disjoint (occupied A) D ∧
      ∀ i s t, s ∉ D → t ∉ D → d i s t ≤ q*b i) ∨
    (∃ (D : Finset S) (A : Finset (S × S)), D.card ≤ 6*r ∧ A.card = k ∧
      Pairing (Weak d b q) A ∧
      ∀ i s t, s ∉ D → t ∉ D → d i s t ≤ η*b i) := by
  obtain ⟨E,mx⟩ := maximum_exists (Weak d b η)
  by_cases big : 3*r ≤ E.card
  · have cap := occupied_card P
    obtain ⟨A,_,kA,hA,dis⟩ := avoid_vertices mx.1 (occupied P) (k := k) (by omega)
    exact Or.inl ⟨occupied P,A,by omega,kA,hA,dis,fun i _ _ s t => diameter thin nq diag s t i⟩
  · have cap := occupied_card E
    have strictCover {s t : S} (hs : s ∉ occupied E) (ht : t ∉ occupied E) (i : I) :
        d i s t ≤ η*b i := by
      by_contra! gt
      have ne : s ≠ t := by intro eq; subst t; rw [diag] at gt; linarith [nη i]
      apply maximum_covers (e := (s,t)) mx ne ⟨i,(nη i).trans_lt gt,gt.le⟩
      simpa [ends,disjoint_left,hs,ht]
    obtain ⟨A,hA,kA⟩ := exists_subset_card_eq (kr.trans large)
    exact Or.inr ⟨occupied E,A,by omega,kA,wide.restrict hA,fun i _ _ hs ht => strictCover hs ht i⟩

/-- The private pool excludes both a small cover and all foreground endpoints,
regardless of overlap between those two excluded sets. -/
theorem private_stock (D : Finset S) (A : Finset (S × S)) {r k : ℕ}
    (cover : D.card ≤ 6*r) (size : A.card = k) :
    Fintype.card S ≤ ((univ \ (D ∪ occupied A)).card + 6*r + 2*k) ∧
      Disjoint (univ \ (D ∪ occupied A)) (occupied A) := by
  have ca := occupied_card A
  have cu := card_union_le D (occupied A)
  have diff := card_sdiff_add_card_eq_card (subset_univ (D ∪ occupied A))
  rw [card_univ] at diff
  constructor
  · omega
  · apply disjoint_left.mpr
    intro x hx hm
    exact (mem_sdiff.mp hx).2 (mem_union_right _ hm)

/-- In the exact branch all whole-slot value vectors outside the small cover
are equal, even when some buyers value some slots at zero. -/
theorem exact_stock (values : I → S → ℝ) {P : Finset (S × S)}
    (thin : Maximum (fun s t => ∃ i, values i s ≠ values i t) P) {r : ℕ} (small : P.card < r) :
    (occupied P).card ≤ 2*r ∧
      ∀ s t, s ∉ occupied P → t ∉ occupied P → ∀ i, values i s = values i t := by
  refine ⟨by have := occupied_card P; omega,?_⟩
  intro s t hs ht i
  by_contra! diff
  have ne : s ≠ t := fun h => diff (congrArg _ h)
  apply maximum_covers (e := (s,t)) thin ne ⟨i,diff⟩
  simp [ends,disjoint_left,hs,ht]

/-- With one search parent removed up front, the remaining concrete stock
supports nine full pairwise disjoint layers, indexed by their private slot. -/
theorem nine_layers {k : ℕ} (hk : 0 < k) (stock : Fintype.card S + 1 = 1000*k)
    (D : Finset S) (A : Finset (S × S)) (cover : D.card ≤ 6*(20*k)) (size : A.card = k) :
    ∃ f : (Fin 9 × Fin k) ↪ S, ∀ a, f a ∉ D ∧ f a ∉ occupied A := by
  classical
  let privatePool := univ \ (D ∪ occupied A)
  have h := (private_stock D A cover size).1
  have enough : Fintype.card (Fin 9 × Fin k) ≤ Fintype.card privatePool := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    dsimp [privatePool]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le enough
  refine ⟨f.trans (Function.Embedding.subtype _),?_⟩
  intro a
  exact not_or.mp (fun h => (mem_sdiff.mp (f a).property).2 (mem_union.mpr h))

/-- The exact branch uses no foreground pairs. -/
theorem exact_layers {k : ℕ} (stock : Fintype.card S + 1 = 1000*k)
    (D : Finset S) (cover : D.card ≤ 2*(20*k)) :
    ∃ f : (Fin 9 × Fin k) ↪ S, ∀ a, f a ∉ D := by
  let pool := univ \ D
  have eq := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ] at eq
  have enough : Fintype.card (Fin 9 × Fin k) ≤ Fintype.card pool := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]; dsimp [pool]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le enough
  exact ⟨f.trans (Function.Embedding.subtype _),fun a => (mem_sdiff.mp (f a).property).2⟩

end
end Cake.NearCubic.Slots
