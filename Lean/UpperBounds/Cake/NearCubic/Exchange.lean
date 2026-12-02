import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite permutation averaging and the numerical exchange arguments. -/
namespace Cake.NearCubic.Exchange

open scoped BigOperators
open Finset
noncomputable section
open Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A permutation places at least one item in its prescribed target. Targets can coincide. -/
def Hits (f : L → L) (p : Equiv.Perm L) : Prop := ∃ s, p s = f s

private def badEncode (f : L → L)
    (input : {p : Equiv.Perm L // ¬ Hits f p} × L) :
    {p : Equiv.Perm L // Hits f p} × L × Bool := by
  let p := input.1.val
  let s := input.2
  let t := p.symm (f s)
  let q := (Equiv.swap s t).trans p
  have hs : q s = f s := by simp [q, t]
  let good : {p : Equiv.Perm L // Hits f p} := ⟨q, s, hs⟩
  let pivot := Classical.choose good.property
  exact (good, if pivot = s then (t, true) else (s, false))

private def badDecode (f : L → L) (out : {p : Equiv.Perm L // Hits f p} × L × Bool) :
    Equiv.Perm L × L :=
  let pivot := Classical.choose out.1.property
  ((Equiv.swap pivot out.2.1).trans out.1.val, if out.2.2 then pivot else out.2.1)

private theorem badDecode_encode (f : L → L)
    (p : {p : Equiv.Perm L // ¬ Hits f p}) (s : L) :
    badDecode f (badEncode f (p, s)) = (p.val, s) := by
  let t := p.val.symm (f s)
  let q := (Equiv.swap s t).trans p.val
  have hs : q s = f s := by simp [q,t]
  let good : {v : Equiv.Perm L // Hits f v} := ⟨q, s, hs⟩
  let a := Classical.choose good.property
  have ha : q a = f a := Classical.choose_spec good.property
  have hor : a = s ∨ a = t := by
    by_contra! h
    exact p.property ⟨a, by simpa [q, Equiv.swap_apply_of_ne_of_ne h.1 h.2] using ha⟩
  change badDecode f (good, if a = s then (t,true) else (s,false)) = _
  by_cases h : a = s
  · rw [if_pos h]
    change ((Equiv.swap a t).trans q, a) = _
    rw [h]
    simp [q, ← Equiv.trans_assoc]
  · rw [if_neg h]
    change ((Equiv.swap a s).trans q, s) = _
    rw [hor.resolve_left h, Equiv.swap_comm t s]
    simp [q, ← Equiv.trans_assoc]

/-- A uniform permutation hits the graph of an arbitrary function with probability at least
one third. The deliberately loose constant suffices for the exchange theorem. -/
theorem card_perm_le_three_hits [Nonempty L] (f : L → L) :
    Fintype.card (Equiv.Perm L) ≤ 3 * Fintype.card {p : Equiv.Perm L // Hits f p} := by
  classical
  have hinj : Function.Injective (badEncode f) := by
    rintro ⟨p,s⟩ ⟨p',s'⟩ h
    have he := congrArg (badDecode f) h
    rw [badDecode_encode, badDecode_encode] at he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun v : Equiv.Perm L × L => v.2) he)
  have hc := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_prod, Fintype.card_bool] at hc
  have hp : 0 < Fintype.card L := Fintype.card_pos
  have hm : Fintype.card {p : Equiv.Perm L // ¬ Hits f p} ≤
      2 * Fintype.card {p : Equiv.Perm L // Hits f p} := by
    apply Nat.le_of_mul_le_mul_right _ hp
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hc
  have sum := Fintype.card_subtype_compl (Hits f)
  have sub := Fintype.card_subtype_le (Hits f)
  omega


/-- Graph of buyers who can take the same label in two allowed matchings.
A matching maps each label to the buyer who receives it. -/
def coholderGraph (H : Finset (Equiv.Perm L)) : SimpleGraph L where
  Adj i h := i ≠ h ∧ ∃ D ∈ H, ∃ E ∈ H, ∃ j, D j = i ∧ E j = h
  symm := by
    constructor
    rintro i h ⟨hih,D,hD,E,hE,j,hj,hj'⟩
    exact ⟨hih.symm,E,hE,D,hD,j,hj',hj⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem walk_bound {G : SimpleGraph L} (z : L → ℝ) {d : ℝ}
    (hadj : ∀ i h, G.Adj i h → |z i - z h| ≤ d) {a b : L} (w : G.Walk a b) :
    |z a - z b| ≤ (w.length : ℝ) * d := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    calc |z a - z c| ≤ |z a - z b| + |z b - z c| := abs_sub_le _ _ _
         _ ≤ d + (w.length : ℝ) * d := add_le_add (hadj _ _ hab) ih
         _ = _ := by simp [SimpleGraph.Walk.length_cons]; ring

/-- Short paths in the co-holder graph turn observed oscillation into two matchings
with different occupants of a common label. -/
theorem exists_coholder_gap [Nonempty L] (H : Finset (Equiv.Perm L))
    (conn : (coholderGraph H).Preconnected) (z : L → ℝ) {g : ℝ} (hg : 0 < g)
    (osc : ∃ a b, g ≤ |z a - z b|) :
    ∃ D ∈ H, ∃ E ∈ H, ∃ j, g / (Fintype.card L : ℝ) ≤ |z (D j) - z (E j)| := by
  obtain ⟨a,b,hab⟩ := osc
  have hk : (0:ℝ) < Fintype.card L := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card L)
  by_contra! hn
  apply (conn a b).elim_path
  intro w
  have hE : ∀ i h, (coholderGraph H).Adj i h → |z i-z h| ≤ g / (Fintype.card L : ℝ) := by
    rintro i h ⟨_,D,hD,E,hE,j,rfl,rfl⟩
    exact (hn D hD E hE j).le
  have hw := walk_bound z hE w.val
  have hlen : (w.val.length : ℝ) < Fintype.card L := by exact_mod_cast w.property.length_lt
  have small := mul_lt_mul_of_pos_right hlen (div_pos hg hk)
  have he : (Fintype.card L : ℝ) * (g / Fintype.card L) = g := by field_simp
  rw [he] at small
  linarith

/-- A zero-sum vector with a large coordinate separates *any* specified label from
some other label. -/
theorem exists_far_coordinate [Nonempty L] (x : L → ℝ) (hs : ∑ j, x j = 0)
    {d : ℝ} (hd : 0 < d) {j : L} (hj : d ≤ |x j|) (s : L) :
    ∃ t, d / 2 ≤ |x s - x t| := by
  have hn : ∃ p, x p ≤ 0 := by
    by_contra! h
    have hp := Finset.sum_pos (s := (Finset.univ : Finset L)) (fun i _ => h i) Finset.univ_nonempty
    linarith
  have hp : ∃ p, 0 ≤ x p := by
    by_contra! h
    have hpos := Finset.sum_pos (s := (Finset.univ : Finset L)) (fun i _ => neg_pos.mpr (h i)) Finset.univ_nonempty
    simpa [hs] using hpos
  by_contra! h
  have hs' := abs_lt.mp (h j)
  obtain hsign | hsign := le_total 0 (x j)
  · rw [abs_of_nonneg hsign] at hj
    obtain ⟨p,hp⟩ := hn
    have := abs_lt.mp (h p)
    linarith
  · rw [abs_of_nonpos hsign] at hj
    obtain ⟨p,hp⟩ := hp
    have := abs_lt.mp (h p)
    linarith


/-- Deterministic double counting, including repeated certificates with identical graphs. -/
theorem averageOn {C P : Type*} [Fintype P] [Nonempty P] (S : Finset C)
    (ok : C → P → Prop) [DecidableRel ok] (v : ℕ)
    (row : ∀ c ∈ S, Fintype.card P ≤ v * (univ.filter (ok c)).card) :
    ∃ p, S.card ≤ v * (S.filter fun c => ok c p).card := by
  classical
  by_contra! hn
  have lo := sum_le_sum (s := S) (fun c hc => row c hc)
  have hi := sum_lt_sum_of_nonempty (s := (univ : Finset P)) univ_nonempty (fun p _ => hn p)
  simp only [sum_const, card_univ, smul_eq_mul, ← mul_sum] at lo hi
  have eq : (∑ c ∈ S, (univ.filter (ok c)).card) = ∑ p : P, (S.filter fun c => ok c p).card := by
    simp_rw [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [eq] at lo
  rw [Nat.mul_comm S.card (Fintype.card P)] at lo
  omega

/-- Switching one sign injects failing placements into successful ones whenever each
placement or its one-coordinate flip succeeds. -/
theorem count_of_involution {Z : Type*} [Fintype Z] (ok : Z → Prop) [DecidablePred ok]
    (flip : Z → Z) (twice : Function.Involutive flip) (hit : ∀ z, ok z ∨ ok (flip z)) :
    Fintype.card Z ≤ 2 * (univ.filter ok).card := by
  classical
  let f : {z // ¬ ok z} → {z // ok z} := fun z => ⟨flip z, (hit z).resolve_left z.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (twice.injective (congrArg Subtype.val h))
  have h := Fintype.card_le_of_injective f hf
  have c := Fintype.card_subtype_compl ok
  have le := Fintype.card_subtype_le ok
  rw [← Fintype.card_subtype] ; omega

/-- Value of a pair to a matching at the false and true orientations, respectively. -/
def pairGain (P Q : L → L → ℝ) (π M : Equiv.Perm L) (s : L) (b : Bool) : ℝ :=
  if b then Q s (M s) + P s (M (π s)) else P s (M s) + Q s (M (π s))

/-- Pair `s` contributes one piece at label `s` and one at label `π s`. Since `π` is a
permutation, every label receives exactly two pieces, counting different pieces at the same label. -/
def placedWeight (a P Q : L → L → ℝ) (π : Equiv.Perm L) (b : L → Bool)
    (M : Equiv.Perm L) : ℝ := (∑ j, a (M j) j) + ∑ s, pairGain P Q π M s (b s)

def flipAt (s : L) (b : L → Bool) : L → Bool := fun t => if t = s then !(b t) else b t

private theorem flip_twice (s : L) : Function.Involutive (flipAt s) := by
  intro b; funext t; by_cases h : t = s <;> simp [flipAt,h]

private theorem matching_change (a P Q : L → L → ℝ) (π M : Equiv.Perm L)
    (b : L → Bool) (s : L) :
    placedWeight a P Q π (flipAt s b) M - placedWeight a P Q π b M =
    pairGain P Q π M s (!(b s)) - pairGain P Q π M s (b s) := by
  unfold placedWeight
  rw [← sum_erase_add univ (fun t => pairGain P Q π M t ((flipAt s b) t)) (mem_univ s),
      ← sum_erase_add univ (fun t => pairGain P Q π M t (b t)) (mem_univ s)]
  have he : (∑ t ∈ univ.erase s, pairGain P Q π M t (flipAt s b t)) =
       ∑ t ∈ univ.erase s, pairGain P Q π M t (b t) := by
    apply sum_congr rfl; intro t ht; simp [flipAt,(mem_erase.mp ht).1]
  rw [he]; simp [flipAt]; ring

private theorem gap_flip (a P Q : L → L → ℝ) (π D E : Equiv.Perm L)
    (b : L → Bool) (s : L) {δ : ℝ}
    (gap : δ ≤ |((P s (D s) - Q s (D s)) - (P s (E s) - Q s (E s))) -
         ((P s (D (π s)) - Q s (D (π s))) - (P s (E (π s)) - Q s (E (π s))))|) :
    δ/2 ≤ |placedWeight a P Q π b D - placedWeight a P Q π b E| ∨
    δ/2 ≤ |placedWeight a P Q π (flipAt s b) D - placedWeight a P Q π (flipAt s b) E| := by
  have hD := matching_change a P Q π D b s
  have hE := matching_change a P Q π E b s
  by_contra! h
  obtain ⟨lo,hi⟩ := abs_lt.mp h.1
  obtain ⟨lo',hi'⟩ := abs_lt.mp h.2
  cases hb : b s <;> simp [pairGain,hb] at hD hE <;> rcases le_abs.mp gap with hp | hm <;> linarith


/-- A certificate's possible placements have a large spread in matching welfare. -/
def Good (a P Q : L → L → ℝ) (π : Equiv.Perm L) (b : L → Bool)
    (H : Finset (Equiv.Perm L)) (δ : ℝ) : Prop :=
  ∃ D ∈ H, ∃ E ∈ H, δ ≤ |placedWeight a P Q π b D - placedWeight a P Q π b E|

private abbrev targetsGap (P Q : L → L → ℝ) (s t : L) (D E : Equiv.Perm L) : ℝ :=
  |((P s (D s) - Q s (D s)) - (P s (E s) - Q s (E s))) -
   ((P s (D t) - Q s (D t)) - (P s (E t) - Q s (E t)))|

/-- Simultaneous exchanges (Lemma 6). Only the second permutation needs to vary.
The deterministic finite averaging bound is one sixth, stronger than the required tenth. -/
theorem scatter [Nonempty L] {C : Type*} [Fintype C] (H : C → Finset (Equiv.Perm L))
    (hconn : ∀ c, (coholderGraph (H c)).Preconnected) (a P Q : L → L → ℝ)
    {g : ℝ} (hg : 0 < g) (hosc : ∀ s, ∃ u v, g ≤ |(P s u-Q s u) - (P s v-Q s v)|) :
    ∃ (π : Equiv.Perm L) (b : L → Bool), Fintype.card C ≤ 6 *
      (univ.filter fun c => Good a P Q π b (H c) (g / (4 * Fintype.card L))).card := by
  classical
  let k : ℝ := Fintype.card L
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card L)
  have hw : ∀ c s, ∃ t, ∃ D ∈ H c, ∃ E ∈ H c, (g/k)/2 ≤ targetsGap P Q s t D E := by
    intro c s
    let z := fun i => P s i - Q s i
    obtain ⟨D,hD,E,hE,j,hj⟩ := exists_coholder_gap _ (hconn c) z hg (hosc s)
    let x := fun t => z (D t) - z (E t)
    have hx : ∑ t, x t = 0 := by simp [x, sum_sub_distrib, Equiv.sum_comp D z, Equiv.sum_comp E z]
    obtain ⟨t,ht⟩ := exists_far_coordinate x hx (div_pos hg hk) hj s
    exact ⟨t,D,hD,E,hE,ht⟩
  choose target htarget using hw
  obtain ⟨π,hπ⟩ := averageOn (univ : Finset C) (fun c π => Hits (target c) π) 3 (by
    intro c _; simpa only [Fintype.card_subtype] using card_perm_le_three_hits (target c))
  let Cs := univ.filter (fun c => Hits (target c) π)
  let ok := fun c b => Good a P Q π b (H c) (g / (4*k))
  have hrow : ∀ c ∈ Cs, Fintype.card (L → Bool) ≤ 2 * (univ.filter (ok c)).card := by
    intro c hc
    obtain ⟨s,hs⟩ := (mem_filter.mp hc).2
    obtain ⟨D,hD,E,hE,hg'⟩ := htarget c s
    rw [← hs] at hg'
    apply count_of_involution _ (flipAt s) (flip_twice s)
    intro b
    have divEq : ((g/k)/2)/2 = g/(4*k) := by ring
    rcases gap_flip a P Q π D E b s hg' with h | h
    · exact Or.inl ⟨D,hD,E,hE,divEq ▸ h⟩
    · exact Or.inr ⟨D,hD,E,hE,divEq ▸ h⟩
  obtain ⟨b,hb⟩ := averageOn Cs ok 2 hrow
  have sub : (Cs.filter (fun c => ok c b)).card ≤ (univ.filter (fun c => ok c b)).card :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  change Fintype.card C ≤ 3 * Cs.card at hπ
  exact ⟨π,b,by change Fintype.card C ≤ 6 * (univ.filter fun c => ok c b).card; omega⟩

end
end Cake.NearCubic.Exchange
