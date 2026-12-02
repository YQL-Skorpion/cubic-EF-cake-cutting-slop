import Cake.NearCubic.Exchange
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-! Disjoint matching pools and the physical threshold of §3. A pair is stored
in either order. Its endpoint set makes all disjointness tests independent of that order. -/
namespace Cake.NearCubic.Slots
open Finset
noncomputable section
open Classical

variable {S : Type*} [DecidableEq S]

def ends (e : S × S) : Finset S := {e.1,e.2}

def occupied (P : Finset (S × S)) : Finset S := P.biUnion ends

def Pairing (R : S → S → Prop) (P : Finset (S × S)) : Prop :=
  (∀ e ∈ P, e.1 ≠ e.2 ∧ R e.1 e.2) ∧
  ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint (ends e) (ends f)

theorem Pairing.restrict {R : S → S → Prop} {P Q : Finset (S × S)}
    (hp : Pairing R P) (hq : Q ⊆ P) : Pairing R Q :=
  ⟨fun e h => hp.1 e (hq h),fun e h f hf => hp.2 e (hq h) f (hq hf)⟩

theorem Pairing.mono {R T : S → S → Prop} {P : Finset (S × S)}
    (h : ∀ x y, R x y → T x y) (hp : Pairing R P) : Pairing T P :=
  ⟨fun e he => ⟨(hp.1 e he).1,h _ _ (hp.1 e he).2⟩,hp.2⟩

theorem occupied_card (P : Finset (S × S)) : (occupied P).card ≤ 2*P.card := by
  calc (occupied P).card ≤ ∑ e ∈ P, (ends e).card := card_biUnion_le
       _ ≤ ∑ _ ∈ P, 2 := sum_le_sum fun e _ => by
         change ({e.1,e.2} : Finset S).card ≤ 2; exact card_le_two
       _ = _ := by simp [Nat.mul_comm]

variable [Fintype S]

def Maximum (R : S → S → Prop) (P : Finset (S × S)) : Prop :=
  Pairing R P ∧ ∀ Q, Pairing R Q → Q.card ≤ P.card

theorem maximum_exists (R : S → S → Prop) : ∃ P, Maximum R P := by
  let all := univ.filter (Pairing R)
  have em : (∅ : Finset (S × S)) ∈ all := mem_filter.mpr ⟨mem_univ _,by simp [Pairing]⟩
  obtain ⟨P,hP,hP'⟩ := exists_max_image all card ⟨_,em⟩
  exact ⟨P,(mem_filter.mp hP).2,fun Q hQ => hP' Q (mem_filter.mpr ⟨mem_univ _,hQ⟩)⟩

/-- Deleting the endpoints of any maximum matching covers every nonloop edge. -/
theorem maximum_covers {R : S → S → Prop} {P : Finset (S × S)} (hp : Maximum R P)
    {e : S × S} (ne : e.1 ≠ e.2) (edge : R e.1 e.2) :
    ¬Disjoint (ends e) (occupied P) := by
  intro dis
  have eq_dis {f : S × S} (hf : f ∈ P) : Disjoint (ends e) (ends f) :=
    dis.mono_right (subset_biUnion_of_mem ends hf)
  have en : e ∉ P := by
    intro h
    have hz := eq_dis h
    have em : e.1 ∈ ends e := by simp [ends]
    exact disjoint_left.mp hz em em
  have hp' : Pairing R (insert e P) := by
    constructor
    · intro f hf; rcases mem_insert.mp hf with rfl|h
      · exact ⟨ne,edge⟩
      · exact hp.1.1 f h
    · intro f hf g hg diff
      rcases mem_insert.mp hf with hfe|hf
      · subst f
        rcases mem_insert.mp hg with hge|hg
        · exact (diff hge.symm).elim
        · exact eq_dis hg
      · rcases mem_insert.mp hg with hge|hg
        · subst g; exact (eq_dis hf).symm
        · exact hp.1.2 f hf g hg diff
  have h := hp.2 _ hp'
  rw [card_insert_of_notMem en] at h
  omega

/-- A deleted slot spoils at most one pair in a disjoint matching. -/
theorem hit_count {R : S → S → Prop} {P : Finset (S × S)} (hp : Pairing R P)
    (V : Finset S) : (P.filter fun e => ¬Disjoint (ends e) V).card ≤ V.card := by
  classical
  let H := P.filter fun e => ¬Disjoint (ends e) V
  have ex (e : H) : ∃ x, x ∈ ends e.val ∧ x ∈ V := not_disjoint_iff.mp (mem_filter.mp e.property).2
  let pick (e : H) : V := ⟨(ex e).choose,(ex e).choose_spec.2⟩
  have inj : Function.Injective pick := by
    intro e f eq
    apply Subtype.ext
    by_contra! ne
    have d := hp.2 e.val (mem_filter.mp e.property).1 f.val (mem_filter.mp f.property).1 ne
    have eq' : (ex e).choose = (ex f).choose := congrArg Subtype.val eq
    exact (disjoint_left.mp d (ex e).choose_spec.1) (eq' ▸ (ex f).choose_spec.1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick inj

theorem avoid_vertices {R : S → S → Prop} {P : Finset (S × S)} (hp : Pairing R P)
    (V : Finset S) {k : ℕ} (enough : k+V.card ≤ P.card) :
    ∃ Q ⊆ P, Q.card = k ∧ Pairing R Q ∧ Disjoint (occupied Q) V := by
  let A := P.filter fun e => Disjoint (ends e) V
  have h := hit_count hp V
  have eq := card_filter_add_card_filter_not (s := P) (fun e => Disjoint (ends e) V)
  have hn : k ≤ A.card := by dsimp [A]; omega
  obtain ⟨Q,hQ,sq⟩ := exists_subset_card_eq hn
  have sub : Q ⊆ P := hQ.trans (filter_subset _ _)
  refine ⟨Q,sub,sq,hp.restrict sub,?_⟩
  apply disjoint_left.mpr
  intro x hx hv
  obtain ⟨e,he,hx'⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (mem_filter.mp (hQ he)).2 hx' hv

variable {I : Type*}
def Strict (d : I → S → S → ℝ) (b : I → ℝ) (q : ℝ) (s t : S) : Prop :=
  ∃ i, 0 < d i s t ∧ q*b i < d i s t

def Weak (d : I → S → S → ℝ) (b : I → ℝ) (q : ℝ) (s t : S) : Prop :=
  ∃ i, 0 < d i s t ∧ q*b i ≤ d i s t

/-- Complement of the strict matching cover has the required per-row diameter. -/
theorem diameter {d : I → S → S → ℝ} {b : I → ℝ} {q : ℝ} {P : Finset (S × S)}
    (mx : Maximum (Strict d b q) P) (nn : ∀ i, 0 ≤ q*b i) (diag : ∀ i s, d i s s = 0)
    {s t : S} (hs : s ∉ occupied P) (ht : t ∉ occupied P) (i : I) : d i s t ≤ q*b i := by
  by_contra! gt
  have ne : s ≠ t := by intro eq; subst t; rw [diag] at gt; linarith [nn i]
  have d := maximum_covers (e := (s,t)) mx ne ⟨i,(nn i).trans_lt gt,gt⟩
  apply d
  simpa [ends,disjoint_left,hs,ht]

/-- Strict and weak graphs may differ only on an actual positive equality. -/
theorem boundary_equality {d : I → S → S → ℝ} {b : I → ℝ} {q : ℝ}
    {P Q : Finset (S × S)} (strict : Maximum (Strict d b q) P)
    (weak : Pairing (Weak d b q) Q) (gap : P.card < Q.card) :
    ∃ s t i, 0 < d i s t ∧ d i s t = q*b i := by
  by_contra! none
  have promote : ∀ s t, Weak d b q s t → Strict d b q s t := by
    rintro s t ⟨i,pos,le⟩
    exact ⟨i,pos,lt_of_le_of_ne le (Ne.symm (none s t i pos))⟩
  exact (not_lt_of_ge (strict.2 Q (weak.mono promote))) gap

end
end Cake.NearCubic.Slots
