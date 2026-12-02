import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Relation
import Mathlib.Tactic.Push

/-! # Sparse certificates and gluing across an arbitrary population split

A certificate records its perfect matching and a set of directed nonmatching arcs in
coordinates contracted by that matching. This is equivalent to recording its matching and
the uncontracted spanning subgraph. Internal arcs can be recovered after block gluing since
all added arcs have endpoints in different blocks.
-/
namespace Cake.NearCubic.Certificates

open scoped BigOperators
open Relation

abbrev Arc (V : Type*) := V × V
def Strong {V : Type*} (G : V → V → Prop) := ∀ x y, ReflTransGen G x y
def edges {V : Type*} (s : Finset (Arc V)) : V → V → Prop := fun x y => (x,y) ∈ s

/-- A directed path leaving a set contains a crossing edge. -/
private theorem crosses {V B : Type*} (g : V → B) (S : Finset B) {G : V → V → Prop}
    {x y : V} (p : ReflTransGen G x y) (hx : g x ∈ S) (hy : g y ∉ S) :
    ∃ u v, g u ∈ S ∧ g v ∉ S ∧ G u v := by
  induction p with
  | refl => contradiction
  | @tail a b p hab ih =>
    by_cases ha : g a ∈ S
    · exact ⟨a,b,ha,hy,hab⟩
    · exact ih ha

/-- At most one bridge for each block other than the root block suffices for outward reach. -/
theorem outward_bridges {V B : Type*} [Fintype B] (g : V → B) (r : V)
    (G I : V → V → Prop) (hg : Strong G)
    (hi : ∀ x y, g x = g y → ReflTransGen I x y) :
    ∃ E : Finset (Arc V), E.card ≤ Fintype.card B - 1 ∧
      (∀ e ∈ E, G e.1 e.2 ∧ g e.1 ≠ g e.2) ∧
      ∀ y, ReflTransGen (fun x z => I x z ∨ edges E x z) r y := by
  classical
  let P (S : Finset B) (E : Finset (Arc V)) : Prop :=
    g r ∈ S ∧ E.card + 1 ≤ S.card ∧ (∀ e ∈ E, G e.1 e.2 ∧ g e.1 ≠ g e.2) ∧
      ∀ y, g y ∈ S → ReflTransGen (fun x z => I x z ∨ edges E x z) r y
  have grow (d : ℕ) (S : Finset B) (E : Finset (Arc V))
      (measure : Fintype.card B - S.card = d) (inv : P S E) :
      ∃ F : Finset (Arc V), F.card ≤ Fintype.card B - 1 ∧
        (∀ e ∈ F, G e.1 e.2 ∧ g e.1 ≠ g e.2) ∧
        ∀ y, ReflTransGen (fun x z => I x z ∨ edges F x z) r y := by
    induction d using Nat.strong_induction_on generalizing S E with
    | h d ih =>
      obtain ⟨hroot,hsize,hold,reach⟩ := inv
      by_cases done : ∀ y, g y ∈ S
      · exact ⟨E, by have := S.card_le_univ; omega, hold, fun y => reach y (done y)⟩
      · push Not at done
        obtain ⟨y,hy⟩ := done
        obtain ⟨u,v,hu,hv,hg'⟩ := crosses g S (hg r y) hroot hy
        let S' := insert (g v) S
        let E' := insert (u,v) E
        have cardS : S'.card = S.card + 1 := Finset.card_insert_of_notMem hv
        have bound := S'.card_le_univ
        have less : Fintype.card B - S'.card < d := by omega
        apply ih _ less S' E' rfl
        refine ⟨Finset.mem_insert_of_mem hroot, ?_, ?_, ?_⟩
        · have hE : E'.card ≤ E.card+1 := Finset.card_insert_le _ _
          omega
        · intro e he
          rcases Finset.mem_insert.mp he with he|he
          · subst e; exact ⟨hg',fun h => hv (h ▸ hu)⟩
          · exact hold e he
        · intro z hz
          have up : ∀ {x y}, ReflTransGen (fun x y => I x y ∨ edges E x y) x y →
              ReflTransGen (fun x y => I x y ∨ edges E' x y) x y :=
            fun hp => ReflTransGen.mono (fun _ _ h => h.imp_right (fun he => Finset.mem_insert_of_mem he)) _ _ hp
          rcases Finset.mem_insert.mp hz with hz|hz
          · exact ((up (reach u hu)).tail (Or.inr (Finset.mem_insert_self _ _))).trans
              (ReflTransGen.mono (fun _ _ hab => Or.inl hab) _ _ (hi v z hz.symm))
          · exact up (reach z hz)
  apply grow _ {g r} ∅ rfl
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro y hy
  have eq : g y = g r := by simpa using hy
  exact ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ (hi r y eq.symm)

/-- Two oppositely rooted collections suffice. The added arcs are all between blocks,
regardless of how the partition was selected. -/
theorem two_way_bridges {V B : Type*} [Fintype B] (g : V → B) (root : V)
    (G I : V → V → Prop) (hg : Strong G)
    (hi : ∀ x y, g x = g y → ReflTransGen I x y) :
    ∃ E : Finset (Arc V), E.card ≤ 2*(Fintype.card B - 1) ∧
      (∀ e ∈ E, G e.1 e.2 ∧ g e.1 ≠ g e.2) ∧ Strong (fun x y => I x y ∨ edges E x y) := by
  classical
  obtain ⟨A,ha,hA,out⟩ := outward_bridges g root G I hg hi
  obtain ⟨B',hb,hB,back⟩ := outward_bridges g root (Function.swap G) (Function.swap I)
    (fun x y => (hg y x).swap) (fun x y h => (hi y x h.symm).swap)
  let E := A ∪ B'.image Prod.swap
  refine ⟨E, ?_, ?_, ?_⟩
  · have h := Finset.card_union_le A (B'.image Prod.swap)
    have h' := Finset.card_image_le (s := B') (f := Prod.swap)
    dsimp [E]; omega
  · intro e he
    rcases Finset.mem_union.mp he with he|he
    · exact hA e he
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
      exact ⟨(hB z hz).1, (hB z hz).2.symm⟩
  · intro x y
    have toRoot : ReflTransGen (fun v w => I v w ∨ edges E v w) x root := by
      have hh := (back x).swap
      apply ReflTransGen.mono (p := fun v w => I v w ∨ edges E v w) (r := Function.swap (fun v w => Function.swap I v w ∨ edges B' v w)) _ _ _ hh
      intro v w he
      rcases he with he|he
      · exact Or.inl he
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(w,v), he, rfl⟩))
    exact toRoot.trans (ReflTransGen.mono (fun _ _ h => h.imp_right (fun e => Finset.mem_union_left _ e)) _ _ (out y))

/-- An open incidence is indexed by its buyer and its uncontracted label. `m` turns
its label coordinate back into a buyer coordinate. -/
def Contracted {V : Type*} (G : V → V → Prop) (m : Equiv.Perm V) (x y : V) := G x (m y)

def Elementary {V : Type*} (G : V → V → Prop) :=
  ∀ m : Equiv.Perm V, (∀ x, G x (m x)) → Strong (Contracted G m)

/-- A certificate, encoded by the matching and the nonmatching contracted arcs. -/
def Certificate {V : Type*} [Fintype V] (G : V → V → Prop) :=
  { z : Equiv.Perm V × Finset (Arc V) // (∀ x, G x (z.1 x)) ∧
    (∀ e ∈ z.2, e.1 ≠ e.2 ∧ Contracted G z.1 e.1 e.2) ∧
    z.2.card ≤ 2*(Fintype.card V - 1) ∧ Strong (edges z.2) }

noncomputable instance certFintype {V : Type*} [Fintype V] (G : V → V → Prop) :
    Fintype (Certificate G) := by classical unfold Certificate; infer_instance

/-- Strong connectivity after contracting one open perfect matching is independent of
which open perfect matching is contracted. A forward-closed buyer set has the same image
under both matchings because one image contains the other and they have equal size. -/
theorem elementary_of_one {V : Type*} [Fintype V] (G : V → V → Prop)
    (m₀ : Equiv.Perm V) (hm₀ : ∀ x, G x (m₀ x)) (h₀ : Strong (Contracted G m₀)) :
    Elementary G := by
  classical
  intro m _ x y
  let S := Finset.univ.filter (fun z => ReflTransGen (Contracted G m) x z)
  have mem (z : V) : z ∈ S ↔ ReflTransGen (Contracted G m) x z := by simp [S]
  have neighbors {a z : V} (ha : a ∈ S) (az : G a z) : z ∈ S.image m := by
    apply Finset.mem_image.mpr
    refine ⟨m.symm z, (mem _).mpr (((mem _).mp ha).tail ?_), m.apply_symm_apply z⟩
    simpa [Contracted] using az
  have sub : S.image m₀ ⊆ S.image m := by
    rintro _ hz; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact neighbors ha (hm₀ a)
  have eq : S.image m₀ = S.image m := Finset.eq_of_subset_of_card_le sub (by
    simp [Finset.card_image_of_injective, m.injective, m₀.injective])
  have oldclosed {a b : V} (ha : a ∈ S) (hab : Contracted G m₀ a b) : b ∈ S := by
    have hz := neighbors ha hab
    rw [← eq] at hz
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hz
    exact m₀.injective he ▸ hz
  apply (mem _).mp
  induction h₀ x y with
  | refl => exact (mem _).mpr .refl
  | tail _ hab ih => exact oldclosed ih hab

/-- Every nonempty elementary contraction has a certificate for its selected matching. -/
theorem exists_certificate {V : Type*} [Fintype V] [Nonempty V]
    (G : V → V → Prop) (m : Equiv.Perm V) (hm : ∀ x, G x (m x))
    (hc : Strong (Contracted G m)) : Nonempty (Certificate G) := by
  classical
  obtain ⟨E,hcard,hlegal,hs⟩ := two_way_bridges id (Classical.choice (inferInstance : Nonempty V))
    (Contracted G m) (fun _ _ => False) hc (fun x y he => by change x = y at he; subst y; exact .refl)
  refine ⟨⟨(m,E),hm,fun e he => ⟨(hlegal e he).2,(hlegal e he).1⟩,hcard,?_⟩⟩
  exact fun x y => ReflTransGen.mono (fun _ _ hab => hab.resolve_left id) _ _ (hs x y)

section Assembly

variable {B : Type*} [Fintype B] {V : B → Type*} [∀ i, Fintype (V i)]
variable {child : (i : B) → V i → V i → Prop}

def embedArc (i : B) (e : Arc (V i)) : Arc (Sigma V) := (⟨i,e.1⟩,⟨i,e.2⟩)

private noncomputable def internalArcs (cs : ∀ i, Certificate (child i)) : Finset (Arc (Sigma V)) := by
  classical exact Finset.univ.biUnion fun i => (cs i).val.2.image (embedArc i)

private theorem internal_iff (cs : ∀ i, Certificate (child i)) (i : B) (e : Arc (V i)) :
    embedArc i e ∈ internalArcs cs ↔ e ∈ (cs i).val.2 := by
  classical
  simp only [internalArcs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨j,z,hz,he⟩
    have hji : j = i := congrArg (fun p : Arc (Sigma V) => p.1.1) he
    subst j
    have inj : Function.Injective (embedArc (V := V) i) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      have ha : (Sigma.mk i a : Sigma V) = ⟨i,c⟩ := congrArg Prod.fst h
      have hb : (Sigma.mk i b : Sigma V) = ⟨i,d⟩ := congrArg Prod.snd h
      simp at ha hb
      simp [ha,hb]
    exact inj he ▸ hz
  · intro he; exact ⟨i,e,he,rfl⟩

/-- The arithmetic of the `2(k-1)` arc budget for any nonempty partition. -/
private theorem arc_budget [Nonempty B] [∀ i, Nonempty (V i)] :
    (∑ i : B, 2*(Fintype.card (V i)-1)) + 2*(Fintype.card B - 1) =
      2*(Fintype.card (Sigma V) - 1) := by
  classical
  have h (i : B) : Fintype.card (V i) - 1 + 1 = Fintype.card (V i) := by
    have := Fintype.card_pos (α := V i); omega
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => h i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_one] at hs
  rw [← Finset.mul_sum, Fintype.card_sigma]
  have := Fintype.card_pos (α := B)
  omega

/-- A family of child certificates glues to a parent certificate agreeing on its
matching and every internal arc. The blocks need not be components of the parent. -/
theorem glue_exists [Nonempty B] [∀ i, Nonempty (V i)]
    (parent : Sigma V → Sigma V → Prop) (elem : Elementary parent)
    (openEdges : ∀ i x y, child i x y → parent ⟨i,x⟩ ⟨i,y⟩)
    (cs : ∀ i, Certificate (child i)) :
    ∃ C : Certificate parent,
      (∀ i x, C.val.1 ⟨i,x⟩ = ⟨i,(cs i).val.1 x⟩) ∧
      ∀ i e, embedArc i e ∈ C.val.2 ↔ e ∈ (cs i).val.2 := by
  classical
  let m : Equiv.Perm (Sigma V) := Equiv.sigmaCongrRight fun i => (cs i).val.1
  let I := internalArcs cs
  have hm (x : Sigma V) : parent x (m x) := by
    rcases x with ⟨i,x⟩; exact openEdges i _ _ ((cs i).property.1 x)
  have hi (x y : Sigma V) (he : x.1 = y.1) : ReflTransGen (edges I) x y := by
    rcases x with ⟨i,x⟩; rcases y with ⟨j,y⟩; dsimp at he; subst j
    have hh := (cs i).property.2.2.2 x y
    exact ReflTransGen.lift (Sigma.mk i) (fun a b hab => (internal_iff cs i (a,b)).mpr hab) _ _ hh
  let b₀ := Classical.choice (inferInstance : Nonempty B)
  let root : Sigma V := ⟨b₀,Classical.choice (inferInstance : Nonempty (V b₀))⟩
  obtain ⟨E,hec,heoc,hstrong⟩ := two_way_bridges Sigma.fst root
    (Contracted parent m) (edges I) (elem m hm) hi
  have hI : I.card ≤ ∑ i, 2*(Fintype.card (V i)-1) := by
    exact (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ =>
      (Finset.card_image_le (s := (cs i).val.2) (f := embedArc i)).trans (cs i).property.2.2.1))
  have hsize : (I ∪ E).card ≤ 2*(Fintype.card (Sigma V)-1) := by
    rw [← arc_budget (B := B) (V := V)]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add hI hec)
  refine ⟨⟨(m,I ∪ E),hm,?_,hsize,?_⟩,fun _ _ => rfl,?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with he|he
    · change e ∈ Finset.univ.biUnion (fun i => (cs i).val.2.image (embedArc i)) at he
      obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
      have hh := (cs i).property.2.1 z hz
      refine ⟨fun eq => hh.1 ?_, openEdges i _ _ hh.2⟩
      have heq : (Sigma.mk i z.1 : Sigma V) = ⟨i,z.2⟩ := eq
      simpa using heq
    · exact ⟨fun eq => (heoc e he).2 (congrArg Sigma.fst eq), (heoc e he).1⟩
  · intro a b; exact ReflTransGen.mono (fun _ _ hab => Finset.mem_union.mpr hab) _ _ (hstrong a b)
  · intro i e
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · exact (internal_iff cs i e).mp h
      · exact ((heoc _ h).2 rfl).elim
    · exact fun h => Finset.mem_union_left _ ((internal_iff cs i e).mpr h)

/-- The counting interface in Lemma 11, with the gluing construction supplied internally. -/
theorem product_counts_le_parent [Nonempty B] [∀ i, Nonempty (V i)]
    (parent : Sigma V → Sigma V → Prop) (elem : Elementary parent)
    (openEdges : ∀ i x y, child i x y → parent ⟨i,x⟩ ⟨i,y⟩) :
    ∏ i, Fintype.card (Certificate (child i)) ≤ Fintype.card (Certificate parent) := by
  classical
  choose f hf using glue_exists parent elem openEdges
  have inj : Function.Injective f := by
    intro cs ds eq
    funext i
    apply Subtype.ext
    apply Prod.ext
    · apply Equiv.ext; intro x
      have h := (hf cs).1 i x
      rw [eq, (hf ds).1] at h
      simpa using h.symm
    · ext e
      rw [← (hf cs).2 i e, eq, (hf ds).2]
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f inj

end Assembly
end Cake.NearCubic.Certificates
