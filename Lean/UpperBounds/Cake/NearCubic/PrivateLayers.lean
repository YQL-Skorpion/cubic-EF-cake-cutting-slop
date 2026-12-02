import Cake.NearCubic.Parking
import Cake.NearCubic.ExchangeSlots

/-! Park the nine private layers and both sides of all k distinguished
pairs simultaneously, then complete the parking of all remaining parents.
This keeps the two foreground layers separate from every private payment. -/
namespace Cake.NearCubic.Parking
open Slots Finset
noncomputable section
open Classical
variable {S : Type*} [DecidableEq S] [Fintype S] {k : ℕ}

private def edgeName (p : Finset (S × S)) (size : p.card=k) :
    Fin k ≃ {a // a ∈ p} := (Fintype.equivFinOfCardEq (by simpa using size)).symm

private def atSide (i : Fin 2) (e : S × S) := if i=0 then e.1 else e.2

private theorem side_mem (i : Fin 2) (e : S × S) : atSide i e ∈ ends e := by
  by_cases z : i=0 <;> simp [atSide,z,ends]

def paired {R : S → S → Prop} (pairs : Finset (S × S)) (valid : Pairing R pairs)
    (size : pairs.card=k) : Fin 2 × Fin k ↪ S where
  toFun p := atSide p.1 ((edgeName pairs size p.2).val)
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    let f := edgeName pairs size
    change atSide a (f i).val = atSide b (f j).val at eq
    have same : (f i).val=(f j).val := by
      by_contra different
      have disj := valid.2 _ (f i).property _ (f j).property different
      exact disjoint_left.mp disj (side_mem a _) (eq.symm ▸ side_mem b _)
    have ij := f.injective (Subtype.ext same)
    subst j
    have ne := (valid.1 _ (f i).property).1
    have ab : a=b := by
      fin_cases a <;> fin_cases b <;> simp [atSide] at eq ⊢ <;> tauto
    simp [ab]

theorem paired_mem {R : S → S → Prop} (pairs : Finset (S × S)) (valid : Pairing R pairs)
    (size : pairs.card=k) (j : Fin 2 × Fin k) : paired pairs valid size j ∈ occupied pairs :=
  (subset_biUnion_of_mem ends (edgeName pairs size j.2).property) (side_mem ..)

def joinLayers (privateParents : Fin 9 × Fin k ↪ S) (front : Fin 2 × Fin k ↪ S)
    (apart : ∀ a b, privateParents a ≠ front b) : Fin (9+2) × Fin k ↪ S where
  toFun p := Sum.elim (fun a => privateParents (a,p.2)) (fun a => front (a,p.2)) (finSumFinEquiv.symm p.1)
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    cases ea : (finSumFinEquiv (m:=9) (n:=2)).symm a with
    | inl l =>
      cases eb : (finSumFinEquiv (m:=9) (n:=2)).symm b with
      | inl m =>
        simp only [ea,eb,Sum.elim_inl] at eq
        have w := privateParents.injective eq
        have ab := finSumFinEquiv.symm.injective (ea.trans ((congrArg Sum.inl (congrArg Prod.fst w)).trans eb.symm))
        exact Prod.ext ab (congrArg (fun p : Fin 9 × Fin k => p.2) w)
      | inr m => exact (apart (l,i) (m,j) (by simpa [ea,eb] using eq)).elim
    | inr l =>
      cases eb : (finSumFinEquiv (m:=9) (n:=2)).symm b with
      | inl m => exact (apart (m,j) (l,i) (by simpa [ea,eb] using eq.symm)).elim
      | inr m =>
        simp only [ea,eb,Sum.elim_inr] at eq
        have w := front.injective eq
        have ab := finSumFinEquiv.symm.injective (ea.trans ((congrArg Sum.inr (congrArg Prod.fst w)).trans eb.symm))
        exact Prod.ext ab (congrArg (fun p : Fin 2 × Fin k => p.2) w)

theorem private_and_foreground (R : S → S → Prop) (pairs : Finset (S × S)) (valid : Pairing R pairs)
    (size : pairs.card=k) (privateParents : Fin 9 × Fin k ↪ S)
    (safe : ∀ a, privateParents a ∉ occupied pairs) (count : Fintype.card S=1000*k) :
    let front := paired pairs valid size
    let both := joinLayers privateParents front (fun a b eq => safe a (eq ▸ paired_mem pairs valid size b))
    ∃ park : Fin 1000 × Fin k ≃ S, ∀ a j, park (Fin.castLE (by decide : 9+2≤1000) a,j)=both (a,j) :=
  extend_layers count (by decide) _

end
end Cake.NearCubic.Parking
