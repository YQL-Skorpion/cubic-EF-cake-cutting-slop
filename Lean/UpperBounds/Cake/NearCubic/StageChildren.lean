import Cake.NearCubic.Transport
import Cake.NearCubic.Relabel
import Cake.NearCubic.ProofRules
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Naming and executing a different subprotocol in each returned group.
Buyer and label names can be renamed independently. Child query budgets add,
including when the child populations and their output types differ. -/
namespace Cake.NearCubic.Stage
open Finset
open scoped BigOperators
open Classical
noncomputable section

variable {I : Type} [Fintype I] {B : Type} [Fintype B]

/-- The inhabited fiber names are precisely the group IDs the split returned. -/
def groups (g : I → B) : Finset B := univ.image g

def groupOf (g : I → B) (i : I) : groups g := ⟨g i, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

abbrev Fiber (g : I → B) (b : groups g) := {i : I // groupOf g i = b}

instance fiberFinite (g : I → B) (b : groups g) : Fintype (Fiber g b) := by
  classical unfold Fiber; infer_instance

instance fiberInhabited (g : I → B) (b : groups g) : Nonempty (Fiber g b) := by
  obtain ⟨i,_,hi⟩ := mem_image.mp b.property
  exact ⟨⟨i,Subtype.ext hi⟩⟩

def localSize (g : I → B) (b : groups g) := Fintype.card (Fiber g b)

/-- Independent Fin names for the buyers in each group, as used by a child
protocol. -/
def buyerNames (g : I → B) : (Σ b : groups g, Fin (localSize g b)) ≃ I :=
  (Equiv.sigmaCongrRight (fun b => (Fintype.equivFin (Fiber g b)).symm)).trans
    (Equiv.sigmaFiberEquiv (groupOf g))

/-- Label names follow the physical matching that seeded the split. -/
def labelNames (g : I → B) (M : Equiv.Perm I) :
    (Σ b : groups g, Fin (localSize g b)) ≃ I := (buyerNames g).trans M

theorem named_fiber (g : I → B) (b : groups g) (j : Fin (localSize g b)) :
    g (buyerNames g ⟨b,j⟩) = b.val :=
  congrArg Subtype.val ((Fintype.equivFin (Fiber g b)).symm j).property

theorem sizes_sum (g : I → B) : (∑ b : groups g, localSize g b) = Fintype.card I := by
  have h := Fintype.card_congr (buyerNames g)
  simpa [Fintype.card_sigma] using h

theorem positive_size (g : I → B) (b : groups g) : 0 < localSize g b := Fintype.card_pos

theorem at_least_two (g : I → B) (split : ∃ i j, g i ≠ g j) : 2 ≤ (groups g).card := by
  obtain ⟨i,j,diff⟩ := split
  exact one_lt_card.mpr ⟨g i,(groupOf g i).property,g j,(groupOf g j).property,diff⟩

theorem child_product [Nonempty I] (g : I → B) (M : Equiv.Perm I)
    (G : I → I → Prop) (el : Certificates.Elementary G)
    (child : (b : groups g) → Fin (localSize g b) → Fin (localSize g b) → Prop)
    (sub : ∀ b x y, child b x y → G (buyerNames g ⟨b,x⟩) (labelNames g M ⟨b,y⟩)) :
    ∏ b : groups g, Fintype.card (Certificates.Certificate (child b)) ≤
      Fintype.card (Certificates.Certificate G) := by
  letI : Nonempty (groups g) := ⟨groupOf g (Classical.arbitrary I)⟩
  letI (b : groups g) : Nonempty (Fin (localSize g b)) := ⟨⟨0,positive_size g b⟩⟩
  exact Certificates.named_partition_count (buyerNames g) (labelNames g M) child G el sub

/-- A dependent, sequential family of oracle strategies. This is a bounded
finite composition, so even a stateful adversary may answer adaptively. -/
def runChildren {ι : Type} : (t : ℕ) → (X : Fin t → Type) →
    ((b : Fin t) → Dialogue ι (X b)) → Dialogue ι ((b : Fin t) → X b)
  | 0,_,_ => .ret (fun b => Fin.elim0 b)
  | t+1,X,d => (d 0).bind fun x =>
      (runChildren t (fun j => X j.succ) (fun j => d j.succ)).bind fun xs =>
      .ret (Fin.cons x xs)

theorem runChildren_checked {ι : Type} (v : ι → Valuation) (t : ℕ)
    (X : Fin t → Type) (d : (b : Fin t) → Dialogue ι (X b))
    (q : Fin t → ℕ) (P : (b : Fin t) → X b → Prop)
    (ok : ∀ b, Dialogue.Checked v (P b) (q b) (d b)) :
    Dialogue.Checked v (fun out => ∀ b, P b (out b)) (∑ b,q b) (runChildren t X d) := by
  induction t with
  | zero => exact .ret (fun b => Fin.elim0 b)
  | succ t ih =>
    rw [Fin.sum_univ_succ]
    apply (ok 0).bind
    intro x h
    have tail := ih (fun j => X j.succ) (fun j => d j.succ) (fun j => q j.succ)
      (fun j => P j.succ) (fun j => ok j.succ)
    simpa using tail.bind (fun xs => Dialogue.ret (Fin.cons x xs)) (n := 0)
      (p' := fun ys => ∀ b, P b (ys b)) (by intro xs hh; exact .ret (Fin.cases h (fun j => hh j)))

theorem named_children_checked {t : ℕ} (v : I → Valuation) (size : Fin t → ℕ)
    (name : (b : Fin t) → Fin (size b) → I) (unit : (b : Fin t) → Units (Fin (size b)))
    (X : Fin t → Type) (d : (b : Fin t) → Dialogue (Fin (size b)) (X b)) (q : Fin t → ℕ)
    (P : (b : Fin t) → X b → Prop)
    (ok : ∀ b, Dialogue.Checked ((unit b).local (name b) v) (P b) (q b) (d b)) :
    Dialogue.Checked v (fun ys => ∀ b, P b (ys b)) (∑ b,q b)
      (runChildren t X (fun b => (d b).inUnits (name b) (unit b))) :=
  runChildren_checked v t X _ q P (fun b => (ok b).inUnits (name b) (unit b) v)

end
end Cake.NearCubic.Stage
