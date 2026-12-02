import Cake.SingleLog.TrialBackRetained

/-! Remove exactly one withdrawal parent per label and the opposite trial's
intact template and money parents from the retained physical table. The
remaining parts stay on their old labels. The same decomposition works in
the holder names of any retained matching. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Stage Invoices TrialAudit
open Cake.SingleLog.TrialFront Cake.SingleLog.OrdinaryExchange Classical Finset
noncomputable section
variable {n m : ℕ} [NeZero n]

def withdrawalLayer (D : ParkingData n) : Fin 1000 := if D.anchor.1=8 then 4 else 8

theorem withdrawal_fresh (D : ParkingData n) (t : Bool) :
    withdrawalLayer D ≠ D.anchor.1 ∧ withdrawalLayer D ≠ cash t ∧ withdrawalLayer D ≠ templateLayer t := by
  by_cases h : D.anchor.1=8
  · cases t <;> simp [withdrawalLayer,h,cash,templateLayer]
  · cases t <;> simp [withdrawalLayer,h,cash,templateLayer,Ne.symm h]

def slotOwner (r : Fin n) (O : Equiv.Perm (Fin n)) (p : PrivateParent n) := O.symm (p.getD r)

theorem slotOwner_onto (r : Fin n) (O : Equiv.Perm (Fin n)) : Function.Surjective (slotOwner r O) :=
  fun j => ⟨some (O j),O.symm_apply_apply j⟩

def sourceSlots (D : ParkingData n) (keep : Bool) (p : Paid n m) (r : Fin n) :=
  fun a => after D keep p.cuts (name (!keep) r a)

def leftoverSlot (D : ParkingData n) (keep : Bool) (p : Paid n m) (r j : Fin n) (a : Fin 1000) :=
  if a=withdrawalLayer D ∨ a=cash (!keep) ∨ (a=templateLayer (!keep) ∧ r=j) then []
  else after D keep p.cuts (a,j)

def stay (D : ParkingData n) (keep : Bool) (p : Paid n m) (r : Fin n)
    (residue : Fin n → Stock n) (j : Fin n) :=
  residue j ++ (List.ofFn (leftoverSlot D keep p r j)).flatten

theorem withdrawal_unchanged (D : ParkingData n) (keep : Bool) (p : Paid n m) (j : Fin n) :
    after D keep p.cuts (withdrawalLayer D,j)=D.stock (withdrawalLayer D,j) := by
  simp [after,keptAt,(withdrawal_fresh D keep).2.1,Prod.ext_iff,(withdrawal_fresh D keep).1]

theorem sources_at_label {A : Type*} [AddCommMonoid A] (D : ParkingData n) (keep : Bool)
    (p : Paid n m) (r : Fin n) (O : Equiv.Perm (Fin n)) (w : Content A) (j : Fin n) :
    w.cells (parkedStock (slotOwner r O) (sourceSlots D keep p r) (.refl _) j) =
      w.cells (after D keep p.cuts (cash (!keep),O j)) +
      (if r=O j then w.cells (after D keep p.cuts (templateLayer (!keep),O j)) else 0) := by
  rw [parked_content,Fintype.sum_option]
  simp only [slotOwner,Equiv.symm_apply_eq,Option.getD_none,Option.getD_some,Equiv.refl_apply]
  rw [Finset.sum_ite_eq' univ (O j)]
  by_cases eq : r=O j <;> simp [eq,sourceSlots,name,add_comm]

/-- A physical equality for arbitrary additive interval contents, including
all observers' values and pointwise occupancies. -/
theorem separate_layers {A : Type*} [AddCommMonoid A] (D : ParkingData n) (keep : Bool)
    (p : Paid n m) (r : Fin n) (O : Equiv.Perm (Fin n)) (residue : Fin n → Stock n)
    (w : Content A) (j : Fin n) :
    w.cells (stay D keep p r residue (O j)) + w.cells (D.stock (withdrawalLayer D,O j)) +
      w.cells (parkedStock (slotOwner r O) (sourceSlots D keep p r) (.refl _) j) =
    w.cells (residue (O j)) + ∑ a : Fin 1000,w.cells (after D keep p.cuts (a,O j)) := by
  let F (a : Fin 1000) := w.cells (after D keep p.cuts (a,O j))
  let x := withdrawalLayer D
  let y := cash (!keep)
  let z := templateLayer (!keep)
  have xy : x≠y := (withdrawal_fresh D (!keep)).2.1
  have xz : x≠z := (withdrawal_fresh D (!keep)).2.2
  have yz : y≠z := by cases keep <;> decide
  have rows (a : Fin 1000) :
      w.cells (leftoverSlot D keep p r (O j) a) + (if a=x then F a else 0) +
      (if a=y then F a else 0) + (if r=O j then (if a=z then F a else 0) else 0) = F a := by
    by_cases ax : a=x <;> by_cases ay : a=y <;> by_cases az : a=z <;> by_cases rj : r=O j <;>
      simp_all [leftoverSlot,F,x,y,z]
  have sum := Finset.sum_congr (s₁:=univ) (s₂:=univ) rfl (fun a _ => rows a)
  simp only [sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true] at sum
  rw [sources_at_label,←withdrawal_unchanged D keep p (O j)]
  simp only [stay,Content.cells_append,w.cells_collect]
  by_cases eq : r=O j <;> simp [eq] at sum ⊢ <;>
    simpa only [F,x,y,z,add_assoc] using congrArg (w.cells (residue (O j))+·) sum

end
end Cake.SingleLog.TrialBack
