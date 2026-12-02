import Cake.NearCubic.Dialogue
import Mathlib.Data.Fin.Tuple.Basic

/-! Sequentially query a finite family and retain a vector of the answers. -/
namespace Cake.NearCubic.Dialogue
noncomputable section
variable {ι X : Type}

/-- The entry procedure can adapt within its queries. Later entries are gathered
in index order, so the assembled strategy uses no choices depending on the valuation. -/
def gather : (m : ℕ) → (Fin m → Dialogue ι X) → Dialogue ι (Fin m → X)
  | 0,_ => .ret Fin.elim0
  | m+1,d => (d 0).bind fun x =>
    (gather m (fun j => d j.succ)).bind fun xs => .ret (Fin.cons x xs)

theorem gather_checked (v : ι → Valuation) (m cost : ℕ) (d : Fin m → Dialogue ι X)
    (P : Fin m → X → Prop) (each : ∀ i, Checked v (P i) cost (d i)) :
    Checked v (fun xs => ∀ i, P i (xs i)) (m*cost) (gather m d) := by
  induction m with
  | zero => exact .ret (fun i => i.elim0)
  | succ m ih =>
    rw [show (m+1)*cost=cost+m*cost by rw [Nat.succ_mul,Nat.add_comm]]
    apply (each 0).bind
    intro x hx
    have rest := ih (fun j => d j.succ) (fun j => P j.succ) (fun j => each j.succ)
    simpa using rest.bind (fun xs => Dialogue.ret (Fin.cons x xs)) (n := 0)
      (p' := fun xs => ∀ i, P i (xs i)) (by
        intro xs h
        apply Checked.ret
        exact Fin.cases hx (fun j => h j))

end
end Cake.NearCubic.Dialogue
