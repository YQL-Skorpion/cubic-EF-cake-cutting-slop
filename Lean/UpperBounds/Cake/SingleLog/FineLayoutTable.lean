import Cake.SingleLog.FineLayout

/-! The nominal weights used by the scattering theorem exactly equal the
costs assembled from the reindexed reference invoices. -/
namespace Cake.SingleLog.TrialFront.FineLayout
open Cake.NearCubic Parking Pricing Trial FineMenu Exchange
open Finset Classical
noncomputable section
variable {n : ℕ}

abbrev book (n : ℕ) := menu (h:=1) (Equiv.refl (Address n))

def base (tab : Table n) (i j : Fin n) :=
  -(book n).cost tab i j - gain tab left j i - gain tab right j i

private theorem mass_list {S : Type} (f : S → ℝ) (l : List S) :
    listMass f l=(l.map f).sum := by induction l with
  | nil => rfl
  | cons a l ih => simp [listMass,ih]

private theorem cost_parts (tab : Table n) (i j : Fin n) :
    (book n).cost tab i j = (tab i (number (.inr (.inl j)))).price +
      (∑ l : Fin 1000, (tab i (slot l j)).price) + (tab i (number (.inr (.inr (0,j))))).price := by
  change (tab i (number (.inr (.inl j)))).price +
    listMass (fun k => (tab i k).price) ((List.ofFn (fun l : Fin 1000 => slot l j)) ++
      List.ofFn (fun p : Fin 1 => number (.inr (.inr (p,j))))) = _
  simp only [mass_list,List.map_append,List.sum_append,List.map_ofFn,Fin.sum_ofFn,Function.comp_apply,Fin.sum_univ_one,add_assoc]

private theorem slot_diff (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) (tab : Table n)
    (i j : Fin n) (l : Fin 1000) :
    (table π bits tab i (slot l j)).price-(tab i (slot l j)).price =
      (if l=9 then (table π bits tab i (left j)).price-(tab i (left j)).price else 0) +
      (if l=10 then (table π bits tab i (right j)).price-(tab i (right j)).price else 0) := by
  by_cases L : l=9
  · subst l; simp
  by_cases R : l=10
  · subst l; simp
  have away := park_other π bits (l,j) L R
  simp only [table,slot,rename_slot,away,sub_self,L,R,if_false,add_zero]

private theorem slot_diff_sum (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) (tab : Table n) (i j : Fin n) :
    (∑ l : Fin 1000,(table π bits tab i (slot l j)).price) - (∑ l : Fin 1000,(tab i (slot l j)).price) =
      ((table π bits tab i (left j)).price-(tab i (left j)).price) +
      ((table π bits tab i (right j)).price-(tab i (right j)).price) := by
  rw [←sum_sub_distrib,Finset.sum_congr rfl (fun l _ => slot_diff π bits tab i j l),sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,if_true]

theorem placed_table (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) (tab : Table n) :
    (fun i j => -(book n).cost (table π bits tab) i j)=
      placedTable (base tab) (gain tab left) (gain tab right) π bits := by
  funext i j
  have delta := slot_diff_sum π bits tab i j
  let l := π.symm j
  change -(book n).cost (table π bits tab) i j =
    base tab i j + (if bits j then gain tab right j i else gain tab left j i) +
      (if bits l then gain tab left l i else gain tab right l i)
  have fg (s : Bool) (k : Fin n) :
      table π bits tab i (slot (foreground s) k)=tab i (number (.inl (encode (addresses π bits (s,k))))) := by
    change tab i (rename π bits (number (.inl (encode (s,k)))))=_
    rw [rename_slot,park_foreground]
  have L := fg false j
  have R := fg true j
  change table π bits tab i (left j) = _ at L
  change table π bits tab i (right j) = _ at R
  have fixed (z : Fin n ⊕ (Fin 1 × Fin n)) : table π bits tab i (number (.inr z))=tab i (number (.inr z)) := by
    unfold table; rw [rename_fixed]
  rw [L,R] at delta
  unfold base
  rw [cost_parts,cost_parts,fixed,fixed]
  change _= _ + (if bits j then _ else _) + (if bits l then _ else _)
  cases bj : bits j <;> cases bl : bits l <;>
    simp only [addresses,Equiv.coe_fn_mk,Bool.false_eq_true,if_false,if_true,bj,show π.symm j=l from rfl,bl,
      Bool.not_true,Bool.not_false,encode,foreground,slot,left,right] at delta <;>
    simp only [bj,bl,Bool.false_eq_true,if_false,if_true,gain,left,right,slot] <;> linarith only [delta]

end
end Cake.SingleLog.TrialFront.FineLayout
