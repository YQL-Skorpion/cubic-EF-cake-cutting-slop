import Cake.NearCubic.MintedParents
import Cake.NearCubic.StageSupplyBranch
import Cake.NearCubic.PrivateLayers

/-! Read the physical parent at any reported minted slot, preserving the
separate mint residue. Private addresses exclude the reserve slot. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Parking
open Cake.NearCubic.Slots Cake.NearCubic.Stage Finset
open Classical
noncomputable section
variable {n m : ℕ} [NeZero n]

def parentAt (C : Parent n) (ss : List (Slots.Slice n)) (j : ℕ) : Parent n :=
  (parents C ss).getD j []

def residue (C : Parent n) (ss : List (Slots.Slice n)) : Parent n := parentAt C ss ss.length

omit [NeZero n] in
private theorem parent_count (C : Parent n) (ss : List (Slots.Slice n)) :
    (parents C ss).length=ss.length+1 := by
  have len (xs : List (Bound n)) : (carve C xs).2.length=xs.length := by
    induction xs with | nil => rfl | cons x xs ih => simp [carve,ih]
  simp [parents,len,boundsOf]

private theorem stock_list (C : Parent n) (ss : List (Slots.Slice n)) {k : ℕ} (size : ss.length=k) :
    (List.ofFn (fun j : Fin k => parentAt C ss j.val)) ++ [residue C ss] = parents C ss := by
  subst k
  apply List.ext_getElem
  · simp [parent_count]
  · intro i ha hb
    by_cases hi : i < ss.length
    · rw [List.getElem_append_left (by simpa using hi),List.getElem_ofFn]
      exact (List.getElem_eq_getD []).symm
    · have last : i=ss.length := by have := parent_count C ss; omega
      subst i
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn,Nat.sub_self,List.getElem_cons_zero,residue,parentAt]
      exact (List.getElem_eq_getD []).symm

/-- This holds for any successful mint, prior to the subsequent choice of a
reserve or foreground. Conservation includes arbitrary additive observers. -/
theorem indexed_mint (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    {F : Fin n → ℝ} {ss : List (Slots.Slice n)} {k : ℕ} (size : ss.length=k)
    (mint : Minted (fun i => chartPrefix (v i) C) F 0 (fun _ => 0) ss) :
    (∀ j : Fin k, Sound v (parentAt C ss j.val)) ∧ Sound v (residue C ss) ∧
    (∀ (i : Fin n) (j : Fin k), total i (parentAt C ss j.val) =
      (sliceAt ss j.val).next i-(sliceAt ss j.val).prev i) ∧
    (∀ i, total i (residue C ss)=total i C-finalRead (fun _ => 0) ss i) ∧
    ∀ (A : Type) (_ : AddCommMonoid A) (w : Content A),
      (∑ j : Fin k, w.cells (parentAt C ss j.val)) + w.cells (residue C ss) = w.cells C := by
  have phys := physical_parents v C ledger mint
  have all := stock_list C ss size
  have sound (z) (mem : z∈(List.ofFn (fun j : Fin k => parentAt C ss j.val)) ++ [residue C ss]) :=
    phys.1 z (all ▸ mem)
  have vectors (i : Fin n) := phys.2.1 i
  simp only [←all,List.map_append,List.map_ofFn,List.map_cons,List.map_nil] at vectors
  refine ⟨fun j => sound _ (by simp [List.mem_ofFn]),
    sound _ (by simp),?_,?_,?_⟩
  · intro i j
    have bound : j.val < ss.length := size ▸ j.isLt
    have eq := congrArg (fun l : List ℝ => l[j.val]?) (vectors i)
    simp only [List.getElem?_append, List.length_ofFn, List.length_map,if_pos j.isLt,if_pos bound,
      List.getElem?_ofFn,List.getElem?_map,List.getElem?_eq_getElem bound] at eq
    simpa [sliceAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,j.isLt] using eq
  · intro i
    have eq := congrArg (fun l : List ℝ => l[k]?) (vectors i)
    simpa [List.getElem?_append,size] using eq
  · intro A _ w
    have eq := phys.2.2 A _ w
    rw [←all] at eq
    simpa [List.map_ofFn,Fin.sum_ofFn] using eq

/-- Indexed true slot deficiencies and their upper bound at the start of every
no-alarm ordinary stage, including the distinguished reserve parent at zero. -/
theorem planned_stock (v : Fin n → Valuation) (C : Parent n) (ledger : Sound v C)
    {ss : List (Slots.Slice n)} {q η ε : ℝ} {k r : ℕ} (plan : StockResult n (Fin m))
    (valid : PrepareSpec v C m q η ε k r (ss,.planned plan)) :
    (∀ i (j : Fin (m+1)), 0 ≤ quota C m i-total i (parentAt C ss j.val) ∧
      quota C m i-total i (parentAt C ss j.val) ≤ quota C m i*ε) ∧
    (∀ i (j : Fin m), stockValues C m ss i j=
      quota C m i-total i (parentAt C ss j.succ.val)) ∧
    ∀ i, total i (residue C ss)=(ss.map fun s => s.cost (quota C m) i).sum := by
  obtain ⟨size,mint,rest,small,_⟩ := valid
  have read := indexed_mint v C ledger size mint
  have cost (i) (j : Fin (m+1)) : quota C m i-total i (parentAt C ss j.val) =
      (sliceAt ss j.val).cost (quota C m) i := by rw [read.2.2.1 i j]; rfl
  refine ⟨?_,fun i j => (cost i j.succ).symm,fun i => (read.2.2.2.1 i).trans (rest i)⟩
  intro i j
  rw [cost]
  exact ⟨((mint.costs _ (slot_mem (by rw [size]; exact j.isLt))).1 i).1,
    le_of_not_gt (small (i,j))⟩

end
end Cake.SingleLog.TrialFront
