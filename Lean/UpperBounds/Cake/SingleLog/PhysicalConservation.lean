import Cake.SingleLog.PhysicalExecution

/-! Embed a paid placement back into *all* parent labels, including the
frozen labels that never participated in assigning the extra pieces. -/
namespace Cake.SingleLog.PhysicalSplit
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Rounding
open Cake.SingleLog.Mint Cake.SingleLog.Rounding Finset Classical
noncomputable section
variable {n k t a d : ℕ}

/-- Scatter a stock family injectively onto global labels. -/
def scatter {I L : Type*} (names : I ↪ L) (T : I → Stock n) (j : L) : Stock n :=
  if h : ∃ i, names i=j then T (Classical.choose h) else []

@[simp] theorem scatter_name {I L : Type*} (f : I ↪ L) (T : I → Stock n) (i : I) :
    scatter f T (f i) = T i := by
  have h : ∃ j, f j=f i := ⟨i,rfl⟩
  rw [scatter, dif_pos h,f.injective (Classical.choose_spec h)]

theorem scatter_missing {I L : Type*} (f : I ↪ L) (T : I → Stock n) (j : L)
    (missing : ∀ i, f i≠j) : scatter f T j = [] := by simp [scatter,missing]

theorem scatter_sum {I L A : Type*} [Fintype I] [Fintype L] [AddCommMonoid A]
    (f : I ↪ L) (T : I → Stock n) (w : Content A) :
    (∑ j, w.cells (scatter f T j)) = ∑ i, w.cells (T i) := by
  classical
  let seen := Finset.univ.image f
  calc
    (∑ j, w.cells (scatter f T j)) = ∑ j ∈ seen, w.cells (scatter f T j) := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ missing
      have no : ∀ i, f i≠j := fun i same => missing (mem_image.mpr ⟨i,mem_univ _,same⟩)
      rw [scatter_missing f T j no]
      rfl
    _ = ∑ i, w.cells (T i) := by
      dsimp only [seen]
      rw [sum_image (fun _ _ _ _ eq => f.injective eq)]
      simp

def extras {pieces : Kind k t n → Stock n} {η scale r : ℝ} (M : Menu pieces η scale r)
    (grants : Fin n → Stock n) (paidMatch : Equiv.Perm (Fin n)) (j : Fin n) : Stock n :=
  firstStock M.first M.second M.threshold (fun x => pieces (xColor x)) (fun x => pieces (yColor x)) j ++
  (otherStock M.first M.second M.threshold (fun x => pieces (xColor x)) (fun x => pieces (yColor x))
    (paidMatch j) ++ grants (paidMatch j))

def globalGrants {pieces : Kind k t n → Stock n} {η scale r : ℝ} (M : Menu pieces η scale r)
    (grants : Fin n → Stock n) (label : Fin n ↪ Fin k)
    (baseMatch paidMatch : Equiv.Perm (Fin n)) (j : Fin k) : Stock n :=
  pieces (baseColor j) ++ scatter (baseMatch.toEmbedding.trans label) (extras M grants paidMatch) j

/-- Each physical label keeps its old stock, and each positive buyer's actual
new stock agrees with the one used in the verified support inequalities. -/
theorem positive_bundle {pieces : Kind k t n → Stock n} {η scale r : ℝ} (M : Menu pieces η scale r)
    (fixed : Fin k → Stock n) (label : Fin n ↪ Fin k) (grants : Fin n → Stock n)
    (baseMatch paidMatch : Equiv.Perm (Fin n)) (j : Fin n) :
    fixed (label (baseMatch j)) ++ globalGrants M grants label baseMatch paidMatch (label (baseMatch j)) =
    finalStock M.first M.second M.threshold
      (fun j => fixed (label j) ++ pieces (baseColor (label j)))
      (fun j => pieces (xColor j)) (fun j => pieces (yColor j)) grants baseMatch paidMatch j := by
  have take := scatter_name (baseMatch.toEmbedding.trans label) (extras M grants paidMatch) j
  change scatter _ _ (label (baseMatch j)) = _ at take
  simp [globalGrants,take,extras,finalStock,List.append_assoc]

theorem frozen_grant {pieces : Kind k t n → Stock n} {η scale r : ℝ} (M : Menu pieces η scale r)
    (grants : Fin n → Stock n) (label : Fin n ↪ Fin k)
    (baseMatch paidMatch : Equiv.Perm (Fin n)) (j : Fin k) (frozen : ∀ i, label i≠j) :
    globalGrants M grants label baseMatch paidMatch j = pieces (baseColor j) := by
  simp only [globalGrants,scatter_missing (baseMatch.toEmbedding.trans label) (extras M grants paidMatch) j (fun i => frozen (baseMatch i)),List.append_nil]

private theorem extras_sum {A : Type*} [AddCommMonoid A]
    {pieces : Kind k t n → Stock n} {η scale r : ℝ} (M : Menu pieces η scale r)
    (grants : Fin n → Stock n) (paidMatch : Equiv.Perm (Fin n)) (w : Content A) :
    (∑ j, w.cells (extras M grants paidMatch j)) =
    (∑ j, w.cells (pieces (xColor j))) + (∑ j, w.cells (pieces (yColor j))) + ∑ j, w.cells (grants j) := by
  have all := assembly_conserves M.first M.second M.threshold (fun _ => []) (fun j => pieces (xColor j))
      (fun j => pieces (yColor j)) grants (Equiv.refl _) paidMatch w
  have none : w.cells ([] : Stock n) = 0 := rfl
  simpa only [finalStock,extras,List.nil_append,none,sum_const_zero,zero_add] using all

theorem global_grants_cover {pieces : Kind k t n → Stock n} {η scale r : ℝ} (M : Menu pieces η scale r)
    (grants : Fin n → Stock n) (label : Fin n ↪ Fin k) (mb mp : Equiv.Perm (Fin n))
    {A : Type*} [AddCommMonoid A] (w : Content A)
    (paid : (∑ j, w.cells (grants j)) = w.cells (pieces auxColor)) :
    (∑ j, w.cells (globalGrants M grants label mb mp j)) +
      (∑ g : Fin t, w.cells (pieces (groupColor g))) = ∑ j, w.cells (pieces j) := by
  simp only [globalGrants,Content.cells_append,sum_add_distrib,scatter_sum,extras_sum,paid]
  change _ = ∑ j : Color k t n, w.cells (pieces j)
  simp only [Color,Fintype.sum_sum_type,Fintype.sum_unique,baseColor,groupColor,auxColor,xColor,yColor]
  ac_rfl

/-- Lift equality of point counts on two finite stock families to equality of
their values for every observer. -/
private theorem values_of_cover {I J : Type*} [Fintype I] [Fintype J]
    (left : I → Stock n) (right : J → Stock n)
    (cover : ∀ x, (∑ i, (atPoint x).cells (left i)) = ∑ j, (atPoint x).cells (right j))
    (observer : Valuation) :
    (∑ i, (byValue observer).cells (left i)) = ∑ j, (byValue observer).cells (right j) := by
  classical
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  let left' := fun j => left (e.symm j)
  let right' := fun j => right (f.symm j)
  have outer := same_points_value (List.ofFn left').flatten (List.ofFn right').flatten
    (fun x => ((atPoint x).cells_collect left').trans
      (((Equiv.sum_comp e.symm _).trans ((cover x).trans (Equiv.sum_comp f.symm _).symm)).trans
        ((atPoint x).cells_collect right').symm)) observer
  exact (Equiv.sum_comp e.symm (fun j => (byValue observer).cells (left j))).symm.trans
    (((byValue observer).cells_collect left').symm.trans
      (outer.trans (((byValue observer).cells_collect right').trans (Equiv.sum_comp f.symm (fun j => (byValue observer).cells (right j))))))

theorem finished_flow [NeZero n] (v : Fin n → Valuation) (D : Fin a → Cell n)
    (pieces : Kind k t n → Stock n) (fixed : Fin k → Stock n) (label : Fin n ↪ Fin k)
    (G : Fin n → Fin n → Prop) (home : Fin n → Fin t) (sig e : Signature n)
    (base : Fin a → Fin k → ℝ) (Q : Fin a → ℝ) (rows : Fin d → Fin n)
    {S γ r scale midpoint η ε τ gap : ℝ} {w : ℕ}
    (mint : Minted v D pieces base Q rows S γ r scale midpoint η ε)
    (M : Menu pieces η scale r) (grants : Fin n → Stock n) (logs : List (PhysicalTest n))
    (res : Placement (assembleStocks pieces fixed label grants) G home M.first M.second M.threshold τ (scale^15))
    (good : FinishSpec v D pieces fixed label G home sig w η scale r τ gap (.placed M grants e logs res)) :
    let out := globalGrants M grants label res.baseMatch res.extraMatch
    let bank := fun g => pieces (groupColor g)
    (∀ x, (∑ j, (atPoint x).cells (out j)) + (∑ g, (atPoint x).cells (bank g)) =
      ∑ z, (atPoint x).cells [D z]) ∧
    ∀ observer : Valuation,
      (∑ j, (byValue observer).cells (fixed j ++ out j)) + (∑ g, (byValue observer).cells (bank g)) =
      (∑ j, (byValue observer).cells (fixed j)) + ∑ z, (byValue observer).cells [D z] := by
  intro out bank
  have pts (x : ℝ) : (∑ j, (atPoint x).cells (out j)) + (∑ g, (atPoint x).cells (bank g)) =
      ∑ z, (atPoint x).cells [D z] :=
    (global_grants_cover M grants label _ _ (atPoint x) (good.1.2.2.1 x)).trans (mint.cover x)
  refine ⟨pts,?_⟩
  intro o
  let joined := Sum.elim out bank
  have value := values_of_cover joined (fun z => [D z]) (by
    intro x; simp only [joined,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]; exact pts x) o
  simp only [joined,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at value
  simp only [Content.cells_append,sum_add_distrib,add_assoc,value]

end
end Cake.SingleLog.PhysicalSplit
