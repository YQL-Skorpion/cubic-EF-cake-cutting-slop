import Cake.NearCubic.Exchange
import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.Chain

/-! Turning strong connectivity of the contracted graph into the co-holder
connectivity used by both exchange arguments. -/

namespace Cake.NearCubic.Exchange
open Relation Finset
noncomputable section
variable {L : Type*}

/-- A directed reachability witness may be shortened so its vertices do not repeat.
The final vertex is kept separately. -/
private theorem simple_chain {R : L → L → Prop} {u v : L} (h : ReflTransGen R u v) :
    ∃ w : List L, w.Nodup ∧ v ∉ w ∧ (w ++ [v]).head? = some u ∧ (w ++ [v]).IsChain R := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | @head a c hac _ ih =>
    by_cases eq : a = v
    · subst a; exact ⟨[], by simp, by simp, by simp, by simp⟩
    obtain ⟨w,nd,nv,hd,hc⟩ := ih
    by_cases mem : a ∈ w
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
      refine ⟨a::r, (List.nodup_append.mp nd).2.1, fun h => nv (List.mem_append_right _ h), by simp, ?_⟩
      exact List.IsChain.right_of_append (l₁ := l) (by simpa only [List.append_assoc] using hc)
    · refine ⟨a::w, List.nodup_cons.mpr ⟨mem,nd⟩, by simp [Ne.symm eq,nv], by simp, ?_⟩
      cases w with
      | nil => simp at hd; subst c; simpa using hac
      | cons d ds =>
        simp at hd; subst d
        exact List.isChain_cons_cons.mpr ⟨hac,hc⟩

/-- Every nonloop arc with a directed return path extends to a permutation that
moves each occupied vertex along an arc and fixes the other vertices. -/
theorem extend_arc [DecidableEq L] (R : L → L → Prop) {x y : L} (ne : x ≠ y)
    (arc : R x y) (back : ReflTransGen R y x) :
    ∃ p : Equiv.Perm L, p x = y ∧ ∀ i, p i = i ∨ R i (p i) := by
  obtain ⟨w,nd,nx,hd,hc⟩ := simple_chain back
  cases w with
  | nil => simp at hd; exact (ne hd).elim
  | cons z zs =>
    simp at hd; subst z
    let l := x :: y :: zs
    have hl : l.Nodup := List.nodup_cons.mpr ⟨nx,nd⟩
    have paths : (l ++ [x]).IsChain R := List.isChain_cons_cons.mpr ⟨arc,hc⟩
    refine ⟨l.formPerm, List.formPerm_apply_head x y zs hl, ?_⟩
    intro i
    by_cases hi : i ∈ l
    · right
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hi
      have bound : j+1 < (l++[x]).length := by simp; omega
      have edge := paths.getElem j bound
      change R (l++[x])[j] (l++[x])[j+1] at edge
      rw [List.getElem_append_left hj] at edge
      by_cases hn : j+1 < l.length
      · rw [List.formPerm_apply_lt_getElem l hl j hn, List.getElem_append_left hn] at *
        exact edge
      · have eq : j = (y::zs).length := by dsimp [l] at hj hn; simp at hj hn ⊢; omega
        subst j
        rw [List.getElem_append_right (by simp [l])] at edge
        simpa [l, List.formPerm_apply_getElem_length] using edge
    · exact Or.inl (List.formPerm_apply_of_notMem hi)

variable [Fintype L]

/-- Actual allowed matchings, oriented label to buyer. The distinguished matching
`m` has the opposite orientation (buyer to label) as in the certificate encoding. -/
def graphMatchings (m : Equiv.Perm L) (R : L → L → Prop) : Finset (Equiv.Perm L) := by
  classical exact univ.filter fun p => ∀ j, p j = m.symm j ∨ R (p j) (m.symm j)

theorem coholders_of_contracted (m : Equiv.Perm L) (R : L → L → Prop)
    (strong : ∀ x y, ReflTransGen R x y) : (coholderGraph (graphMatchings m R)).Preconnected := by
  classical
  have step {x y : L} (arc : R x y) : (coholderGraph (graphMatchings m R)).Reachable x y := by
    by_cases eq : x = y
    · exact eq ▸ SimpleGraph.Reachable.refl _
    obtain ⟨q,hq,hopen⟩ := extend_arc R eq arc (strong y x)
    let p := (q.trans m).symm
    have mp : p ∈ graphMatchings m R := by
      simp only [graphMatchings,mem_filter,mem_univ,true_and]
      intro j
      have eq' : q (p j) = m.symm j := by simp [p]
      simpa only [eq'] using ((hopen (p j)).imp_left Eq.symm)
    have md : m.symm ∈ graphMatchings m R := by simp [graphMatchings]
    apply SimpleGraph.Adj.reachable
    refine ⟨eq,p,mp,m.symm,md,m y,?_,m.symm_apply_apply y⟩
    simp [p,← hq]
  intro x y
  induction strong x y with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ arc ih => exact ih.trans (step arc)

end
end Cake.NearCubic.Exchange
