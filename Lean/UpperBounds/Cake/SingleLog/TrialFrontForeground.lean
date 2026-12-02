import Cake.SingleLog.TrialFrontSelection

/-! Keep the two members of each nominated pair on the same label before
the first scatter. They occupy layers 9 and 10 and are disjoint from the
nine private layers, also in the fine case. -/
namespace Cake.SingleLog.TrialFront
open Cake.NearCubic Cake.NearCubic.Parking Cake.NearCubic.Slots Classical Finset
noncomputable section
variable {n m : ℕ}

def usable : StockResult n (Fin m) → Fin m → Prop
  | .exact cover, j => j∉cover
  | .measured _ _ plan, j => j∉plan.cover ∧ j∉occupied plan.pairs

def Foreground (pairs : Finset (Fin m × Fin m)) (e : Address n ≃ Fin (m+1)) : Prop :=
  ∀ j : Fin n, ∃ pair ∈ pairs, e (9,j)=pair.1.succ ∧ e (10,j)=pair.2.succ

def LayoutRules (plan : StockResult n (Fin m)) (e : Address n ≃ Fin (m+1)) : Prop :=
  Permitted (usable plan) e ∧ match plan with
    | .exact _ => True
    | .measured _ _ p => Foreground p.pairs e

def selectLayout (plan : StockResult n (Fin m)) : Option (Address n ≃ Fin (m+1)) :=
  if ok : ∃ e, LayoutRules plan e then some ok.choose else none

private theorem together (R : Fin m → Fin m → Prop) (pairs : Finset (Fin m × Fin m))
    (pairing : Pairing R pairs) (size : pairs.card=n) (j : Fin n) :
    ∃ a ∈ pairs, paired pairs pairing size (0,j)=a.1 ∧ paired pairs pairing size (1,j)=a.2 := by
  let ids : Fin n ≃ {a // a∈pairs} := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  exact ⟨(ids j).val,(ids j).property,rfl,rfl⟩

private theorem measured_layout (size : m+1=1000*n) (keep : Fin m → Prop)
    (pairs : Finset (Fin m × Fin m)) (R : Fin m → Fin m → Prop) (pairing : Pairing R pairs) (many : pairs.card=n)
    (supply : ∃ f : Fin 9 × Fin n ↪ Fin m, ∀ a, keep (f a) ∧ f a∉occupied pairs) :
    ∃ e : Address n ≃ Fin (m+1), Permitted keep e ∧ Foreground pairs e := by
  obtain ⟨f,safe⟩ := supply
  let front := paired pairs pairing many
  have apart (a b) : f a≠ front b := fun eq => (safe a).2 (eq ▸ paired_mem pairs pairing many b)
  let both := joinLayers f front apart
  obtain ⟨e,acts⟩ := extend_layers (by simpa using size : Fintype.card (Fin (m+1))=1000*n)
    (by decide : 9+2≤1000) (both.trans (Fin.succEmb m))
  have left (a : Fin 9) (j : Fin n) :
      both (a.castAdd 2,j)=f (a,j) := by
    change Sum.elim (fun l => f (l,j)) (fun l => front (l,j)) ((finSumFinEquiv (m:=9) (n:=2)).symm (a.castAdd 2))=_
    rw [show (finSumFinEquiv (m:=9) (n:=2)).symm (a.castAdd 2) = Sum.inl a from finSumFinEquiv.symm_apply_apply (.inl a)]
    rfl
  have right (a : Fin 2) (j : Fin n) :
      both (a.natAdd 9,j)=front (a,j) := by
    change Sum.elim (fun l => f (l,j)) (fun l => front (l,j)) ((finSumFinEquiv (m:=9) (n:=2)).symm (a.natAdd 9))=_
    rw [show (finSumFinEquiv (m:=9) (n:=2)).symm (a.natAdd 9) = Sum.inr a from finSumFinEquiv.symm_apply_apply (.inr a)]
    rfl
  refine ⟨e,?_,?_⟩
  · rintro ⟨a,j⟩ small
    let l : Fin 9 := ⟨a.val,small⟩
    refine ⟨f (l,j),?_,(safe _).1⟩
    exact (acts (l.castAdd 2) j).trans (congrArg Fin.succ (left l j))
  · intro j
    obtain ⟨p,mem,L,R'⟩ := together R pairs pairing many j
    refine ⟨p,mem,?_,?_⟩
    · exact (acts ((0 : Fin 2).natAdd 9) j).trans (congrArg Fin.succ ((right 0 j).trans L))
    · exact (acts ((1 : Fin 2).natAdd 9) j).trans (congrArg Fin.succ ((right 1 j).trans R'))

def Nominated : StockResult n (Fin m) → Prop
  | .exact _ => True
  | .measured _ _ p => ∃ R, Pairing R p.pairs ∧ p.pairs.card=n

/-- A valid stock decision produces a profile-independent balanced layout
that parks its private and foreground layers simultaneously. -/
theorem selectLayout_checked (plan : StockResult n (Fin m)) (size : m+1=1000*n)
    (supply : ∃ f : Fin 9 × Fin n ↪ Fin m, ∀ a, usable plan (f a))
    (pairs : Nominated plan) :
    ∃ e, selectLayout plan=some e ∧ LayoutRules plan e := by
  have ok : ∃ e, LayoutRules plan e := by
    cases plan with
    | exact cover =>
      obtain ⟨e,_,eligible⟩ := chooseParking_checked _ size supply
      exact ⟨e,eligible,trivial⟩
    | measured x b p =>
      obtain ⟨R,paired,sz⟩ := pairs
      obtain ⟨f,safe⟩ := supply
      exact measured_layout size (usable (.measured x b p)) p.pairs R paired sz
        ⟨f,fun a => ⟨safe a,(safe a).2⟩⟩
  exact ⟨ok.choose,by simp [selectLayout,ok],ok.choose_spec⟩

end
end Cake.SingleLog.TrialFront
