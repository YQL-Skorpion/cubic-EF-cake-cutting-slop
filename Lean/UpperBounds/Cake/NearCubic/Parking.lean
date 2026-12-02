import Cake.NearCubic.Trial
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Fin

/-! Physical slots, private layers and the debit table (P1). The quoted
offsets and debits refer to finite recorded requests, each of which is
queried at most once per requesting buyer when constructing the trial. -/
namespace Cake.NearCubic.Parking
open Physical Trial Pricing Finset
noncomputable section
open Classical

/-- Extend the designated disjoint private and foreground layers to a full
balanced parking of every slot. -/
theorem extend_layers {S : Type*} [Fintype S] {n layers reserved : ℕ}
    (size : Fintype.card S=layers*n) (room : reserved≤layers)
    (designated : Fin reserved × Fin n ↪ S) :
    ∃ park : Fin layers × Fin n ≃ S, ∀ a j, park (Fin.castLE room a,j)=designated (a,j) := by
  let base : Fin layers × Fin n ≃ S := Fintype.equivOfCardEq (by simpa using size.symm)
  let initial := fun p : Fin reserved × Fin n => base (Fin.castLE room p.1,p.2)
  have inj : Function.Injective initial := by
    intro a b eq
    have h := base.injective eq
    exact Prod.ext (Fin.ext (congrArg (fun v => v.1.val) h)) (congrArg (fun p : Fin layers × Fin n => p.2) h)
  obtain ⟨σ,acts⟩ := Equiv.Perm.exists_extending_pair initial designated inj designated.injective
  exact ⟨base.trans σ,fun a j => acts (a,j)⟩

variable {S : Type*} [Fintype S] {n d h : ℕ}

/-- A request records either a minted slot deficit, a clipped old offset,
or a physical withdrawal in one of h designated layers. -/
abbrev Request (S : Type*) (n h : ℕ) := S ⊕ (Fin n ⊕ (Fin h × Fin n))

private def number : Request S n h ≃ Fin (Fintype.card (Request S n h)) := Fintype.equivFin _

def amounts (F : Fin n → ℝ) (slot : S → List (Cell n)) (offset : Fin n → Fin n → ℝ)
    (crop : Fin h → Fin n → List (Cell n)) (ceiling : ℝ) (i : Fin n) :
    Fin (Fintype.card (Request S n h)) → ℝ := fun z =>
  match number.symm z with
  | .inl s => F i - total i (slot s)
  | .inr (.inl j) => min ceiling (max 0 (offset i j))
  | .inr (.inr (a,j)) => total i (crop a j)

def menu (park : Fin d × Fin n ≃ S) : Menu n (Fintype.card (Request S n h)) where
  offset _ j := number (.inr (.inl j))
  debits _ j := (List.ofFn (fun a : Fin d => number (.inl (park (a,j))))) ++
                (List.ofFn (fun a : Fin h => number (.inr (.inr (a,j)))))

theorem menu_length (park : Fin d × Fin n ≃ S) (i j : Fin n) :
    (((menu (h:=h) park).debits i j).length)=d+h := by simp [menu]

/-- The mass of the physically retained parents after the designated
withdrawals, with their cyclic trial payments still to be made. -/
def before (fixed : Fin n → Fin n → ℝ) (kept : Fin d → Fin n → List (Cell n)) (i j : Fin n) :=
  fixed i j + ∑ a, total i (kept a j)

private theorem listMass_append {A : Type*} (f : A → ℝ) (a b : List A) :
    listMass f (a++b)=listMass f a+listMass f b := by
  induction a with
  | nil => simp [listMass]
  | cons x xs ih => simp [listMass,ih,add_assoc]

private theorem listMass_ofFn {A : Type*} {k} (f : A → ℝ) (g : Fin k → A) :
    listMass f (List.ofFn g) = ∑ i, f (g i) := by
  have h (l : List A) : listMass f l = (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [listMass,ih]
  rw [h,List.map_ofFn,Fin.sum_ofFn]; rfl

theorem invoice_identity (park : Fin d × Fin n ≃ S) (F : Fin n → ℝ)
    (slot : S → List (Cell n)) (kept : Fin d → Fin n → List (Cell n))
    (crop : Fin h → Fin n → List (Cell n)) (fixed : Fin n → Fin n → ℝ)
    (rowMax : Fin n → ℝ) (ceiling : ℝ)
    (conservation : ∀ i j, (∑ a, total i (kept a j)) + (∑ a, total i (crop a j)) = ∑ a, total i (slot (park (a,j)))) :
    let offset := fun i j => rowMax i - fixed i j
    let x := amounts F slot offset crop ceiling
    ∀ i j, before fixed kept i j =
      (rowMax i+d*F i) - offset i j - listMass (x i) ((menu (h:=h) park).debits i j) := by
  intro offset x i j
  have h := conservation i j
  simp only [menu,listMass_append,listMass_ofFn]
  simp only [x,amounts,Equiv.symm_apply_apply,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp [before,offset]; linarith

theorem requests_count [DecidableEq S] : Fintype.card (Request S n h)=Fintype.card S+n+h*n := by
  simp [Request,Nat.add_assoc]

/-- A private parent of the unretained trial is physically intact in
the retained trial if its index avoids that trial's withdrawal list. -/
def replaceLayer {A : Type*} (stock : A → List (Cell n)) (paid : A → Prop) [DecidablePred paid]
    (cuts : A → List (Cell n)) (a : A) := if paid a then cuts a else stock a

theorem opposite_intact {A : Type*} (stock : A → List (Cell n)) (paid : Bool → A → Prop)
    [∀ b, DecidablePred (paid b)] (cuts : Bool → A → List (Cell n))
    (disjoint : ∀ a, ¬ (paid false a ∧ paid true a)) {b a} (source : paid b a) :
    replaceLayer stock (paid (!b)) (cuts (!b)) a = stock a := by
  have safe : ¬paid (!b) a := by
    cases b with
    | false => exact fun h => disjoint a ⟨source,h⟩
    | true => exact fun h => disjoint a ⟨h,source⟩
  simp [replaceLayer,safe]

end
end Cake.NearCubic.Parking
