import Cake.SingleLog.TrialFrontComparable
import Cake.NearCubic.FineMenu

/-! The two foreground layers are the only parent addresses moved by a
scatter. The template, cash, crop and all offset requests retain their
original physical readings. -/
namespace Cake.SingleLog.TrialFront.FineLayout
open Cake.NearCubic Physical Parking Stage Trial TrialAudit Invoices Matching Slots FineMenu
open Finset Classical
noncomputable section
variable {n m : ℕ}

def encode (p : Bool × Fin n) : Address n := (foreground p.1,p.2)

private def extend (g : Equiv.Perm (Bool × Fin n)) (a : Address n) : Address n :=
  if a.1=9 then encode (g (false,a.2)) else if a.1=10 then encode (g (true,a.2)) else a

private theorem extend_fg (g : Equiv.Perm (Bool × Fin n)) (p : Bool × Fin n) :
    extend g (encode p)=encode (g p) := by
  rcases p with ⟨b,j⟩; cases b <;> simp [extend,encode,foreground]

private theorem extend_inv (g : Equiv.Perm (Bool × Fin n)) (a : Address n) :
    extend g.symm (extend g a)=a := by
  rcases a with ⟨l,j⟩
  by_cases left : l=9
  · subst l
    change extend g.symm (extend g (encode (false,j)))=encode (false,j)
    rw [extend_fg,extend_fg,Equiv.symm_apply_apply]
  by_cases right : l=10
  · subst l
    change extend g.symm (extend g (encode (true,j)))=encode (true,j)
    rw [extend_fg,extend_fg,Equiv.symm_apply_apply]
  simp [extend,left,right]

/-- At a destination address, return the original physical parent used there. -/
def park (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) : Equiv.Perm (Address n) where
  toFun := extend (addresses π bits)
  invFun := extend (addresses π bits).symm
  left_inv := extend_inv _
  right_inv := extend_inv (addresses π bits).symm

theorem park_foreground (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) (p : Bool × Fin n) :
    park π bits (encode p)=encode (addresses π bits p) := extend_fg _ _

theorem park_other (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) (a : Address n)
    (L : a.1≠9) (R : a.1≠10) : park π bits a=a := by
  change extend _ a=a; simp [extend,L,R]

theorem park_name (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) (t : Bool) (r : Fin n) (x : PrivateParent n) :
    park π bits (name t r x)=name t r x := by
  apply park_other <;> cases x <;> cases t <;> simp [name,cash,templateLayer]

/-- The anchor is off the two foreground layers, since every designated
foreground parent has a positive minted index and the anchor has index zero. -/
theorem anchor_safe [NeZero n] {C : Parent n} {ss : List (Slots.Slice n)} {x : ℝ} {b : Fin n → ℝ}
    {p : PrivatePlan (Fin m)} {old : Fin n → Fin n → ℝ} {recipient : Fin n} {D : ParkingData n}
    (started : Started C ss (.measured x b p) old recipient D) : D.anchor.1≠9 ∧ D.anchor.1≠10 := by
  obtain ⟨e,rules,rfl⟩ := started.names
  let a := e.symm 0
  obtain ⟨pair,_,L,R⟩ := rules.2 a.2
  change a.1≠9 ∧ a.1≠10
  have atZero : e a=0 := e.apply_symm_apply _
  constructor
  · intro h
    have z := show a=(9,a.2) from Prod.ext h rfl
    rw [z,L] at atZero
    exact Fin.succ_ne_zero _ atZero
  · intro h
    have z := show a=(10,a.2) from Prod.ext h rfl
    rw [z,R] at atZero
    exact Fin.succ_ne_zero _ atZero

def data (D : ParkingData n) (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) : ParkingData n :=
  {D with stock := fun a => D.stock (park π bits a)}

theorem physical (D : ParkingData n) (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool)
    (v : Fin n → Valuation) (h : PhysicalReady D v) (safe : D.anchor.1≠9 ∧ D.anchor.1≠10) :
    PhysicalReady (data D π bits) v :=
  ⟨fun _ => h.ledger _, by simpa only [data,park_other π bits D.anchor safe.1 safe.2] using h.withdraw,
    h.reserveSound,h.remainderSound,h.privateSafe⟩

theorem equipped [NeZero n] (D : ParkingData n) (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool)
    (v : Fin n → Valuation) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (h : Equipped v D G B)
    (safe : D.anchor.1≠9 ∧ D.anchor.1≠10) : Equipped v (data D π bits) G B :=
  ⟨physical D π bits v h.physical safe,fun i a => h.small i _,h.reserve,h.old⟩

abbrev Id (n : ℕ) := Requests (Address n) n 1
abbrev Table (n : ℕ) := InvoicesFor (Address n) n 1
def number : Request (Address n) n 1 ≃ Id n := Fintype.equivFin _
def slot (l : Fin 1000) (j : Fin n) : Id n := number (.inl (l,j))
abbrev left (j : Fin n) := slot 9 j
abbrev right (j : Fin n) := slot 10 j

def rename (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) : Equiv.Perm (Id n) :=
  number.symm.trans (((park π bits).sumCongr (Equiv.refl _)).trans number)

theorem rename_slot (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) (a : Address n) :
    rename π bits (number (.inl a))=number (.inl (park π bits a)) := by simp [rename]

theorem rename_fixed (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) (a : Fin n ⊕ (Fin 1 × Fin n)) :
    rename π bits (number (.inr a))=number (.inr a) := by simp [rename]

def table (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool) (tab : Table n) : Table n :=
  fun i z => tab i (rename π bits z)

theorem request_at [NeZero n] (D : ParkingData n) (t : Bool) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n))
    (r : Fin n) (F : ℝ) (i : Fin n) (z : Request (Address n) n 1) :
    requests (arrangement D t G B r) F i (number z) =
      match z with
      | .inl a => F-total i (D.stock a)
      | .inr (.inl j) => min (F/(1000*(n:ℝ))^3) (max 0 (rowMaximum D G B i-D.base i j))
      | .inr (.inr (_,j)) => total i (cropAt D j) := by
  unfold requests amounts
  erw [number.symm_apply_apply z]
  cases z with
  | inl a => rfl
  | inr a => rcases a with j|⟨s,j⟩ <;> rfl

theorem requests_eq [NeZero n] (D : ParkingData n) (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool)
    (t : Bool) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) (F : ℝ) (i : Fin n) (z : Id n) :
    requests (arrangement (data D π bits) t G B r) F i z =
      requests (arrangement D t G B r) F i (rename π bits z) := by
  obtain ⟨a,rfl⟩ := number.surjective z
  cases a with
  | inl a => rw [rename_slot,request_at,request_at]; rfl
  | inr a => rw [rename_fixed,request_at,request_at]; rcases a with j|⟨s,j⟩ <;> rfl

theorem invoices [NeZero n] (D : ParkingData n) (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool)
    (t : Bool) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) (F : ℝ) (v : Fin n → Valuation)
    (tab : Table n) (h : ∀ i z, RealInvoice v i r (D.stock (name t r none)) (requests (arrangement D t G B r) F i z) (tab i z)) :
    ∀ i z, RealInvoice v i r ((data D π bits).stock (name t r none))
      (requests (arrangement (data D π bits) t G B r) F i z) (table π bits tab i z) := by
  intro i z; rw [requests_eq]
  simpa only [data,park_name,table] using h i (rename π bits z)

theorem agreement [NeZero n] (D : ParkingData n) (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool)
    (t : Bool) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) (F bound : ℝ)
    (tab : Table n) (h : ∀ i z, |(tab i z).price-requests (arrangement D t G B r) F i z|≤bound) :
    ∀ i z, |(table π bits tab i z).price-requests (arrangement (data D π bits) t G B r) F i z|≤bound := by
  intro i z; rw [requests_eq]; exact h i _

theorem ordered [NeZero n] (D : ParkingData n) (π : Equiv.Perm (Fin n)) (bits : Fin n → Bool)
    (t : Bool) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n)) (r : Fin n) (F : ℝ)
    (tab : Table n) (h : ∀ i z w, requests (arrangement D t G B r) F i z≤requests (arrangement D t G B r) F i w →
        (tab i z).price≤(tab i w).price) :
    ∀ i z w, requests (arrangement (data D π bits) t G B r) F i z≤requests (arrangement (data D π bits) t G B r) F i w →
      (table π bits tab i z).price≤(table π bits tab i w).price := by
  intro i z w; rw [requests_eq,requests_eq]; exact h i _ _

end
end Cake.SingleLog.TrialFront.FineLayout
