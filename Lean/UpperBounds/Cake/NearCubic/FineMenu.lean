import Cake.NearCubic.FinePlaced
import Cake.NearCubic.FineTests

/-! A balanced layout of two foreground slots per label, leaving every
background debit and every old offset in place. The observed nominal table
is literally the one used in the scattering argument. -/
namespace Cake.NearCubic.FineMenu
open Physical Pricing Trial Matching Witness Invoices PrivateFee FinePlaced Exchange
open Classical
noncomputable section
variable {n m : ℕ}

/-- `left` and `right` are the two physical slot request IDs in each pair. -/
def lay (bg : Menu n m) (left right : Fin n → Fin m) (π : Equiv.Perm (Fin n)) (b : Fin n → Bool) : Menu n m where
  offset := bg.offset
  debits i j := (if b j then right j else left j)::(if b (π.symm j) then left (π.symm j) else right (π.symm j))::bg.debits i j

def base (bg : Menu n m) (tab : Fin n → Fin m → Invoice) (i j : Fin n) := -bg.cost tab i j

def gain (tab : Fin n → Fin m → Invoice) (slot : Fin n → Fin m) (s i : Fin n) := -(tab i (slot s)).price

theorem table_eq (bg : Menu n m) (left right : Fin n → Fin m) (π : Equiv.Perm (Fin n)) (b : Fin n → Bool)
    (tab : Fin n → Fin m → Invoice) :
    placedTable (base bg tab) (gain tab left) (gain tab right) π b=(fun i j => -(lay bg left right π b).cost tab i j) := by
  funext i j
  change -bg.cost tab i j + (if b j then _ else _)+(if b (π.symm j) then _ else _)=_
  by_cases a : b j <;> by_cases c : b (π.symm j) <;> simp [a,c,lay,Menu.cost,listMass,gain] <;> ring

/-- Place paired slots on two different labelled layers; a fixed point of
π simply brings the two original parents together on one label. -/
def addresses (π : Equiv.Perm (Fin n)) (b : Fin n → Bool) : Bool × Fin n ≃ Bool × Fin n where
  toFun p := if p.1 then (!(b (π.symm p.2)),π.symm p.2) else (b p.2,p.2)
  invFun p := if p.1=b p.2 then (false,p.2) else (true,π p.2)
  left_inv p := by rcases p with ⟨t,j⟩; cases t <;> simp
  right_inv p := by rcases p with ⟨t,j⟩; cases t <;> cases bj : b j <;> simp [bj]

def actualRange (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice) (i : Fin n) (a b : Fin m) :
    Piece (PrivateParent n) := between none (debit i a x tab).right (debit i b x tab).right

theorem range_spec (v : Fin n → Valuation) (temp : List (Cell n)) (money : Fin n → List (Cell n)) (r i : Fin n)
    (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice) (a b : Fin m)
    (posted : ∀ z, RealInvoice v i r temp (x i z) (tab i z)) :
    Good v r i (charts temp money) (actualRange x tab i a b) ∧
      ref (actualRange x tab i a b)=|(tab i a).price-(tab i b).price| ∧ val (actualRange x tab i a b)=|x i a-x i b| := by
  have pt (z : Fin m) : (debit i z x tab).right.correct v r i (charts temp money none) := ⟨(posted z).2.2.symm,(posted z).2.1.symm⟩
  obtain ⟨good,refs,values⟩ := between_spec v (charts temp money) r i none _ _ (pt a) (pt b)
  exact ⟨good,refs.trans (abs_sub_comm ..),values.trans (abs_sub_comm ..)⟩

/-- Test for a small marked reference distance before scattering. -/
def smallIndex (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice) (l r : Fin n → Fin m) (b : Fin n → ℝ) (q g : ℝ) :=
  if h : ∃ p : Fin n × Fin n, q*b p.2 ≤ |x p.2 (l p.1)-x p.2 (r p.1)| ∧ |(tab p.2 (l p.1)).price-(tab p.2 (r p.1)).price| < g
       then some (Classical.choose h) else none

theorem smallIndex_spec (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice) (l r : Fin n → Fin m) (b : Fin n → ℝ) (q g : ℝ)
    (bp : ∀ i, 0<b i) (qp : 0<q) (far : ∀ s, ∃ i, q*b i ≤ |x i (l s)-x i (r s)|)
    (zeroL : ∀ s, ∃ i, x i (l s)=0) (zeroR : ∀ s, ∃ i, x i (r s)=0) (nn : ∀ i j, 0≤x i j)
    (mono : ∀ i j h, x i j ≤ x i h → (tab i j).price ≤ (tab i h).price) :
    match smallIndex x tab l r b q g with
    | some (s,i) => q*b i ≤ |x i (l s)-x i (r s)| ∧ |(tab i (l s)).price-(tab i (r s)).price| < g
    | none => ∀ s, ∃ i j, g ≤ |(gain tab l s i-gain tab r s i)-(gain tab l s j-gain tab r s j)| := by
  rw [smallIndex]; split_ifs with h
  · exact Classical.choose_spec h
  · exact (FineScatter.scatter_or_small x tab l r b bp qp far zeroL zeroR nn mono).resolve_left (fun ⟨s,i,info⟩ => h ⟨(s,i),info⟩)

end
end Cake.NearCubic.FineMenu
