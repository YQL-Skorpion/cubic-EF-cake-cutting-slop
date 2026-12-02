import Cake.NearCubic.FineTests
import Cake.NearCubic.FineScatter

/-! The observable fields of one paid trial, the hypotheses derived from
its parked menu, and the bounded post-payment experiments. In particular
true offsets on *closed* edges can be negative and are never compared. -/
namespace Cake.NearCubic.TrialAudit
open Physical Pricing Trial Witness Invoices Shortfalls
open Classical
noncomputable section
variable {n m : ℕ}

structure Paid (n m : ℕ) where
  template : List (Cell n)
  money : Fin n → List (Cell n)
  menu : Menu n m
  amounts : Fin n → Fin m → ℝ
  posted : Fin n → Fin m → Invoice
  fixed : Fin n → Fin n → ℝ
  assignment : Equiv.Perm (Fin n)
  price : Fin n → ℝ
  cuts : CutTable n

def Paid.values (p : Paid n m) := actualTable p.fixed p.cuts

def Paid.stock (p : Paid n m) := charts p.template p.money

structure Valid (v : Fin n → Valuation) (G : Fin n → Fin n → Prop) (p : Paid n m) (r : Fin n)
    (other : PrivateParent n → PrivateParent n) (N : ℕ) (cap : ℝ)
    (rowUnit : Fin n → ℝ) (d : Fin n → Fin n → ℝ) : Prop where
  cap0 : 0≤cap
  ledger : ∀ s, Sound v (p.stock s)
  spare : ∀ s, cap ≤ total r (p.stock (other s))
  different : ∀ s, s≠other s
  invoices : ∀ i j, RealInvoice v i r p.template (p.amounts i j) (p.posted i j)
  cuts : ∀ j, spec v r (flow p.price (j.val+1)) (p.money j) (p.cuts j)
  p1 : ∀ i j, p.fixed i j=rowUnit i-d i j-listMass (p.amounts i) (p.menu.debits i j)
  eligible : Matching.Feasible G p.assignment
  unclip : ∀ i, p.amounts i (p.menu.offset i (p.assignment i))=d i (p.assignment i)
  clip : ∀ i j, G i j → p.amounts i (p.menu.offset i j) ≤ d i j
  support : Matching.Supports G (fun i j => -p.menu.cost p.posted i j) p.assignment p.price
  charges : ∀ i j, (p.posted i j).price ≤ cap
  flows : ∀ j : Fin n, flow p.price (j.val+1) ≤ cap
  count : ∀ i j, (p.menu.debits i j).length ≤ N
  ordered : ∀ i j l, p.amounts i j ≤ p.amounts i l → (p.posted i j).price ≤ (p.posted i l).price
  agreement : ∀ i j, |(p.posted i j).price-p.amounts i j| ≤ (2*cap)/(N:ℝ)^11

abbrev Pair (n : ℕ) := Piece (PrivateParent n) × Piece (PrivateParent n)

def GoodPair (v : Fin n → Valuation) (p : Paid n m) (r i : Fin n) (w : Pair n) :=
  Good v r i p.stock w.1 ∧ Good v r i p.stock w.2 ∧ w.1.parent≠w.2.parent ∧ ref w.1=ref w.2

def short (G : Fin n → Fin n → Prop) (p : Paid n m) (r : Fin n) (other : PrivateParent n → PrivateParent n) :=
  Dialogue.gather n fun i => spotRow G p.menu r i p.amounts p.posted p.cuts p.assignment p.fixed p.template p.money other

theorem short_checked (v : Fin n → Valuation) (G : Fin n → Fin n → Prop) (p : Paid n m) (r : Fin n) (other : PrivateParent n → PrivateParent n)
    {N : ℕ} (n4 : 4≤N) {cap : ℝ} {rowUnit : Fin n → ℝ} {d : Fin n → Fin n → ℝ} (ok : Valid v G p r other N cap rowUnit d) :
    Dialogue.Checked v (fun w => ∀ i, GoodPair v p r i (w i) ∧ ∀ j, G i j →
      p.values i j ≤ p.values i (p.assignment i)+8*N*|val (w i).1-val (w i).2|)
      (n*(4*N+14)) (short G p r other) := by
  unfold short
  apply Dialogue.gather_checked v n _ _ (fun i w => GoodPair v p r i w ∧ ∀ j, G i j →
    p.values i j ≤ p.values i (p.assignment i)+8*N*|val w.1-val w.2|)
  intro i; apply (spotRow_checked v G p.menu r i p.amounts p.posted p.cuts p.price p.assignment p.fixed p.template p.money other (d i)
    n4 ok.cap0 ok.different ok.ledger ok.spare (ok.invoices i) ok.cuts (ok.p1 i) (ok.eligible i) (ok.unclip i) (ok.clip i)
    ok.support (ok.charges i) ok.flows (ok.count i)).post
  rintro w ⟨ga,gb,nm,eq,loss⟩; exact ⟨⟨ga,gb,nm,eq⟩,loss⟩

/-- A failed fee need only be investigated once per buyer. If no edge is
selected in a row it passes vacuously and returns no witness. -/
def failed (G marked : Fin n → Fin n → Prop) (p : Paid n m) (threshold : Fin n → ℝ) (i : Fin n) : Option (Fin n) :=
  if h : ∃ j, G i j ∧ marked i j ∧ p.values i (p.assignment i)-p.values i j < threshold i then some (Classical.choose h) else none

def fees (G mark : Fin n → Fin n → Prop) (p : Paid n m) (r : Fin n) (other : PrivateParent n → PrivateParent n)
    (N : ℕ) (b : Fin n → ℝ) (Z : Fin n → Piece (PrivateParent n)) :=
  Dialogue.gather n fun i => match failed G mark p (fun i => ((1/(N:ℝ)^3000)/(N:ℝ)^23)*b i) i with
  | none => .ret none
  | some j => FineTests.failedFee p.menu r i (p.assignment i) j p.amounts p.posted p.cuts p.template p.money other N (Z i)

theorem fees_checked (v : Fin n → Valuation) (G mark : Fin n → Fin n → Prop) (p : Paid n m) (r : Fin n) (other : PrivateParent n → PrivateParent n)
    {N : ℕ} {cap : ℝ} {rowUnit : Fin n → ℝ} {d : Fin n → Fin n → ℝ} (ok : Valid v G p r other N cap rowUnit d)
    (b : Fin n → ℝ) (Z : Fin n → Piece (PrivateParent n)) (hk : 2≤(n:ℝ)) (hn : (N:ℝ)=1000*(n:ℝ)) (bp : ∀ i, 0<b i)
    (good : ∀ i, Good v r i p.stock (Z i)) (H : ∀ i, 0<ref (Z i)) (cal : ∀ i, b i ≤ val (Z i)) (Hcap : ∀ i, ref (Z i) ≤ cap)
    (promise : ∀ i j, G i j → mark i j → (1/(N:ℝ)^3000)*ref (Z i)/(N:ℝ)^20 ≤
      (-p.menu.cost p.posted i (p.assignment i)+p.price (p.assignment i))-(-p.menu.cost p.posted i j+p.price j)) :
    let q := 1/(N:ℝ)^3000
    Dialogue.Checked v (fun w => ∀ i, match w i with
      | none => ∀ j, G i j → mark i j → (q/(N:ℝ)^23)*b i ≤ p.values i (p.assignment i)-p.values i j
      | some pair => GoodPair v p r i pair ∧ (q/(N:ℝ)^35)*b i < |val pair.1-val pair.2|)
      (n*(2*(Nat.log 2 (N^3020)+2)+(4*N+16))) (fees G mark p r other N b Z) := by
  intro q
  unfold fees
  apply Dialogue.gather_checked v n _ _ (fun i (out : Option (Pair n)) => match out with
    | none => ∀ j, G i j → mark i j → q/(N:ℝ)^23 * b i ≤ p.values i (p.assignment i)-p.values i j
    | some pair => GoodPair v p r i pair ∧ q/(N:ℝ)^35 * b i < |val pair.1-val pair.2|)
  intro i; unfold failed
  split_ifs with h
  · obtain ⟨ij,marked,low⟩ := Classical.choose_spec h
    apply (FineTests.failedFee_checked v p.menu r i (p.assignment i) _ p.amounts p.posted p.cuts p.price p.template p.money other (Z i) (d i) p.fixed N hk hn
      (bp i) (good i) (H i) (cal i) (Hcap i) ok.different ok.ledger ok.spare (ok.invoices i) ok.cuts (ok.p1 i) (ok.unclip i) (ok.clip i _ ij)
      (promise i _ ij marked) low (ok.charges i) ok.flows (ok.count i)).post
    rintro _ ⟨a,b',rfl,ga,gb,ne,eq,hit⟩; exact ⟨⟨ga,gb,ne,eq⟩,hit⟩
  · apply Dialogue.Checked.ret; intro j ij mark; exact le_of_not_gt (fun low => h ⟨j,ij,mark,low⟩)

end
end Cake.NearCubic.TrialAudit
