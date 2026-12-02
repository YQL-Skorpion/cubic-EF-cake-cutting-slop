import Cake.NearCubic.StageRetire
import Cake.SingleLog.FinePaid
import Cake.SingleLog.FineLayoutTable
import Cake.SingleLog.TrialBackFineProbe

/-! A calibrated trial either keeps a measured witness in its original
private parents or actually pays a newly scattered layout. The later audit
can read both alternatives through the same interface. -/
namespace Cake.SingleLog.FineTrial
open NearCubic Physical Trial TrialAudit Parking Witness Invoices Matching Exchange Certificates Dialogue
open TrialFront TrialBack Classical
noncomputable section
set_option maxRecDepth 5000
variable {n : ℕ} [NeZero n]

abbrev Ledger (n : ℕ) := Paid n (requestCount n)

inductive Result (n : ℕ) where
  | witness (i : Fin n) (pieces : Pair n)
  | paid (out : FinePaid.Output n)

def paper (p : Ledger n) : Result n → Ledger n
  | .witness .. => p
  | .paid out => out.report

def layout (D : ParkingData n) : Result n → ParkingData n
  | .witness .. => D
  | .paid out => FineLayout.data D out.placement out.signs

def first : Result n → Option (Fin n × Pair n)
  | .witness i w => some (i,w)
  | .paid _ => none

def nominal (p : Ledger n) (i j : Fin n) := -p.menu.cost p.posted i j

def limit (n : ℕ) (H : ℝ) := (1/(scale n)^3000)*H/(scale n)^14

def marks (G : Fin n → Fin n → Prop) (p : Ledger n) (H : ℝ) (out : Result n) (i j : Fin n) :=
  first out=none ∧ Stage.marked G (nominal (paper p out)) (paper p out).assignment (limit n H) i j

def run (D : ParkingData n) (G : Fin n → Fin n → Prop) (B : Equiv.Perm (Fin n))
    (r : Fin n) (t : Bool) (p : Ledger n) (b : Fin n → ℝ)
    (Z : Fin n → Piece (PrivateParent n)) (H : ℝ) : Dialogue (Fin n) (Option (Result n)) :=
  let N := scale n
  let tab := p.posted
  (fineProbe p FineLayout.left FineLayout.right r (spare r) (1000*n) b Z H).bind fun w =>
    match w with
    | some (i,w) => .ret (some (.witness i w))
    | none =>
      (FinePaid.run G B r t (1/N) H (1/N^3000) (FineLayout.data D) (fun π bits => FineLayout.table π bits tab)
        (FineLayout.base tab) (FineMenu.gain tab FineLayout.left) (FineMenu.gain tab FineLayout.right)
        (arrangement D t G B r).money).bind fun result => .ret (result.map Result.paid)

structure Facts (v : Fin n → Valuation) (D : ParkingData n) (G : Fin n → Fin n → Prop)
    (B : Equiv.Perm (Fin n)) (r : Fin n) (t : Bool) (p : Ledger n) (b : Fin n → ℝ) (H : ℝ)
    (out : Result n) : Prop where
  actual : OnePaid (arrangement (layout D out) t G B r) v G r (1/scale n) (paper p out)
  retained : Retained (layout D out) v t r (paper p out)
  firstOK : ∀ i w, first out=some (i,w) → GoodPair v (paper p out) r i w ∧
    ((1/(scale n)^3000)/(scale n)^35)*b i < |val w.1-val w.2|
  margins : ∀ i j, G i j → marks G p H out i j → ((1/(scale n)^3000)*H)/(scale n)^20 ≤
    slack (nominal (paper p out)) (paper p out).assignment (paper p out).price i j
  hits : first out=none → Fintype.card (Certificate G) ≤
    6*(Finset.univ.filter (Broken G (nominal (paper p out)) (paper p out).assignment (limit n H))).card

def cost (n : ℕ) := ((2*Nat.log 2 ((1000*n)^3006)+2)+2)+n*(n+1)

theorem checked (v : Fin n → Valuation) (D : ParkingData n) (G : Fin n → Fin n → Prop)
    (B : Equiv.Perm (Fin n)) (r : Fin n) (t : Bool) (p : Ledger n) (b : Fin n → ℝ)
    (Z : Fin n → Piece (PrivateParent n)) (H : ℝ) (hk : 2≤(n:ℝ))
    (valid : OnePaid (arrangement D t G B r) v G r (1/scale n) p) (keep : Retained D v t r p)
    (bp : ∀ i, 0<b i) (Hp : 0<H) (Hcap : H≤(1/scale n)/2)
    (cal : ∀ i, val (Z i)≤4*(n:ℝ)*b i) (length : ∀ i, ref (Z i)=H)
    (good : ∀ i, Good v r i p.stock (Z i))
    (far : ∀ s, ∃ i, (1/(scale n)^3000)*b i ≤ |p.amounts i (FineLayout.left s)-p.amounts i (FineLayout.right s)|)
    (zeroL : ∀ s, ∃ i, p.amounts i (FineLayout.left s)=0)
    (zeroR : ∀ s, ∃ i, p.amounts i (FineLayout.right s)=0)
    (input : FinePaid.Inputs v G B r t (1/scale n) (FineLayout.data D) (fun π bits => FineLayout.table π bits p.posted)
      (FineLayout.base p.posted) (FineMenu.gain p.posted FineLayout.left) (FineMenu.gain p.posted FineLayout.right)
      (arrangement D t G B r).money) :
    Dialogue.Checked v (fun result => ∃ out, result=some out ∧ Facts v D G B r t p b H out)
      (cost n) (run D G B r t p b Z H) := by
  let N := scale n
  have eqN : ((1000*n:ℕ):ℝ)=N := by simp [N,scale]
  have N0 : 0<N := by dsimp [N,scale]; linarith
  have N1 : 1≤N := by dsimp [N,scale]; linarith
  have localProbe := fineProbe_checked v p FineLayout.left FineLayout.right r (spare r) (1000*n) b Z H hk
    (by simp) bp Hp cal length good valid.2.invoices valid.2.ordered
    (fun i j => (valid.2.invoices i j).2.1 ▸ prefix_nonneg ..)
    (by rw [eqN]; exact far) zeroL zeroR valid.2.different (fun a => Hcap.trans (valid.2.spare a)) valid.2.ledger
  rw [eqN] at localProbe
  apply localProbe.bind
  intro w hw
  cases w with
  | some pair =>
    rcases pair with ⟨i,w⟩
    apply Dialogue.Checked.ret
    refine ⟨.witness i w,rfl,valid,keep,?_,?_,?_⟩
    · intro j z h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hw
    · intro _ _ _ h; cases h.1
    · intro h; cases h
  | none =>
    have pay := FinePaid.checked v G B r t (1/N) H (1/N^3000) _ _ _ _ _ _ input hk Hp
      (by linarith) (by positivity) ((div_le_one (by positivity)).mpr (one_le_pow₀ N1)) hw
    apply pay.bind (n:=0)
    rintro _ ⟨out,rfl,actual,retained,same,mark,hit⟩
    apply Dialogue.Checked.ret
    refine ⟨.paid out,rfl,actual,retained,?_,?_,?_⟩
    · intro _ _ h; cases h
    · intro i j edge tagged
      rw [same] at mark
      exact mark i j edge tagged.2.2
    · rw [same] at hit
      exact fun _ => hit

theorem stock (v : Fin n → Valuation) (D : ParkingData n) (G : Fin n → Fin n → Prop)
    (B : Equiv.Perm (Fin n)) (r : Fin n) (t : Bool) (p : Ledger n) (b : Fin n → ℝ) (H : ℝ)
    (out : Result n) (truth : Facts v D G B r t p b H out) (a : PrivateParent n) :
    (paper p out).stock a = D.stock (name t r a) := by
  have h := congrArg (fun z : Ledger n => z.stock a) truth.actual.1
  apply h.trans
  have eq : (layout D out).stock (name t r a)=D.stock (name t r a) := by
    cases out with
    | witness i pieces => rfl
    | paid out => exact congrArg D.stock (FineLayout.park_name ..)
  cases a <;> exact eq

end
end Cake.SingleLog.FineTrial
