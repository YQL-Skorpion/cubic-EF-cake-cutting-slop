import Cake.SingleLog.TrialBackSurvey
import Cake.SingleLog.TrialBackFunding
import Cake.SingleLog.TrialBackPayment

/-! The ordinary back end from two actual, audited payments. Cross-read the
witness list, test measurements against the original and provisional banks,
and make a funded exchange only after the withdrawal has identified which
trial must be kept. All three decisions use public ledgers and query replies. -/
namespace Cake.SingleLog.TrialBack
open Cake.NearCubic Physical Witness Invoices CrossRead TrialList TrialAudit FundedTrial
open Cake.SingleLog.OrdinaryExchange Classical
noncomputable section
variable {n m : ℕ} [NeZero n]

abbrev Readings (n : ℕ) := Fin (size n) → Fin n → ℝ

inductive Decision (n : ℕ) where
  | original (buyer : Fin n) (piece : OriginalPiece n)
  | small
  | funded (s : Result n (size n)) (out : Transfer n (PrivateParent n))
  | invalid

def afterRead (p : Bool → Paid n m) (s : Audited n) (W : Fin n → Stock n) (r home : Fin n)
    (c : Fin n → ℝ) (N d t : ℝ) (z : Readings n) : Dialogue (Fin n) (Decision n) :=
  if big : ∃ i, d < D z i then
    let i := big.choose
    let w := booked s (winner z i)
    (originalPiece (p w.trial).stock w r i d).bind fun out => .ret (.original i out)
  else if ∃ i, t*c i < D z i then
    (finance W home c (booked s) z t N).bind fun financed =>
      match financed with
      | none => .ret .invalid
      | some f =>
        let pair := booked s f.witness
        (exchange (p pair.trial).stock pair.left pair.right).bind fun out => .ret (.funded f out)
  else .ret .small

def inspect (p : Bool → Paid n m) (s : Audited n) (W : Fin n → Stock n) (r home : Fin n)
    (c : Fin n → ℝ) (N d t : ℝ) : Dialogue (Fin n) (Readings n × Decision n) :=
  (TrialList.run p s).bind fun z =>
    (afterRead p s W r home c N d t z).bind fun next => .ret (z,next)

def DecisionSpec (v : Fin n → Valuation) (p : Bool → Paid n m) (s : Audited n) (W : Fin n → Stock n)
    (r home : Fin n) (G : Fin n → Fin n → Prop) (c b : Fin n → ℝ) (N d t e : ℝ)
    (owner : Bool → PrivateParent n → Fin n) (z : Readings n) : Decision n → Prop
  | .invalid => False
  | .small => ∀ i, D z i≤d ∧ D z i≤t*c i
  | .original i out =>
    let pair := booked s (winner z i)
    d < D z i ∧ OriginalSpec v (p pair.trial).stock pair r i d out
  | .funded f out =>
    let pair := booked s f.witness
    let O := (p f.retained).assignment
    let src := (p pair.trial).stock
    Financed v W (booked s) z c b r home (fun a => (p a).values) (fun a => (p a).assignment) G t N e f ∧
    Transferred v src r (observer s f.witness) pair.left pair.right out ∧
    Finish v (fun i j => (p f.retained).values i (O j)) (fun i j => total i (W (O j)))
      (fun i j => total i (f.crop (O j)).left) c (Deposit c f) f.pivot (O.symm home)
      (fun i j => G i (O j)) (owner f.retained) src pair out N t

theorem inspection_cost (n : ℕ) (two : 2≤n) :
    size n*(n*4)+(((n+n)+n*(n+n))+4*n) ≤ 25*n^2 := by
  letI : NeZero n := ⟨by omega⟩
  rw [TrialList.length]
  nlinarith [Nat.mul_le_mul_left n two]

/-- Every branch has a quadratic query bound after the audits. The first
alternative exhibits one physical subpiece, and the third returns the
actual opposite-trial matching, withdrawal, and transferred parents. -/
theorem inspect_checked (v : Fin n → Valuation) (p : Bool → Paid n m) (s : Audited n)
    (W : Fin n → Stock n) (r home : Fin n) (G : Fin n → Fin n → Prop)
    (mark : Bool → Fin n → Fin n → Prop) (c b : Fin n → ℝ) {N d t e q : ℝ}
    (owner : Bool → PrivateParent n → Fin n) (onto : ∀ a, Function.Surjective (owner a))
    (audit : TestSpec v p r G mark s b N q)
    (sound : ∀ a j, Sound v ((p a).stock j)) (wSound : ∀ j, Sound v (W j))
    (feasible : ∀ a i, G i ((p a).assignment i))
    (hk : 2≤(n:ℝ)) (hn : N=1000*(n:ℝ)) (tp : 0<t) (tm : t≤1/N^1200)
    (ep : 0≤e) (em : e≤t/N^16) (b0 : ∀ i, 0≤b i) (bC : ∀ i, b i≤c i)
    (floor : ∀ i j, N^600*d ≤ total i (W j))
    (width : ∀ i j l, |total i (W j)-total i (W l)|≤e*b i)
    (privateWidth : ∀ a i j l, |total i ((p a).stock j)-total i ((p a).stock l)|≤e*b i) :
    Dialogue.Checked v (fun result =>
      let z := result.1
      (∀ a i, z a i = amount (v i) (p (booked s a).trial).stock (booked s a).left -
          amount (v i) (p (booked s a).trial).stock (booked s a).right) ∧
      (∀ a i j, G i j → (p a).values i j ≤ (p a).values i ((p a).assignment i)+8*N*D z i) ∧
      ((∃ i, (q/N^35)*b i < D z i) ∨ (∀ a, s.first a=none) ∧ ∀ a i j, G i j → mark a i j →
        (q/N^23)*b i ≤ (p a).values i ((p a).assignment i)-(p a).values i j) ∧
      DecisionSpec v p s W r home G c b N d t e owner z result.2)
      (size n*(n*4)+(((n+n)+n*(n+n))+4*n)) (inspect p s W r home c N d t) := by
  have Npos : 0<N := by linarith
  apply (run_checked v p r G mark s b Npos sound audit).bind
  rintro z ⟨measured,ref0,shortfall,fees⟩
  apply Dialogue.Checked.bind (n:=0) (p:=DecisionSpec v p s W r home G c b N d t e owner z)
  · unfold afterRead
    split
    next big =>
      let i := big.choose
      let a := winner z i
      let pair := booked s a
      have good := booked_good v p r G mark s b audit a
      have same : amount (v r) (p pair.trial).stock pair.left =
          amount (v r) (p pair.trial).stock pair.right := by
        have eq := measured a r; rw [(ref0 a).1] at eq; linarith
      have wide : d < |amount (v i) (p pair.trial).stock pair.left -
          amount (v i) (p pair.trial).stock pair.right| := by
        rw [←measured a i]; exact big.choose_spec
      have test := original_checked v _ pair r i d (sound _) good.1.1 good.2.1.1 same wide
      apply (test.bind (n:=0) (fun out => Dialogue.ret (Decision.original i out))
        (p':=DecisionSpec v p s W r home G c b N d t e owner z) (fun _ ok => .ret ⟨big.choose_spec,ok⟩)).larger
      exact Nat.le_add_left _ _
    next small =>
      split
      next need =>
        have fits (i j) : N^600*D z i ≤ total i (W j) :=
          (mul_le_mul_of_nonneg_left (le_of_not_gt (fun h => small ⟨i,h⟩)) (by positivity)).trans (floor i j)
        apply (finance_checked v W r home c b (booked s) z (fun a => (p a).values)
          (fun a => (p a).assignment) G hk hn tp tm ep em b0 bC wSound need fits
          (fun a => (ref0 a).1) width shortfall).bind
        rintro _ ⟨f,rfl,fin⟩
        let pair := booked s f.witness
        obtain ⟨ga,gb,apart,eq⟩ := booked_good v p r G mark s b audit f.witness
        have check := finish_checked v W r home c b (booked s) z (fun a => (p a).values)
          (fun a => (p a).assignment) G f fin hk hn tp tm ep em b0 bC (feasible _)
          (owner f.retained) (onto _) (p pair.trial).stock (sound _) (observer s f.witness)
          ga gb apart eq (measured _) (privateWidth _)
        exact check.bind (n:=0) _ (fun _ ok => .ret ⟨fin,ok⟩)
      next no =>
        exact .ret (fun i => ⟨le_of_not_gt (fun h => small ⟨i,h⟩),le_of_not_gt (fun h => no ⟨i,h⟩)⟩)
  · exact fun _ h => .ret ⟨measured,shortfall,fees,h⟩

end
end Cake.SingleLog.TrialBack
