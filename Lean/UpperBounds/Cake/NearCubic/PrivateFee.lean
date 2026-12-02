import Cake.NearCubic.Invoices
import Cake.NearCubic.Fine

/-! Section 4.5's two dyadic experiments on a labelled private interval.
Each output retains its *coordinate in the original private parent*, for
the invoice comparison and the cross-reads by other buyers. -/
namespace Cake.NearCubic.PrivateFee
open Physical Witness Pricing Fine Trial Invoices
noncomputable section
variable {P : Type} {n m : ℕ}

private theorem amounts {v : Fin n → Valuation} {C : P → List (Cell n)} {r i : Fin n} {a : Piece P}
    (good : Good v r i C a) : 0 ≤ ref a ∧ 0 ≤ val a := by
  refine ⟨?_,?_⟩
  · rw [ref,good.2.1.1,good.2.2.1]; exact sub_nonneg.mpr (prefix_mono _ _ good.1)
  · rw [val,good.2.1.2,good.2.2.2]; exact sub_nonneg.mpr (prefix_mono _ _ good.1)

private def side (heavy : Bool) (a b : Piece P) :=
  if (if heavy then val b ≤ val a else val a ≤ val b) then a else b

def halves (C : P → List (Cell n)) (r i : Fin n) (heavy : Bool) : ℕ → Piece P → Dialogue (Fin n) (Piece P)
  | 0,a => .ret a
  | m+1,a => (subcut C r i a (ref a/2)).bind fun halves' => halves C r i heavy m (side heavy halves'.1 halves'.2)

theorem halves_checked (v : Fin n → Valuation) (C : P → List (Cell n)) (r i : Fin n) (heavy : Bool)
    (m : ℕ) (a : Piece P) (ledger : ∀ s, Sound v (C s)) (good : Good v r i C a) :
    Dialogue.Checked v (fun x => Good v r i C x ∧ x.parent=a.parent ∧ ref x=ref a/2^m ∧
      (if heavy then val a/2^m ≤ val x else val x ≤ val a/2^m)) (2*m) (halves C r i heavy m a) := by
  induction m generalizing a with
  | zero => apply Dialogue.Checked.ret; refine ⟨good,rfl,by simp,?_⟩; cases heavy <;> simp
  | succ m ih =>
    rw [halves,show 2*(m+1)=2+2*m by omega]
    apply (subcut_checked v C r i a ledger good (by linarith [(amounts good).1]) (by linarith [(amounts good).1])).bind
    rintro ⟨l,h⟩ ⟨gl,gh,pl,ph,rl,refs,vs⟩
    have next : Good v r i C (side heavy l h) ∧ (side heavy l h).parent=a.parent ∧ ref (side heavy l h)=ref a/2 ∧
        (if heavy then val a/2 ≤ val (side heavy l h) else val (side heavy l h) ≤ val a/2) := by
      cases heavy <;> simp only [side,Bool.false_eq_true,if_false,if_true] <;> split_ifs
      · exact ⟨gl,pl,rl,by linarith⟩
      · exact ⟨gh,ph,by linarith,by linarith⟩
      · exact ⟨gl,pl,rl,by linarith⟩
      · exact ⟨gh,ph,by linarith,by linarith⟩
    apply (ih _ next.1).post
    rintro x ⟨gx,px,rx,ineq⟩
    have div (z : ℝ) : z/2/2^m = z/2^(m+1) := by rw [pow_succ]; ring
    refine ⟨gx,px.trans next.2.1,by rw [rx,next.2.2.1,div],?_⟩
    have s := next.2.2.2
    cases heavy <;> dsimp at s ineq ⊢
    · rw [← div]; exact ineq.trans (div_le_div_of_nonneg_right s (by positivity))
    · rw [← div]; exact (div_le_div_of_nonneg_right s (by positivity)).trans ineq

/-- Record the calibrated anchor as a private coupon, preserving the
original chart coordinate from the threshold race. -/
def templateCoupon (s : P) (z : ℝ) (refValue buyerValue : ℝ) : Piece P := ⟨s,origin,⟨z,refValue,buyerValue⟩⟩

def light (C : P → List (Cell n)) (r i : Fin n) (N c : ℕ) (Z : Piece P) (target : ℝ) :=
  (halves C r i false (Nat.log 2 (N^c)) Z).bind fun y => (subcut C r i y target).bind fun lr => .ret lr.1

theorem light_checked (v : Fin n → Valuation) (C : P → List (Cell n)) (r i : Fin n) (N c : ℕ) (N1 : 1 ≤ N)
    (Z : Piece P) (target : ℝ) (ledger : ∀ s, Sound v (C s)) (good : Good v r i C Z) (rp : 0<ref Z)
    (t0 : 0 ≤ target) (cap : target ≤ ref Z/(N:ℝ)^c) :
    Dialogue.Checked v (fun x => Good v r i C x ∧ x.parent=Z.parent ∧ ref x = target ∧ val x ≤ 2*val Z/(N:ℝ)^c)
      (2*(Nat.log 2 (N^c))+2) (light C r i N c Z target) := by
  apply (halves_checked v C r i false _ Z ledger good).bind
  rintro y ⟨gy,py,ry,vy⟩
  have scale := dyadic_scales (c:=c) N1 rp (amounts good).2
  apply (subcut_checked v C r i y ledger gy t0 (cap.trans (scale.1.trans_eq ry.symm))).bind (n:=0)
  rintro ⟨X,R⟩ ⟨gx,gr,px,_,rx,_,sum⟩; apply Dialogue.Checked.ret
  refine ⟨gx,px.trans py,rx,?_⟩
  dsimp at vy scale; linarith [(amounts gr).2,scale.2.2.2]

theorem heavy_checked (v : Fin n → Valuation) (C : P → List (Cell n)) (r i : Fin n) (N c : ℕ) (N1 : 1 ≤ N)
    (Z : Piece P) (ledger : ∀ s, Sound v (C s)) (good : Good v r i C Z) (rp : 0<ref Z) :
    let m := Nat.log 2 (N^c)+2
    Dialogue.Checked v (fun x => Good v r i C x ∧ x.parent=Z.parent ∧ ref Z/(4*(N:ℝ)^c) ≤ ref x ∧
      ref x ≤ ref Z/(2*(N:ℝ)^c) ∧ val Z/(4*(N:ℝ)^c) ≤ val x) (2*m) (halves C r i true m Z) := by
  apply (halves_checked v C r i true _ Z ledger good).post
  rintro x ⟨gx,px,rx,vx⟩
  let m := Nat.log 2 (N^c)
  have scale := dyadic_scales (c:=c) N1 rp (amounts good).2
  have eq (u : ℝ) : u/2^(m+2)=u/2^m/4 := by rw [pow_add]; ring
  rw [eq] at rx; change val Z/2^(m+2) ≤ val x at vx; rw [eq] at vx
  have d4 (x : ℝ) : x/(4*(N:ℝ)^c)=(x/(N:ℝ)^c)/4 := by ring
  have d2 (x : ℝ) : x/(2*(N:ℝ)^c)=(2*x/(N:ℝ)^c)/4 := by ring
  refine ⟨gx,px,?_,?_,?_⟩
  · rw [d4,rx]; exact div_le_div_of_nonneg_right scale.1 (by norm_num)
  · rw [d2,rx]; exact div_le_div_of_nonneg_right scale.2.1 (by norm_num)
  · rw [d4]; exact (div_le_div_of_nonneg_right scale.2.2.1 (by norm_num)).trans vx

/-- Join two actual template marks into one unsigned interval; their order
is the physical chart order and common endpoints can have zero reference
but positive buyer value. -/
def between (s : P) (A B : Point) : Piece P := if A.position ≤ B.position then ⟨s,A,B⟩ else ⟨s,B,A⟩

theorem between_spec (v : Fin n → Valuation) (C : P → List (Cell n)) (r i : Fin n) (s : P) (A B : Point)
    (ga : A.correct v r i (C s)) (gb : B.correct v r i (C s)) :
    Good v r i C (between s A B) ∧ ref (between s A B)=|B.reference-A.reference| ∧
    val (between s A B)=|B.buyer-A.buyer| := by
  unfold between
  split_ifs with order
  · refine ⟨⟨order,ga,gb⟩,?_,?_⟩
    · dsimp [ref]; exact (abs_of_nonneg (by rw [ga.1,gb.1]; exact sub_nonneg.mpr (prefix_mono _ _ order))).symm
    · dsimp [val]; exact (abs_of_nonneg (by rw [ga.2,gb.2]; exact sub_nonneg.mpr (prefix_mono _ _ order))).symm
  · have rev := (lt_of_not_ge order).le
    refine ⟨⟨rev,gb,ga⟩,?_,?_⟩
    · have cmp := prefix_mono (v r) (C s) rev; dsimp [ref]; rw [abs_of_nonpos (by linarith [ga.1,gb.1])]; ring
    · have cmp := prefix_mono (v i) (C s) rev; dsimp [val]; rw [abs_of_nonpos (by linarith [ga.2,gb.2])]; ring

end
end Cake.NearCubic.PrivateFee
