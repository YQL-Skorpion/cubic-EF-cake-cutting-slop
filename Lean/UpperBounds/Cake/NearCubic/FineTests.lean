import Cake.NearCubic.PrivateFee
import Cake.NearCubic.Shortfalls

/-! The physical small-distance and failed-fee tests (Section 4.5).
Both procedures output pieces of named private parents and the actual
quantitative trigger for the two-trial financing procedure. -/
namespace Cake.NearCubic.FineTests
open Physical Witness Pricing Trial Invoices PrivateFee
noncomputable section
variable {P : Type} [DecidableEq P] {n m : ℕ}

/-- Put a reference-matched pair in distinct parents, losing at most half
its observed discrepancy. -/
def apart (C : P → List (Cell n)) (r i : Fin n) (other : P → P) (X Y : Piece P) :=
  if X.parent≠Y.parent then Dialogue.ret (X,Y) else
    (sparePrefix C r i (other X.parent) (ref X)).bind fun z =>
      if |val X-val z| < |val Y-val z| then .ret (Y,z) else .ret (X,z)

theorem apart_checked (v : Fin n → Valuation) (C : P → List (Cell n)) (r i : Fin n) (other : P → P)
    (X Y : Piece P) (gx : Good v r i C X) (gy : Good v r i C Y) (eq : ref X=ref Y)
    (different : ∀ p, p≠other p) (fits : ref X ≤ total r (C (other X.parent)))
    (ledger : ∀ j, Sound v (C j)) :
    Dialogue.Checked v (fun p => Good v r i C p.1 ∧ Good v r i C p.2 ∧
      p.1.parent≠p.2.parent ∧ ref p.1=ref p.2 ∧ |val X-val Y|/2 ≤ |val p.1-val p.2|) 2 (apart C r i other X Y) := by
  rw [apart]; split_ifs with ne
  · apply Dialogue.Checked.ret; exact ⟨gx,gy,ne,eq,by linarith [abs_nonneg (val X-val Y)]⟩
  · have low : 0 ≤ ref X := by rw [ref,gx.2.1.1,gx.2.2.1]; exact sub_nonneg.mpr (prefix_mono _ _ gx.1)
    apply (sparePrefix_checked v C r i (other X.parent) (ledger _) low fits).bind (n:=0)
    rintro Z ⟨gz,par,rz⟩
    have triangle : |val X-val Y| ≤ |val X-val Z|+|val Y-val Z| := calc
      _ = |(val X-val Z)-(val Y-val Z)| := by ring_nf
      _ ≤ _ := abs_sub ..
    split_ifs with pick <;> apply Dialogue.Checked.ret
    · exact ⟨gy,gz,by rw [par,←not_ne_iff.mp ne]; exact different _,eq.symm.trans rz.symm,by linarith⟩
    · exact ⟨gx,gz,by rw [par]; exact different _,rz.symm,by linarith⟩

/-- Execute the small nominal-distance test: some actual pair was far in
buyer value, but the reference distance of its two marks was small. -/
def small (C : P → List (Cell n)) (r i : Fin n) (other : P → P) (N : ℕ) (Z X : Piece P) :=
  (light C r i N 3006 Z (ref X)).bind (fun y => apart C r i other X y)

theorem small_checked (v : Fin n → Valuation) (C : P → List (Cell n)) (r i : Fin n) (other : P → P)
    (N : ℕ) {k b : ℝ} (hk : 2≤k) (hn : (N:ℝ)=1000*k) (bp : 0<b) (Z X : Piece P)
    (gz : Good v r i C Z) (gx : Good v r i C X) (H : 0<ref Z) (cal : val Z ≤ 4*k*b)
    (far : (1/(N:ℝ)^3000)*b ≤ val X) (tiny : ref X ≤ (1/(N:ℝ)^3000)*ref Z/(N:ℝ)^6)
    (different : ∀ p, p≠other p) (fits : ref X ≤ total r (C (other X.parent)))
    (ledger : ∀ j, Sound v (C j)) :
    let q := 1/(N:ℝ)^3000
    Dialogue.Checked v (fun p => Good v r i C p.1 ∧ Good v r i C p.2 ∧ p.1.parent≠p.2.parent ∧ ref p.1=ref p.2 ∧
      (q/(N:ℝ)^35)*b < |val p.1-val p.2|) ((2*Nat.log 2 (N^3006)+2)+2) (small C r i other N Z X) := by
  let q := 1/(N:ℝ)^3000
  have np : 0<(N:ℝ) := by linarith
  have n1 : 1 ≤ N := by exact_mod_cast (show (1:ℝ) ≤ N by linarith)
  have qpos : 0<q := by dsimp [q]; positivity
  have low : 0 ≤ ref X := by rw [ref,gx.2.1.1,gx.2.2.1]; exact sub_nonneg.mpr (prefix_mono _ _ gx.1)
  have eq (u : ℝ) : q*u/(N:ℝ)^6=u/(N:ℝ)^3006 := by dsimp [q]; ring
  apply (light_checked v C r i N 3006 n1 Z (ref X) ledger gz H low (tiny.trans_eq (eq _))).bind
  rintro Y ⟨gy,_,ry,vy⟩
  apply (apart_checked v C r i other X Y gx gy ry.symm different fits ledger).post
  rintro ⟨a,b'⟩ ⟨ga,gb,ne,refs,hit⟩
  have bound : val Y ≤ 8*k*q*b/(N:ℝ)^6 := calc
    _ ≤ 2*val Z/(N:ℝ)^3006 := vy
    _ ≤ 2*(4*k*b)/(N:ℝ)^3006 := by gcongr
    _ = _ := by dsimp [q]; ring
  exact ⟨ga,gb,ne,refs,Fine.failed_trial_threshold hk hn bp qpos (Or.inl ⟨val X,val Y,far,bound,hit⟩)⟩

/-- In a failed comparison, use a heavy dyadic fee in the calibrated
private template, and immediately pass the recorded interval to the real
invoice-alignment experiment. -/
def failedFee (M : Menu n m) (r i own alt : Fin n) (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice)
    (cuts : CutTable n) (temp : List (Cell n)) (parents : Fin n → List (Cell n)) (other : PrivateParent n → PrivateParent n)
    (N : ℕ) (Z : Piece (PrivateParent n)) :=
  (PrivateFee.halves (charts temp parents) r i true (Nat.log 2 (N^3020)+2) Z).bind fun fee =>
    localize M r i own alt x tab cuts temp parents other [fee]

theorem failedFee_checked (v : Fin n → Valuation) (M : Menu n m) (r i own alt : Fin n)
    (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice) (cuts : CutTable n) (p : Fin n → ℝ)
    (temp : List (Cell n)) (parents : Fin n → List (Cell n)) (other : PrivateParent n → PrivateParent n)
    (Z : Piece (PrivateParent n)) (d : Fin n → ℝ) (fixed : Fin n → Fin n → ℝ)
    {cap rowUnit b : ℝ} (N : ℕ) (hk : 2 ≤ (n:ℝ)) (hn : (N:ℝ)=1000*(n:ℝ)) (bp : 0<b)
    (gz : Good v r i (charts temp parents) Z) (H : 0<ref Z) (cal : b ≤ val Z) (Hcap : ref Z ≤ cap)
    (different : ∀ s, s≠other s) (ledger : ∀ s, Sound v (charts temp parents s))
    (spare : ∀ s, cap ≤ total r (charts temp parents (other s))) (inv : ∀ j, RealInvoice v i r temp (x i j) (tab i j))
    (cut : ∀ j, spec v r (flow p (j.val+1)) (parents j) (cuts j))
    (raw : ∀ j, fixed i j=rowUnit-d j-listMass (x i) (M.debits i j)) (unclip : x i (M.offset i own)=d own)
    (clip : x i (M.offset i alt) ≤ d alt) (marked : (1/(N:ℝ)^3000)*ref Z/(N:ℝ)^20 ≤ (-M.cost tab i own+p own)-(-M.cost tab i alt+p alt))
    (failed : actualTable fixed cuts i own-actualTable fixed cuts i alt < ((1/(N:ℝ)^3000)/(N:ℝ)^23)*b)
    (amounts : ∀ j, (tab i j).price ≤ cap) (flows : ∀ j : Fin n, flow p (j.val+1) ≤ cap)
    (count : ∀ j, (M.debits i j).length ≤ N) :
    let C := charts temp parents; let q := 1/(N:ℝ)^3000
    Dialogue.Checked v (fun out => ∃ a b' : Piece (PrivateParent n), out=some (a,b') ∧ Good v r i C a ∧ Good v r i C b' ∧
      a.parent≠b'.parent ∧ ref a=ref b' ∧ (q/(N:ℝ)^35)*b < |val a-val b'|)
      (2*(Nat.log 2 (N^3020)+2)+(4*N+16)) (failedFee M r i own alt x tab cuts temp parents other N Z) := by
  let q := 1/(N:ℝ)^3000
  let gap := actualTable fixed cuts i own-actualTable fixed cuts i alt
  have N0 : 0<(N:ℝ) := by linarith
  have N1 : 1 ≤ N := by exact_mod_cast (show (1:ℝ)≤N by linarith)
  have qp : 0<q := by dsimp [q]; positivity
  have eq (y : ℝ) : q*y/(N:ℝ)^20=y/(N:ℝ)^3020 := by dsimp [q]; ring
  apply (heavy_checked v (charts temp parents) r i N 3020 N1 Z ledger gz H).bind
  rintro fee ⟨gf,pf,_,upper,value⟩
  have cheap : ref fee ≤ ref Z/(N:ℝ)^3020 := upper.trans (by
    apply div_le_div_of_nonneg_left H.le (by positivity); nlinarith [show 0<(N:ℝ)^3020 by positivity])
  have width : q*b/(4*(N:ℝ)^20) ≤ val fee := calc
    _ = b/(4*(N:ℝ)^3020) := by dsimp [q]; ring
    _ ≤ _ := (div_le_div_of_nonneg_right cal (by positivity)).trans value
  have wins := Fine.failed_trial_threshold hk hn bp qp (D:=(val fee-gap)/(8*N))
    (Or.inr ⟨val fee,gap,width,failed,le_rfl⟩)
  have ex : 0<val fee-gap := by
    have gain := (show 0<(q/(N:ℝ)^35)*b by positivity).trans wins
    simpa using (lt_div_iff₀ (show 0<8*(N:ℝ) by positivity)).mp gain
  have fcap : ref fee ≤ cap := cheap.trans ((div_le_self H.le (one_le_pow₀ (show 1≤(N:ℝ) by exact_mod_cast N1) (n:=3020))).trans Hcap)
  have locate := localize_checked (N:=(N:ℝ)) v M r i own alt x tab cuts p temp parents other [fee] d fixed
    (H.le.trans Hcap) (by linarith) ex different ledger spare inv cut raw unclip clip
    (by simp [listMass,gap]) (by simp only [listMass,add_zero]; rw [←eq] at cheap; exact cheap.trans marked)
    amounts flows (by intro x hx; simp only [List.mem_singleton] at hx; subst x; exact ⟨gf,fcap⟩) (by simp)
    (fun j => by exact_mod_cast count j)
  apply locate.larger (k:=4*N+16) (by
    simp only [leftList,rightList,charges,List.length_cons,List.length_map,List.length_append,List.length_nil]
    have := count own; have := count alt; omega) |>.post
  rintro _ ⟨A,B,rfl,ga,gb,ne,refs,w⟩; exact ⟨A,B,rfl,ga,gb,ne,refs,wins.trans_le w⟩

end
end Cake.NearCubic.FineTests
