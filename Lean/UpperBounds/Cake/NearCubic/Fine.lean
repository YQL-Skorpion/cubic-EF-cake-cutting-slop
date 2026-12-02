import Cake.NearCubic.PhysicalCut
import Cake.NearCubic.Forcing
import Cake.NearCubic.Pricing
import Mathlib.Data.Nat.Log

/-! The physical template, dyadic fee search, and final actual-table price
checks in Sections 4.4--4.5. -/
namespace Cake.NearCubic.Fine
open scoped BigOperators
open Cake.IntervalRW Cake.NearCubic.Physical Cake.NearCubic.Matching
noncomputable section

/-- A path of chart cuts selects a single consecutive interval in the saved
chart order, regardless of how many physical components make up the chart. -/
inductive Nested : Chart → Chart → Prop where
  | same (C) : Nested C C
  | left {C P L R} : Nested C P → Split P L R → Nested C L
  | right {C P L R} : Nested C P → Split P L R → Nested C R

theorem Nested.trans {C D E : Chart} (h : Nested C D) (t : Nested D E) : Nested C E := by
  induction t with
  | same => exact h
  | left _ cut ih => exact .left ih cut
  | right _ cut ih => exact .right ih cut

private def sel (heavy : Bool) (A B : List (Cell 2)) :=
  if (if heavy then total 1 B ≤ total 1 A else total 1 A ≤ total 1 B) then A else B

/-- The only two observers queried are the reference (0) and the marked
buyer (1). All choices, including ties, are functions of their readings. -/
def halves (heavy : Bool) : ℕ → List (Cell 2) → Dialogue (Fin 2) (List (Cell 2))
  | 0, C => .ret C
  | m+1, C => (split 0 (total 0 C/2) C).bind (fun lr => halves heavy m (sel heavy lr.1 lr.2))

private theorem monoPost {ι X : Type*} {v : ι → Valuation} {P Q : X → Prop} {m : ℕ}
    {D : Dialogue ι X} (checked : Dialogue.Checked v P m D) (f : ∀ x, P x → Q x) :
    Dialogue.Checked v Q m D := by
  induction checked with
  | ret hx => exact .ret (f _ hx)
  | ask _ ih => exact .ask ih

private theorem total_nonnegative {n : ℕ} (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (h : Sound v C) : 0 ≤ total i C := by
  refine List.sum_nonneg (fun z hz => ?_)
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
  rw [h c hc i]; exact (v i).mass_nonneg ..

def HalfResult (v : Fin 2 → Valuation) (heavy : Bool) (m : ℕ) (C X : List (Cell 2)) :=
  Sound v X ∧ Nested (C.map Cell.interval) (X.map Cell.interval) ∧
  total 0 X = total 0 C/2^m ∧
  (if heavy then total 1 C/2^m ≤ total 1 X else total 1 X ≤ total 1 C/2^m)

/-- Exactly three ordinary queries per bisection suffice even for arbitrary
legal choices on reference plateaus. The retained interval is nested, and
has the requested relative lower or upper bound for the second observer. -/
theorem halves_checked (v : Fin 2 → Valuation) (heavy : Bool) (m : ℕ) (C : List (Cell 2))
    (ledger : Sound v C) : Dialogue.Checked v (HalfResult v heavy m C) (3*m) (halves heavy m C) := by
  induction m generalizing C with
  | zero =>
    apply Dialogue.Checked.ret
    refine ⟨ledger,.same _,by simp,?_⟩; cases heavy <;> simp
  | succ m ih =>
    have nn := total_nonnegative v 0 C ledger
    have checked := split_checked v 0 (total 0 C/2) C ledger (by linarith) (by linarith)
    rw [halves,show 3*(m+1)=3+3*m by omega]
    apply checked.bind
    rintro ⟨A,B⟩ ⟨sA,sB,parts,half,cons⟩
    have hB : total 0 B=total 0 C/2 := by linarith [cons 0]
    have ma := cons 1
    have F : Sound v (sel heavy A B) ∧ Nested (C.map Cell.interval) ((sel heavy A B).map Cell.interval) ∧
        total 0 (sel heavy A B)=total 0 C/2 ∧
        (if heavy then total 1 C/2 ≤ total 1 (sel heavy A B) else total 1 (sel heavy A B) ≤ total 1 C/2) := by
      cases heavy <;> dsimp [sel] <;> split_ifs
      · exact ⟨sA,.left (.same _) parts,half,by linarith⟩
      · exact ⟨sB,.right (.same _) parts,hB,by linarith⟩
      · exact ⟨sA,.left (.same _) parts,half,by linarith⟩
      · exact ⟨sB,.right (.same _) parts,hB,by linarith⟩
    apply monoPost (ih _ F.1)
    rintro R ⟨ok,nested,ref,obs⟩
    refine ⟨ok,F.2.1.trans nested,?_,?_⟩
    · rw [ref,F.2.2.1,pow_succ]; ring
    · have expn (x : ℝ) : x/2/2^m=x/2^(m+1) := by rw [pow_succ]; ring
      have step := F.2.2.2
      cases heavy <;> dsimp at obs step ⊢
      · have x := div_le_div_of_nonneg_right step (show (0:ℝ) ≤ 2^m by positivity)
        rw [← expn]; exact obs.trans x
      · have x := div_le_div_of_nonneg_right step (show (0:ℝ) ≤ 2^m by positivity)
        rw [← expn]; exact x.trans obs

/-- Renumber the two observers as any two actual buyers, without changing
the query count; equality of the names is permitted. -/
private def queryNames {ι κ : Type*} (f : ι → κ) : Query ι → Query κ
  | .eval i x y h => .eval (f i) x y h
  | .cut i x a => .cut (f i) x a

def names {ι κ X : Type*} (f : ι → κ) : Dialogue ι X → Dialogue κ X
  | .ret x => .ret x
  | .ask q next => .ask (queryNames f q) (fun r => names f (next r))

theorem names_checked {ι κ X : Type*} (f : ι → κ) (v : κ → Valuation) (P : X → Prop)
    (d : Dialogue ι X) (m : ℕ) (check : Dialogue.Checked (v ∘ f) P m d) :
    Dialogue.Checked v P m (names f d) := by
  induction check with
  | ret hx => exact .ret hx
  | @ask m q next legal ih =>
    apply Dialogue.Checked.ask
    intro r hr
    apply ih r
    cases q with
    | eval i x y ord => cases hr; exact .eval ..
    | cut i x a =>
      cases hr with
      | cut i x a y within amount => exact .cut _ _ _ _ within amount
      | failed i x a tooLarge => exact .failed _ _ _ tooLarge

/-- The number of reference bisections needed to localize a polynomial
fraction of any reference interval, even one of arbitrarily small mass. -/
theorem dyadic_depth (N c : ℕ) (n : 1 ≤ N) :
    let m := Nat.log 2 (N^c)
    2^m ≤ N^c ∧ N^c < 2*2^m ∧ m ≤ c*(Nat.log 2 N+1) := by
  refine ⟨Nat.pow_log_le_self _ (by positivity),?_,?_⟩
  · simpa [pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) (N^c)
  · have step := Nat.lt_pow_succ_log_self (by decide : 1<2) N
    have bigger : N^c ≤ 2^(c*(Nat.log 2 N+1)) := by rw [Nat.mul_comm,pow_mul]; gcongr
    calc
      _ ≤ Nat.log 2 (2^(c*(Nat.log 2 N+1))) := Nat.log_mono_right bigger
      _ = _ := Nat.log_pow (by decide : 1<2) _

/-- (P7). This is the no-disagreement conclusion in units of the temporary
bank C, for both private templates at once. Every individual chart is
compared with its own equality witness, which may vary by chart. -/
theorem calibration {α : Type*} [Fintype α] (b : α → ℝ) (Z : Bool → α → ℝ)
    (Q : Bool → α → α → ℝ) {N : ℝ} (hk : 2 ≤ (Fintype.card α : ℝ))
    (hn : N=1000*(Fintype.card α : ℝ)) (b0 : ∀ i, 0 ≤ b i) (latest : ∀ t i, b i ≤ Z t i)
    (anchor : ∀ t, ∃ i, Z t i=b i) (matched : ∀ t j, ∃ i, Q t j i=Z t i)
    (hb : ∀ i j, |b i-b j| ≤ 1/N^30) (hz : ∀ t i j, |Z t i-Z t j| ≤ 1/N^30)
    (hq : ∀ t s i j, |Q t s i-Q t s j| ≤ 1/N^30)
    (totalC : ∀ i, b i+(∑ j, Q false j i)+(∑ j, Q true j i)=1)
    (hZ : ∀ t i, Z t i ≤ 1) :
    ∀ i, 0 < b i ∧ 1 ≤ 4*(Fintype.card α : ℝ)*b i ∧ ∀ t, b i ≤ Z t i ∧ Z t i ≤ 1 := by
  let k : ℝ := Fintype.card α
  let δ := 1/N^30
  have k2 : 2 ≤ k := hk
  have kp : 0 < k := by linarith
  have np : 1 ≤ N := by linarith
  have nN : N ≤ N^30 := by simpa using pow_le_pow_right₀ np (show 1 ≤ 30 by decide)
  have kd : k*δ ≤ 1/100 := by dsimp [δ]; rw [mul_div_assoc']; apply (div_le_iff₀ (by positivity)).mpr; change N=1000*k at hn; nlinarith
  have all (t : Bool) (j i : α) : Q t j i ≤ b i+3*δ := by
    obtain ⟨u,hu⟩ := matched t j
    obtain ⟨w,hw⟩ := anchor t
    have p := (abs_le.mp (hq t j i u)).2
    have q := (abs_le.mp (hz t u w)).2
    have r := (abs_le.mp (hb w i)).2
    dsimp [δ]; linarith
  intro i
  have sums (t : Bool) : (∑ j, Q t j i) ≤ k*(b i+3*δ) := by
    calc
      _ ≤ ∑ _j : α, (b i+3*δ) := Finset.sum_le_sum (fun j _ => all t j i)
      _ = _ := by simp [k,mul_add]
  have raw := totalC i
  have floor : 1 ≤ 4*k*b i := by
    by_contra! bad
    have bsmall : b i ≤ k*b i/2 := by nlinarith [mul_le_mul_of_nonneg_right k2 (b0 i)]
    nlinarith only [sums false,sums true,raw,kd,bad,bsmall]
  exact ⟨by by_contra! nb; nlinarith [mul_nonpos_of_nonneg_of_nonpos kp.le nb],floor,fun t => ⟨latest t i,hZ t i⟩⟩

/-- A dyadic search in a calibrated template of reference mass H. This
bound chooses its depth using only an integer input, not the unknown ratio
of two buyers' densities. -/
theorem dyadic_scales {N c : ℕ} (n : 1 ≤ N) {H z : ℝ} (H0 : 0 < H) (z0 : 0 ≤ z) :
    let m := Nat.log 2 (N^c)
    H/(N:ℝ)^c ≤ H/2^m ∧ H/2^m ≤ 2*H/(N:ℝ)^c ∧
    z/(N:ℝ)^c ≤ z/2^m ∧ z/2^m ≤ 2*z/(N:ℝ)^c := by
  dsimp only
  obtain ⟨l,r,_⟩ := dyadic_depth N c n
  let m := Nat.log 2 (N^c)
  have L : (2:ℝ)^m ≤ (N:ℝ)^c := by exact_mod_cast l
  have R : (N:ℝ)^c ≤ 2*(2:ℝ)^m := by exact_mod_cast r.le
  have N0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have bounds (x : ℝ) (hx : 0 ≤ x) : x/(N:ℝ)^c ≤ x/2^m ∧ x/2^m ≤ 2*x/(N:ℝ)^c := by
    refine ⟨div_le_div_of_nonneg_left hx (by positivity) L,?_⟩
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right R hx]
  exact ⟨(bounds H H0.le).1,(bounds H H0.le).2,(bounds z z0).1,(bounds z z0).2⟩

/-- A marked raw edge that is already worse than the baseline by h must
lose at least h-kE in the forced assignment problem. This uses the same
baseline in all rows, including rows unrelated to the marked edge. -/
theorem raw_margin_forces {α : Type*} [Fintype α] (G : α → α → Prop) (a : α → α → ℝ)
    (B M : Equiv.Perm α) (feas : Feasible G B) (opt : Optimal G a M)
    {E h : ℝ} (E0 : 0 ≤ E) (near : NearFavorite G a B E)
    (i j : α) (bad : h ≤ a i (B i)-a i j) :
    LossAtLeast G a M (h-(Fintype.card α)*E) i j := by
  classical
  intro σ σok ij
  let diff := fun x => a x (B x)-a x (σ x)
  have low (x : α) : 0 ≤ diff x+E := by dsimp [diff]; linarith [near x _ (σok x)]
  have sum := Finset.single_le_sum (s:=Finset.univ) (f:=fun x => diff x+E) (fun x _ => low x) (Finset.mem_univ i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,diff,Finset.sum_sub_distrib,ij] at sum
  have best := opt.2 B feas; dsimp [welfare] at best ⊢; linarith

/-- Robust marking in the fine branch: a single affordable price vector
supports an actual optimum while certifying every marked true edge. -/
theorem pay_true_margins {α : Type*} [Fintype α] [Nonempty α] (G : α → α → Prop)
    (a : α → α → ℝ) (B : Equiv.Perm α) (marked : α → α → Prop) {E h : ℝ}
    (hp : 0<h) (E0 : 0 ≤ E) (feas : Feasible G B) (near : NearFavorite G a B E)
    (margins : ∀ i j, marked i j → h ≤ a i (B i)-a i j)
    (tight : Fintype.card α*E ≤ h/2)
    (bill : (Fintype.card α:ℝ)^3 * (E+(h/2)/Fintype.card α) ≤ 1/4) :
    ∃ (M : Equiv.Perm α) (p : α → ℝ), Optimal G a M ∧ (∀ j, 0 ≤ p j) ∧ Supports G a M p ∧
      (∑ j, p j) ≤ 1/4 ∧ ∀ i j, G i j → marked i j → (h/2)/Fintype.card α ≤ slack a M p i j := by
  obtain ⟨M,optimal⟩ := optimal_exists G a feas
  obtain ⟨p,p0,sup,cost,sl⟩ := simultaneous_credits G a M B optimal feas E0 (by positivity : 0 < h/2) near
  refine ⟨M,p,optimal,p0,sup,cost.trans bill,?_⟩
  intro i j edge mark
  apply sl i j edge
  intro σ ok take
  have hraw := raw_margin_forces G a B M feas optimal E0 near i j (margins _ _ mark) σ ok take
  linarith

/-- The light-piece search trims the chosen dyadic interval to precisely the
reference amount already obtained from the two debit marks. -/
def lightPiece (N c : ℕ) (target : ℝ) (C : List (Cell 2)) : Dialogue (Fin 2) (List (Cell 2)) :=
  (halves false (Nat.log 2 (N^c)) C).bind fun X =>
    (split 0 target X).bind (fun lr => .ret lr.1)

theorem lightPiece_checked (v : Fin 2 → Valuation) (C : List (Cell 2)) (ledger : Sound v C)
    (N c : ℕ) (np : 1 ≤ N) {target : ℝ} (t0 : 0 ≤ target) (Hp : 0 < total 0 C)
    (fits : target ≤ total 0 C/(N:ℝ)^c) :
    Dialogue.Checked v (fun X => Sound v X ∧ Nested (C.map Cell.interval) (X.map Cell.interval) ∧
      total 0 X=target ∧ total 1 X ≤ 2*total 1 C/(N:ℝ)^c)
      (3*(Nat.log 2 (N^c))+3) (lightPiece N c target C) := by
  apply (halves_checked v false (Nat.log 2 (N^c)) C ledger).bind
  rintro X ⟨xs,sub,ref,other⟩
  obtain ⟨Hlo,_,_,othermax⟩ := dyadic_scales (c:=c) np Hp (total_nonnegative v 1 C ledger)
  dsimp at other
  have can : target ≤ total 0 X := by rw [ref]; exact fits.trans Hlo
  apply (show 3=3+0 by omega) ▸ (split_checked v 0 target X xs t0 can).bind
  rintro ⟨L,R⟩ ⟨Ls,Rs,splitL,am,cons⟩
  apply Dialogue.Checked.ret
  exact ⟨Ls,.left sub splitL,am,by linarith [total_nonnegative v 1 R Rs,cons 1,other.trans othermax]⟩

/-- Starting two rounds below the selected power of two places the fee
between one quarter and one half of the promised nominal slack. -/
theorem heavyPiece_checked (v : Fin 2 → Valuation) (C : List (Cell 2)) (ledger : Sound v C)
    (N c : ℕ) (np : 1 ≤ N) (Hp : 0 < total 0 C) :
    let m := Nat.log 2 (N^c)+2
    Dialogue.Checked v (fun X => Sound v X ∧ Nested (C.map Cell.interval) (X.map Cell.interval) ∧
      total 0 C/(4*(N:ℝ)^c) ≤ total 0 X ∧ total 0 X ≤ total 0 C/(2*(N:ℝ)^c) ∧
      total 1 C/(4*(N:ℝ)^c) ≤ total 1 X) (3*m) (halves true m C) := by
  dsimp only
  apply monoPost (halves_checked v true _ C ledger)
  rintro X ⟨xs,sub,ref,obs⟩
  have bounds := dyadic_scales (c:=c) np Hp (total_nonnegative v 1 C ledger)
  dsimp at obs bounds
  have np' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let m := Nat.log 2 (N^c)
  have eq (x : ℝ) : x/2^(m+2) = (x/2^m)/4 := by rw [pow_add]; ring
  have c4 (x : ℝ) : (x/(N:ℝ)^c)/4 = x/(4*(N:ℝ)^c) := by ring
  have c2 (x : ℝ) : (2*x/(N:ℝ)^c)/4 = x/(2*(N:ℝ)^c) := by ring
  change total 0 X= total 0 C/2^(m+2) at ref
  change total 1 C/2^(m+2) ≤ total 1 X at obs
  rw [eq] at ref obs
  refine ⟨xs,sub,?_,?_,?_⟩
  · rw [ref,←c4]; exact div_le_div_of_nonneg_right bounds.1 (by norm_num)
  · rw [ref,←c2]; exact div_le_div_of_nonneg_right bounds.2.1 (by norm_num)
  · rw [←c4]; exact (div_le_div_of_nonneg_right bounds.2.2.1 (by norm_num)).trans obs

/-- The scale printed for both tests. A small nominal distance on a far pair
or a failed marked fee forces `D > t*b`; in the complementary branch neither
type of failure can survive in either trial. -/
theorem failed_trial_threshold {N k b q D : ℝ} (hk : 2 ≤ k) (hn : N=1000*k)
    (b0 : 0<b) (q0 : 0<q) (failed :
      (∃ X Y : ℝ, q*b ≤ X ∧ Y ≤ 8*k*q*b/N^6 ∧ |X-Y|/2 ≤ D) ∨
      (∃ X gap : ℝ, q*b/(4*N^20) ≤ X ∧ gap < (q/N^23)*b ∧ (X-gap)/(8*N) ≤ D)) :
    (q/N^35)*b < D := by
  have N1 : 1 ≤ N := by linarith
  have N0 : 0 < N := by linarith
  have k0 : 0 < k := by linarith
  have qb : 0 < q*b := mul_pos q0 b0
  have big (m : ℕ) (h : 1 ≤ m) : N ≤ N^m := by simpa using pow_le_pow_right₀ N1 h
  rcases failed with ⟨X,Y,hx,hy,ds⟩ | ⟨X,gap,hx,loss,ds⟩
  · have easy : 8*k*q*b/N^6 ≤ q*b/2 := by apply (div_le_iff₀ (by positivity)).mpr; nlinarith only [mul_le_mul_of_nonneg_right (show 16*k ≤ N^6 by linarith [big 6 (by decide)]) qb.le]
    have small : (q/N^35)*b < q*b/4 := by field_simp; nlinarith [big 35 (by decide)]
    linarith [le_abs_self (X-Y)]
  · have a : (q*b/(4*N^20)) ≥ (10*N)*((q/N^23)*b) := by
      field_simp; nlinarith [big 2 (by decide)]
    have comp : (q/N^35)*b ≤ (q/N^23)*b := by
      apply mul_le_mul_of_nonneg_right _ b0.le
      exact div_le_div_of_nonneg_left q0.le (by positivity) (pow_le_pow_right₀ N1 (by decide))
    have good : (q/N^23)*b ≤ (10*N-8*N)*((q/N^23)*b) := by
      have pos : 0 < (q/N^23)*b := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ 2*N by linarith) pos.le]
    have scaled : (q/N^23)*b < (X-gap)/(8*N) := by
      apply (lt_div_iff₀ (by positivity)).mpr; nlinarith only [a,hx,loss,good]
    exact comp.trans_lt (scaled.trans_le ds)

open Cake.NearCubic.Pricing

/-- The failed marked-fee experiment returns a violating pair in two
*different* private whole parents. In particular it can safely keep the
other trial's arrangement. -/
theorem failed_fee_witness {P : Type*} [Nonempty P] (r v : P → ℝ → ℝ)
    (cont : ∀ p, Continuous (r p)) (mr : ∀ p, Monotone (r p)) (mv : ∀ p, Monotone (v p))
    {cap N k q b gap : ℝ} (cap0 : 0 ≤ cap) (k2 : 2 ≤ k) (n : N=1000*k)
    (qp : 0<q) (bp : 0<b) (L R : List {I : PrivateInterval P // privateValue r I ≤ cap})
    (X : {I : PrivateInterval P // privateValue r I ≤ cap})
    (budget : listMass (fun x => privateValue r x.val) R+privateValue r X.val ≤
      listMass (fun x => privateValue r x.val) L)
    (count : (L.length+(X::R).length : ℕ) < 4*N)
    (true_gap : listMass (fun x => privateValue v x.val) L-listMass (fun x => privateValue v x.val) R ≤ gap)
    (value : q*b/(4*N^20) ≤ privateValue v X.val) (failed : gap < (q/N^23)*b)
    (spare : ∀ I : PrivateInterval P, privateValue r I ≤ cap →
      ∃ J : PrivateInterval P, I.parent ≠ J.parent ∧ privateValue r I=privateValue r J) :
    ∃ A B : PrivateInterval P, A.parent ≠ B.parent ∧ privateValue r A=privateValue r B ∧
      (q/N^35)*b < |privateValue v A-privateValue v B| := by
  let e := privateValue v X.val-gap
  have N0 : 0 < N := by linarith
  have vip : (q/N^35)*b < e/(8*N) := failed_trial_threshold k2 n bp qp
    (Or.inr ⟨privateValue v X.val,gap,value,failed,le_rfl⟩)
  have ep : 0 < e := by
    have pos : 0 < (q/N^35)*b := by positivity
    have := (lt_div_iff₀ (show 0<8*N by positivity)).mp (pos.trans vip)
    simpa using this
  obtain ⟨A,B,ab,eq,strong⟩ := private_list_witness r v cont mr mv cap0 N0 ep L (X::R)
    (by simp only [listMass,add_comm (privateValue r X.val)]; exact budget) count
    (by simp only [listMass]; dsimp [e]; linarith) spare
  exact ⟨A,B,ab,eq,vip.trans_le strong⟩

/-- The near-favorite and forcing thresholds in §4.5 at the stated values of
`q,h,t`; no hidden lower bound on the earlier template mass is needed. -/
theorem final_amounts {k N q : ℝ} (hk : 2 ≤ k) (hn : N=1000*k) (q0 : 0<q) (q1 : q ≤ 1) :
    let h := q/N^23; let E := 8*N*(q/N^35)
    k*E ≤ h/2 ∧ k^3*(E+(h/2)/k) ≤ 1/4 := by
  have N1 : 1 ≤ N := by linarith
  have N0 : 0 < N := by linarith
  have k0 : 0 < k := by linarith
  have kap : k ≤ N := by linarith
  have cap : 16*k ≤ N^11 := by
    have z : N ≤ N^11 := by simpa using pow_le_pow_right₀ N1 (show 1 ≤ 11 by decide)
    linarith
  have narrow : k*(8*N*(q/N^35)) ≤ q/N^23/2 := by field_simp; nlinarith only [cap]
  refine ⟨narrow,?_⟩
  have a : 8*N*(q/N^35) ≤ (q/N^23/2)/k := (le_div_iff₀ k0).mpr (by linarith)
  calc
    _ ≤ k^3 * ((q/N^23/2)/k + (q/N^23/2)/k) := by gcongr
    _ = k^2*q/N^23 := by field_simp; ring
    _ ≤ k^2/N^23 := by gcongr; nlinarith [mul_le_mul_of_nonneg_left q1 (sq_nonneg k)]
    _ ≤ 1/4 := by
      have bound : 4*k^2 ≤ N^23 := calc
        _ ≤ N*N^2 := by gcongr; linarith
        _ = N^3 := by ring
        _ ≤ _ := pow_le_pow_right₀ N1 (by decide)
      apply (div_le_iff₀ (by positivity)).mpr; nlinarith

/-- The two-trial numerical conclusion of Sec. 4.5. The marks and placements
can differ between trials. A failed test supplies the finite physical
witness just proved; the other trial remains undisturbed. When no witness
exceeds the threshold, both original marked sets can be supported in their
respective actual tables. -/
theorem final_trials {α : Type*} [Fintype α] [Nonempty α] (G : α → α → Prop)
    (a : Bool → α → α → ℝ) (B : Bool → Equiv.Perm α) (mark : Bool → α → α → Prop)
    (paired : Bool → Prop) (D b : α → ℝ) {N q : ℝ} (hk : 2 ≤ (Fintype.card α:ℝ))
    (hn : N=1000*(Fintype.card α:ℝ)) (q0 : 0<q) (q1 : q ≤ 1) (bp : ∀ i, 0 < b i)
    (feas : ∀ t, Feasible G (B t))
    (near : ∀ t i j, G i j → a t i j ≤ a t i (B t i)+8*N*D i/b i)
    (first : ∀ t, ¬paired t → ∃ i X Y, q*b i ≤ X ∧ Y ≤ 8*Fintype.card α*q*b i/N^6 ∧ |X-Y|/2 ≤ D i)
    (fees : ∀ t i j, paired t → mark t i j →
      (a t i (B t i)-a t i j < q/N^23) →
      ∃ X gap : ℝ, q*b i/(4*N^20) ≤ X ∧ gap < (q/N^23)*b i ∧ (X-gap)/(8*N) ≤ D i) :
    (∃ i, (q/N^35)*b i < D i) ∨
    ∀ t, paired t ∧ ∃ (M : Equiv.Perm α) (p : α → ℝ), Optimal G (a t) M ∧
        (∀ i, 0 ≤ p i) ∧ Supports G (a t) M p ∧ (∑ j, p j) ≤ 1/4 ∧
        ∀ i j, G i j → mark t i j → (q/N^23/2)/Fintype.card α ≤ slack (a t) M p i j := by
  classical
  by_cases above : ∃ i, (q/N^35)*b i < D i
  · exact Or.inl above
  · right; intro t
    have ok : paired t := by
      by_contra nope
      obtain ⟨i,xx,yy,w⟩ := first t nope
      exact above ⟨i,failed_trial_threshold hk hn (bp i) q0 (Or.inl ⟨xx,yy,w⟩)⟩
    refine ⟨ok,?_⟩
    have np : 0 < N := by linarith
    obtain ⟨tight,bill⟩ := final_amounts hk hn q0 q1
    apply pay_true_margins G (a t) (B t) (mark t) (by positivity) (by positivity) (feas t) _ _ tight bill
    · intro i j ij
      have cap : D i ≤ (q/N^35)*b i := le_of_not_gt (fun hh => above ⟨i,hh⟩)
      have bound : 8*N*D i/b i ≤ 8*N*(q/N^35) := by
        apply (div_le_iff₀ (bp i)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ 8*N by positivity)]
      linarith [near t i j ij]
    · intro i j marked
      by_contra! low
      exact above ⟨i,failed_trial_threshold hk hn (bp i) q0 (Or.inr (fees t i j ok marked low))⟩

end
end Cake.NearCubic.Fine
