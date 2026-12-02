import Cake.NearCubic.CrossRead
import Cake.NearCubic.TwoTrial

/-! The complete Proposition 10 financing preparation from the recorded
shortfall and private-witness tables of both physical trials. -/
namespace Cake.NearCubic.FundedTrial
open Physical Withdrawals CrossRead Pricing TwoTrial
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {P : Type}

structure Result (n m : ℕ) where
  witness : Fin m
  retained : Bool
  pivot : Fin n
  crop : Fin n → Outcome n

def active (z : Fin m → Fin n → ℝ) (c : Fin n → ℝ) (t : ℝ) :=
  Finset.univ.filter fun i => t*c i<D z i

/-- The provisional withdrawals are decided before the source trial is
chosen. The anchor parent is not cropped twice: the second, redundant race
on its column is ignored. Allowing that race costs O(n) queries. -/
def finance (W : Fin n → List (Cell n)) (home : Fin n) (c : Fin n → ℝ)
    (w : Fin m → Listed P) (z : Fin m → Fin n → ℝ) (t N : ℝ) : Dialogue (Fin n) (Option (Result n m)) :=
  (layer (active z c t) (fun i => N^600*D z i) (W home) W).bind fun out =>
    match out with
    | none => .ret none
    | some (atHome,other) =>
      let a := winner z atHome.buyer
      let crop := fun j => if j=home then atHome else (other j).getD atHome
      .ret (some ⟨a,!(w a).trial,atHome.buyer,crop⟩)

abbrev Deposit (c : Fin n → ℝ) (s : Result n m) (i : Fin n) := c i + ∑ j, total i (s.crop j).left

/-- Every field is tied to the physical outcome of a completed withdrawal
race. Reindexing the stock by the retained paid matching is essential: the
two trials may choose different optimum matchings. -/
structure Financed (v : Fin n → Valuation) (W : Fin n → List (Cell n))
    (w : Fin m → Listed P) (z : Fin m → Fin n → ℝ) (c b : Fin n → ℝ) (r home : Fin n)
    (T : Bool → Fin n → Fin n → ℝ) (M : Bool → Equiv.Perm (Fin n)) (G : Fin n → Fin n → Prop)
    (t N e : ℝ) (s : Result n m) : Prop where
  cuts : ∀ j, Boundary v (W j) (s.crop j).position ((s.crop j).left,(s.crop j).right)
  independent : s.retained≠(w s.witness).trial
  refZero : z s.witness r=0
  positive : 0 < Deposit c s s.pivot
  pivotValue : t/2 ≤ |z s.witness s.pivot| / Deposit c s s.pivot
  everyValue : ∀ i, 0<Deposit c s i → |z s.witness i|/Deposit c s i ≤ 1/N^600
  eligible : Prepared
    (fun i j => T s.retained i (M s.retained j)) (fun i j => total i (W (M s.retained j)))
    (fun i j => total i (s.crop (M s.retained j)).left) (Deposit c s) c s.pivot ((M s.retained).symm home)
    (fun i j => G i (M s.retained j)) e N

/-- At most 2n(n+1) ordinary queries. It accepts the old trial tables, the
already cross-read witness vectors, and actual parents with verified ledgers.
All subsequent financial hypotheses are proved from these inputs, including
for null buyers and distinct trial matchings. -/
theorem finance_checked (v : Fin n → Valuation) (W : Fin n → List (Cell n)) (r home : Fin n)
    (c b : Fin n → ℝ) (w : Fin m → Listed P) (z : Fin m → Fin n → ℝ)
    (T : Bool → Fin n → Fin n → ℝ) (M : Bool → Equiv.Perm (Fin n)) (G : Fin n → Fin n → Prop)
    {t N e : ℝ} (hk : 2 ≤ (n:ℝ)) (hn : N=1000*(n:ℝ)) (tp : 0<t)
    (tmax : t ≤ 1/N^1200) (e0 : 0≤e) (emax : e ≤ t/N^16) (b0 : ∀ i, 0≤b i) (bC : ∀ i, b i ≤ c i)
    (sound : ∀ j, Sound v (W j)) (present : ∃ i, t*c i < D z i)
    (fits : ∀ i j, N^600*D z i ≤ total i (W j)) (equalRef : ∀ a, z a r=0)
    (width : ∀ i j l, |total i (W j)-total i (W l)| ≤ e*b i)
    (short : ∀ q i j, G i j → T q i j ≤ T q i (M q i)+8*N*D z i) :
    Dialogue.Checked v (fun out => ∃ s, out=some s ∧ Financed v W w z c b r home T M G t N e s)
      ((n+n)+n*(n+n)) (finance W home c w z t N) := by
  classical
  let A := active z c t
  let K := N^600
  have N0 : 0<N := by linarith
  have N1 : 1≤N := by linarith
  have kp : 0<K := by dsimp [K]; positivity
  have mem (i : Fin n) : i ∈ A ↔ t*c i<D z i := by simp [A,active]
  have can : A.Nonempty := by obtain ⟨i,h⟩ := present; exact ⟨i,(mem i).mpr h⟩
  have Dz (i : Fin n) : 0 ≤ D z i := abs_nonneg _
  have pay := layer_checked v A (fun i => K*D z i) (W home) W (sound _) sound can
    (fun i _ => mul_nonneg kp.le (Dz i)) (fun i _ => fits i _) (fun i _ => fits i)
  apply pay.bind (n:=0)
  rintro _ ⟨atHome,others,rfl,race,high,each⟩
  let pivot := atHome.buyer
  let a := winner z pivot
  let keep := !(w a).trial
  let crop (j : Fin n) := if j=home then atHome else (others j).getD atHome
  let s : Result n m := ⟨a,keep,pivot,crop⟩
  let cut (i j : Fin n) := total i (crop j).left
  let B (i : Fin n) := Deposit c s i
  have H : crop home=atHome := by simp [crop]
  have pin : total pivot atHome.left=K*D z pivot := race.2.2.1
  have act : pivot ∈ A := (Finset.mem_filter.mp race.1).1
  have cutshape (j : Fin n) : Boundary v (W j) (crop j).position ((crop j).left,(crop j).right) := by
    by_cases h : j=home
    · subst j; exact H ▸ race.2.1
    · obtain ⟨s,eq,ok,_⟩ := each j; simpa [crop,h,eq] using ok.2.1
  have bound (i : Fin n) (hi : i ∈ A) (j : Fin n) : cut i j ≤ cut i home := by
    by_cases h : j=home
    · rw [h]
    · obtain ⟨s,eq,_,less,_,_⟩ := each j; simpa [crop,cut,h,eq] using less i hi
  have equal (j : Fin n) : ∃ i ∈ A, cut i j=cut i home := by
    by_cases h : j=home
    · exact ⟨pivot,act,by rw [h]⟩
    · obtain ⟨s,eq,_,_,sa,val⟩ := each j; exact ⟨s.buyer,sa,by simpa [crop,cut,h,eq] using val⟩
  have cut0 (i j : Fin n) : 0 ≤ cut i j := by
    apply List.sum_nonneg; intro a ha; obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
    rw [(cutshape j).1 l hl i]; exact (v i).mass_nonneg ..
  have c0 (i : Fin n) := (b0 i).trans (bC i)
  have cB (i : Fin n) : c i ≤ B i := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => cut0 i j)
  have wB (i j : Fin n) : cut i j ≤ B i := by
    have single := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => cut0 i j) (Finset.mem_univ j)
    change cut i j ≤ c i + ∑ j, cut i j; linarith [c0 i]
  have fund (i : Fin n) : D z i ≤ t*c i ∨ N^600*D z i ≤ cut i home := by
    by_cases hi : i ∈ A
    · right; simpa [cut,H] using high i hi
    · left; exact le_of_not_gt fun h => hi ((mem i).mpr h)
  have posA (i : Fin n) (hi : i ∈ A) : 0 < B i := by
    have dt := (mem _).mp hi
    have pos := mul_pos kp (show 0<D z i by linarith [mul_nonneg tp.le (c0 i)])
    exact lt_of_lt_of_le pos ((high i hi).trans (by simpa only [cut,H] using wB i home))
  have sumK : (n:ℝ)*K*t ≤ 1 := calc
    _ ≤ (n:ℝ)*K*(1/N^1200) := mul_le_mul_of_nonneg_left tmax (by positivity)
    _ ≤ 1 := by dsimp [K]; field_simp; have b := pow_le_pow_right₀ N1 (show 1 ≤ 600 by decide); simp at b; linarith
  have tk : K*t ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hk (mul_pos kp tp).le]
  have upper (i : Fin n) (p : 0<B i) : D z i/B i ≤ 1/N^600 :=
    witness_scale_upper p kp tp.le (by linarith) (cB i) (wB i home) (fund i)
  have lower : t/2 ≤ D z pivot/B pivot := by
    apply pivot_scale_lower (cut pivot) tp (Dz _) (posA pivot act) ((mem _).mp act)
    · intro j; simpa [cut,H,pin] using bound pivot act j
    · simpa using sumK
  apply Dialogue.Checked.ret
  refine ⟨s,rfl,?_,by simp [s,keep],equalRef a,posA pivot act,lower,?_,?_⟩
  · exact cutshape
  · intro i pos; exact (div_le_div_of_nonneg_right (bounds z a i) pos.le).trans (upper i pos)
  · let chosen := M keep
    let home' := chosen.symm home
    have eqB (i : Fin n) : bank c (fun i j => cut i (chosen j)) i=B i := by
      dsimp [bank,B,Deposit,cut,s]; rw [Equiv.sum_comp chosen (fun j => total i (crop j).left)]
    have pre := prepare (fun i j => T keep i (chosen j)) (fun i j => total i (W (chosen j)))
      (fun i j => cut i (chosen j)) c b (D z) home' pivot (fun i j => G i (chosen j))
      (by simpa using hk) (by simpa using hn) tp tmax e0 emax b0 bC (fun i j => cut0 _ _) Dz
      (by rw [eqB]; exact posA pivot act)
      (fun i => by simpa [home'] using fund i) (fun j => by
        obtain ⟨i,act,yes⟩ := equal (chosen j); exact ⟨i,by rw [eqB]; exact posA i act,by simpa [home'] using yes⟩)
      (fun i j l => width _ _ _) (fun i j => short keep i (chosen j))
    have eqFun : bank c (fun i j => cut i (chosen j))=B := funext eqB
    rw [eqFun] at pre; exact pre

end
end Cake.NearCubic.FundedTrial
