import Cake.NearCubic.Financing
import Cake.NearCubic.Withdrawals
import Cake.NearCubic.Trial
import Cake.NearCubic.Invoices
import Cake.NearCubic.Fine
import Cake.NearCubic.StageDiscrepancy

/-! Composition of the actual records and normalized finances of the two
trials. Rows with zero enlarged-bank mass never divide by their mass in a
physical comparison. -/
namespace Cake.NearCubic.TwoTrial
open scoped BigOperators
open Cake.NearCubic.Financing Cake.NearCubic.Pricing
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

omit [DecidableEq α] in
/-- A maximal oriented column spread produces at once the extremal column
and the uniform absolute bound on every other column. -/
theorem largest_spread (r : α → α → ℝ) :
    ∃ s i h, ∀ u w j, |r u j-r w j| ≤ r i s-r h s := by
  classical
  let f := fun p : α × α × α => r p.2.1 p.1-r p.2.2 p.1
  obtain ⟨⟨s,i,h⟩,_,maximal⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  refine ⟨s,i,h,?_⟩
  intro u w j; exact abs_le.mpr ⟨by have := maximal (j,w,u) (Finset.mem_univ _); dsimp [f] at this; linarith,
    maximal (j,u,w) (Finset.mem_univ _)⟩

/-- Reissuing the enlarged bank makes the old trial's true shortfall small
enough for the flat financial case. All estimates use its own row's unit. -/
theorem old_error {k N e t : ℝ} (hk : 2≤k) (n : N=1000*k) (tp : 0<t)
    (ht : t ≤ 1/N^1200) (he : e ≤ t/N^16) : 8*N/N^600+e ≤ 1/N^500 := by
  have N1 : 1 ≤ N := by linarith
  have N0 : 0 < N := by linarith
  have up (m : ℕ) (h : 1 ≤ m) : N ≤ N^m := by simpa using pow_le_pow_right₀ N1 h
  have one : 8*N/N^600 ≤ (1/N^500)/2 := by field_simp; nlinarith [up 99 (by decide)]
  have two : 1/N^1200 ≤ (1/N^500)/2 := by field_simp; nlinarith [up 700 (by decide)]
  have te : t/N^16 ≤ t := by apply (div_le_iff₀ (by positivity)).mpr; nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ N1 (n:=16)) tp.le]
  linarith

abbrev bank (C : α → ℝ) (cut : α → α → ℝ) (i : α) := C i+∑ j, cut i j

def representative (B : α → ℝ) (positive : α) (i : α) := if 0<B i then i else positive

/-- Changes in the observable physical table after returning the cropped
parents to their new destination labels. `T` includes the old whole parents.
Labels are indexed by the holders of the retained physical matching. -/
def physical (T whole cut : α → α → ℝ) (M : Equiv.Perm α) (i j : α) :=
  T i j - whole i j + (whole i (M j)-cut i (M j))

/-- Equality of the original and normalized tables modulo a row constant
is enough to transport every within/cross comparison of a payment plan. -/
def SplitPayment.rowConstants {v a : α → α → ℝ} {z : α → ℝ} {live : α → α → Prop}
    {lo hi tau b : ℝ} (plan : Financing.SplitPayment v z live lo hi tau b)
    (c : α → ℝ) (eq : ∀ i j, a i j=v i j+c i) : Financing.SplitPayment a z live lo hi tau b where
  high := plan.high
  high_nonempty := plan.high_nonempty
  low_nonempty := plan.low_nonempty
  rate := plan.rate
  affine := plan.affine
  nonnegative := plan.nonnegative
  total := plan.total
  withinGroup i j ij same := by rw [eq,eq]; linarith [plan.withinGroup i j ij same]
  crossGroup i j ij diff := by rw [eq,eq]; linarith [plan.crossGroup i j ij diff]

/-- Numerical records are calculated on all actual positive rows.
Only the privately generated remainder table copies the specified positive
row on null inputs. Old shortfalls for such numerical rows are set to zero. -/
def old (T whole : α → α → ℝ) (B : α → ℝ) (i j : α) := if 0<B i then (T i j-whole i j)/B i else 0

def frac (C : α → ℝ) (cut : α → α → ℝ) (B : α → ℝ) (p i j : α) :=
  let u := representative B p i
  (cut u j+C u/(Fintype.card α))/B u

def centered (whole : α → α → ℝ) (B : α → ℝ) (anchor p i j : α) :=
  let u := representative B p i
  (whole u j-whole u anchor)/B u

structure Prepared (T whole cut : α → α → ℝ) (B : α → ℝ) (C : α → ℝ) (p anchor : α)
    (live : α → α → Prop) (e N : ℝ) : Prop where
  rNonnegative : ∀ i j, 0 ≤ frac C cut B p i j
  rSum : ∀ i, ∑ j, frac C cut B p i j=1
  fBound : ∀ i j, |centered whole B anchor p i j| ≤ e
  witnesses : ∀ j, ∃ u, frac C cut B p u j=frac C cut B p u anchor
  near : ∀ i j, live i j → old T whole B i j ≤ old T whole B i i+1/N^500
  actual : ∀ (M : Equiv.Perm α) i, 0<B i → ∃ c : ℝ, ∀ j,
    physical T whole cut M i j/B i = old T whole B i j+ (centered whole B anchor p i (M j)-frac C cut B p i (M j))+c
  null : ∀ (M : Equiv.Perm α) i, B i=0 → ∀ j, live i j → physical T whole cut M i j ≤ physical T whole cut M i i

/-- Explicit preparatory bridge for Proposition 10, including the frozen
null-label guarantee for *every* placement of the cropped remainders. -/
theorem prepare (T whole cut : α → α → ℝ) (C b D : α → ℝ) (anchor p : α)
    (live : α → α → Prop) {N e t : ℝ} (hk : 2 ≤ (Fintype.card α : ℝ))
    (n : N=1000*(Fintype.card α : ℝ)) (tp : 0<t) (tmax : t ≤ 1/N^1200)
    (e0 : 0≤e) (ecap : e ≤ t/N^16) (b0 : ∀ i, 0≤b i) (bC : ∀ i, b i ≤ C i)
    (cut0 : ∀ i j, 0 ≤ cut i j) (D0 : ∀ i, 0 ≤ D i)
    (pivotPositive : 0 < bank C cut p)
    (active : ∀ i, D i ≤ t*C i ∨ N^600*D i ≤ cut i anchor)
    (equality : ∀ j, ∃ u, 0<bank C cut u ∧ cut u j=cut u anchor)
    (width : ∀ i j l, |whole i j-whole i l| ≤ e*b i)
    (initial : ∀ i j, live i j → T i j ≤ T i i+8*N*D i) :
    Prepared T whole cut (bank C cut) C p anchor live e N := by
  let B := bank C cut
  let k : ℝ := Fintype.card α
  have k0 : 0<k := by change 2 ≤ k at hk; linarith
  have n0 : 0<N := by linarith
  have n1 : 1≤N := by linarith
  have c0 (i : α) := (b0 i).trans (bC i)
  have cb (i : α) : C i ≤ B i := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => cut0 i j)
  have wb (i j : α) : cut i j ≤ B i := by
    have single := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset α)) => cut0 i j) (Finset.mem_univ j)
    dsimp [B,bank]; linarith [c0 i]
  have tk : t*N^600 ≤ 1 := calc
    _ ≤ (1/N^1200)*N^600 := mul_le_mul_of_nonneg_right tmax (by positivity)
    _ ≤ 1 := by field_simp; exact one_le_pow₀ n1
  have dup (i : α) (pos : 0<B i) : D i/B i ≤ 1/N^600 :=
    witness_scale_upper pos (by positivity) tp.le tk (cb i) (wb i anchor) (active i)
  have rep (i : α) : 0 < B (representative B p i) := by unfold representative; split_ifs <;> assumption
  have stable (i : α) (pos : 0<B i) : representative B p i=i := if_pos pos
  have nearCap := old_error hk n tp tmax ecap
  change Prepared T whole cut B C p anchor live e N
  constructor
  · intro i j; dsimp [frac]; exact div_nonneg (add_nonneg (cut0 _ _) (div_nonneg (c0 _) k0.le)) (rep i).le
  · intro i; dsimp only [frac]; rw [←Finset.sum_div,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    let u := representative B p i
    change ((∑ j, cut u j)+k*(C u/k))/B u=1
    have numer : (∑ j, cut u j)+k*(C u/k)=B u := by dsimp [B,bank]; field_simp; ring
    rw [numer]; exact div_self (rep i).ne'
  · intro i j
    let u := representative B p i
    change |(whole u j-whole u anchor)/B u| ≤ e
    rw [abs_div,abs_of_pos (rep i)]; apply (div_le_iff₀ (rep i)).mpr
    exact (width _ _ _).trans (mul_le_mul_of_nonneg_left ((bC u).trans (cb u)) e0)
  · intro j; obtain ⟨u,pos,eq⟩ := equality j; exact ⟨u,by simp [frac,stable u pos,eq]⟩
  · intro i j edge
    by_cases pos : 0<B i
    · simp only [old,if_pos pos]
      have dev := (abs_le.mp (width i i j)).2
      have eb := mul_le_mul_of_nonneg_left ((bC i).trans (cb i)) e0
      have move : (T i j-whole i j)/B i ≤ (T i i-whole i i)/B i+8*N*(D i/B i)+e := by
        field_simp; nlinarith only [initial i j edge,dev,eb]
      have sz := mul_le_mul_of_nonneg_left (dup i pos) (show 0 ≤ 8*N by positivity)
      rw [show 8*N/N^600=(8*N)*(1/N^600) by ring] at nearCap
      linarith
    · simp only [old,if_neg pos,zero_add]; positivity
  · intro M i pos
    refine ⟨(whole i anchor+C i/k)/B i,?_⟩; intro j
    simp only [physical,old,if_pos pos,centered,frac,stable i pos]; dsimp [k]; ring
  · intro M i zero j ij
    have cZ : C i=0 := le_antisymm (zero ▸ cb i) (c0 i)
    have bZ : b i=0 := le_antisymm (cZ ▸ bC i) (b0 i)
    have z (j : α) : cut i j=0 := le_antisymm (zero ▸ wb i j) (cut0 i j)
    have dz : D i=0 := by
      rcases active i with small | big
      · simp [cZ] at small; exact le_antisymm small (D0 i)
      · rw [z] at big; exact le_antisymm (nonpos_of_mul_nonpos_right big (by positivity)) (D0 i)
    have W (j l : α) : whole i j=whole i l := by
      have w := width i j l; rw [bZ,mul_zero,abs_nonpos_iff] at w; linarith
    dsimp [physical]; rw [z,z,W j i,W (M j) i,W (M i) i]
    have := initial i j ij; rw [dz] at this; linarith

/-- The bank's concrete chart cells are the old reserve C and the k actual
withdrawals. The feature equals 1/k on C, 1 on the selected withdrawal,
and 0 on the others. -/
def cellMass (C : α → ℝ) (cut : α → α → ℝ) (B : α → ℝ) (p i : α) : Option α → ℝ
  | none => C (representative B p i) / B (representative B p i)
  | some j => cut (representative B p i) j / B (representative B p i)

def feature (s : α) : Option α → ℝ
  | none => 1/(Fintype.card α : ℝ)
  | some j => if j=s then 1 else 0

/-- The fixed table is the actual paid and reparked value on all positive
rows. Values copied into null numerical rows are ignored by the physical
split, which applies the separately established true-favorite condition. -/
def effective (T whole cut : α → α → ℝ) (C B : α → ℝ) (p anchor : α) (M : Equiv.Perm α) (i j : α) :=
  if 0<B i then physical T whole cut M i j/B i else
    old T whole B i j+(centered whole B anchor p i (M j)-frac C cut B p i (M j))

/-- The result for the physically retained trial: a Lemma 8/positive-null
baseline or a purchased split on the `k+1` real enlarged-bank chart cells.
Every null buyer is still matched to her actual open favorite in either
output, without needing to assign prices to her zero bank. -/
theorem prepared_outcome (T whole cut : α → α → ℝ) (C : α → ℝ) (anchor p : α) (live : α → α → Prop)
    {N t e : ℝ} (hk : 2 ≤ (Fintype.card α : ℝ)) (hn : N=1000*(Fintype.card α:ℝ)) (tp : 0<t)
    (tmax : t ≤ 1/N^1200) (emax : e ≤ t/N^16) (pp : 0<bank C cut p)
    (ready : Prepared T whole cut (bank C cut) C p anchor live e N) :
    let B := bank C cut; let k : ℝ := Fintype.card α
    (∃ short : ℝ, short ≤ 1/N^12 ∧ 20*k*e ≤ (t/2)/(4*k) ∧
      k^3*(short+2/N^600+10*e+(t/2)/(16*k^2)) ≤ 1/4 ∧
      (∀ i j, 0<B i → live i j → physical T whole cut (Equiv.refl α) i j/B i ≤ physical T whole cut (Equiv.refl α) i i/B i + short) ∧
      (∀ i j, B i=0 → live i j → physical T whole cut (Equiv.refl α) i j ≤ physical T whole cut (Equiv.refl α) i i)) ∨
    (∃ (M : Equiv.Perm α) (b : ℝ), 1/N^100 ≤ b ∧ 0<b ∧
      Nonempty (Stage.Seed Bool live (effective T whole cut C B p anchor M) (cellMass C cut B p) ((1/N^12)/(2*k)) b) ∧
      ∀ i j, B i=0 → live i j → physical T whole cut M i j ≤ physical T whole cut M i i) := by
  let B := bank C cut
  let F := centered whole B anchor p
  let R := frac C cut B p
  let A := old T whole B
  let k : ℝ := Fintype.card α
  have kp : 0<k := by change 2 ≤ k at hk; linarith
  have rp (i : α) : 0 < B (representative B p i) := by unfold representative; split_ifs <;> assumption
  obtain ⟨s,x,y,osc⟩ := largest_spread R
  let d := R x s-R y s
  rcases financed_remainders A F R live anchor s hk hn tp tmax emax ready.rNonnegative ready.rSum ready.fBound osc
    ⟨x,y,le_rfl⟩ ready.witnesses ready.near with flat | spread
  · left
    obtain ⟨fav,small,eta,bill⟩ := flat
    refine ⟨_,small,eta,?_,?_,fun i j z edge => ready.null _ i z j edge⟩
    · convert bill using 1; ring
    · intro i j pos edge
      obtain ⟨c,hc⟩ := ready.actual (Equiv.refl α) i pos
      rw [hc,hc]; exact (by dsimp [A,F,R] at fav; have h := fav _ _ edge; dsimp at h ⊢; linarith)
  · right
    obtain ⟨M,b,floor,bp,plan⟩ := spread
    let V := effective T whole cut C B p anchor M
    have equiv (i : α) : ∃ c : ℝ, ∀ j, V i j=A i j+(F i (M j)-R i (M j))+c := by
      by_cases pos : 0<B i
      · obtain ⟨c,eq⟩ := ready.actual M i pos
        exact ⟨c,fun j => (show V i j=physical T whole cut M i j/B i by exact if_pos pos).trans (eq j)⟩
      · exact ⟨0,fun j => by simp [V,effective,pos,A,F,R]⟩
    choose c eq using equiv
    obtain ⟨paid⟩ := plan
    let realPay := SplitPayment.rowConstants paid c eq
    let mass := cellMass C cut B p
    have norm (i : α) : ∑ z, mass i z=1 := by
      let u := representative B p i
      rw [Fintype.sum_option]
      change C u/B u + ∑ j, cut u j/B u=1
      rw [←Finset.sum_div,←add_div]; exact div_self (rp i).ne'
    have average (i : α) : (∑ z, mass i z*feature s z)=R i s := by
      rw [Fintype.sum_option]; dsimp only [mass,cellMass,feature,R,frac]
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      ring
    have rangeQ (z : Option α) : 0 ≤ feature s z ∧ feature s z ≤ 1 := by
      cases z with
      | none => change 0 ≤ 1/k ∧ 1/k ≤ 1; exact ⟨by positivity,(div_le_iff₀ kp).mpr (by change 2 ≤ k at hk; linarith)⟩
      | some j => simp only [feature]; split_ifs <;> norm_num
    have converted : Financing.SplitPayment V (fun i => ∑ z, mass i z*feature s z) live 0 1 ((1/N^12)/(2*k)) b := by
      simpa only [average] using realPay
    exact ⟨M,b,floor,bp,⟨Stage.affine_seed live V mass (feature s) norm rangeQ converted⟩,fun i j z edge => ready.null M i z j edge⟩

end
end Cake.NearCubic.TwoTrial
