import Cake.NearCubic.Financing
import Cake.NearCubic.GroupFrozen

/-! Lemma 4. A measured difference produces an explicit two-cell division
plan, ready for the physical group-division routine. -/
namespace Cake.NearCubic.Stage
open Finset GroupPlan Financing Matching
open scoped BigOperators
open Classical
noncomputable section

variable {I C B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype C]

/-- A fractional plan whose labels have been indexed by their current matched
buyers. Both positive groups are present in the all-positive stages considered here. -/
structure Seed (B : Type*) [Fintype C] (G : I → I → Prop) (fixed : I → I → ℝ)
    (mass : I → C → ℝ) (tau beta : ℝ) where
  group : I → B
  separates : ∃ i j, group i ≠ group j
  rate : I → C → ℝ
  rate0 : ∀ j c, 0 ≤ rate j c
  total : ∀ c, (∑ j, rate j c) + beta = 1
  internal : ∀ i j, G i j → group i = group j →
    expected fixed rate mass i j ≤ expected fixed rate mass i i + tau*beta
  apart : ∀ i j, G i j → group i ≠ group j →
    expected fixed rate mass i j + 4*beta ≤ expected fixed rate mass i i

/-- All-positive plan preparation in the manuscript's stage tolerance. -/
theorem Seed.prepared {G : I → I → Prop} {fixed : I → I → ℝ} {mass : I → C → ℝ} {β : ℝ}
    (seed : Seed B G fixed mass (1/(1000*(Fintype.card I:ℝ))^12) β)
    (openId : ∀ i, G i i) (positive : 0 < β) :
    let k : ℝ := Fintype.card I
    let τ := 1/(1000*k)^12
    Nonempty (Prepared univ seed.group G (expected fixed seed.rate mass)
      (τ*β) β (β/(8*k))) := by
  let k : ℝ := Fintype.card I
  let τ := 1/(1000*k)^12
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast Fintype.card_pos (α := I)
  have τ0 : 0 ≤ τ := by dsimp [τ]; positivity
  obtain ⟨bill,nul,cross⟩ := preparation_constants hk τ0 positive.le (manuscript_tolerance hk)
  exact prepare univ seed.group G (expected fixed seed.rate mass) openId (mul_nonneg τ0 positive.le)
    (div_nonneg positive.le (by positivity)) (fun i _ j => seed.internal i j)
    (fun i _ j => seed.apart i j) bill nul cross

/-- Any of the affine plans in the financing argument specializes to measured
chart cells by summing the affine rates against the exact normalized readings. -/
def affine_seed (G : I → I → Prop) (fixed : I → I → ℝ) (mass : I → C → ℝ)
    (z : C → ℝ) (norm : ∀ i, ∑ c, mass i c = 1) {lo hi tau beta : ℝ}
    (ranged : ∀ c, lo ≤ z c ∧ z c ≤ hi)
    (plan : SplitPayment fixed (fun i => ∑ c, mass i c*z c) G lo hi tau beta) :
    Seed Bool G fixed mass tau beta := by
  let group := fun i => decide (i ∈ plan.high)
  let rate := fun j c => plan.rate j (z c)
  have totalRate (i j : I) : expected fixed rate mass i j =
      fixed i j + plan.rate j (∑ c, mass i c*z c) := by
    obtain ⟨a,b,h⟩ := plan.affine j
    simp only [expected,rate,h]
    congr 1
    calc (∑ c, mass i c * (a+b*z c)) = ∑ c, (mass i c*a + b*(mass i c*z c)) := by
           apply sum_congr rfl; intro _ _; ring
         _ = a + b*(∑ c, mass i c*z c) := by rw [sum_add_distrib,← sum_mul,← mul_sum,norm,one_mul]
  refine ⟨group,?_,rate,fun j c => plan.nonnegative j _ (ranged c).1 (ranged c).2,?_,?_,?_⟩
  · obtain ⟨i,ih⟩ := plan.high_nonempty; obtain ⟨j,jh⟩ := plan.low_nonempty
    exact ⟨i,j,by simp [group,ih,jh]⟩
  · intro c; change (∑ j, plan.rate j (z c))+beta=1; rw [plan.total]; ring
  · intro i j hij same; rw [totalRate,totalRate]
    exact plan.withinGroup i j hij (by simpa [group] using same)
  · intro i j hij diff; rw [totalRate,totalRate]
    exact plan.crossGroup i j hij (by simpa [group] using diff)

def bit (c : Bool) : ℝ := if c then 1 else 0
def bitMass (z : I → ℝ) (i : I) (c : Bool) := if c then z i else 1-z i

/-- The plan uses a half-width `d/(4(k+1))` if the recorded spread is `d`.
The stated spare is inverse polynomial whenever `d` is. The two chart cells
are the recorded part and its complement. -/
theorem measured_split (G : I → I → Prop) (fixed : I → I → ℝ) (p z : I → ℝ)
    {d tau : ℝ} (hd : 0 < d) (tau0 : 0 ≤ tau)
    (bounds : ∀ i, 0 ≤ z i ∧ z i ≤ 1) (span : ∃ low high, d ≤ z high-z low)
    (p0 : ∀ j, 0 ≤ p j) (bill : ∑ j, p j ≤ 1/4)
    (supports : ∀ i j, G i j → fixed i j + p j ≤ fixed i i+p i) :
    let k : ℝ := Fintype.card I
    let gap := d/(4*(k+1))
    let beta := gap/(128*k)
    Nonempty (Seed Bool G fixed (bitMass z) tau beta) := by
  let k : ℝ := Fintype.card I
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast Fintype.card_pos (α := I)
  have kp : 0 < k := by linarith
  let g := d/(4*(k+1))
  let beta := g/(128*k)
  have gp : 0 < g := div_pos hd (by positivity)
  have bp : 0 < beta := div_pos gp (by positivity)
  obtain ⟨l,h,span⟩ := span
  obtain ⟨mid,lo,hi,clear⟩ := clear_threshold z (a := z l+g) gp
  have clearance : (2*k+2)*g = d/2 := by dsimp [g]; field_simp; ring
  change mid ≤ z l+g+(2*k+1)*g at hi
  have ml : z l < mid := by linarith
  have mh : mid < z h := by nlinarith
  let H := univ.filter fun i => mid < z i
  have hiH i (ih : i ∈ H) : mid+g ≤ z i := by
    have gt := (mem_filter.mp ih).2
    have hh := clear i; rw [abs_of_pos (sub_pos.mpr gt)] at hh; linarith
  have loH i (ih : i ∉ H) : z i ≤ mid-g := by
    have le : z i ≤ mid := le_of_not_gt (fun h => ih (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hh := clear i; rw [abs_of_nonpos (sub_nonpos.mpr le)] at hh; linarith
  have g1 : g ≤ 1 := by
    have d1 : d ≤ 1 := by linarith [(bounds l).1,(bounds h).2]
    dsimp [g]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have b1 : beta ≤ 1/128 := by dsimp [beta]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith
  have payment : SplitPayment fixed z G 0 1 tau beta :=
    underspend_payment H ⟨h,mem_filter.mpr ⟨mem_univ _,mh⟩⟩
      ⟨l,fun mem => (not_lt_of_ge ml.le) (mem_filter.mp mem).2⟩ fixed p z G
      (lam := 1/2) (oldErr := 0) (mid := mid) (gap := g)
      ((bounds l).1.trans ml.le) (mh.le.trans (bounds h).2) (by norm_num) bp gp p0 (by linarith)
      (by linarith) (fun i j hij => by simpa using supports i j hij) hiH loH (mul_nonneg tau0 bp.le)
      (by change 0+4*beta ≤ (1/2)*g/(8*k); dsimp [beta]; field_simp; nlinarith)
  have norm (i : I) : ∑ c, bitMass z i c = 1 := by simp [bitMass,Fintype.sum_bool]
  have eq : (fun i => ∑ c, bitMass z i c*bit c) = z := by funext i; simp [bitMass,bit,Fintype.sum_bool]
  exact ⟨affine_seed G fixed (bitMass z) bit norm (by intro c; cases c <;> simp [bit])
    (eq.symm ▸ payment)⟩

end
end Cake.NearCubic.Stage
