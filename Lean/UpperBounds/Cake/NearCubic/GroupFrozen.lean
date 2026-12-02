import Cake.NearCubic.GroupColors

/-! # One complete frozen fractional proposal

This combines the initial fractional plan with the restricted rematching, common
positive grant, all tests, and the constant bank for every returned class. -/
namespace Cake.NearCubic.GroupPlan
noncomputable section
open Finset Classical
open scoped BigOperators
variable {I C A B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [Fintype C]

def expected (fixed : I → I → ℝ) (rate : I → C → ℝ) (mass : I → C → ℝ) (i j : I) : ℝ :=
  fixed i j + ∑ c, mass i c * rate j c

def readTest {pos : Finset I} (tests : A → Test I C pos) (mass : I → C → ℝ) (a : A) (i : I) : ℝ :=
  ∑ c, mass i c * (tests a).bit c

/-- The constructed labels are indexed by their *new holders*. In each positive
buyer’s row, both their fixed stock and the preexisting rates remain attached
to the label even if its holder has changed. The banks have constant rate γ. -/
theorem frozen_proposal {pos : Finset I} (hp : 0 < pos.card) (tests : A → Test I C pos)
    (group : I → B) (G : I → I → Prop) (fixed : I → I → ℝ) (rate : I → C → ℝ)
    (unused : C → ℝ) (mass : I → C → ℝ) (normalized : ∀ i ∈ pos, ∑ c, mass i c = 1)
    (rate0 : ∀ j c, 0 ≤ rate j c) (rows : ∀ c, (∑ j, rate j c)+unused c = 1)
    {E β α g : ℝ} (hb : 0 < β) (hg : 0 < g) (g1 : g ≤ 1)
    (alpha : α = β/(8*(Fintype.card I:ℝ))) (left : ∀ c, β ≤ unused c)
    (prepared : Prepared pos group G (expected fixed rate mass) E β α)
    (t : ℕ) (tk : t ≤ Fintype.card I) (testBound : Fintype.card A ≤ Fintype.card I)
    (high : ∀ a i, i ∈ (tests a).high → (tests a).mid+g/2 ≤ readTest tests mass a i)
    (low : ∀ a i, i ∈ pos → i ∉ (tests a).high → readTest tests mass a i ≤ (tests a).mid-g/2) :
    let k : ℝ := Fintype.card I
    let ρ := β/(16*k*(k+1))
    let γ := ρ*g/64
    ∃ grant : I → C → ℝ, (∀ j c, 0 ≤ grant j c) ∧
      (∀ c, (∑ j, grant j c)+t*γ = 1) ∧
      (∀ i ∈ pos, ∀ j, G i (prepared.matching j) →
        let table := expected (fun i j => fixed i (prepared.matching j)) grant mass
        (sameClass group tests i j → table i j ≤ table i i) ∧
        (¬sameClass group tests i j → table i j+8*γ ≤ table i i)) := by
  dsimp only
  let k : ℝ := Fintype.card I
  let ρ := β/(16*k*(k+1))
  let γ := ρ*g/64
  let p := prepared
  let fee := added pos p.price α
  let prior := fun j c => rate (p.matching j) c + fee (p.matching j)
  let remain := fun c => unused c - ∑ j, fee j
  let grant := labelRate tests ρ γ t prior remain
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast Fintype.card_pos (α := I)
  have hk' : 0 < k := by linarith
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hα : 0 ≤ α := by rw [alpha]; positivity
  have pr0 (j c) : 0 ≤ prior j c := by
    apply add_nonneg (rate0 _ _); dsimp [fee,added]; split <;> first | positivity | exact add_nonneg (p.price0 _) hα
  have prTot (c : C) : (∑ j, prior j c) + remain c = 1 := by
    simp only [prior,remain,Finset.sum_add_distrib,Equiv.sum_comp]
    have e := Equiv.sum_comp p.matching (fun j => rate j c)
    rw [e]; linarith [rows c]
  have rem3 (c : C) : 3*β/4 ≤ remain c := by
    dsimp [remain]; have h := p.bill; change (∑ j, fee j) ≤ β/4 at h; linarith [left c]
  have room (c : C) := freeze_constants hk (Nat.cast_nonneg t) (by dsimp [k]; exact_mod_cast tk : (t:ℝ)≤k)
    (by dsimp [k]; exact_mod_cast testBound : (Fintype.card A:ℝ)≤k) hb hg g1 (rem3 c)
  have floors := freeze_constants (t := 0) (tests := 0) hk le_rfl (by linarith) (by linarith) hb hg g1
    (S := 3*β/4) le_rfl
  have part (c) := label_partition tests hp hρ t prior remain pr0 prTot (fun c => (room c).2.1) c
  refine ⟨grant,fun j c => (part c).1 j,fun c => (part c).2,?_⟩
  intro i pi j openJ
  let A₀ := fun i j => expected fixed rate mass i (p.matching j) + fee (p.matching j)
  let T' := expected (fun i j => fixed i (p.matching j)) grant mass
  let common := ∑ c, mass i c * ((remain c-t*γ)/k)
  have val (j : I) : T' i j = A₀ i j + testAward tests ρ (readTest tests mass) i j + common := by
    unfold T' expected grant
    have calcValue := label_value tests ρ γ t prior remain (fun _ => mass i) (fun _ => normalized i pi) i j
    rw [calcValue]
    have pull : (∑ c, mass i c * fee (p.matching j)) = fee (p.matching j) := by
      rw [←Finset.sum_mul,normalized i pi,one_mul]
    simp only [prior,mul_add,Finset.sum_add_distrib,pull]
    rw [show testAward tests ρ (fun a _ => ∑ c, mass i c * (tests a).bit c) i j =
        testAward tests ρ (readTest tests mass) i j from rfl]
    dsimp only [A₀,expected,common,k]
    abel
  have hm := p.base_margins (H := 8*γ) floors.2.2.1 (by rw [alpha]; exact floors.2.2.2.1)
  have margins := class_margins tests group (readTest tests mass) A₀ (fun i j => G i (p.matching j))
    hp hρ hg.le floors.2.2.2.2 high low hm.1 hm.2 i pi j openJ
  change (sameClass group tests i j → T' i j ≤ T' i i) ∧
    (¬sameClass group tests i j → T' i j+8*γ ≤ T' i i)
  dsimp only at margins
  rw [val,val]
  constructor
  · intro h; linarith [margins.1 h]
  · intro h
    have bound := margins.2 h
    change A₀ i j + testAward tests ρ (readTest tests mass) i j + 8*γ ≤ _ at bound
    linarith

end
end Cake.NearCubic.GroupPlan
