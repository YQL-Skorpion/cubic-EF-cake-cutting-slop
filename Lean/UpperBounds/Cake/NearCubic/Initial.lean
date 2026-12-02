import Cake.NearCubic.Transport
import Cake.NearCubic.Gather
import Cake.NearCubic.ProofRules
import Mathlib.Data.Fintype.EquivFin

/-! Initial physical normalization, including zero-total buyers. The zero
buyers receive empty allocations, except in the all-zero case. -/
namespace Cake.NearCubic.Initial
open Set IntervalRW
noncomputable section
open Classical
variable {n : ℕ}

private def beginPoint : UnitPoint := ⟨0,by norm_num⟩
private def endPoint : UnitPoint := ⟨1,by norm_num⟩

private def readWhole (i : Fin n) : Dialogue (Fin n) ℝ :=
  .ask (.eval i beginPoint endPoint (by change (0:ℝ) ≤ 1; norm_num)) fun
    | .value t => .ret t | .cut _ => .ret 0

def rootRead (n : ℕ) : Dialogue (Fin n) (Fin n → ℝ) := Dialogue.gather n readWhole

theorem rootRead_checked (v : Fin n → Valuation) :
    Dialogue.Checked v (fun readings => ∀ i, readings i = (v i).mass 0 1) n (rootRead n) := by
  have once i : Dialogue.Checked v (fun t => t=(v i).mass 0 1) 1 (readWhole i) := by
    apply Dialogue.Checked.ask; intro _ h; cases h; exact .ret rfl
  simpa only [rootRead,Nat.mul_one] using Dialogue.gather_checked v n 1 readWhole _ once

def positiveNames (tot : Fin n → ℝ) := Finset.univ.filter (fun i => 0 < tot i)

private def index (S : Finset (Fin n)) : {i // i ∈ S} ≃ Fin S.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

def includeName (S : Finset (Fin n)) (i : Fin S.card) : Fin n := ((index S).symm i).val

def extend (S : Finset (Fin n)) (X : Allocation (Fin S.card)) : Allocation (Fin n) :=
  fun i => if mem : i ∈ S then X (index S ⟨i,mem⟩) else ∅

private theorem extend_name (S : Finset (Fin n)) (X : Allocation (Fin S.card)) (i : Fin S.card) :
    extend S X (includeName S i) = X i := by
  simp [extend,includeName,((index S).symm i).property]

theorem extend_complete (S : Finset (Fin n)) (X : Allocation (Fin S.card)) (h : Complete X) :
    Complete (extend S X) := by
  constructor
  · intro i t ht
    unfold extend at ht; split at ht
    · exact h.bounded _ _ ht
    · simp at ht
  · intro x hx
    obtain ⟨i,t,mem,cover⟩ := h.covers x hx
    exact ⟨includeName S i,t,by rwa [extend_name],cover⟩
  · intro i t j u hi hj diff
    unfold extend at hi hj
    split at hi <;> (try simp at hi)
    split at hj <;> (try simp at hj)
    apply h.separate _ _ _ _ hi hj
    rcases diff with ne | ne
    · left; exact fun e => ne (congrArg Subtype.val ((index S).injective e))
    · exact Or.inr ne
  · intro i t u ht hu
    unfold extend at ht hu
    by_cases mem : i ∈ S
    · simp only [dif_pos mem] at ht hu; exact h.merged _ _ _ ht hu
    · simp [mem] at ht

private def whole (recipient : Fin n) : Allocation (Fin n) :=
  fun i => if i=recipient then {(0,1)} else ∅

private theorem whole_complete (r : Fin n) : Complete (whole r) := by
  constructor
  · intro i t mem
    by_cases h : i=r <;> simp [whole,h] at mem
    subst t; norm_num
  · intro x hx; exact ⟨r,(0,1),by simp [whole],hx⟩
  · intro i t j u hi hj diff
    by_cases ir : i=r <;> simp [whole,ir] at hi
    by_cases jr : j=r <;> simp [whole,jr] at hj
    simp [ir,jr,hi,hj] at diff
  · intro i t u ht hu
    by_cases ir : i=r <;> simp [whole,ir] at ht hu
    simp [ht,hu]

theorem Valuation.zero_pieces (v : Valuation) (zero : v.mass 0 1=0)
    {I : Type*} {X : Allocation I} (h : Complete X) (i : I) :
    bundleValue v (X i)=0 := by
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨lo,lt,hi⟩ := h.bounded i a ha
  have first := v.mass_add lo lt.le
  have second := v.mass_add (lo.trans lt.le) hi
  have nonneg := v.mass_nonneg a.1 a.2
  linarith [v.mass_nonneg 0 a.1,v.mass_nonneg a.2 1]

private def units (tot : Fin n → ℝ) : Units (Fin (positiveNames tot).card) where
  amount j := tot (includeName _ j)
  positive j := (Finset.mem_filter.mp (((index (positiveNames tot)).symm j).property)).2

private theorem bundle_in_units {I J : Type*} (names : J → I) (u : Units J) (v : I → Valuation)
    (j : J) (s : Finset (ℝ × ℝ)) :
    bundleValue (u.local names v j) s = (u.amount j)⁻¹ * bundleValue (v (names j)) s := by
  unfold bundleValue
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => Valuation.withScale_mass ..)

def normalize (hn : 0<n) (strategy : ∀ m, 0<m → Dialogue (Fin m) (Allocation (Fin m))) :
    Dialogue (Fin n) (Allocation (Fin n)) :=
  (rootRead n).bind fun tot =>
    let S := positiveNames tot
    if h : 0<S.card then
      ((strategy S.card h).inUnits (includeName S) (units tot)).bind (fun X => .ret (extend S X))
    else .ret (whole ⟨0,hn⟩)

theorem normalized_input (hn : 0<n) (strategy : ∀ m, 0<m → Dialogue (Fin m) (Allocation (Fin m)))
    (cost : ℕ → ℕ) (mono : Monotone cost)
    (valid : ∀ m hm (w : Fin m → Valuation), (∀ i, (w i).mass 0 1=1) →
      Dialogue.Checked w (fun X => Complete X ∧ IsEnvyFree w X) (cost m) (strategy m hm)) :
    SolvesWithin (normalize hn strategy).compile (n+cost n) := by
  apply Dialogue.solves_of_checked
  intro v
  apply (rootRead_checked v).bind
  intro tot read
  let S := positiveNames tot
  dsimp only
  split
  next has =>
    let name := includeName S
    let unit := units tot
    let w := unit.local name v
    have norm (i : Fin S.card) : (w i).mass 0 1=1 := by
      have h : (w i).mass 0 1 = (tot (name i))⁻¹ * (v (name i)).mass 0 1 := Valuation.withScale_mass ..
      rw [h,←read]; exact inv_mul_cancel₀ (unit.positive i).ne'
    have asked := (valid _ has w norm).inUnits name unit v
    have sz : S.card ≤ n := by simpa using Finset.card_le_univ S
    apply (asked.larger (mono sz)).bind (n := 0)
    rintro X ⟨good,fair⟩
    apply Dialogue.Checked.ret
    have finished := extend_complete S X good
    refine ⟨finished,?_⟩
    intro i j
    change bundleValue (v i) (extend S X j) ≤ bundleValue (v i) (extend S X i)
    by_cases hi : i ∈ S
    · let ii := index S ⟨i,hi⟩
      have ei : name ii=i := by simp [ii,name,includeName]
      by_cases hj : j ∈ S
      · let jj := index S ⟨j,hj⟩
        have f := fair ii jj
        change bundleValue (unit.local name v ii) _ ≤ bundleValue (unit.local name v ii) _ at f
        rw [bundle_in_units,bundle_in_units,ei] at f
        have h := (mul_le_mul_iff_right₀ (inv_pos.mpr (unit.positive ii))).mp f
        simpa only [extend,dif_pos hi,dif_pos hj,ii,jj] using h
      · simp only [extend,dif_neg hj,dif_pos hi,bundleValue,Finset.sum_empty]
        exact Finset.sum_nonneg (fun a _ => (v i).mass_nonneg a.1 a.2)
    · have zero : (v i).mass 0 1=0 := by
        have z : ¬0 < tot i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        exact le_antisymm ((read i) ▸ le_of_not_gt z) ((v i).mass_nonneg ..)
      rw [Valuation.zero_pieces (v i) zero finished,Valuation.zero_pieces (v i) zero finished]
  next none =>
    apply Dialogue.Checked.ret
    have wholeOK := whole_complete (⟨0,hn⟩ : Fin n)
    refine ⟨wholeOK,?_⟩
    intro i j
    have z : ¬0<tot i := fun h => none (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    have zero := le_antisymm ((read i) ▸ le_of_not_gt z) ((v i).mass_nonneg ..)
    rw [Valuation.zero_pieces (v i) zero wholeOK,Valuation.zero_pieces (v i) zero wholeOK]

end
end Cake.NearCubic.Initial
