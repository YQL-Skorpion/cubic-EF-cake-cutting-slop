import Cake.NearCubic.GroupFrozen
import Cake.NearCubic.MeasuredTest

/-! Fixed color slots across a sequence of restarts. The first k slots are
label additions. Of the other k slots, exactly one per current class receives
the constant bank rate; unused slots are identically zero. -/
namespace Cake.NearCubic.Rounding
noncomputable section
open Classical Finset Physical GroupPlan
open scoped BigOperators
variable {n k d : ℕ} {B : Type*}

def classKey (name : Fin n ↪ Fin k) (sig : Signature n) (j : Fin k) : Option (List Bool) :=
  if h : ∃ i, name i = j then some (sig (Classical.choose h)) else none

theorem classKey_name (name : Fin n ↪ Fin k) (sig : Signature n) (i : Fin n) :
    classKey name sig (name i) = some (sig i) := by
  have h : ∃ l, name l = name i := ⟨i,rfl⟩
  simp only [classKey,dif_pos h,name.injective (Classical.choose_spec h)]

theorem classKey_none (name : Fin n ↪ Fin k) (sig : Signature n) {j : Fin k}
    (h : ¬ ∃ i, name i = j) : classKey name sig j = none := dif_neg h

def bankRep (name : Fin n ↪ Fin k) (sig : Signature n) (j : Fin k) : Fin k :=
  Classical.choose (show ∃ l, classKey name sig l = classKey name sig j from ⟨j,rfl⟩)

theorem bankRep_eq (name : Fin n ↪ Fin k) (sig : Signature n) (i j : Fin k) :
    bankRep name sig i = bankRep name sig j ↔ classKey name sig i = classKey name sig j := by
  have spec (j) : classKey name sig (bankRep name sig j) = classKey name sig j :=
    Classical.choose_spec (show ∃ l, classKey name sig l = classKey name sig j from ⟨j,rfl⟩)
  constructor
  · intro h; rw [←spec i,←spec j,h]
  · intro h; unfold bankRep; congr 1; simp only [h]

def bankSlots (name : Fin n ↪ Fin k) (sig : Signature n) : Finset (Fin k) := univ.image (bankRep name sig)

def labelColor (j : Fin k) : Fin (k+k) := finSumFinEquiv (.inl j)
def bankColor (j : Fin k) : Fin (k+k) := finSumFinEquiv (.inr j)

def ratesToPlan {m : ℕ} (labelRate : Fin k → Fin m → ℝ) (live : Finset (Fin k)) (γ : ℝ)
    (zero : ∀ j a, 0 ≤ labelRate j a) (γ0 : 0 ≤ γ)
    (total : ∀ a, (∑ j, labelRate j a) + (live.card:ℝ)*γ = 1) : Plan m (k+k) where
  rate a j := Sum.elim (fun l => labelRate l a) (fun g => if g ∈ live then γ else 0) (finSumFinEquiv.symm j)
  nonneg a j := by cases finSumFinEquiv.symm j with
                   | inl l => exact zero _ _
                   | inr g => change 0 ≤ if g ∈ live then γ else 0; split <;> first | assumption | exact le_rfl
  total a := by
    let f : Fin (k+k) → ℝ := fun j =>
      Sum.elim (fun l => labelRate l a) (fun g => if g ∈ live then γ else 0) (finSumFinEquiv.symm j)
    change ∑ j, f j = 1
    rw [←finSumFinEquiv.sum_comp f,Fintype.sum_sum_type]
    simp only [f,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    simpa [←Finset.sum_filter] using total a

def bankRate (β : ℝ) (k b l : ℕ) : ℝ :=
  (β/(16*(k:ℝ)*((k:ℝ)+1)))*gapSize b l/64

/-- Comparisons use the original fixed table renamed by the prepared matching.
The class key has a separate common value for all frozen null labels. -/
def splitRequest (name : Fin n ↪ Fin k) (live : Fin n → Fin k → Prop) (fixed : Fin n → Fin k → ℝ)
    (β : ℝ) (b : ℕ) : Request n (k+k) :=
  fun l sig _ V =>
    let γ := bankRate β k b l
    (∀ i j, V i (bankColor j) = if j ∈ bankSlots name sig then γ else 0) ∧
    ∀ i j, live i j →
      let value := fun j => fixed i j + V i (labelColor j)
      (classKey name sig (name i) = classKey name sig j → value j ≤ value (name i)) ∧
      (classKey name sig (name i) ≠ classKey name sig j → value j + 8*γ ≤ value (name i))

theorem request_of_grants {m : ℕ} (atoms : Fin m → Cell n) (name : Fin n ↪ Fin k) (sig : Signature n)
    (graph : Fin n → Fin k → Prop) (fixed : Fin n → Fin k → ℝ) (β : ℝ) (b l : ℕ)
    (normalized : ∀ i, (∑ a, (atoms a).mass i) = 1) (γ0 : 0 ≤ bankRate β k b l)
    (grant : Fin k → Fin m → ℝ) (zero : ∀ j a, 0 ≤ grant j a)
    (total : ∀ a, (∑ j, grant j a) + ((bankSlots name sig).card:ℝ)*bankRate β k b l = 1)
    (margins : ∀ i j, graph i j →
      let value := fun j => fixed i j + ∑ a, (atoms a).mass i * grant j a
      (classKey name sig (name i) = classKey name sig j → value j ≤ value (name i)) ∧
      (classKey name sig (name i) ≠ classKey name sig j → value j + 8*bankRate β k b l ≤ value (name i))) :
    ∃ p : Plan m (k+k), splitRequest name graph fixed β b l sig [] (grantTable atoms p) := by
  let p := ratesToPlan grant (bankSlots name sig) (bankRate β k b l) zero γ0 total
  refine ⟨p,?_,?_⟩
  · intro i j
    simp only [grantTable,p,bankColor,ratesToPlan,Equiv.symm_apply_apply,Sum.elim_inr,←Finset.mul_sum,normalized,mul_one]
  · intro i j g
    simpa only [grantTable,p,labelColor,ratesToPlan,Equiv.symm_apply_apply,Sum.elim_inl,mul_comm] using margins i j g

/-- The physical test history retains the ledger and margin of each test
as well as the exact relation it imposed on preexisting signatures. -/
theorem TestHistory.members [NeZero n] {v : Fin n → Valuation} {g : ℝ} {s e : Signature n}
    {logs : List (PhysicalTest n)} (h : TestHistory v g s e logs) :
    ∀ z ∈ logs, Sound v z.chart ∧ (∀ i, g ≤ |total i z.chart-z.center|) ∧
      ∃ h : Signature n, (classes h).card < (classes (z.extend h)).card := by
  induction h with
  | empty => simp
  | @add a b rest t sound gap growth tail ih =>
    intro z mem; rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨sound,gap,_,growth⟩
    · exact ih _ mem

theorem TestHistory.same_iff [NeZero n] {v : Fin n → Valuation} {g : ℝ} {s e : Signature n}
    {logs : List (PhysicalTest n)} (h : TestHistory v g s e logs) (i j : Fin n) :
    e i=e j ↔ s i=s j ∧ ∀ z∈logs, (z.center<total i z.chart ↔ z.center<total j z.chart) := by
  induction h with
  | empty => simp
  | add t ledger gap grow tail ih =>
    rw [ih]
    simp only [PhysicalTest.extend,List.cons.injEq,List.mem_cons,forall_eq_or_imp,decide_eq_decide]
    tauto

end
end Cake.NearCubic.Rounding
