import Cake.IntervalProtocol
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The ordinary Robertson–Webb oracle for the upper bound. A profile consists of actual
finite measures on the real line, restricted to the cake. Null intervals and zero-total
rows are allowed. An inverse query may have many legal replies. -/

namespace Cake.NearCubic
open MeasureTheory Set Cake.IntervalRW
noncomputable section

structure Valuation where
  measure : Measure ℝ
  finite : IsFiniteMeasure measure
  atomless : NullSingletonClass measure

attribute [instance] Valuation.finite Valuation.atomless

/-- Endpoint conventions do not affect a valuation. -/
def Valuation.mass (v : Valuation) (x y : ℝ) : ℝ := v.measure.real (Ioc x y)

theorem Valuation.mass_nonneg (v : Valuation) (x y : ℝ) : 0 ≤ v.mass x y :=
  measureReal_nonneg

@[simp] theorem Valuation.mass_self (v : Valuation) (x : ℝ) : v.mass x x = 0 := by
  simp [Valuation.mass]

theorem Valuation.mass_add (v : Valuation) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    v.mass x y + v.mass y z = v.mass x z := by
  unfold Valuation.mass
  rw [← measureReal_union (Set.Ioc_disjoint_Ioc_of_le (le_refl y)) measurableSet_Ioc,
    Set.Ioc_union_Ioc_eq_Ioc hxy hyz]

theorem Valuation.mass_continuous (v : Valuation) (a b : ℝ) :
    ContinuousOn (v.mass a) (Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive (μ := v.measure) (a := a) (b := b)
    (f := fun _ => (1 : ℝ)) (integrableOn_const (by simp))
  change ContinuousOn (fun x => v.measure.real (Ioc a x)) _
  simpa using h

theorem Valuation.cut_exists (v : Valuation) {x z a : ℝ} (order : x ≤ z)
    (ha : 0 ≤ a) (fits : a ≤ v.mass x z) :
    ∃ y ∈ Icc x z, v.mass x y = a :=
  intermediate_value_Icc order (v.mass_continuous x z) ⟨by simpa using ha, fits⟩

inductive LegalReply {ι : Type*} (v : ι → Valuation) : Query ι → Reply → Prop where
  | eval (i : ι) (x y : UnitPoint) (h : x.val ≤ y.val) :
      LegalReply v (.eval i x y h) (.value ((v i).mass x y))
  | cut (i : ι) (x : UnitPoint) (a : RequestedValue) (y : ℝ)
      (within : y ∈ Icc x.val 1) (amount : (v i).mass x y = a.val) :
      LegalReply v (.cut i x a) (.cut (some y))
  | failed (i : ι) (x : UnitPoint) (a : RequestedValue)
      (tooLarge : (v i).mass x 1 < a.val) : LegalReply v (.cut i x a) (.cut none)

theorem legalReply_total {ι : Type*} (v : ι → Valuation) (q : Query ι) :
    ∃ r, LegalReply v q r := by
  cases q with
  | eval i x y h => exact ⟨_, .eval i x y h⟩
  | cut i x a =>
    by_cases fits : a.val ≤ (v i).mass x 1
    · obtain ⟨y, hy, hm⟩ := (v i).cut_exists x.property.2 a.property fits
      exact ⟨_, .cut i x a y hy hm⟩
    · exact ⟨_, .failed i x a (lt_of_not_ge fits)⟩

def bundleValue (v : Valuation) (S : Finset (ℝ × ℝ)) : ℝ :=
  ∑ t ∈ S, v.mass t.1 t.2

def IsEnvyFree {ι : Type*} (v : ι → Valuation) (X : Allocation ι) : Prop :=
  ∀ i j, bundleValue (v i) (X j) ≤ bundleValue (v i) (X i)

inductive Run {ι : Type*} (v : ι → Valuation) (p : IntervalRW.Protocol ι) : List Reply → Prop where
  | start : Run v p []
  | step {h q r} : Run v p h → p h = .ask q → LegalReply v q r → Run v p (r :: h)

/-- The protocol is fixed before the profile and the legal replies are chosen. The
second clause forces termination, even on a run that repeatedly chooses plateau endpoints. -/
def SolvesWithin {ι : Type*} (p : IntervalRW.Protocol ι) (budget : ℕ) : Prop :=
  ∀ (v : ι → Valuation) (h : List Reply), Run v p h →
    (∀ X, p h = .done X → Complete X ∧ IsEnvyFree v X) ∧
    (∀ q, p h = .ask q → h.length < budget)

/-- The precise uniform query upper bound to be established for the supplied paper. -/
def NearCubicUpperBound : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, 0 < n → ∃ p : IntervalRW.Protocol (Fin n),
    SolvesWithin p (c * n ^ 3 * (1 + Nat.log2 n) ^ 2)

end
end Cake.NearCubic
