import Cake.NearCubic.Dialogue
import Mathlib.MeasureTheory.Measure.Real

/-! Running a subprotocol on a named subset of the buyers in its own units.
Normalization uses a recorded scale for each local row. Scalar query counts
and arbitrary legal plateau replies are preserved exactly. -/
namespace Cake.NearCubic
open MeasureTheory IntervalRW
noncomputable section
variable {I J X : Type*}

def Valuation.withScale (v : Valuation) (c : NNReal) : Valuation where
  measure := c • v.measure
  finite := inferInstance
  atomless := ⟨fun x => by simp [Measure.smul_apply]⟩

@[simp] theorem Valuation.withScale_mass (v : Valuation) (c : NNReal) (x y : ℝ) :
    (v.withScale c).mass x y = (c : ℝ) * v.mass x y := by simp [Valuation.mass,Valuation.withScale]

/-- A unit is the physical value of one local unit. -/
structure Units (J : Type*) where
  amount : J → ℝ
  positive : ∀ j, 0 < amount j

def Units.local (unit : Units J) (name : J → I) (v : I → Valuation) (j : J) : Valuation :=
  (v (name j)).withScale ⟨(unit.amount j)⁻¹,inv_nonneg.mpr (unit.positive j).le⟩

def liftQuery (name : J → I) (unit : Units J) : Query J → Query I
  | .eval j a b h => .eval (name j) a b h
  | .cut j a z => .cut (name j) a ⟨unit.amount j*z.val,mul_nonneg (unit.positive j).le z.property⟩

def localReply (unit : Units J) : Query J → Reply → Reply
  | .eval j _ _ _, .value t => .value ((unit.amount j)⁻¹*t)
  | _,r => r

def Dialogue.inUnits (name : J → I) (unit : Units J) : Dialogue J X → Dialogue I X
  | .ret x => .ret x
  | .ask q next => .ask (liftQuery name unit q) (fun r => (next (localReply unit q r)).inUnits name unit)

theorem local_legal (name : J → I) (unit : Units J) (v : I → Valuation)
    {q : Query J} {r : Reply} (h : LegalReply v (liftQuery name unit q) r) :
    LegalReply (unit.local name v) q (localReply unit q r) := by
  cases q with
  | eval j x y hxy =>
    cases h
    have vals : (unit.local name v j).mass x y = (unit.amount j)⁻¹ * (v (name j)).mass x y := by
      exact (Valuation.withScale_mass _ _ _ _)
    change LegalReply _ _ (.value ((unit.amount j)⁻¹ * (v (name j)).mass x y))
    rw [← vals]; exact .eval j x y hxy
  | cut j x z =>
    cases h with
    | cut _ _ _ y hy amount =>
      apply LegalReply.cut _ _ _ _ hy
      simp only [Units.local,Valuation.withScale_mass]
      change (unit.amount j)⁻¹ * (v (name j)).mass x y = z.val
      rw [amount]; simp [(unit.positive j).ne']
    | failed _ _ _ tooLarge =>
      apply LegalReply.failed
      simp only [Units.local,Valuation.withScale_mass]
      change (v (name j)).mass x 1 < unit.amount j*z.val at tooLarge
      exact (inv_mul_lt_iff₀ (unit.positive j)).mpr tooLarge

theorem Dialogue.Checked.inUnits (name : J → I) (unit : Units J) (v : I → Valuation)
    {P : X → Prop} {d : Dialogue J X} {q : ℕ} (good : Dialogue.Checked (unit.local name v) P q d) :
    Dialogue.Checked v P q (d.inUnits name unit) := by
  induction good with
  | ret x => exact .ret x
  | ask _ ih =>
    apply Dialogue.Checked.ask
    intro reply legal
    exact ih _ (local_legal name unit v legal)

end
end Cake.NearCubic
