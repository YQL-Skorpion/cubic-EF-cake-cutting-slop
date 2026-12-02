import Cake.NearCubic.Transport
import Cake.NearCubic.Verification
import Cake.NearCubic.ChartGeometry

/-! Normalize and restore every recorded cell in the current bills, with no
oracle queries. Scaling the dialogue preserves the exact branch length. -/
namespace Cake.NearCubic
noncomputable section
open Classical Physical
variable {I J X : Type*} {n : ℕ}

theorem Dialogue.Completes.of_inUnits (name : J → I) (unit : Units J) (v : I → Valuation)
    (d : Dialogue J X) {out q} (got : Completes v (d.inUnits name unit) out q) :
    Completes (unit.local name v) d out q := by
  induction d generalizing q with
  | ret x => cases got; exact .ret _
  | ask query next ih =>
    cases got with
    | ask legal rest => exact .ask (local_legal name unit v legal) (ih _ rest)

namespace Physical
def inRowUnits (u : Units (Fin n)) (c : Cell n) : Cell n :=
  ⟨c.interval,fun i => c.mass i/u.amount i⟩
def fromRowUnits (u : Units (Fin n)) (c : Cell n) : Cell n :=
  ⟨c.interval,fun i => c.mass i*u.amount i⟩

theorem inRowUnits_sound (u : Units (Fin n)) (v : Fin n → Valuation) (C : List (Cell n)) (h : Sound v C) :
    Sound (u.local id v) (C.map (inRowUnits u)) := by
  intro c mem i; obtain ⟨a,m,rfl⟩ := List.mem_map.mp mem
  rw [show (inRowUnits u a).interval.value (u.local id v i) = (u.amount i)⁻¹*a.interval.value (v i) from Valuation.withScale_mass _ _ _ _]
  change a.mass i / u.amount i = _
  rw [h a m i,div_eq_mul_inv,mul_comm]

theorem fromRowUnits_sound (u : Units (Fin n)) (v : Fin n → Valuation) (C : List (Cell n))
    (h : Sound (u.local id v) C) : Sound v (C.map (fromRowUnits u)) := by
  intro c mem i; obtain ⟨a,m,rfl⟩ := List.mem_map.mp mem
  change a.mass i * u.amount i = a.interval.value (v i)
  rw [h a m i]
  rw [show a.interval.value (u.local id v i) = (u.amount i)⁻¹*a.interval.value (v i) from Valuation.withScale_mass _ _ _ _]
  field_simp [(u.positive i).ne']

theorem inRowUnits_total (u : Units (Fin n)) (C : List (Cell n)) (i : Fin n) :
    total i (C.map (inRowUnits u)) = total i C/u.amount i := by
  induction C with
  | nil => simp [total]
  | cons a C ih => simpa [total,inRowUnits,add_div] using congrArg (a.mass i/u.amount i + ·) ih

theorem fromRowUnits_total (u : Units (Fin n)) (C : List (Cell n)) (i : Fin n) :
    total i (C.map (fromRowUnits u)) = total i C*u.amount i := by
  induction C with
  | nil => simp [total]
  | cons a C ih => simpa [total,fromRowUnits,add_mul] using congrArg (a.mass i*u.amount i + ·) ih

theorem inRowUnits_content {A : Type*} [AddCommMonoid A] (w : Content A) (u : Units (Fin n))
    (C : List (Cell n)) : w.cells (C.map (inRowUnits u)) = w.cells C := by simp [Content.cells,inRowUnits,Function.comp_def]

theorem fromRowUnits_content {A : Type*} [AddCommMonoid A] (w : Content A) (u : Units (Fin n))
    (C : List (Cell n)) : w.cells (C.map (fromRowUnits u)) = w.cells C := by simp [Content.cells,fromRowUnits,Function.comp_def]

end Physical
end
end Cake.NearCubic
