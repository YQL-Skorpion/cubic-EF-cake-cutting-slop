import Cake.Cubic.DialogueFeasible
import Cake.Cubic.CertificateSampleQueries

/-! Every Cut used to mark a priced chart sample is strictly feasible. -/

namespace Cake.NearCubic.Physical

open Cake.Cubic Set

variable {n : ℕ}

theorem readPrefix_feasible (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n)) (x : ℝ) :
    Dialogue.Feasible v (readPrefix i C x) := by
  induction C generalizing x with
  | nil => exact .ret _
  | cons c cs ih =>
    simp only [readPrefix]
    split
    · exact .ask trivial (fun r _ => by cases r <;> apply Dialogue.Feasible.ret)
    · exact (ih _).bind_all _ (fun _ => .ret _)

theorem separate_feasible (v : Fin n → Valuation) (C : List (Cell n)) (x : ℝ) :
    Dialogue.Feasible v (separate C x) := by
  induction C generalizing x with
  | nil => exact .ret _
  | cons c cs ih =>
    simp only [separate]
    split
    · exact (Dialogue.Feasible.gather (fun i => readPrefix_feasible v i [c] x)).bind_all _
        (fun _ => .ret _)
    · exact (ih _).bind_all _ (fun _ => .ret _)

theorem mark_feasible (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (sound : Sound v C) (a : ℝ) (nonnegative : 0 ≤ a) (fits : a ≤ total i C) :
    Dialogue.Feasible v (mark i C a) := by
  induction C generalizing a with
  | nil => exact .ret _
  | cons c cs ih =>
    have tail : Sound v cs := fun d mem => sound d (List.mem_cons_of_mem _ mem)
    have cell := sound c (by simp) i
    simp only [mark]
    split
    · exact .ret _
    · rename_i nonzero
      split
      · rename_i enough
        have remain : a - c.mass i ≤ total i cs := by
          change a ≤ c.mass i + total i cs at fits
          linarith
        exact (ih tail _ (sub_nonneg.mpr enough) remain).bind_all _ (fun _ => .ret _)
      · rename_i insufficient
        apply Dialogue.Feasible.ask
        · show max a 0 ≤ (v i).mass c.interval.left.val 1
          rw [max_eq_left nonnegative]
          have later := (v i).mass_add c.interval.order c.interval.right.property.2
          have extra := (v i).mass_nonneg c.interval.right.val 1
          change c.mass i = (v i).mass c.interval.left.val c.interval.right.val at cell
          linarith [lt_of_not_ge insufficient]
        · intro r _
          rcases r with _ | (_ | _) <;> exact .ret _

end Cake.NearCubic.Physical

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical

theorem pricedChartSample_feasible {n : ℕ} (v : Fin n → Valuation) (i : Fin n) (C : List (Cell n))
    (sound : Sound v C) (nonnegative : 0 ≤ total i C) (u : UnitPoint) :
    Dialogue.Feasible v (pricedChartSample i C u) := by
  apply (mark_feasible v i C sound _ (mul_nonneg u.property.1 nonnegative)
    (mul_le_of_le_one_left nonnegative u.property.2)).bind_all
  intro raw
  apply (separate_feasible v C _).bind_all
  intro out
  exact .ret _

end Cake.Cubic
