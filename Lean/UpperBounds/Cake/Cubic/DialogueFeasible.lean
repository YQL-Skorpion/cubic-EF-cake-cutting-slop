import Cake.Cubic.DialogueBorel
import Cake.NearCubic.Gather

/-! Robertson–Webb Cut questions must have enough remaining value. This
certificate accompanies the query count certificate and is carried through
every branch with legal answers. -/

namespace Cake.NearCubic.Dialogue

open Cake.Cubic

variable {ι X Y : Type*}

def CutFeasible (v : ι → Valuation) : IntervalRW.Query ι → Prop
  | .eval .. => True
  | .cut i x amount => amount.val ≤ (v i).mass x.val 1

inductive Feasible (v : ι → Valuation) : Dialogue ι X → Prop where
  | ret (x : X) : Feasible v (.ret x)
  | ask {q next} (fits : CutFeasible v q)
      (future : ∀ r, LegalReply v q r → Feasible v (next r)) :
      Feasible v (.ask q next)

theorem Feasible.bind_all {v : ι → Valuation} {d : Dialogue ι X}
    (safe : Feasible v d) (f : X → Dialogue ι Y) (next : ∀ x, Feasible v (f x)) :
    Feasible v (d.bind f) := by
  induction safe with
  | ret x => exact next x
  | ask fits _ ih => exact .ask fits ih

theorem Feasible.bind_checked {v : ι → Valuation} {d : Dialogue ι X} {P : X → Prop} {k : ℕ}
    (safe : Feasible v d) (checked : Checked v P k d) (f : X → Dialogue ι Y)
    (next : ∀ x, P x → Feasible v (f x)) :
    Feasible v (d.bind f) := by
  induction checked with
  | ret good => exact next _ good
  | ask all ih =>
    cases safe with
    | ask here future =>
      exact .ask here (fun r hr => ih r hr (future r hr))

theorem Feasible.gather {ι X : Type} {v : ι → Valuation} {k : ℕ} {d : Fin k → Dialogue ι X}
    (each : ∀ i, Feasible v (d i)) :
    Feasible v (Dialogue.gather k d) := by
  induction k with
  | zero => exact .ret _
  | succ k ih =>
    exact (each 0).bind_all _ (fun _ => (ih (fun j => each j.succ)).bind_all _ (fun _ => .ret _))

end Cake.NearCubic.Dialogue
