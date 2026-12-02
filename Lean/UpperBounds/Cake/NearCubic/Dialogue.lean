import Cake.NearCubic.Oracle

/-! Compiling a deterministic adaptive query tree into the ordinary history-based
Robertson–Webb model. Returns are free and each oracle node costs exactly one. -/
namespace Cake.NearCubic
open IntervalRW
noncomputable section

inductive Dialogue (ι X : Type*) where
  | ret (x : X)
  | ask (q : Query ι) (next : Reply → Dialogue ι X)

namespace Dialogue
variable {ι X Y : Type*}

def bind (d : Dialogue ι X) (f : X → Dialogue ι Y) : Dialogue ι Y :=
  match d with
  | .ret x => f x
  | .ask q next => .ask q (fun r => bind (next r) f)

def after (d : Dialogue ι X) (r : Reply) : Dialogue ι X :=
  match d with
  | .ret x => .ret x
  | .ask _ next => next r

/-- Histories are newest-first, as in the original project. -/
def state (d : Dialogue ι X) : List Reply → Dialogue ι X
  | [] => d
  | r :: h => after (state d h) r

def compile (d : Dialogue ι (Allocation ι)) : IntervalRW.Protocol ι := fun h =>
  match state d h with
  | .ret x => .done x
  | .ask q _ => .ask q

inductive Checked (v : ι → Valuation) (post : X → Prop) : ℕ → Dialogue ι X → Prop where
  | ret {n x} (hx : post x) : Checked v post n (.ret x)
  | ask {n q next} (all : ∀ r, LegalReply v q r → Checked v post n (next r)) :
      Checked v post (n+1) (.ask q next)

theorem Checked.bind {v : ι → Valuation} {p : X → Prop} {p' : Y → Prop}
    {d : Dialogue ι X} {m n : ℕ} (check : Checked v p m d) (f : X → Dialogue ι Y)
    (next : ∀ x, p x → Checked v p' n (f x)) :
    Checked v p' (m+n) (d.bind f) := by
  induction check with
  | @ret j x hx =>
    have h := next x hx
    have liftOne : ∀ {a} {s : Dialogue ι Y}, Checked v p' a s → Checked v p' (a+1) s := by
      intro a s hs
      induction hs with
      | ret hy => exact .ret hy
      | ask _ ih => exact .ask ih
    change Checked v p' (j+n) (f x)
    induction j with
    | zero => simpa
    | succ j ih => exact Nat.succ_add j n ▸ liftOne ih
  | @ask m q k all ih =>
    change Checked v p' (m+1+n) (.ask q _)
    rw [show m+1+n = (m+n)+1 by omega]
    exact .ask ih

theorem remaining {v : ι → Valuation} {post : Allocation ι → Prop} {n : ℕ}
    {d : Dialogue ι (Allocation ι)} (checked : Checked v post n d) {h : List Reply}
    (run : Run v d.compile h) :
    h.length ≤ n ∧ Checked v post (n-h.length) (state d h) := by
  induction run with
  | start => exact ⟨Nat.zero_le _, by simpa [state] using checked⟩
  | @step old q r path action legal ih =>
    obtain ⟨hlen,cert⟩ := ih
    generalize eq : state d old = s at cert
    generalize fuel : n - old.length = budget at cert
    cases cert with
    | ret hx => simp [compile,eq] at action
    | @ask b q' next valid =>
      simp [compile,eq] at action
      subst q'
      have hc := valid r legal
      exact ⟨by simp; omega, by simpa [state,eq,after,show n-(old.length+1)=b by omega] using hc⟩

theorem solves_of_checked {n : ℕ} (d : Dialogue ι (Allocation ι))
    (valid : ∀ v, Checked v (fun X => Complete X ∧ IsEnvyFree v X) n d) :
    SolvesWithin d.compile n := by
  intro v h path
  obtain ⟨hlen, cert⟩ := remaining (valid v) path
  generalize eq : state d h = s at cert
  generalize fuel : n - h.length = budget at cert
  cases cert with
  | @ret b result good =>
    constructor
    · intro X done
      have same : result = X := by simpa [compile, eq] using done
      exact same ▸ good
    · intro q ask; simp [compile,eq] at ask
  | ask all =>
    constructor
    · intro X done; simp [compile,eq] at done
    · intro q ask; omega

end Dialogue
end
end Cake.NearCubic
