import Cake.NearCubic.Dialogue

namespace Cake.NearCubic.Dialogue
variable {ι X : Type*} {v : ι → Valuation} {P Q : X → Prop} {m k : ℕ} {d : Dialogue ι X}

theorem Checked.post (h : Checked v P m d) (f : ∀ x, P x → Q x) : Checked v Q m d := by
  induction h with
  | ret hp => exact .ret (f _ hp)
  | ask _ ih => exact .ask ih

theorem Checked.larger (h : Checked v P m d) (more : m ≤ k) : Checked v P k d := by
  induction h generalizing k with
  | ret hp => exact .ret hp
  | @ask n q next all ih =>
    cases k with
    | zero => omega
    | succ k => exact .ask (fun r hr => ih r hr (by omega))

/-- Two proofs about the same physical dialogue can be combined without
executing any of its queries a second time. -/
theorem Checked.and (a : Checked v P m d) (b : Checked v Q m d) :
    Checked v (fun x => P x ∧ Q x) m d := by
  induction a with
  | ret hp => cases b with | ret hq => exact .ret ⟨hp,hq⟩
  | ask _ ih => cases b with | ask legal => exact .ask (fun r hr => ih r hr (legal r hr))

end Cake.NearCubic.Dialogue
