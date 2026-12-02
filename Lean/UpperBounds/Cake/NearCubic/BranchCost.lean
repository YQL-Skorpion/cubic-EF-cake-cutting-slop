import Cake.NearCubic.Verification
import Cake.NearCubic.ProofRules

/-! Branch-sensitive scalar query accounting. In particular a split may cost
more when its physically returned partition contains more groups. -/
namespace Cake.NearCubic.Dialogue
variable {I X Y : Type*} {v : I → Valuation} {d : Dialogue I X} {k : ℕ} {x : X}

theorem Completes.checked {P : X → Prop} {m} (done : Completes v d x k)
    (valid : Checked v P m d) : P x ∧ k ≤ m := by
  induction done generalizing m with
  | ret => cases valid with | ret hp => exact ⟨hp,Nat.zero_le _⟩
  | ask legal _ ih =>
    cases valid with
    | ask choices =>
      have h := ih (choices _ legal)
      exact ⟨h.1,Nat.succ_le_succ h.2⟩

theorem Completes.bind_iff (f : X → Dialogue I Y) {q : ℕ} {y : Y} :
    Completes v (d.bind f) y q ↔
      ∃ x a b, Completes v d x a ∧ Completes v (f x) y b ∧ q=a+b := by
  induction d generalizing q with
  | ret t =>
    constructor
    · intro h; exact ⟨_,0,q,.ret t,h,(Nat.zero_add _).symm⟩
    · rintro ⟨_,_,_,left,right,rfl⟩
      cases left; simpa only [Nat.zero_add,Dialogue.bind] using right
  | ask u next ih =>
    constructor
    · intro done
      change Completes v (.ask u _) y q at done
      cases done with
      | ask legal tail =>
        obtain ⟨x,a,b,left,right,eq⟩ := (ih _).mp tail
        exact ⟨x,a+1,b,.ask legal left,right,by omega⟩
    · rintro ⟨x,a,b,left,right,rfl⟩
      cases left with
      | ask legal tail =>
        rw [Nat.succ_add]
        exact .ask legal ((ih _).mpr ⟨_,_,_,tail,right,rfl⟩)

theorem Completes.map_iff {f : X → Y} {y q} :
    Completes v (d.bind (fun x => .ret (f x))) y q ↔ ∃ x, Completes v d x q ∧ y = f x := by
  rw [Completes.bind_iff]
  constructor
  · rintro ⟨x,a,b,first,last,rfl⟩; cases last; exact ⟨x,first,rfl⟩
  · rintro ⟨x,first,rfl⟩; exact ⟨x,q,0,first,.ret _,rfl⟩

end Cake.NearCubic.Dialogue
