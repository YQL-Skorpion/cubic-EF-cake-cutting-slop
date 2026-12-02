import Cake.SingleLog.WholeBankCases
import Cake.SingleLog.DispatchSplit
import Cake.SingleLog.NullTerminal

/-! The ordinary program is needed only in a positive elementary market with
at least two buyers. Every prescribed input and every other ordinary input
has a concrete, unconditional Robertson–Webb stage below. -/
namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Recursion NearCubic.Dialogue NearCubic.Certificates
open Preparation Classical
noncomputable section
variable {n b : ℕ} {B : Type} [DecidableEq B]

abbrev StageProgram (_s : Market n) := Dialogue (Fin n) (Step (Node n) (Allocation (Fin n)))

def WholeTicket.run {s : Market n} {order : Option (Instruction s.k)} (z : WholeTicket s order b B) :
    StageProgram s := by
  letI : NeZero s.bank.length := ⟨z.atoms.ne'⟩
  letI : NeZero (positiveSet z.plan.call.bank).card := ⟨z.buyers.ne'⟩
  exact dispatchSplit (present s z.plan.M s.bank) z.plan.call

theorem WholeTicket.checked {s : Market n} {order : Option (Instruction s.k)} (z : WholeTicket s order b B)
    (f : Program n) (v : Fin n → Valuation) (old : Eligible v s) {ρ : ℝ} {base fee : ℕ}
    (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q} (path : Completes v z.run o q) :
    Checks b f v ρ base fee ⟨s,order⟩ o q := by
  letI : NeZero s.bank.length := ⟨z.atoms.ne'⟩
  letI : NeZero (positiveSet z.plan.call.bank).card := ⟨z.buyers.ne'⟩
  apply present_checks s z.plan.M s.bank (fun _ => rfl) order
  exact dispatchSplit_spec (present s z.plan.M s.bank) z.plan.call order f v
    (present_eligible s z.plan.M s.bank v old old.bankSound (fun _ => rfl)) rfl rfl
    (List.ofFn_get s.bank) z.plan.unit z.plan.fine z.separates z.incoming large path

/-- Choose among fractional certificates in the recorded tables. An invalid
transcript can have no such certificate. -/
def useWhole (s : Market n) (order : Option (Instruction s.k)) (b : ℕ) (B : Type) [DecidableEq B] :
    StageProgram s :=
  if h : Nonempty (WholeTicket s order b B) then (Classical.choice h).run else .ret (.done (fun _ => ∅))

theorem useWhole_checked (s : Market n) (order : Option (Instruction s.k))
    (has : Nonempty (WholeTicket s order b B)) (f : Program n) (v : Fin n → Valuation) (old : Eligible v s)
    {ρ : ℝ} {base fee : ℕ} (large : 512*DivisionData.factor (b:=b) ≤ fee) {o q}
    (path : Completes v (useWhole s order b B) o q) : Checks b f v ρ base fee ⟨s,order⟩ o q := by
  rw [useWhole,dif_pos has] at path
  exact (Classical.choice has).checked f v old large path

def dispatch (b : ℕ) (elementary : (s : Market n) → StageProgram s) : Program n
  | ⟨s,some p⟩ => useWhole s (some p) b Bool
  | ⟨s,none⟩ =>
    if s.k=1 then .ret (.done s.singletonAllocation)
    else if ∀ i, total i s.bank=0 then .ret (.done (s.exactAllocation s.incumbent (nullGrant s)))
    else if ¬ ∀ i, 0 < total i s.bank then useWhole s none b Unit
    else if Elementary s.graph then elementary s else useWhole s none b (Finset (Fin s.k))

theorem dispatch_checked (level : 5 ≤ b) (elementary : (s : Market n) → StageProgram s)
    (v : Fin n → Valuation) (f : Program n) {ρ : ℝ} {base fee : ℕ}
    (large : 512*DivisionData.factor (b:=b) ≤ fee)
    (solve : ∀ s, 1<s.k → Market.Ready v s → ∀ o q, Completes v (elementary s) o q →
      Checks b f v ρ base fee (ordinary s) o q)
    (z : Node n) (valid : z.ready b v) {o q} (path : Completes v (dispatch b elementary z) o q) :
    Checks b f v ρ base fee z o q := by
  obtain ⟨s,_|p⟩ := z
  · simp only [dispatch] at path
    split at path
    · rename_i one
      cases path; exact terminal b f v s valid.1 one ρ base fee
    split at path
    · rename_i zero
      cases path; exact null_terminal b f v s valid.1 zero ρ base fee
    rename_i nonzero
    split at path
    · rename_i nonpos
      push Not at nonzero nonpos
      obtain ⟨i,hi⟩ := nonzero
      have pos := lt_of_le_of_ne (total_nonneg _ _ valid.1.bankSound i) (Ne.symm hi)
      exact useWhole_checked s none (mixed_ticket valid.1 ⟨i,pos⟩ (by simpa using nonpos)) f v valid.1 large path
    rename_i all
    have positive : ∀ i,0 < total i s.bank := by simpa using all
    split at path
    · rename_i elem
      exact solve s (by have := s.positive; omega)
        ⟨valid.1.fixedSound,valid.1.bankSound,fun _ => positive,valid.1.feasible,valid.1.near,elem,valid.1.disjoint⟩ _ _ path
    · rename_i disconnected
      exact useWhole_checked s none (component_ticket level valid.1 positive disconnected) f v valid.1 large path
  · exact useWhole_checked s (some p) (prescribed_ticket p valid) f v valid.1 large path

/-- It suffices to supply the stage on positive elementary markets. This
quantifies over the same public program and all of its legal reply paths. -/
theorem from_elementary (level : 5 ≤ b) {ρ : ℝ} {base fee : ℕ} (hρ : 0<ρ) (lt : ρ<1)
    (large : 512*DivisionData.factor (b:=b) ≤ fee)
    (elementary : ∀ n, (s : Market n) → StageProgram s)
    (solve : ∀ n v s, 1<s.k → Market.Ready v s → ∀ o q, Completes v (elementary n s) o q →
      Checks b (dispatch b (elementary n)) v ρ base fee (ordinary s) o q) : UpperBound := by
  apply from_market_programs b hρ lt (fun n _ => dispatch b (elementary n))
  exact fun n _ v z valid o q path =>
    dispatch_checked level _ v _ large (solve n v) z valid path

end
end Cake.SingleLog.Markets
