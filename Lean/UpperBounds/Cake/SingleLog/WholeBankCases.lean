import Cake.SingleLog.WholeBankSeed

namespace Cake.SingleLog.Markets
open NearCubic NearCubic.Physical NearCubic.Stage NearCubic.Rounding
open Preparation Finset Classical
noncomputable section
variable {n b : ℕ} {s : Market n} {v : Fin n → Valuation}

theorem all_bank_names (positive : ∀ i, 0 < total i s.bank) :
    positives (rowName (bankAtom s)) = univ := by
  ext i; simp only [mem_univ,iff_true]; exact (bankAtom_names s i).mpr (positive i)

private theorem two_codes {B : Type} [DecidableEq B] (g : Fin s.k → B)
    (positive : ∀ i, 0 < total i s.bank) (two : ∃ i j, g i ≠ g j) :
    ∃ i j, groupCode (rowName (bankAtom s)) g i ≠ groupCode (rowName (bankAtom s)) g j := by
  obtain ⟨i,j,diff⟩ := two
  exact ⟨i,j,fun e => diff ((pos_code _ g ((bankAtom_names s i).mpr (positive i))).mp e).2⟩

theorem mixed_ticket (ok : Eligible v s) (pos : ∃ i, 0 < total i s.bank)
    (nullRow : ∃ i, ¬ 0 < total i s.bank) : Nonempty (WholeTicket s none b Unit) := by
  have k : 1 ≤ (s.k:ℝ) := by exact_mod_cast s.positive
  have oldPrecision : ((1000*(s.k:ℝ))^b)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  let z : WholePlan s b Unit := {
    M := s.incumbent, group := fun _ => (), rate := fun _ => 0, margin := 1, reserve := 1
    margin_pos := by norm_num
    unit := le_rfl
    fits := le_rfl
    funded := Or.inr (by norm_num)
    fine := (Schedule.ordinary s.positive oldPrecision).2
    nonnegative := fun _ => le_rfl
    sum_rate := by simp
    feasible := ok.feasible
    near := fun i _ j e _ => by simpa using ok.near i (s.incumbent j) e
    apart := fun _ _ _ _ ne => (ne rfl).elim
    frozen := fun i h j e => ok.nullFavorite i (le_antisymm (le_of_not_gt h) (total_nonneg _ _ ok.bankSound i)) (s.incumbent j) e }
  obtain ⟨a,buyers⟩ := bank_active pos
  obtain ⟨i,hi⟩ := pos; obtain ⟨j,hj⟩ := nullRow
  exact ⟨⟨z,a,buyers,⟨i,j,fun e => hj ((bankAtom_names s j).mp ((pos_code _ z.group ((bankAtom_names s i).mpr hi)).mp e).1)⟩,
    Nat.zero_le _⟩⟩

theorem prescribed_ticket (p : Instruction s.k) (valid : (⟨s,some p⟩ : Node n).ready b v) :
    Nonempty (WholeTicket s (some p) b Bool) := by
  obtain ⟨positive,β0,cap,fine,rate0,bill,two,near,apart⟩ := valid.2 p rfl
  let z : WholePlan s b Bool := {
    M := s.incumbent, group := p.side, rate := fun i => p.rate (s.incumbent i)
    margin := p.margin, reserve := 1 - ∑ j,p.rate j
    margin_pos := β0
    unit := cap.trans (by norm_num)
    fits := by linarith
    funded := Or.inr (by linarith)
    fine := fine
    nonnegative := fun j => rate0 _
    sum_rate := by simpa using Equiv.sum_comp s.incumbent p.rate
    feasible := valid.1.feasible
    near := fun i _ => near i
    apart := fun i _ => apart i
    frozen := fun i h => (h (positive i)).elim }
  have pop := bank_active (s:=s) ⟨⟨0,s.positive⟩,positive _⟩
  refine ⟨⟨z,pop.1,pop.2,two_codes p.side positive two,?_⟩⟩
  exact (prepared_decrease_eq_debt (rowName (bankAtom s)) p.side (Equiv.refl _) (all_bank_names positive)
    p two (fun _ _ => Iff.rfl)).symm.le

theorem component_ticket (level : 5 ≤ b) (ok : Eligible v s) (positive : ∀ i, 0 < total i s.bank)
    (disconnected : ¬ Certificates.Elementary s.graph) : Nonempty (WholeTicket s none b (Finset (Fin s.k))) := by
  letI : Nonempty (Fin s.k) := ⟨⟨0,s.positive⟩⟩
  have near : Matching.NearFavorite s.graph s.fixedAmount s.incumbent (Stage.tolerance (Fintype.card (Fin s.k))) := by simpa using ok.near
  obtain h|⟨M,feas,⟨seed⟩⟩ := Stage.precheck s.graph s.fixedAmount s.incumbent ok.feasible near
  · exact (disconnected h).elim
  let β := 1/(1000*(s.k:ℝ))^5
  have k : 1 ≤ (s.k:ℝ) := by exact_mod_cast s.positive
  have lower : ((1000*(s.k:ℝ))^b)⁻¹ ≤ β := by
    change ((1000*(s.k:ℝ))^b)⁻¹ ≤ 1/_
    rw [one_div]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact pow_le_pow_right₀ (by linarith) level
  have totalRate : (∑ j,seed.rate j ()) + β = 1 := by simpa [β] using seed.total ()
  let z : WholePlan s b (Finset (Fin s.k)) := {
    M := M, group := seed.group, rate := fun j => seed.rate j (), margin := β, reserve := β
    margin_pos := by dsimp [β]; positivity
    unit := by linarith [sum_nonneg (s:=univ) (f:=fun j => seed.rate j ()) (fun j _ => seed.rate0 j ())]
    fits := le_rfl
    funded := Or.inl (Schedule.ordinary s.positive lower).1
    fine := (Schedule.ordinary s.positive lower).2
    nonnegative := fun j => seed.rate0 j ()
    sum_rate := by linarith
    feasible := feas
    near := fun i _ j e same => by simpa [GroupPlan.expected,β] using seed.internal i j e same
    apart := fun i _ j e diff => by simpa [GroupPlan.expected,β] using seed.apart i j e diff
    frozen := fun i h => (h (positive i)).elim }
  have pop := bank_active (s:=s) ⟨⟨0,s.positive⟩,positive _⟩
  exact ⟨⟨z,pop.1,pop.2,two_codes z.group positive seed.separates,Nat.zero_le _⟩⟩

end
end Cake.SingleLog.Markets
