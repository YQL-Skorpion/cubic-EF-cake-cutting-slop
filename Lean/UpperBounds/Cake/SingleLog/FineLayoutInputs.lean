import Cake.SingleLog.FineLayoutPaid
import Cake.SingleLog.FinePaid

/-! Supply each physical fine trial with the cached public invoice responses
of its original parking. Labels 9 and 10 alone provide the two gains. -/
namespace Cake.SingleLog.TrialFront.FineLayout
open Cake.NearCubic Physical Parking Slots Stage Trial TrialAudit Matching Markets FineMenu
open Finset Classical
noncomputable section
variable {n : ℕ}

theorem inputs {s : Market n} [NeZero s.k] (pos : PositiveBank s) (v : Fin n → Valuation)
    {ls x b plan D p} (input : PaidInput s v pos ls (.measured x b plan) D p) (t : Bool) :
    let r := firstBuyer s
    let F := 1/scale s.k
    let tab := (p t).posted
    FinePaid.Inputs ((bankUnits s pos).local s.buyer v) s.graph s.incumbent r t F
      (data D) (fun π bits => table π bits tab) (base tab) (gain tab left) (gain tab right)
      (fun j => D.stock (name t r (.some j))) := by
  intro r F tab
  let w := (bankUnits s pos).local s.buyer v
  let a := arrangement D t s.graph s.incumbent r
  have fresh := anchor_safe input.started
  have original : OnePaid a w s.graph r F (p t) := (input.reports t).1
  have amounts : (p t).amounts=requests a F := congrArg (fun o : Paid s.k (requestCount s.k) => o.amounts) original.1
  have temp : (p t).template=D.stock (name t r none) := congrArg (fun o : Paid s.k (requestCount s.k) => o.template) original.1
  have truth := original.2.invoices
  rw [temp,amounts] at truth
  have ord := original.2.ordered
  rw [amounts] at ord
  have agree := original.2.agreement
  rw [amounts] at agree
  have same : 2*(F/2)=F := by ring
  have eqN : ((1000*s.k:ℕ):ℝ)=1000*(s.k:ℝ) := by push_cast; rfl
  rw [same,eqN] at agree
  refine ⟨fun π bits => physical _ _ _ _ input.equipped.physical fresh,?_,?_,?_,?_,?_,?_⟩
  · intro π bits
    have h := equipped D π bits w s.graph s.incumbent input.equipped fresh
    apply ready_of_stock (data D π bits) w h.physical s.graph s.incumbent input.original.feasible r F input.many
    · dsimp [F,scale]; have := s.positive; positivity
    · exact h.small
    · exact h.reserve
    · exact h.old
  · intro π bits
    funext j
    change D.stock (park π bits (name t r (.some j)))=_
    rw [park_name]
  · intro π bits; exact invoices D π bits t s.graph s.incumbent r F w tab truth
  · intro π bits; exact ordered D π bits t s.graph s.incumbent r F tab ord
  · intro π bits; exact agreement D π bits t s.graph s.incumbent r F _ tab agree
  · intro π bits; exact (placed_table π bits tab).symm

end
end Cake.SingleLog.TrialFront.FineLayout
