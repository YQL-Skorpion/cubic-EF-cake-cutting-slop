import Cake.SingleLog.QueryBound

/-! Simulation under the Robertson–Webb convention in which every inverse
query must fit in the suffix. Only an evaluation can detect an insufficient
suffix. A feasible inverse query is passed through with all its legal marks. -/
namespace Cake.SingleLog.FeasibleQueries
open Cake.IntervalRW Cake.NearCubic
noncomputable section
variable {ι : Type*}

/-- Every cut requested on a legal history fits in the remaining cake for
the requested agent, including the case of equality. -/
def FeasibleCuts (p : IntervalRW.Protocol ι) : Prop :=
  ∀ (v : ι → Valuation) (h : List Reply) (i : ι) (x : UnitPoint) (a : RequestedValue),
    NearCubic.Run v p h → p h=.ask (.cut i x a) → a.val≤(v i).mass x 1

private inductive State (ι : Type*) where
  | ready (original : List Reply)
  | paid (original : List Reply) (i : ι) (x : UnitPoint) (a : RequestedValue)

private def rightEnd : UnitPoint := ⟨1,by constructor <;> norm_num⟩

private def emit (p : IntervalRW.Protocol ι) : State ι → IntervalRW.Action ι
  | .ready h => match p h with
    | .done X => .done X
    | .ask (.eval i x y order) => .ask (.eval i x y order)
    | .ask (.cut i x _) => .ask (.eval i x rightEnd x.property.2)
  | .paid _ i x a => .ask (.cut i x a)

private def advance (p : IntervalRW.Protocol ι) (r : Reply) : State ι → State ι
  | .ready h => match p h with
    | .done _ => .ready h
    | .ask (.eval ..) => .ready (r::h)
    | .ask (.cut i x a) => match r with
      | .value amt => if a.val≤amt then .paid h i x a else .ready (.cut none :: h)
      | .cut _ => .ready h
  | .paid h .. => .ready (r::h)

private def decode (p : IntervalRW.Protocol ι) : List Reply → State ι
  | [] => .ready []
  | r::h => advance p r (decode p h)

/-- A procedure on reply histories only. It does not consult a profile. -/
def guard (p : IntervalRW.Protocol ι) : IntervalRW.Protocol ι := fun h => emit p (decode p h)

private def Invariant (v : ι → Valuation) (p : IntervalRW.Protocol ι) (cost : ℕ) : State ι → Prop
  | .ready h => NearCubic.Run v p h ∧ cost ≤ 2*h.length
  | .paid h i x a => NearCubic.Run v p h ∧ p h=.ask (.cut i x a) ∧ a.val≤(v i).mass x 1 ∧ cost ≤ 2*h.length+1

private theorem advance_valid (v : ι → Valuation) (p : IntervalRW.Protocol ι) (s : State ι)
    (cost : ℕ) (ok : Invariant v p cost s) (q : Query ι) (r : Reply)
    (ask : emit p s=.ask q) (legal : LegalReply v q r) : Invariant v p (cost+1) (advance p r s) := by
  cases s with
  | paid h i x a =>
    obtain ⟨old,picks,_,bound⟩ := ok
    cases ask
    refine ⟨old.step picks legal,?_⟩
    simp only [List.length_cons]; omega
  | ready h =>
    obtain ⟨old,bound⟩ := ok
    cases act : p h with
    | done X => simp [emit,act] at ask
    | ask query =>
      cases query with
      | eval i x y ord =>
        simp only [emit,act,IntervalRW.Action.ask.injEq] at ask; subst q
        simp only [advance,act,Invariant,List.length_cons]
        exact ⟨old.step act legal,by omega⟩
      | cut i x a =>
        simp only [emit,act,IntervalRW.Action.ask.injEq] at ask; subst q
        cases legal
        simp only [advance,act]
        change Invariant v p (cost+1) (if a.val≤(v i).mass x 1 then .paid h i x a else .ready (.cut none::h))
        by_cases fits : a.val≤(v i).mass x 1
        · rw [if_pos fits]
          exact ⟨old,act,fits,by omega⟩
        · rw [if_neg fits]
          refine ⟨old.step act (.failed i x a (lt_of_not_ge fits)),?_⟩
          simp only [List.length_cons]; omega

private theorem decode_valid (v : ι → Valuation) (p : IntervalRW.Protocol ι) (h : List Reply)
    (path : NearCubic.Run v (guard p) h) : Invariant v p h.length (decode p h) := by
  induction path with
  | start => exact ⟨.start,by simp⟩
  | @step h q r old act legal ih => exact advance_valid v p _ h.length ih q r act legal

theorem guarded_queries (p : IntervalRW.Protocol ι) : FeasibleCuts (guard p) := by
  intro v h i x a path ask
  have ok := decode_valid v p h path
  change emit p (decode p h)=.ask (.cut i x a) at ask
  cases st : decode p h with
  | ready virtual =>
    rw [st] at ask
    cases issued : p virtual with
    | done => simp [emit,issued] at ask
    | ask q => cases q <;> simp [emit,issued] at ask
  | paid virtual j y b =>
    rw [st] at ok ask
    cases ask
    exact ok.2.2.1

theorem guarded_bound (p : IntervalRW.Protocol ι) (budget : ℕ) (solves : SolvesWithin p budget) :
    SolvesWithin (guard p) (2*budget) := by
  intro v h path
  have ok := decode_valid v p h path
  change (∀ X, emit p (decode p h)=.done X → _) ∧ (∀ q, emit p (decode p h)=.ask q → _)
  cases st : decode p h with
  | ready virtual =>
    rw [st] at ok
    obtain ⟨old,bound⟩ := ok
    obtain ⟨correct,remaining⟩ := solves v virtual old
    cases act : p virtual with
    | done X => simpa [emit,act] using correct X act
    | ask q =>
      have spare := remaining q act
      cases q <;> simp [emit,act] <;> omega
  | paid virtual j y a =>
    rw [st] at ok
    obtain ⟨old,issued,_,bound⟩ := ok
    have spare := (solves v virtual old).2 _ issued
    simp [emit]; omega

/-- The same absolute asymptotic upper bound in the convention forbidding
failed-cut queries. The constant increases by at most a factor of two. -/
theorem upper_bound (verified : UpperBound) : ∃ C : ℕ, ∀ n : ℕ, 0<n →
    ∃ p : IntervalRW.Protocol (Fin n), FeasibleCuts p ∧ SolvesWithin p (C*n^3*logFactor n) := by
  obtain ⟨K,protocol⟩ := verified
  refine ⟨2*K,fun n pos => ?_⟩
  obtain ⟨p,h⟩ := protocol n pos
  exact ⟨guard p,guarded_queries p,by simpa only [Nat.mul_assoc] using guarded_bound p _ h⟩

end
end Cake.SingleLog.FeasibleQueries
