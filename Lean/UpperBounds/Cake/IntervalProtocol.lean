import Cake.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordinary interval queries and their simulation by pairs of prefix queries.
The ordinary protocol receives only one answer per query. -/

namespace Cake.IntervalRW
noncomputable section

abbrev RequestedValue := {a : ℝ // 0 ≤ a}

inductive Query (ι : Type*) where
  | eval (i : ι) (left right : UnitPoint) (ordered : left.val ≤ right.val)
  | cut (i : ι) (start : UnitPoint) (amount : RequestedValue)

inductive Reply where
  | value (v : ℝ)
  | cut (point : Option ℝ)

/-- Every action may name a new real coordinate. A final allocation is
arbitrary finite unions of intervals, independently of the query marks. -/
inductive Action (ι : Type*) where
  | ask (q : Query ι)
  | done (X : Allocation ι)

abbrev Protocol (ι : Type*) := List Reply → Action ι

/-- A failed cut has insufficient remaining value; a successful cut gives
the coordinate at or to the right of the stipulated starting point. -/
inductive Answers {ι : Type*} (F : ι → CDF) : Query ι → Reply → Prop where
  | eval (i : ι) (x y : UnitPoint) (ord : x.val ≤ y.val) :
    Answers F (.eval i x y ord) (.value ((F i).val y - (F i).val x))
  | cut (i : ι) (x : UnitPoint) (a : RequestedValue) (y : ℝ) (where_ : y ∈ Set.Icc x.val 1)
      (value : (F i).val y - (F i).val x = a.val) :
    Answers F (.cut i x a) (.cut (some y))
  | failed (i : ι) (x : UnitPoint) (a : RequestedValue) (insufficient : 1 - (F i).val x < a.val) :
    Answers F (.cut i x a) (.cut none)

theorem Answers.unique {ι : Type*} {F : ι → CDF} {q : Query ι} {r s : Reply}
    (hr : Answers F q r) (hs : Answers F q s) : r = s := by
  cases hr with
  | eval => cases hs; rfl
  | cut i x a y hy hv =>
    cases hs with
    | cut _ _ _ z hz hv' =>
      have eq : y = z := (F i).strictMono_val.injective (by linarith)
      rw [eq]
    | failed _ _ _ fail =>
      have cap := (F i).strictMono_val.monotone hy.2
      rw [(F i).at_one] at cap
      exfalso
      linarith
  | failed i x a fail =>
    cases hs with
    | failed => rfl
    | cut _ _ _ z hz hv =>
      have cap := (F i).strictMono_val.monotone hz.2
      rw [(F i).at_one] at cap
      exfalso
      linarith

inductive Run {ι : Type*} (F : ι → CDF) (p : Protocol ι) : List Reply → Prop where
  | start : Run F p []
  | step {h q r} : Run F p h → p h = .ask q → Answers F q r → Run F p (r::h)

def Correct {ι : Type*} (p : Protocol ι) : Prop :=
  ∀ F h X, Run F p h → p h = .done X → Complete X ∧ EnvyFree F X

def HasLongInput {ι : Type*} (p : Protocol ι) (q : ℕ) : Prop :=
  ∃ (F : ι → CDF) (h : List Reply), Run F p h ∧ q ≤ h.length

namespace Simulation

private inductive PrefixAnswer {ι : Type*} (F : ι → CDF) : Cake.Action ι → Mark ι → Prop where
  | eval (i : ι) (x : UnitPoint) :
    PrefixAnswer F (.eval i x) ⟨i,x,(F i).val x⟩
  | cut (i : ι) (a : UnitPoint) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (ans : (F i).val x = a) :
    PrefixAnswer F (.cut i a) ⟨i,x,a⟩

private def startValue {ι : Type*} (F : ι → CDF) : Query ι → ℝ
  | .eval i x _ _ | .cut i x _ => (F i).val x

private def first {ι : Type*} : Query ι → Cake.Action ι
  | .eval i x _ _ | .cut i x _ => .eval i x

private def second {ι : Type*} (v : ℝ) : Query ι → Cake.Action ι
  | .eval i _ y _ => .eval i y
  | .cut i _ a =>
    if feasible : v + a ∈ Set.Icc (0:ℝ) 1 then .cut i ⟨v+a, feasible⟩
    else .eval i ⟨0,by norm_num⟩

private def finish {ι : Type*} (v : ℝ) (m : Mark ι) : Query ι → Reply
  | .eval .. => .value (m.amount-v)
  | .cut _ _ a => .cut (if v+a ∈ Set.Icc (0:ℝ) 1 then some m.point else none)

private theorem first_correct {ι : Type*} {F : ι → CDF} (q : Query ι) {m : Mark ι}
    (hm : PrefixAnswer F (first q) m) : m.amount = startValue F q := by
  cases q <;> cases hm <;> rfl

private theorem second_correct {ι : Type*} {F : ι → CDF} (q : Query ι) {m : Mark ι}
    (hm : PrefixAnswer F (second (startValue F q) q) m) :
    Answers F q (finish (startValue F q) m q) := by
  cases q with
  | eval i x y order =>
    cases hm
    exact .eval .. 
  | cut i x a =>
    have fx : (F i).val 0 ≤ (F i).val x := (F i).strictMono_val.monotone x.property.1
    rw [(F i).at_zero] at fx
    by_cases ht : (F i).val x + a ∈ Set.Icc (0:ℝ) 1
    · simp only [startValue,second,ht,dif_pos] at hm
      cases hm with
      | cut _ _ y hy hv =>
        simp only [startValue,finish,ht,if_pos]
        change (F i).val y = (F i).val x + a at hv
        have hxy : x.val ≤ y := (F i).strictMono_val.le_iff_le.mp
          (by rw [hv]; exact le_add_of_nonneg_right a.property)
        exact .cut i x a y ⟨hxy,hy.2⟩ (by linarith)
    · simp only [startValue,finish,ht]
      apply Answers.failed
      have hp : 0 ≤ (F i).val x + a := add_nonneg fx a.property
      by_contra! h
      exact ht ⟨hp,by linarith⟩

private theorem first_ne_done {ι : Type*} (q : Query ι) (X : Allocation ι) :
    first q ≠ .done X := by cases q <;> simp [first]

private theorem second_ne_done {ι : Type*} (q : Query ι) (v : ℝ) (X : Allocation ι) :
    second v q ≠ .done X := by
  cases q with
  | eval => simp [second]
  | cut i x a =>
    by_cases feasible : v + a ∈ Set.Icc (0:ℝ) 1
    · simp only [second,dif_pos feasible]; intro h; cases h
    · simp only [second,dif_neg feasible]; intro h; cases h

private theorem next_answer {ι : Type*} (F : ι → CDF) (act : Cake.Action ι)
    (running : ∀ X, act ≠ .done X) : ∃ m, PrefixAnswer F act m := by
  cases act with
  | done X => exact (running X rfl).elim
  | eval i x => exact ⟨_,.eval i x⟩
  | cut i a =>
    obtain ⟨x,hx,hv⟩ := (F i).inverse_exists a
    exact ⟨_,.cut i a x hx hv⟩

theorem answer_exists {ι : Type*} (F : ι → CDF) (q : Query ι) : ∃ r, Answers F q r := by
  obtain ⟨m,hm⟩ := next_answer F (second (startValue F q) q) (second_ne_done q _)
  exact ⟨_,second_correct q hm⟩

private inductive State (ι : Type*) where
  | ready (h : List Reply)
  | half (h : List Reply) (q : Query ι) (v : ℝ)

private def emit {ι : Type*} (p : Protocol ι) : State ι → Cake.Action ι
  | .ready h => match p h with
      | .ask q => first q
      | .done X => .done X
  | .half _ q v => second v q

private def advance {ι : Type*} (p : Protocol ι) (m : Mark ι) : State ι → State ι
  | .ready h => match p h with
      | .ask q => .half h q m.amount
      | .done _ => .ready h
  | .half h q v => .ready (finish v m q :: h)

private def decode {ι : Type*} (p : Protocol ι) : List (Mark ι) → State ι
  | [] => .ready []
  | m::h => advance p m (decode p h)

def compile {ι : Type*} (p : Protocol ι) : Cake.Protocol ι := fun h ↦ emit p (decode p h)

private def Sound {ι : Type*} (F : ι → CDF) (p : Protocol ι) (n : ℕ) : State ι → Prop
  | .ready h => Run F p h ∧ n = 2*h.length
  | .half h q v => Run F p h ∧ p h = .ask q ∧ v = startValue F q ∧ n = 2*h.length+1

private theorem advance_sound {ι : Type*} {F : ι → CDF} {p : Protocol ι} {n : ℕ}
    (s : State ι) (m : Mark ι) (ok : Sound F p n s) (hm : PrefixAnswer F (emit p s) m) :
    Sound F p (n+1) (advance p m s) := by
  cases s with
  | ready h =>
    obtain ⟨history,count⟩ := ok
    cases act : p h with
    | done X => simp only [emit,act] at hm; cases hm
    | ask q =>
      simp only [emit,act] at hm
      simp only [advance,act,Sound]
      exact ⟨history,True.intro,first_correct q hm,by omega⟩
  | half h q v =>
    obtain ⟨history,ask,rfl,count⟩ := ok
    exact ⟨history.step ask (second_correct q hm),by simp; omega⟩

private theorem transcript_sound {ι : Type*} {F : ι → CDF} {p : Protocol ι} {h : List (Mark ι)}
    (path : Cake.Transcript (compile p) h) : agrees F h → Sound F p h.length (decode p h) := by
  induction path with
  | start => exact fun _ ↦ ⟨.start,rfl⟩
  | @eval h i x y old act ih =>
    intro agree
    have previous := ih (fun m hm ↦ agree m (.tail _ hm))
    have value : (F i).val x = y := agree ⟨i,x,y⟩ (.head _)
    apply advance_sound _ _ previous
    change PrefixAnswer F (compile p h) _
    rw [act,←value]
    exact .eval i x
  | @cut h i x a old act hx ih =>
    intro agree
    have previous := ih (fun m hm ↦ agree m (.tail _ hm))
    have value : (F i).val x = a := agree ⟨i,x,a⟩ (.head _)
    apply advance_sound _ _ previous
    change PrefixAnswer F (compile p h) _
    rw [act]
    exact .cut i a x hx value

theorem correct {ι : Type*} {p : Protocol ι} (hp : Correct p) : Cake.Correct (compile p) := by
  intro F h X path ans done
  have good := transcript_sound path ans
  change emit p (decode p h) = .done X at done
  cases s : decode p h with
  | ready r =>
    rw [s] at good done
    cases a : p r with
    | ask q => exact ((first_ne_done q X) (by simpa only [emit,a] using done)).elim
    | done Y =>
      have eq : Y = X := by simpa only [emit,a,Action.done.injEq,Cake.Action.done.injEq] using done
      exact hp F r X good.1 (eq ▸ a)
  | half r q v =>
    rw [s] at done
    exact ((second_ne_done q v X) done).elim

/-- Each prefix history on a fixed actual input corresponds to a whole
ordinary history on that very input. A prefix history ending halfway through
one ordinary query is completed by its genuine reply. -/
theorem cost {ι : Type*} {F : ι → CDF} {p : Protocol ι} {h : List (Mark ι)}
    (path : Cake.Transcript (compile p) h) (ans : agrees F h) :
    ∃ r : List Reply, Run F p r ∧ h.length ≤ 2*r.length := by
  have good := transcript_sound path ans
  cases s : decode p h with
  | ready r =>
    rw [s] at good
    exact ⟨r,good.1,good.2.le⟩
  | half r q v =>
    rw [s] at good
    obtain ⟨history,ask,_,len⟩ := good
    obtain ⟨reply,ha⟩ := answer_exists F q
    exact ⟨reply::r,history.step ask ha,by simp; omega⟩

end Simulation

theorem lower_of_prefix {ι : Type*} (p : Protocol ι) {q : ℕ}
    (lower : Cake.HasLongInput (Simulation.compile p) q) : HasLongInput p ((q+1)/2) := by
  obtain ⟨F,h,path,ans,big⟩ := lower
  obtain ⟨r,run,size⟩ := Simulation.cost path ans
  exact ⟨F,r,run,by omega⟩

/-- A prefix lower bound of Q queries loses at most a factor of two in
the leading constant when expressed as an ordinary interval-query bound. -/
theorem cubic_of_prefix {n C Q : ℕ} (bound : n^3 ≤ C*Q)
    (prefixBound : ∀ p : Cake.Protocol (Fin n), Cake.Correct p → Cake.HasLongInput p Q)
    (p : Protocol (Fin n)) (hp : Correct p) :
    ∃ F r, Run F p r ∧ n^3 ≤ (2*C)*r.length := by
  obtain ⟨F,h,path,ans,big⟩ := prefixBound (Simulation.compile p) (Simulation.correct hp)
  obtain ⟨r,run,size⟩ := Simulation.cost path ans
  refine ⟨F,r,run, bound.trans ?_⟩
  calc
    _ ≤ C*(2*r.length) := Nat.mul_le_mul_left C (big.trans size)
    _ = _ := by ring

end
end Cake.IntervalRW
