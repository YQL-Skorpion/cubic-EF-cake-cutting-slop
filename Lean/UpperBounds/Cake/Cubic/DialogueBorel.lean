import Cake.Cubic.TranscriptMachine
import Cake.NearCubic.Verification

/-! A deterministic dialogue can be replayed measurably when its observable
requests and returns are Borel functions of its input and recorded scalar
answers. The property is preserved by arithmetic decisions and sequencing. -/

namespace Cake.Cubic.Request

open IntervalRW

def ofQuery {ι : Type*} : Query ι → Request ι
  | .eval i x y ordered => .inl (i, ⟨(x,y), ordered⟩)
  | .cut i x a => .inr (i,x,a)

@[simp] theorem query_ofQuery {ι : Type*} (q : Query ι) : (ofQuery q).query = q := by
  cases q <;> rfl

@[simp] theorem ofQuery_query {ι : Type*} (q : Request ι) : ofQuery q.query = q := by
  rcases q with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

end Cake.Cubic.Request

namespace Cake.NearCubic.Dialogue

open Cake.Cubic MeasureTheory Set
noncomputable section

abbrev AnswerTape := ℕ → Answer

def replay {ι X : Type*} (d : Dialogue ι X) (a : AnswerTape) (start : ℕ) :
    ℕ → Dialogue ι X
  | 0 => d
  | k+1 => (d.after (a start).reply).replay a (start+1) k

@[simp] theorem replay_ret {ι X : Type*} (x : X) (a : AnswerTape) (s k : ℕ) :
    (Dialogue.ret (ι := ι) x).replay a s k = .ret x := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih _

theorem replay_add {ι X : Type*} (d : Dialogue ι X) (a : AnswerTape) (s m k : ℕ) :
    d.replay a s (m+k) = (d.replay a s m).replay a (s+m) k := by
  induction m generalizing d s with
  | zero => simp [replay]
  | succ m ih =>
    rw [show m+1+k = (m+k)+1 by omega, replay, replay, ih, show s+1+m = s+(m+1) by omega]

def observation {ι X : Type*} : Dialogue ι X → X ⊕ Request ι
  | .ret x => .inl x
  | .ask q _ => .inr (Request.ofQuery q)

/-- Every finite replay has a Borel observable return or request. The
reply array in this definition also covers invalid histories so that the
compiled command is a total Borel function. -/
def BorelFamily {ι P X : Type*} [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace X]
    (d : P → Dialogue ι X) : Prop :=
  ∀ s k : ℕ, Measurable (fun p : P × AnswerTape => ((d p.1).replay p.2 s k).observation)

namespace BorelFamily

variable {ι P Q X Y : Type*}
variable [MeasurableSpace ι] [MeasurableSpace P] [MeasurableSpace Q]
variable [MeasurableSpace X] [MeasurableSpace Y]

protected theorem ret {f : P → X} (hf : Measurable f) :
    BorelFamily (fun p => Dialogue.ret (ι := ι) (f p)) := by
  intro s k
  simp only [replay_ret, observation]
  exact measurable_inl.comp (hf.comp measurable_fst)

protected theorem ask {q : P → Request ι} (hq : Measurable q) {next : P → IntervalRW.Reply → Dialogue ι X}
    (hn : BorelFamily fun p : P × Answer => next p.1 p.2.reply) :
    BorelFamily (fun p => Dialogue.ask (q p).query (next p)) := by
  intro s k
  cases k with
  | zero =>
    simp only [replay, observation, Request.ofQuery_query]
    exact measurable_inr.comp (hq.comp measurable_fst)
  | succ k =>
    have h : Measurable (fun p : P × AnswerTape => ((p.1, p.2 s), p.2)) :=
      (measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd)).prodMk measurable_snd
    exact (hn (s+1) k).comp h

protected theorem comp {d : P → Dialogue ι X} (hd : BorelFamily d) {f : Q → P}
    (hf : Measurable f) : BorelFamily (d ∘ f) :=
  fun s k => (hd s k).comp ((hf.comp measurable_fst).prodMk measurable_snd)

protected theorem ite {S : Set P} [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    {d e : P → Dialogue ι X} (hd : BorelFamily d) (he : BorelFamily e) :
    BorelFamily (fun p => if p ∈ S then d p else e p) := by
  classical
  intro s k
  have piece : Measurable (fun p : P × AnswerTape =>
      if p.1 ∈ S then ((d p.1).replay p.2 s k).observation
      else ((e p.1).replay p.2 s k).observation) :=
    (hd s k).ite (measurable_fst hS) (he s k)
  convert piece using 1
  funext p
  by_cases h : p.1 ∈ S <;> simp only [h, if_true, if_false]

private def bindLook (u : ℕ → X ⊕ Request ι)
    (cont : ℕ → ℕ → X → Y ⊕ Request ι) (m : ℕ) :
    ℕ → Y ⊕ Request ι
  | 0 => (u m).elim (cont m 0) Sum.inr
  | k+1 => (u m).elim (cont m (k+1)) (fun _ => bindLook u cont (m+1) k)

private theorem measurable_sumCases {E U V W : Type*} [MeasurableSpace E] [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace W] {tag : E → U ⊕ V} (htag : Measurable tag)
    {left : E × U → W} (hl : Measurable left) {right : E × V → W} (hr : Measurable right) :
    Measurable (fun e => (tag e).elim (fun u => left (e,u)) (fun v => right (e,v))) := by
  let distribute := MeasurableEquiv.prodSumDistrib E U V
  convert ((hl.sumElim hr).comp distribute.measurable).comp (measurable_id.prodMk htag) using 1
  funext e
  rcases h : tag e with _ | _ <;> simp only [Function.comp_apply, id_eq, h] <;> rfl

private theorem measurable_bindLook {E : Type*} [MeasurableSpace E]
    {u : E → ℕ → X ⊕ Request ι} (hu : ∀ m, Measurable (fun e => u e m))
    {cont : E → ℕ → ℕ → X → Y ⊕ Request ι}
    (hc : ∀ m k, Measurable (fun p : E × X => cont p.1 m k p.2)) (m k : ℕ) :
    Measurable (fun e => bindLook (u e) (cont e) m k) := by
  induction k generalizing m with
  | zero =>
    exact measurable_sumCases (hu m) (hc m 0) (measurable_inr.comp measurable_snd)
  | succ k ih =>
    exact measurable_sumCases (hu m) (hc m (k+1)) ((ih (m+1)).comp measurable_fst)

omit [MeasurableSpace ι] [MeasurableSpace X] [MeasurableSpace Y] in
private theorem bindLook_eq
    (d : Dialogue ι X) (f : X → Dialogue ι Y) (a : AnswerTape) (s m k : ℕ) :
    bindLook (fun j => (d.replay a s j).observation)
      (fun j l x => ((f x).replay a (s+j) l).observation) m k =
      (((d.replay a s m).bind f).replay a (s+m) k).observation := by
  induction k generalizing m with
  | zero =>
    rcases h : d.replay a s m with x | ⟨q,nxt⟩ <;> simp [bindLook, h, observation, replay, bind]
  | succ k ih =>
    rcases h : d.replay a s m with x | ⟨q,nxt⟩
    · simp [bindLook, h, observation, bind]
    · rw [bindLook, h]
      change bindLook (fun j => (d.replay a s j).observation)
        (fun j l x => ((f x).replay a (s+j) l).observation) (m+1) k =
        (((nxt (a (s+m)).reply).bind f).replay a (s+m+1) k).observation
      rw [ih, replay_add d a s m 1, h]
      simp [replay, after, Nat.add_assoc]

protected theorem bind {d : P → Dialogue ι X} (hd : BorelFamily d)
    {f : P → X → Dialogue ι Y} (hf : BorelFamily (fun p : P × X => f p.1 p.2)) :
    BorelFamily (fun p => (d p).bind (f p)) := by
  intro s k
  let u (p : P × AnswerTape) (j : ℕ) := ((d p.1).replay p.2 s j).observation
  let cont (p : P × AnswerTape) (j l : ℕ) (x : X) :=
    ((f p.1 x).replay p.2 (s+j) l).observation
  have hc j l : Measurable (fun z : (P × AnswerTape) × X => cont z.1 j l z.2) :=
    (hf (s+j) l).comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  convert measurable_bindLook (u := u) (cont := cont) (hd s) hc 0 k using 1
  funext p
  simpa only [u, cont, replay, Nat.add_zero] using (bindLook_eq (d p.1) (f p.1) p.2 s 0 k).symm

end BorelFamily
end
end Cake.NearCubic.Dialogue
