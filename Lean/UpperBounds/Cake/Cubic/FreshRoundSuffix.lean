import Cake.Cubic.FreshDialogueRounds
import Cake.Cubic.DrainStageHandoff

/-! A fresh suffix at any fixed round boundary of an adaptive chain. The
restarted local policy receives the whole prior transcript, and the
restart uses the actual recorded checkpoint. -/

namespace Cake.Cubic

open MeasureTheory
noncomputable section

variable {ι : Type*} [MeasurableSpace ι] {v : ι → NearCubic.Valuation}

theorem History.empty_append_of_trace (p : RandomProtocol ι) {h : History} (trace : p.LegalTrace v h) :
    History.empty.append h = h := by
  induction trace with
  | start => exact History.append_empty _
  | draw _ _ _ ih => rw [History.append_push,ih]
  | ask _ _ _ _ ih => rw [History.append_push,ih]

theorem ReplyPolicy.withPrefix_append (π : ReplyPolicy v) (before after : History) :
    (π.withPrefix before).withPrefix after = π.withPrefix (before.append after) := by
  cases π
  unfold ReplyPolicy.withPrefix
  congr 1
  funext pair
  rw [History.append_assoc]

theorem RandomProtocol.state_withPrefix_empty (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    p.state (π.withPrefix History.empty) tape j = p.state π tape j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [RandomProtocol.state,ih]
    let h := p.state π tape j
    have trim := History.empty_append_of_trace p (p.state_legalTrace π tape j)
    change p.advance (π.withPrefix History.empty) h (tape j) = p.advance π h (tape j)
    cases tag : p.command h with
    | inl _ => simp only [RandomProtocol.advance,tag]; rfl
    | inr instr =>
      cases instr with
      | inl _ => simp only [RandomProtocol.advance,tag]; rfl
      | inr req =>
        have eq : (π.withPrefix History.empty).answer (h,req) = π.answer (h,req) := by
          change π.answer (History.empty.append h,req) = _
          rw [trim]
        rw [p.advance_ask _ tag,p.advance_ask _ tag,eq]

theorem suffixTape_add (a b : ℕ) (tape : RandomTape) : suffixTape b (suffixTape a tape) = suffixTape (a+b) tape := by
  funext j
  simp only [suffixTape, Nat.add_assoc]

end
end Cake.Cubic

namespace Cake.NearCubic.Dialogue

open Cake.Cubic MeasureTheory
noncomputable section

variable {ι P : Type*} [MeasurableSpace ι] [MeasurableSpace P]
variable {d : P × UnitPoint → Dialogue ι P} (borel : BorelFamily d)
variable (cap : ℕ) (render : P → Allocation ι) (fallback : Allocation ι) {v : ι → Valuation}

local notation "block" => drawMachine d borel
local notation "blocks" => freshRounds borel cap render fallback

theorem freshRounds_at_suffix (π : ReplyPolicy v) (tape : RandomTape) (j n : ℕ) (p : P) (offset : ℕ) :
    let M := blocks (n+j) p
    let h := M.compile.state π tape (j*(cap+1))
    let next := FreshRoundState.checkpoint d (n+j) (M.decode h)
    let N := blocks n next
    let localHist := N.compile.state (π.withPrefix h) (suffixTape (j*(cap+1)) tape) offset
    let globalHist := M.compile.state π tape (j*(cap+1)+offset)
    globalHist = h.append localHist ∧
      M.compile.command globalHist = N.compile.command localHist ∧
      FreshRoundState.checkpoint d (n+j) (M.decode globalHist) =
        FreshRoundState.checkpoint d n (N.decode localHist) := by
  induction j generalizing p π tape with
  | zero =>
    dsimp only
    simp only [Nat.zero_add,Nat.add_zero,Nat.zero_mul, RandomProtocol.state]
    let M := blocks n p
    have init : FreshRoundState.checkpoint d n (M.decode History.empty) = p := by
      change FreshRoundState.checkpoint d n M.initial = p
      exact (freshRounds_initial borel cap render fallback n p) ▸ FreshRoundState.checkpoint_enter d n p
    rw [init]
    have zero : suffixTape 0 tape = tape := by funext i; simp [suffixTape]
    rw [zero,M.compile.state_withPrefix_empty]
    exact ⟨(History.empty_append_of_trace M.compile (M.compile.state_legalTrace π tape offset)).symm,rfl,rfl⟩
  | succ j ih =>
    let M := blocks ((n+j)+1) p
    let one := block p cap render fallback
    let prefixHistory := one.compile.state π tape (cap+1)
    let shifted := π.withPrefix prefixHistory
    let fresh := suffixTape (cap+1) tape
    let current := (one.decode prefixHistory).checkpoint d
    let R := blocks (n+j) current
    let step := j*(cap+1)
    let middle := R.compile.state shifted fresh step
    let h := M.compile.state π tape ((cap+1)+step)
    let before := M.compile.state π tape ((cap+1)+(step+offset))
    have align := freshRounds_after borel cap render fallback π tape (n+j) p step
    have alignEnd := freshRounds_after borel cap render fallback π tape (n+j) p (step+offset)
    have tail := ih shifted fresh current
    dsimp only at tail ⊢
    rw [Nat.succ_mul, Nat.add_comm (j*(cap+1)), Nat.add_assoc]
    simp only [Nat.add_succ]
    change before = h.append _ ∧ M.compile.command before = _ ∧ _
    have joined : h = prefixHistory.append middle := align.1
    have next : FreshRoundState.checkpoint d ((n+j)+1) (M.decode h) =
        FreshRoundState.checkpoint d (n+j) (R.decode middle) := align.2.2
    have samePolicy : π.withPrefix h = shifted.withPrefix middle := by
      rw [joined]
      exact (ReplyPolicy.withPrefix_append π prefixHistory middle).symm
    have sameTape : suffixTape (cap+1+step) tape = suffixTape step fresh := (suffixTape_add _ _ _).symm
    rw [next,samePolicy,sameTape]
    refine ⟨?_,alignEnd.2.1.trans tail.2.1,alignEnd.2.2.trans tail.2.2⟩
    let L := (blocks n (FreshRoundState.checkpoint d (n+j) (R.decode middle))).compile.state
      (shifted.withPrefix middle) (suffixTape step fresh) offset
    exact alignEnd.1.trans ((congrArg (prefixHistory.append) tail.1).trans
      ((History.append_assoc prefixHistory middle L).symm.trans (congrArg (fun z => z.append L) joined.symm)))

theorem freshRounds_continue_output (π : ReplyPolicy v) (tape fresh : RandomTape) (j n a : ℕ) (p : P)
    (within : a ≤ n) :
    let M := blocks (n+j) p
    let h := M.compile.state π tape (j*(cap+1))
    let next := FreshRoundState.checkpoint d (n+j) (M.decode h)
    FreshRoundState.checkpoint d (n+j) (M.decode (M.compile.continueFrom π h fresh (a*(cap+1)))) =
      freshRoundsOutput borel cap render fallback (π.withPrefix h) a next fresh := by
  let M := blocks (n+j) p
  let time := j*(cap+1)
  let h := M.compile.state π tape time
  let joined : RandomTape := fun i => if i < time then tape i else fresh (i-time)
  have before : M.compile.state π joined time = h := M.compile.state_congr π (fun i hi => if_pos hi)
  have after : suffixTape time joined = fresh := by
    funext i
    simp [suffixTape, joined, show ¬time+i < time by omega]
  have localRun := freshRounds_at_suffix borel cap render fallback π joined j n p (a*(cap+1))
  dsimp only at localRun ⊢
  change FreshRoundState.checkpoint d (n+j) (M.decode (M.compile.continueFrom π h fresh (a*(cap+1)))) = _
  have state : M.compile.state π joined (time+a*(cap+1)) = M.compile.continueFrom π h fresh (a*(cap+1)) := by
    rw [M.compile.state_add π joined time (a*(cap+1)),before]
    exact congrArg (fun tape => M.compile.continueFrom π h tape (a*(cap+1))) after
  have checkpoints := localRun.2.2
  change FreshRoundState.checkpoint d (n+j) (M.decode (M.compile.state π joined (time+a*(cap+1)))) = _ at checkpoints
  rw [state] at checkpoints
  have boundaries := freshRounds_prefix_checkpoint borel cap render fallback (π.withPrefix h) fresh n a
    (FreshRoundState.checkpoint d (n+j) (M.decode h)) within
  have equivalent : M.compile.state π joined (j*(cap+1)) = h := before
  have residue : suffixTape (j*(cap+1)) joined = fresh := after
  rw [equivalent,residue] at checkpoints
  exact checkpoints.trans boundaries

end
end Cake.NearCubic.Dialogue
