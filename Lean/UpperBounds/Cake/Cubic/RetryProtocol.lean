import Cake.Cubic.FreshBlock
import Cake.Cubic.Retry

/-! The retry bound applied to the actual transcript execution. A bounded
trial can be padded to a fixed window with unused tape coordinates. -/

namespace Cake.Cubic.RandomProtocol

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {ι : Type*} [MeasurableSpace ι] {v : ι → NearCubic.Valuation}

def continueFrom (p : RandomProtocol ι) (π : ReplyPolicy v) (h : History) (tape : RandomTape) :
    ℕ → History
  | 0 => h
  | n + 1 => p.advance π (continueFrom p π h tape n) (tape n)

theorem continueFrom_congr (p : RandomProtocol ι) (π : ReplyPolicy v) (h : History)
    {u t : RandomTape} {n : ℕ} (eq : ∀ j < n, u j = t j) :
    p.continueFrom π h u n = p.continueFrom π h t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [continueFrom, continueFrom, ih (fun j hj => eq j (Nat.lt_succ_of_lt hj)), eq n (Nat.lt_succ_self n)]

theorem state_add (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape) (m n : ℕ) :
    p.state π tape (m + n) = p.continueFrom π (p.state π tape m) (fun j => tape (m + j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, state, continueFrom, ih]

theorem measurable_continueFrom (p : RandomProtocol ι) (π : ReplyPolicy v) (n : ℕ) :
    Measurable (fun x : History × RandomTape => p.continueFrom π x.1 x.2 n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih => exact (p.measurable_advance π).comp (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

def trialWindow (m len : ℕ) : Finset ℕ := Finset.Ico m (m + len)

private def tapeWindow (m len : ℕ) (block : Block (trialWindow m len)) : RandomTape :=
  fun j => if hj : j < len then block ⟨m + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩ else ⟨0, by norm_num⟩

private theorem measurable_tapeWindow (m len : ℕ) : Measurable (tapeWindow m len) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j < len
  · simp only [tapeWindow, dif_pos hj]
    exact measurable_pi_apply _
  · simp only [tapeWindow, dif_neg hj]
    exact measurable_const

def runWindow (p : RandomProtocol ι) (π : ReplyPolicy v) (m len : ℕ) (h : History)
    (block : Block (trialWindow m len)) : History :=
  p.continueFrom π h (tapeWindow m len block) len

theorem measurable_runWindow (p : RandomProtocol ι) (π : ReplyPolicy v) (m len : ℕ) :
    Measurable (fun x : History × Block (trialWindow m len) => p.runWindow π m len x.1 x.2) :=
  (p.measurable_continueFrom π len).comp (measurable_fst.prodMk ((measurable_tapeWindow m len).comp measurable_snd))

theorem runWindow_restrict (p : RandomProtocol ι) (π : ReplyPolicy v) (m len : ℕ)
    (h : History) (tape : RandomTape) :
    p.runWindow π m len h ((trialWindow m len).restrict tape) =
      p.continueFrom π h (fun j => tape (m + j)) len := by
  apply p.continueFrom_congr π
  intro j hj
  simp [tapeWindow, hj]

theorem state_add_eq_runWindow (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape)
    (m len : ℕ) : p.state π tape (m + len) =
      p.runWindow π m len (p.state π tape m) ((trialWindow m len).restrict tape) := by
  rw [state_add, p.runWindow_restrict]

private theorem window_fresh (m len : ℕ) : Disjoint (Finset.range m) (trialWindow m len) := by
  refine Finset.disjoint_left.mpr fun a ha hb => ?_
  exact (not_lt_of_ge (Finset.mem_Ico.mp hb).1) (Finset.mem_range.mp ha)

theorem runWindow_of_finished (p : RandomProtocol ι) (π : ReplyPolicy v) (m len : ℕ) (h : History)
    (done : p.command h = Instruction.finish) (block : Block (trialWindow m len)) :
    p.runWindow π m len h block = h := by
  have frozen (tape : RandomTape) (n : ℕ) : p.continueFrom π h tape n = h := by
    induction n with
    | zero => rfl
    | succ n ih => rw [continueFrom, ih, p.advance_finish π done]
  exact frozen _ _

def pendingHistory (p : RandomProtocol ι) : Set History := {h | p.command h ≠ Instruction.finish}

theorem measurableSet_pendingHistory (p : RandomProtocol ι) : MeasurableSet p.pendingHistory := by
  have eq : p.pendingHistory = p.command ⁻¹' (range Sum.inl : Set (Instruction ι))ᶜ := by
    ext h
    cases tag : p.command h with
    | inl a => cases a; simp [pendingHistory, Instruction.finish, tag]
    | inr a => simp [pendingHistory, Instruction.finish, tag]
  rw [eq]
  exact p.measurable_command measurableSet_range_inl.compl

def failsWindow (p : RandomProtocol ι) (π : ReplyPolicy v) (m len : ℕ) :
    Set (History × Block (trialWindow m len)) :=
  (fun x => p.runWindow π m len x.1 x.2) ⁻¹' p.pendingHistory

theorem window_pending_decay_on_states (p : RandomProtocol ι) (π : ReplyPolicy v) (m len : ℕ)
    {failure : ℝ≥0∞} (pass : ∀ tape, ¬p.stopped π tape m →
      blockLaw (trialWindow m len)
        (Prod.mk (p.state π tape m) ⁻¹' p.failsWindow π m len) ≤ failure) :
    tapeLaw {tape | ¬p.stopped π tape (m + len)} ≤ failure * tapeLaw {tape | ¬p.stopped π tape m} := by
  have onlyPending : p.failsWindow π m len ⊆ Prod.fst ⁻¹' p.pendingHistory := by
    intro x hx
    by_contra! done
    have eq : p.command x.1 = Instruction.finish := by simpa [pendingHistory] using done
    have now : p.command (p.runWindow π m len x.1 x.2) = Instruction.finish := by
      rw [p.runWindow_of_finished π m len x.1 eq x.2, eq]
    exact hx now
  have est := p.block_failure_le π m (trialWindow m len) (window_fresh m len)
    p.measurableSet_pendingHistory
    ((p.measurable_runWindow π m len) p.measurableSet_pendingHistory) onlyPending pass
  simpa only [stopped, failsWindow, mem_preimage, pendingHistory, mem_setOf_eq,
    ← p.state_add_eq_runWindow π] using est

theorem window_pending_decay (p : RandomProtocol ι) (π : ReplyPolicy v) (m len : ℕ)
    {failure : ℝ≥0∞} (pass : ∀ h, p.LegalTrace v h → h ∈ p.pendingHistory →
      blockLaw (trialWindow m len) (Prod.mk h ⁻¹' p.failsWindow π m len) ≤ failure) :
    tapeLaw {tape | ¬p.stopped π tape (m + len)} ≤ failure * tapeLaw {tape | ¬p.stopped π tape m} :=
  p.window_pending_decay_on_states π m len
    (fun tape pending => pass _ (p.state_legalTrace π tape m) pending)

theorem ae_stopped_of_window_success (p : RandomProtocol ι) (π : ReplyPolicy v) (len : ℕ)
    {failure : ℝ≥0∞} (hf : failure < 1)
    (pass : ∀ n h, p.LegalTrace v h → h ∈ p.pendingHistory →
      blockLaw (trialWindow (n * len) len) (Prod.mk h ⁻¹' p.failsWindow π (n * len) len) ≤ failure) :
    ∀ᵐ tape ∂tapeLaw, ∃ m, p.stopped π tape m := by
  have stop := ae_stops_of_pending_decay (μ := tapeLaw)
    (pending := fun n => {tape | ¬p.stopped π tape (n * len)})
    (events := fun n => (p.measurableSet_stopped π (n * len)).compl)
    (step := fun n => by
      rw [Nat.succ_mul]
      exact p.window_pending_decay π (n * len) len (pass n)) hf
  filter_upwards [stop] with tape hs
  obtain ⟨n, done⟩ := hs
  exact ⟨n * len, not_not.mp done⟩

def windowQueries (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape) (m len : ℕ) : ℝ≥0∞ :=
  ∑ j : Fin len, Instruction.queryCharge (p.command (p.state π tape (m + j.val)))

theorem windowQueries_of_stopped (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape)
    (m len : ℕ) (done : p.stopped π tape m) : p.windowQueries π tape m len = 0 := by
  unfold windowQueries
  apply Finset.sum_eq_zero
  intro j _
  rw [p.state_add_eq_runWindow π, p.runWindow_of_finished π _ _ _ done, done]
  rfl

theorem totalQueries_eq_windows (p : RandomProtocol ι) (π : ReplyPolicy v) (tape : RandomTape)
    {len : ℕ} (positive : 0 < len) :
    p.totalQueries π tape = ∑' n, p.windowQueries π tape (n * len) len := by
  letI : NeZero len := ⟨positive.ne'⟩
  let e := Nat.divModEquiv len
  unfold totalQueries windowQueries
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
  congr 1 with n
  rw [tsum_fintype]
  congr 1 with j

/-- The budget charges every window that starts pending, even when it
fails, and charges zero after the protocol returns. -/
theorem expected_queries_of_window_success (p : RandomProtocol ι) (π : ReplyPolicy v) {len : ℕ}
    (lengthPositive : 0 < len) {failure cap : ℝ≥0∞}
    (pass : ∀ n h, p.LegalTrace v h → h ∈ p.pendingHistory →
      blockLaw (trialWindow (n * len) len) (Prod.mk h ⁻¹' p.failsWindow π (n * len) len) ≤ failure)
    (budget : ∀ n tape, ¬p.stopped π tape (n * len) → p.windowQueries π tape (n * len) len ≤ cap) :
    (∫⁻ tape, p.totalQueries π tape ∂tapeLaw) ≤ cap * (1 - failure)⁻¹ := by
  classical
  simp_rw [p.totalQueries_eq_windows π _ lengthPositive]
  refine expected_capped_query_cost
    (pending := fun n => {tape | ¬p.stopped π tape (n * len)})
    (events := fun n => (p.measurableSet_stopped π (n * len)).compl)
    (step := fun n => by
      rw [Nat.succ_mul]
      exact p.window_pending_decay π (n * len) len (pass n)) ?_
  intro n tape
  by_cases done : p.stopped π tape (n * len)
  · rw [p.windowQueries_of_stopped π tape (n * len) len done]
    exact zero_le
  · rw [Set.indicator_of_mem (show tape ∈ {t | ¬p.stopped π t (n * len)} from done)]
    exact budget n tape done

/-- A controller with aligned retry windows needs a conditional bound on
actual initial states of those windows. -/
theorem retry_bound_on_states (p : RandomProtocol ι) (π : ReplyPolicy v)
    {len : ℕ} (positive : 0 < len) {failure cap : ℝ≥0∞} (hf : failure < 1)
    (pass : ∀ n tape, ¬p.stopped π tape (n*len) →
      blockLaw (trialWindow (n*len) len)
        (Prod.mk (p.state π tape (n*len)) ⁻¹' p.failsWindow π (n*len) len) ≤ failure)
    (budget : ∀ n tape, ¬p.stopped π tape (n*len) → p.windowQueries π tape (n*len) len ≤ cap) :
    (∀ᵐ tape ∂tapeLaw, ∃ m, p.stopped π tape m) ∧
      (∫⁻ tape, p.totalQueries π tape ∂tapeLaw) ≤ cap * (1-failure)⁻¹ := by
  let pending (n : ℕ) := {tape | ¬p.stopped π tape (n*len)}
  have measured (n : ℕ) : MeasurableSet (pending n) := (p.measurableSet_stopped π _).compl
  have step (n : ℕ) : tapeLaw (pending (n+1)) ≤ failure * tapeLaw (pending n) := by
    change tapeLaw {tape | ¬p.stopped π tape ((n+1)*len)} ≤ _
    rw [Nat.succ_mul]
    exact p.window_pending_decay_on_states π (n*len) len (pass n)
  constructor
  · have stops := ae_stops_of_pending_decay measured step hf
    filter_upwards [stops] with tape ht
    obtain ⟨n, done⟩ := ht
    exact ⟨n*len, not_not.mp done⟩
  · simp_rw [p.totalQueries_eq_windows π _ positive]
    refine expected_capped_query_cost measured step ?_
    intro n tape
    by_cases stopped : p.stopped π tape (n*len)
    · rw [p.windowQueries_of_stopped π tape _ _ stopped]
      exact zero_le
    · rw [Set.indicator_of_mem (show tape ∈ pending n from stopped)]
      exact budget n tape stopped

end
end Cake.Cubic.RandomProtocol
