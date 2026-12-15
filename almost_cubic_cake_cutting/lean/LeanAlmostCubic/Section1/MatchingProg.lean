import LeanAlmostCubic.ProgM
import LeanAlmostCubic.Section1.MatchingCredits

/-!
# The matching computations of Section 1 as register programs

`MatchingCredits.lean` computes a maximum-weight open matching, its least nonnegative credits, and
the subtractive prices with exact real arithmetic on values. Here we run the same computations
inside `ProgM n`, so that every arithmetic operation and every comparison is an instruction of the
protocol, and we prove with `ProgSpec` that they use no queries and `O(k⁴)` operations.

* `solveMaxMatchingCreditsM` mirrors `maxWeightMatching` and `bfCredits` step by step. Every
  comparison of reals in the pure algorithm becomes an `emitLt`, so the program takes the same
  branches and returns the same matching (`matchingPhaseM_spec`, `runMatchingPhasesM_spec`). It
  also writes the least credits and the supported slacks into registers
  (`solveMaxMatchingCreditsM_spec`, with the facts collected in `MatchingCreditsFacts`).
* `markTrialEdgesM` compares a threshold with the slack of every open edge
  (`markTrialEdgesM_spec`, `markTrialEdgesM_spec_matched`).
* `solveCompleteSubtractiveMatchingM` computes, on a complete table, the matching, the least
  credits, the subtractive prices, and the best net values that Section 2.2 uses for the families
  `X` and `Y` (`solveCompleteSubtractiveMatchingM_spec`, with the facts collected in
  `SubtractiveMatchingFacts`).

All budgets are explicit: `matchCreditsOps k ≤ C_match * (k + 1)⁴` and
`subtractiveOps p ≤ C_subtractive * (p + 1)⁴`.
-/

namespace LeanAlmostCubic.Section1

open Finset

variable {n : ℕ} {V : Fin n → CakeValuation}

/-! ### Generic tools -/

section Tools

/-- Sequential composition of query-free fragments in budget-passing style. -/
theorem progSpec_bind0 {α β : Type} {m : ProgM n α} {f : α → ProgM n β} {regs : List ℝ}
    {op₁ op : ℕ} {Post₁ : α → List ℝ → Prop} {Post₂ : β → List ℝ → Prop}
    (hm : ProgSpec m V regs 0 op₁ Post₁) (hop : op₁ ≤ op)
    (hf : ∀ a regs₁, regs.IsPrefix regs₁ → Post₁ a regs₁ →
      ProgSpec (f a) V regs₁ 0 (op - op₁) Post₂) :
    ProgSpec (m >>= f) V regs 0 op Post₂ :=
  ProgSpec.bind_le hm hf le_rfl (by omega)

/-- Simulation rule for `List.foldlM`: if every step keeps the register state `Rel`-related to
the state of a pure left fold, then so does the whole loop. -/
theorem foldlM_sim {β βr γ : Type} {fM : βr → γ → ProgM n βr} {f : β → γ → β}
    (Rel : βr → List ℝ → β → Prop) {opStep : ℕ} {regs : List ℝ}
    (hstep : ∀ (x : γ) (accR : βr) (acc : β) (regsCur : List ℝ), regs.IsPrefix regsCur →
      Rel accR regsCur acc →
      ProgSpec (fM accR x) V regsCur 0 opStep fun accR' regs' => Rel accR' regs' (f acc x)) :
    ∀ (l : List γ) (accR : βr) (acc : β) (regsCur : List ℝ), regs.IsPrefix regsCur →
      Rel accR regsCur acc →
      ProgSpec (l.foldlM fM accR) V regsCur 0 (l.length * opStep)
        fun out regs' => Rel out regs' (l.foldl f acc)
  | [], _, _, _, _, h => by
    rw [List.foldlM_nil]
    exact ProgSpec.pure_le h
  | x :: l, accR, acc, regsCur, hp, h => by
    rw [List.foldlM_cons]
    exact ProgSpec.bind_le (hstep x accR acc regsCur hp h)
      (fun accR' regs₁ hp₁ h₁ => foldlM_sim Rel hstep l accR' (f acc x) regs₁ (hp.trans hp₁) h₁)
      le_rfl (le_of_eq (by simp only [List.length_cons]; ring))

/-- Run `g x` for every `x : Fin k` in order, and collect the results into a function. -/
def tabulateM {β : Type} [Inhabited β] (k : ℕ) (g : Fin k → ProgM n β) :
    ProgM n (Fin k → β) := do
  let l ← (List.finRange k).mapM g
  pure fun x => l.getD x default

theorem tabulateM_spec {β : Type} [Inhabited β] {k : ℕ} {g : Fin k → ProgM n β}
    {regs : List ℝ} {op : ℕ} (P : Fin k → β → List ℝ → Prop)
    (hP : ∀ x b regs₁ regs₂, regs₁.IsPrefix regs₂ → P x b regs₁ → P x b regs₂)
    (hg : ∀ x regsCur, regs.IsPrefix regsCur → ProgSpec (g x) V regsCur 0 op (P x)) :
    ProgSpec (tabulateM k g) V regs 0 (k * op) fun f regs' => ∀ x, P x (f x) regs' := by
  unfold tabulateM
  refine ProgSpec.bind_le (ProgSpec.mapM_pointwise (l := List.finRange k) (f := g)
      (fun i b regs' => ∀ h : i < k, P ⟨i, h⟩ b regs') 0 op
      (fun i b regs₁ regs₂ hp hb h => hP _ _ _ _ hp (hb h)) fun i hi regsCur hp => ?_)
    (fun l regs₁ _ hl => ProgSpec.pure ?_) (q₂ := 0) (op₂ := 0) (by simp) (by simp)
  · have hik : i < k := by simpa using hi
    have hget : (List.finRange k)[i] = ⟨i, hik⟩ := Fin.ext (by simp)
    rw [hget]
    exact (hg _ regsCur hp).weaken fun b regs' _ hb _ => hb
  · intro x
    have hx : (x : ℕ) < l.length := by rw [hl.1, List.length_finRange]; exact x.2
    show P x (l.getD x default) regs₁
    rw [List.getD_eq_getElem _ _ hx]
    exact hl.2 x hx x.2

/-- A left fold that adds `g x` for every `x` adds the sum of the `g x`. -/
lemma foldl_add_eq_add_sum {α : Type*} (g : α → ℝ) :
    ∀ (l : List α) (a : ℝ), l.foldl (fun a x => a + g x) a = a + (l.map g).sum
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_add_eq_add_sum g l, List.map_cons, List.sum_cons]
    ring

/-- A left fold that inserts the elements satisfying `P` collects them. -/
lemma foldl_insert_filter {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P] :
    ∀ (l : List α) (s : Finset α),
      l.foldl (fun acc x => if P x then insert x acc else acc) s = s ∪ l.toFinset.filter P
  | [], s => by simp
  | x :: l, s => by
    rw [List.foldl_cons, foldl_insert_filter P l]
    ext y
    by_cases hx : P x
    · simp only [hx, ite_true, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
        List.mem_toFinset, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h)
        · exact Or.inr ⟨Or.inl rfl, hx⟩
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h.1, h.2⟩
      · rintro (h | ⟨rfl | h, hy⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨h, hy⟩
    · simp only [hx, ite_false, Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
        List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h.1, h.2⟩
      · rintro (h | ⟨rfl | h, hy⟩)
        · exact Or.inl h
        · exact absurd hy hx
        · exact Or.inr ⟨h, hy⟩

end Tools

/-! ### Registers that hold values -/

section Rep

/-- Register `r` is written and holds the value `a`. -/
def RegHolds (regs : List ℝ) (r : Reg) (a : ℝ) : Prop := r < regs.length ∧ evalReg regs r = a

lemma RegHolds.mono {regs regs' : List ℝ} (hp : regs.IsPrefix regs') {r : Reg} {a : ℝ}
    (h : RegHolds regs r a) : RegHolds regs' r a :=
  ⟨lt_length_of_isPrefix hp h.1, (evalReg_of_isPrefix hp h.1).trans h.2⟩

variable {k : ℕ}

/-- The register table `TR` holds the table `T`. -/
def TabRep (regs : List ℝ) (TR : Fin k → Fin k → Reg) (T : Fin k → Fin k → ℝ) : Prop :=
  ∀ i j, RegHolds regs (TR i j) (T i j)

lemma TabRep.mono {regs regs' : List ℝ} (hp : regs.IsPrefix regs') {TR : Fin k → Fin k → Reg}
    {T : Fin k → Fin k → ℝ} (h : TabRep regs TR T) : TabRep regs' TR T :=
  fun i j => (h i j).mono hp

/-- A Bellman–Ford entry on registers holds the entry `e`: its register holds the value, and it
records the same walk. -/
def EntryRep (regs : List ℝ) (eR : Reg × List (Fin k)) (e : ℝ × List (Fin k)) : Prop :=
  RegHolds regs eR.1 e.1 ∧ eR.2 = e.2

lemma EntryRep.mono {regs regs' : List ℝ} (hp : regs.IsPrefix regs') {eR : Reg × List (Fin k)}
    {e : ℝ × List (Fin k)} (h : EntryRep regs eR e) : EntryRep regs' eR e :=
  ⟨h.1.mono hp, h.2⟩

/-- A Bellman–Ford state on registers holds the state `st`. -/
def BFRep (regs : List ℝ) (stR : Fin k → Reg × List (Fin k)) (st : Fin k → ℝ × List (Fin k)) :
    Prop :=
  ∀ x, EntryRep regs (stR x) (st x)

lemma BFRep.mono {regs regs' : List ℝ} (hp : regs.IsPrefix regs')
    {stR : Fin k → Reg × List (Fin k)} {st : Fin k → ℝ × List (Fin k)} (h : BFRep regs stR st) :
    BFRep regs' stR st :=
  fun x => (h x).mono hp

end Rep

/-! ### Bellman–Ford on registers

The arc `x → y` of the residual digraph of `M` has length `T (M⁻¹ x) y - T (M⁻¹ x) x`
(`arcLen T M x y`), which we compute with one subtraction whenever we need it. -/

section BellmanFordProg

variable {k : ℕ}

/-- `relaxStep` on registers: relax the entry of `x` along the arc `x → y`. -/
def relaxStepM (R : Fin k → Fin k → Prop) [DecidableRel R] (TR : Fin k → Fin k → Reg)
    (M : Equiv.Perm (Fin k)) (stR : Fin k → Reg × List (Fin k)) (x : Fin k)
    (acc : Reg × List (Fin k)) (y : Fin k) : ProgM n (Reg × List (Fin k)) :=
  if R x y then do
    let a ← emitSub (TR (M.symm x) y) (TR (M.symm x) x)
    let v ← emitAdd a (stR y).1
    let b ← emitLt acc.1 v
    pure (if b then (v, x :: (stR y).2) else acc)
  else pure acc

/-- `bfStep` on registers: one Bellman–Ford round. -/
def bfStepM (R : Fin k → Fin k → Prop) [DecidableRel R] (TR : Fin k → Fin k → Reg)
    (M : Equiv.Perm (Fin k)) (stR : Fin k → Reg × List (Fin k)) :
    ProgM n (Fin k → Reg × List (Fin k)) :=
  tabulateM k fun x => (List.finRange k).foldlM (relaxStepM R TR M stR x) (stR x)

/-- `bfIter` on registers: `m` Bellman–Ford rounds from the state `init`. -/
def bfIterM (R : Fin k → Fin k → Prop) [DecidableRel R] (TR : Fin k → Fin k → Reg)
    (M : Equiv.Perm (Fin k)) (init : Fin k → Reg × List (Fin k)) :
    ℕ → ProgM n (Fin k → Reg × List (Fin k))
  | 0 => pure init
  | m + 1 => bfIterM R TR M init m >>= bfStepM R TR M

variable {R : Fin k → Fin k → Prop} [DecidableRel R] {TR : Fin k → Fin k → Reg}
  {T : Fin k → Fin k → ℝ} {M : Equiv.Perm (Fin k)}

theorem relaxStepM_spec {stR : Fin k → Reg × List (Fin k)} {st : Fin k → ℝ × List (Fin k)}
    {x y : Fin k} {accR : Reg × List (Fin k)} {acc : ℝ × List (Fin k)} {regs : List ℝ}
    (hT : TabRep regs TR T) (hst : BFRep regs stR st) (hacc : EntryRep regs accR acc) :
    ProgSpec (relaxStepM R TR M stR x accR y) V regs 0 3 fun e regs' =>
      EntryRep regs' e (relaxStep R (arcLen T M) st x acc y) := by
  unfold relaxStepM
  refine ProgSpec.ite' (fun hR => ?_) (fun hR => ?_)
  · refine progSpec_bind0 (emitSub_spec (hT _ _).1 (hT _ _).1) (by norm_num)
      fun a regs₁ hp₁ ha => ?_
    have hy₁ := (hst y).1.mono hp₁
    refine progSpec_bind0 (emitAdd_spec ha.1 hy₁.1) (by norm_num) fun v regs₂ hp₂ hv => ?_
    have hacc₂ := (hacc.1.mono hp₁).mono hp₂
    refine progSpec_bind0 (emitLt_spec hacc₂.1 hv.1) (by norm_num)
      fun b regs₃ _ hb => ProgSpec.pure_le ?_
    obtain ⟨hregs₃, hlt, hge⟩ := hb
    subst regs₃
    have hval : evalReg regs₂ v = arcLen T M x y + (st y).1 := by
      rw [hv.2, ha.2, (hT _ _).2, (hT _ _).2, hy₁.2]
      rfl
    rw [hval, hacc₂.2] at hlt hge
    cases b
    · have hn : ¬ (R x y ∧ acc.1 < arcLen T M x y + (st y).1) :=
        fun h => absurd h.2 (not_lt.mpr (hge.mp rfl))
      rw [relaxStep, ite_eq_right hn]
      exact (hacc.mono hp₁).mono hp₂
    · have hy : R x y ∧ acc.1 < arcLen T M x y + (st y).1 := ⟨hR, hlt.mp rfl⟩
      rw [relaxStep, ite_eq_left hy]
      exact ⟨⟨hv.1, hval⟩, show x :: (stR y).2 = x :: (st y).2 by rw [(hst y).2]⟩
  · refine ProgSpec.pure_le ?_
    rw [relaxStep, ite_eq_right fun h => hR h.1]
    exact hacc

theorem bfStepM_spec {stR : Fin k → Reg × List (Fin k)} {st : Fin k → ℝ × List (Fin k)}
    {regs : List ℝ} (hT : TabRep regs TR T) (hst : BFRep regs stR st) :
    ProgSpec (bfStepM R TR M stR) V regs 0 (k * (k * 3)) fun out regs' =>
      BFRep regs' out (bfStep R (arcLen T M) st) := by
  unfold bfStepM
  refine tabulateM_spec (fun x e regs' => EntryRep regs' e (bfStep R (arcLen T M) st x))
    (fun _ _ _ _ hp h => h.mono hp) fun x regsCur hp => ?_
  have h := foldlM_sim (V := V) (fM := relaxStepM R TR M stR x)
    (f := relaxStep R (arcLen T M) st x) (fun eR regs' e => EntryRep regs' eR e) (opStep := 3)
    (regs := regsCur)
    (fun _ _ _ _ hp' hacc => relaxStepM_spec ((hT.mono hp).mono hp') ((hst.mono hp).mono hp') hacc)
    (List.finRange k) (stR x) (st x) regsCur (List.prefix_refl _) ((hst.mono hp) x)
  rw [List.length_finRange] at h
  exact h

theorem bfIterM_spec {init : Fin k → Reg × List (Fin k)} {regs : List ℝ} (c : Fin k → ℝ)
    (hT : TabRep regs TR T) (hinit : BFRep regs init fun x => (c x, [x])) :
    ∀ m, ProgSpec (bfIterM R TR M init m) V regs 0 (m * (k * (k * 3))) fun out regs' =>
      BFRep regs' out (bfIter R (arcLen T M) c m)
  | 0 => by
    rw [bfIterM]
    exact ProgSpec.pure_le hinit
  | m + 1 => by
    rw [bfIterM]
    exact ProgSpec.bind_le (bfIterM_spec c hT hinit m)
      (fun _ regs₁ hp₁ hst => bfStepM_spec (hT.mono hp₁) hst) le_rfl (le_of_eq (by ring))

end BellmanFordProg

/-! ### The phases of the matching algorithm on registers -/

section PhasesProg

variable {k : ℕ}

/-- `argmaxLabel` on registers: scanning from `j₀`, the first label whose register holds the
largest value. -/
def argmaxLabelM (fR : Fin k → Reg) (j₀ : Fin k) : ProgM n (Fin k) :=
  (List.finRange k).foldlM (fun b j => do
    let c ← emitLt (fR b) (fR j)
    pure (if c then j else b)) j₀

theorem argmaxLabelM_spec {fR : Fin k → Reg} {f : Fin k → ℝ} {regs : List ℝ}
    (hf : ∀ j, RegHolds regs (fR j) (f j)) (j₀ : Fin k) :
    ProgSpec (argmaxLabelM fR j₀) V regs 0 k fun j _ => j = argmaxLabel f j₀ := by
  unfold argmaxLabelM
  have h := foldlM_sim (V := V)
    (fM := fun b j => do
      let c ← emitLt (fR b) (fR j)
      pure (if c then j else b))
    (f := fun b j => if f b < f j then j else b) (fun b (_ : List ℝ) b' => b = b')
    (opStep := 1) (regs := regs) ?_ (List.finRange k) j₀ j₀ regs (List.prefix_refl _) rfl
  · rw [List.length_finRange, mul_one] at h
    exact h
  · intro j b b' regsCur hp hb
    subst hb
    have hb' := (hf b).mono hp
    have hj' := (hf j).mono hp
    refine progSpec_bind0 (emitLt_spec hb'.1 hj'.1) le_rfl fun c regs₁ _ hc => ProgSpec.pure_le ?_
    obtain ⟨rfl, hlt, hge⟩ := hc
    rw [hb'.2, hj'.2] at hlt hge
    cases c
    · simp [not_lt.mpr (hge.mp rfl)]
    · simp [hlt.mp rfl]

/-- `matchingPhase` on registers: the table `T` is held by `TR`, buyer `s`'s row has just
changed, and we rotate along the best cycle through her label `M s`. -/
def matchingPhaseM (TR : Fin k → Fin k → Reg) (s : Fin k) (M : Equiv.Perm (Fin k)) :
    ProgM n (Equiv.Perm (Fin k)) := do
  let cR ← tabulateM k fun x => emitSub (TR (M.symm x) (M s)) (TR (M.symm x) x)
  let st ← bfIterM (avoidArc (M s)) TR M (fun x => (cR x, [x])) (k - 1)
  let fR ← tabulateM k fun j => do
    let a ← emitSub (TR (M.symm (M s)) j) (TR (M.symm (M s)) (M s))
    emitAdd a (st j).1
  let j ← argmaxLabelM fR (M s)
  pure (if j = M s then M else M.trans (List.formPerm (M s :: loopErase (st j).2)))

/-- The operations of one phase: the terminal rewards, `k - 1` Bellman–Ford rounds, the values
of the cycles, and the scan for the best one. -/
def phaseOps (k : ℕ) : ℕ := k + (k - 1) * (k * (k * 3)) + k * 2 + k

theorem matchingPhaseM_spec {TR : Fin k → Fin k → Reg} {T : Fin k → Fin k → ℝ} {regs : List ℝ}
    (hT : TabRep regs TR T) (s : Fin k) (M : Equiv.Perm (Fin k)) :
    ProgSpec (matchingPhaseM TR s M) V regs 0 (phaseOps k) fun M' _ =>
      M' = matchingPhase T s M := by
  unfold matchingPhaseM phaseOps
  -- The terminal rewards `arcLen T M x (M s)`.
  refine progSpec_bind0 (tabulateM_spec (op := 1)
      (fun x r regs' => RegHolds regs' r (arcLen T M x (M s)))
      (fun _ _ _ _ hp h => h.mono hp) fun x regsCur hp => ?_) (by omega)
    fun cR regs₁ hp₁ hcR => ?_
  · have hT' := hT.mono hp
    exact (emitSub_spec (hT' _ _).1 (hT' _ _).1).weaken fun r regs' _ h =>
      ⟨h.1, by rw [h.2, (hT' _ _).2, (hT' _ _).2]; rfl⟩
  -- The Bellman–Ford walks of the phase.
  refine progSpec_bind0 (bfIterM_spec (R := avoidArc (M s)) (init := fun x => (cR x, [x]))
      (fun x => arcLen T M x (M s)) (hT.mono hp₁) (fun x => ⟨hcR x, rfl⟩) (k - 1)) (by omega)
    fun st regs₂ hp₂ hst => ?_
  -- The values `arcLen T M (M s) j + d j` of the cycles through `M s`.
  refine progSpec_bind0 (tabulateM_spec (op := 2)
      (fun j r regs' => RegHolds regs' r (arcLen T M (M s) j + (matchingPhaseBF T M (M s) j).1))
      (fun _ _ _ _ hp h => h.mono hp) fun j regsCur hp => ?_) (by omega)
    fun fR regs₃ hp₃ hfR => ?_
  · have hT' := hT.mono (hp₁.trans (hp₂.trans hp))
    have hst' := hst.mono hp
    refine progSpec_bind0 (emitSub_spec (hT' _ _).1 (hT' _ _).1) (by norm_num)
      fun a regs₄ hp₄ ha => ?_
    have hj := (hst' j).1.mono hp₄
    exact (emitAdd_spec ha.1 hj.1).weaken fun r regs' _ h =>
      ⟨h.1, by rw [h.2, ha.2, (hT' _ _).2, (hT' _ _).2, hj.2]; rfl⟩
  -- The best cycle.
  refine progSpec_bind0 (argmaxLabelM_spec
      (f := fun j => arcLen T M (M s) j + (matchingPhaseBF T M (M s) j).1) hfR (M s)) (by omega)
    fun j regs₄ _ hj => ProgSpec.pure_le ?_
  subst hj
  rw [(hst _).2]
  rfl

/-- The table of a phase: rows `i < s` hold the penalized table, the other rows hold zero. -/
def phaseTableR (PR : Fin k → Fin k → Reg) (zR : Reg) (s : ℕ) (i j : Fin k) : Reg :=
  if (i : ℕ) < s then PR i j else zR

/-- `runMatchingPhases` on registers: bring in the rows `0, 1, …, s - 1` one phase at a time. -/
def runMatchingPhasesM (PR : Fin k → Fin k → Reg) (zR : Reg) :
    ℕ → ProgM n (Equiv.Perm (Fin k))
  | 0 => pure 1
  | s + 1 =>
    if h : s < k then
      runMatchingPhasesM PR zR s >>= matchingPhaseM (phaseTableR PR zR (s + 1)) ⟨s, h⟩
    else runMatchingPhasesM PR zR s

theorem runMatchingPhasesM_spec {PR : Fin k → Fin k → Reg} {PT : Fin k → Fin k → ℝ} {zR : Reg}
    {regs : List ℝ} (hP : TabRep regs PR PT) (hz : RegHolds regs zR 0) :
    ∀ s, ProgSpec (runMatchingPhasesM PR zR s) V regs 0 (s * phaseOps k) fun M _ =>
      M = runMatchingPhases PT s
  | 0 => by
    rw [runMatchingPhasesM]
    exact ProgSpec.pure_le rfl
  | s + 1 => by
    rw [runMatchingPhasesM]
    have hsucc : (s + 1) * phaseOps k = s * phaseOps k + phaseOps k := Nat.succ_mul _ _
    refine ProgSpec.dite' (fun h => ?_) (fun h => ?_)
    · refine progSpec_bind0 (runMatchingPhasesM_spec hP hz s) (by omega)
        fun M regs₁ hp₁ hM => ?_
      have hT : TabRep regs₁ (phaseTableR PR zR (s + 1)) (matchingPhaseTable PT (s + 1)) := by
        intro i j
        unfold phaseTableR matchingPhaseTable
        split_ifs
        · exact (hP i j).mono hp₁
        · exact hz.mono hp₁
      refine (matchingPhaseM_spec hT ⟨s, h⟩ M).mono le_rfl (by omega) fun M' _ _ hM' => ?_
      rw [hM', hM]
      simp only [runMatchingPhases, h, dite_true]
    · refine (runMatchingPhasesM_spec hP hz s).mono le_rfl (by omega) fun M _ _ hM => ?_
      rw [hM]
      simp only [runMatchingPhases, h, dite_false]

end PhasesProg

/-! ### The penalty, the credits, and the slacks on registers -/

section MatchingProg

variable {k : ℕ}

/-- `∑ᵢ ∑ⱼ |T i j|` on registers, given a register `z` that holds zero. -/
def absSumM (TR : Fin k → Fin k → Reg) (z : Reg) : ProgM n Reg :=
  (List.finRange k).foldlM (fun acc i => (List.finRange k).foldlM (fun acc j => do
    let a ← emitAbs (TR i j) z
    emitAdd acc a) acc) z

lemma foldl_absSum (T : Fin k → Fin k → ℝ) :
    (List.finRange k).foldl (fun a i => (List.finRange k).foldl (fun a j => a + |T i j|) a) 0 =
      ∑ i, ∑ j, |T i j| := by
  have h : (fun a i => (List.finRange k).foldl (fun a j => a + |T i j|) a) =
      fun a i => a + ∑ j, |T i j| := by
    funext a i
    rw [foldl_add_eq_add_sum (fun j => |T i j|), Fin.sum_univ_def]
  rw [h, foldl_add_eq_add_sum (fun i => ∑ j, |T i j|), Fin.sum_univ_def, zero_add]

theorem absSumM_spec {TR : Fin k → Fin k → Reg} {T : Fin k → Fin k → ℝ} {z : Reg}
    {regs : List ℝ} (hT : TabRep regs TR T) (hz : RegHolds regs z 0) :
    ProgSpec (absSumM TR z) V regs 0 (k * (k * 3)) fun r regs' =>
      RegHolds regs' r (∑ i, ∑ j, |T i j|) := by
  unfold absSumM
  have hrow : ∀ (i : Fin k) (accR : Reg) (acc : ℝ) (regsCur : List ℝ),
      regs.IsPrefix regsCur → RegHolds regsCur accR acc →
      ProgSpec ((List.finRange k).foldlM (fun acc j => do
          let a ← emitAbs (TR i j) z
          emitAdd acc a) accR) V regsCur 0 (k * 3) fun r regs' =>
        RegHolds regs' r ((List.finRange k).foldl (fun a j => a + |T i j|) acc) := by
    intro i accR acc regsCur hp hacc
    have h := foldlM_sim (V := V)
      (fM := fun acc j => do
        let a ← emitAbs (TR i j) z
        emitAdd acc a)
      (f := fun a j => a + |T i j|) (fun r regs' a => RegHolds regs' r a) (opStep := 3)
      (regs := regsCur) ?_ (List.finRange k) accR acc regsCur (List.prefix_refl _) hacc
    · rw [List.length_finRange] at h
      exact h
    · intro j accR' acc' regs' hp' hacc'
      have hz' := (hz.mono hp).mono hp'
      have hT' := (hT i j).mono (hp.trans hp')
      refine progSpec_bind0 (emitAbs_spec hT'.1 hz'.1 hz'.2) (by norm_num)
        fun a regs₁ hp₁ ha => ?_
      have hacc₁ := hacc'.mono hp₁
      refine (emitAdd_spec hacc₁.1 ha.1).weaken fun r regs₂ _ hr => ⟨hr.1, ?_⟩
      rw [hr.2, hacc₁.2, ha.2, hT'.2]
  have h := foldlM_sim (V := V)
    (fM := fun acc i => (List.finRange k).foldlM (fun acc j => do
      let a ← emitAbs (TR i j) z
      emitAdd acc a) acc)
    (f := fun a i => (List.finRange k).foldl (fun a j => a + |T i j|) a)
    (fun r regs' a => RegHolds regs' r a) (opStep := k * 3) (regs := regs)
    (fun i accR acc regsCur hp hacc => hrow i accR acc regsCur hp hacc)
    (List.finRange k) z 0 regs (List.prefix_refl _) hz
  rw [List.length_finRange] at h
  refine h.weaken fun r regs' _ hr => ?_
  rwa [foldl_absSum] at hr

/-- The penalized table on registers: open edges keep their register, missing edges get the
register `negP` that holds `-penaltyBound T`. -/
def penRegs (G : Fin k → Fin k → Bool) (TR : Fin k → Fin k → Reg) (negP : Reg) (i j : Fin k) :
    Reg :=
  if G i j then TR i j else negP

/-- The supported slacks `T i (M i) + p (M i) - p j - T i j` on registers. -/
def slackTableM (TR : Fin k → Fin k → Reg) (M : Equiv.Perm (Fin k)) (pR : Fin k → Reg) :
    ProgM n (Fin k → Fin k → Reg) :=
  tabulateM k fun i => tabulateM k fun j => do
    let a ← emitAdd (TR i (M i)) (pR (M i))
    let b ← emitSub a (pR j)
    emitSub b (TR i j)

theorem slackTableM_spec {TR : Fin k → Fin k → Reg} {T : Fin k → Fin k → ℝ}
    {M : Equiv.Perm (Fin k)} {pR : Fin k → Reg} {p : Fin k → ℝ} {regs : List ℝ}
    (hT : TabRep regs TR T) (hp : ∀ j, RegHolds regs (pR j) (p j)) :
    ProgSpec (slackTableM TR M pR) V regs 0 (k * (k * 3)) fun sR regs' =>
      ∀ i j, RegHolds regs' (sR i j) (T i (M i) + p (M i) - p j - T i j) := by
  unfold slackTableM
  refine tabulateM_spec
    (fun i (f : Fin k → Reg) regs' => ∀ j, RegHolds regs' (f j) (T i (M i) + p (M i) - p j - T i j))
    (fun _ _ _ _ hpr h j => (h j).mono hpr) fun i regsCur hpc => ?_
  refine tabulateM_spec (fun j r regs' => RegHolds regs' r (T i (M i) + p (M i) - p j - T i j))
    (fun _ _ _ _ hpr h => h.mono hpr) fun j regs₀ hp₀ => ?_
  have hT₀ := hT.mono (hpc.trans hp₀)
  have hp' : ∀ j, RegHolds regs₀ (pR j) (p j) := fun j => (hp j).mono (hpc.trans hp₀)
  refine progSpec_bind0 (emitAdd_spec (hT₀ _ _).1 (hp' _).1) (by norm_num)
    fun a regs₁ hp₁ ha => ?_
  have hpj := (hp' j).mono hp₁
  refine progSpec_bind0 (emitSub_spec ha.1 hpj.1) (by norm_num) fun b regs₂ hp₂ hb => ?_
  have hTij := ((hT₀ i j).mono hp₁).mono hp₂
  refine (emitSub_spec hb.1 hTij.1).weaken fun r regs₃ _ hr => ⟨hr.1, ?_⟩
  rw [hr.2, hb.2, ha.2, hTij.2, hpj.2, (hT₀ _ _).2, (hp' _).2]

/-- The maximum-weight open matching, its least credits, and its supported slacks:
* we penalize the missing edges with `-penaltyBound T` and run the phases of
  `maxWeightMatching`;
* we run `k - 1` Bellman–Ford rounds on the residual digraph of `M` from zero (`bfCredits`);
* we compute the slack of every pair. -/
def solveMaxMatchingCreditsM (k : ℕ) (G : Fin k → Fin k → Bool) (TR : Fin k → Fin k → Reg) :
    ProgM n (Equiv.Perm (Fin k) × (Fin k → Reg) × (Fin k → Fin k → Reg)) := do
  let z ← emitConst 0
  let S ← absSumM TR z
  let S2 ← emitAdd S S
  let one ← emitConst 1
  let P ← emitAdd S2 one
  let negP ← emitSub z P
  let M ← runMatchingPhasesM (penRegs G TR negP) z k
  let st ← bfIterM (resArc (fun i j => G i j = true) M) TR M (fun x => (z, [x])) (k - 1)
  let sR ← slackTableM TR M fun j => (st j).1
  pure (M, fun j => (st j).1, sR)

/-- The operations of `solveMaxMatchingCreditsM`. -/
def matchCreditsOps (k : ℕ) : ℕ :=
  1 + k * (k * 3) + 1 + 1 + 1 + 1 + k * phaseOps k + (k - 1) * (k * (k * 3)) + k * (k * 3)

/-- The constant of the `O(k⁴)` bound for `solveMaxMatchingCreditsM`. -/
def C_match : ℕ := 5

theorem matchCreditsOps_le (k : ℕ) : matchCreditsOps k ≤ C_match * (k + 1) ^ 4 := by
  have h1 : (k - 1) * (k * (k * 3)) ≤ k * (k * (k * 3)) :=
    Nat.mul_le_mul_right _ (Nat.sub_le k 1)
  have h2 : k * ((k - 1) * (k * (k * 3))) ≤ k * (k * (k * (k * 3))) := Nat.mul_le_mul_left k h1
  unfold matchCreditsOps phaseOps C_match
  generalize (k - 1) * (k * (k * 3)) = a at h1 h2 ⊢
  nlinarith

/-- What `solveMaxMatchingCreditsM` establishes about the matching `M`, the credits `p`, and the
slacks `slack`, for the open graph `G` and the table `T`. -/
structure MatchingCreditsFacts {k : ℕ} (G : Fin k → Fin k → Bool) (T : Fin k → Fin k → ℝ)
    (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (slack : Fin k → Fin k → ℝ) : Prop where
  isOpen : ∀ i, G i (M i) = true
  isMax : IsMaxOpenMatching (fun i j => G i j = true) T M
  maximizes : ∀ M' : Equiv.Perm (Fin k), (∀ i, G i (M' i) = true) →
    ∑ i, T i (M' i) ≤ ∑ i, T i (M i)
  credits_eq : p = leastCredits (fun i j => G i j = true) T M
  credits_nonneg : ∀ j, 0 ≤ p j
  supported : ∀ i j, G i j = true → T i j + p j ≤ T i (M i) + p (M i)
  credits_least : ∀ p' : Fin k → ℝ, (∀ j, 0 ≤ p' j) →
    (∀ i j, G i j = true → T i j + p' j ≤ T i (M i) + p' (M i)) → ∀ j, p j ≤ p' j
  exists_credit_zero : 1 ≤ k → ∃ j₀, p j₀ = 0
  amplification : ∀ (M₀ : Equiv.Perm (Fin k)) (E : ℝ), (∀ i, G i (M₀ i) = true) →
    (∀ i, shortfall (fun i j => G i j = true) T M₀ i ≤ E) →
    (∀ i, shortfall (fun i j => G i j = true) T M i ≤ (k : ℝ) * E) ∧ ∀ j, p j ≤ (k : ℝ) * E
  slack_eq : ∀ i j, slack i j = T i (M i) + p (M i) - p j - T i j
  slack_nonneg : ∀ i j, G i j = true → 0 ≤ slack i j
  slack_matched : ∀ i, slack i (M i) = 0

theorem MatchingCreditsFacts.of_isMax {G : Fin k → Fin k → Bool} {T : Fin k → Fin k → ℝ}
    {M : Equiv.Perm (Fin k)} {p : Fin k → ℝ} {slack : Fin k → Fin k → ℝ}
    (hM : IsMaxOpenMatching (fun i j => G i j = true) T M)
    (hp : ∀ j, p j = leastCredits (fun i j => G i j = true) T M j)
    (hs : ∀ i j, slack i j = T i (M i) + p (M i) - p j - T i j) :
    MatchingCreditsFacts G T M p slack := by
  obtain rfl : p = leastCredits (fun i j => G i j = true) T M := funext hp
  obtain ⟨-, h0, hsup, -, -, hleast, hzero⟩ := leastCredits_spec hM
  exact
    { isOpen := hM.1
      isMax := hM
      maximizes := fun M' hM' => hM.2 M' hM'
      credits_eq := rfl
      credits_nonneg := h0
      supported := hsup
      credits_least := hleast
      exists_credit_zero := hzero
      amplification := fun M₀ E hM₀ hE => by
        obtain ⟨-, -, h3, h4⟩ := shortfall_credit_amplification hM (M₀ := M₀) hM₀ hE
        exact ⟨h3, h4⟩
      slack_eq := hs
      slack_nonneg := fun i j hij => by
        rw [hs]
        have := hsup i j hij
        linarith
      slack_matched := fun i => by
        rw [hs]
        ring }

/-- The facts depend only on the values, not on where they were read. -/
theorem MatchingCreditsFacts.congr {G : Fin k → Fin k → Bool} {T : Fin k → Fin k → ℝ}
    {M : Equiv.Perm (Fin k)} {p p' : Fin k → ℝ} {slack slack' : Fin k → Fin k → ℝ}
    (h : MatchingCreditsFacts G T M p slack) (hp : ∀ j, p' j = p j)
    (hs : ∀ i j, slack' i j = slack i j) : MatchingCreditsFacts G T M p' slack' := by
  obtain rfl : p' = p := funext hp
  obtain rfl : slack' = slack := funext fun i => funext (hs i)
  exact h

/-- **The maximum-weight open matching with its least credits and slacks, on registers.** Given
an open graph `G` that has an open matching and registers `TR` that hold the table `T`, the
program uses no queries and `matchCreditsOps k ≤ C_match (k + 1)⁴` operations. It returns the
maximum-weight open matching `M = maxWeightMatching`, registers that hold the least nonnegative
credits `leastCredits` of `M`, and registers that hold the supported slacks. -/
theorem solveMaxMatchingCreditsM_spec {k : ℕ} (G : Fin k → Fin k → Bool)
    (TR : Fin k → Fin k → Reg) {regs : List ℝ} (hTR : ∀ i j, TR i j < regs.length)
    (hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, G i (M₀ i) = true) :
    ProgSpec (solveMaxMatchingCreditsM k G TR) V regs 0 (matchCreditsOps k) fun out regs' =>
      (∀ j, out.2.1 j < regs'.length) ∧ (∀ i j, out.2.2 i j < regs'.length) ∧
      out.1 = maxWeightMatching (fun i j => G i j = true) (fun i j => evalReg regs (TR i j)) ∧
      MatchingCreditsFacts G (fun i j => evalReg regs (TR i j)) out.1
        (fun j => evalReg regs' (out.2.1 j)) (fun i j => evalReg regs' (out.2.2 i j)) := by
  set T : Fin k → Fin k → ℝ := fun i j => evalReg regs (TR i j) with hTdef
  have hT : TabRep regs TR T := fun i j => ⟨hTR i j, rfl⟩
  unfold solveMaxMatchingCreditsM matchCreditsOps
  -- The penalty `-penaltyBound T`.
  refine progSpec_bind0 (emitConst_spec 0) (by omega) fun z regs₁ hp₁ hz => ?_
  have hz₁ : RegHolds regs₁ z 0 := ⟨hz.1, by rw [hz.2]; simp⟩
  refine progSpec_bind0 (absSumM_spec (hT.mono hp₁) hz₁) (by omega) fun S regs₂ hp₂ hS => ?_
  refine progSpec_bind0 (emitAdd_spec hS.1 hS.1) (by omega) fun S2 regs₃ hp₃ hS2 => ?_
  refine progSpec_bind0 (emitConst_spec 1) (by omega) fun one regs₄ hp₄ hone => ?_
  have hS2₄ := RegHolds.mono hp₄ hS2
  refine progSpec_bind0 (emitAdd_spec hS2₄.1 hone.1) (by omega) fun P regs₅ hp₅ hP => ?_
  have hz₅ := (((hz₁.mono hp₂).mono hp₃).mono hp₄).mono hp₅
  refine progSpec_bind0 (emitSub_spec hz₅.1 hP.1) (by omega) fun negP regs₆ hp₆ hnegP => ?_
  have hp₆' : regs.IsPrefix regs₆ :=
    hp₁.trans (hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans hp₆))))
  have hneg : RegHolds regs₆ negP (-penaltyBound T) := by
    refine ⟨hnegP.1, ?_⟩
    rw [hnegP.2, hz₅.2, hP.2, hS2₄.2, hone.2, hS.2, penaltyBound]
    push_cast
    ring
  have hpen : TabRep regs₆ (penRegs G TR negP)
      (penalizedTable (fun i j => G i j = true) T) := by
    intro i j
    by_cases hG : G i j = true
    · simp only [penRegs, penalizedTable, hG, ↓reduceIte]
      exact (hT i j).mono hp₆'
    · simp only [penRegs, penalizedTable, hG]
      exact hneg
  -- The phases of `maxWeightMatching`.
  refine progSpec_bind0 (runMatchingPhasesM_spec hpen (hz₅.mono hp₆) k) (by omega)
    fun M regs₇ hp₇ hM => ?_
  have hMmax : IsMaxOpenMatching (fun i j => G i j = true) T M := by
    rw [hM]
    exact maxWeightMatching_spec hopen
  -- The least credits.
  have hp₇' : regs.IsPrefix regs₇ := hp₆'.trans hp₇
  refine progSpec_bind0 (bfIterM_spec (R := resArc (fun i j => G i j = true) M)
      (init := fun x => (z, [x])) (fun _ => 0) (hT.mono hp₇')
      (fun x => ⟨(hz₅.mono hp₆).mono hp₇, rfl⟩) (k - 1)) (by omega)
    fun st regs₈ hp₈ hst => ?_
  have hcred : ∀ j, RegHolds regs₈ (st j).1 (leastCredits (fun i j => G i j = true) T M j) := by
    intro j
    rw [← bfCredits_eq_leastCredits hMmax]
    exact (hst j).1
  -- The slacks.
  refine progSpec_bind0 (slackTableM_spec (M := M) (hT.mono (hp₇'.trans hp₈)) hcred) (by omega)
    fun sR regs₉ hp₉ hsR => ProgSpec.pure_le ⟨fun j => ((hcred j).mono hp₉).1,
      fun i j => (hsR i j).1, hM, MatchingCreditsFacts.of_isMax hMmax
        (fun j => ((hcred j).mono hp₉).2) fun i j => ?_⟩
  rw [(hsR i j).2, ((hcred _).mono hp₉).2, ((hcred _).mono hp₉).2]

/-- `solveMaxMatchingCreditsM_spec` within the budget `C_match (k + 1)⁴`. -/
theorem solveMaxMatchingCreditsM_spec' {k : ℕ} (G : Fin k → Fin k → Bool)
    (TR : Fin k → Fin k → Reg) {regs : List ℝ} (hTR : ∀ i j, TR i j < regs.length)
    (hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, G i (M₀ i) = true) :
    ProgSpec (solveMaxMatchingCreditsM k G TR) V regs 0 (C_match * (k + 1) ^ 4) fun out regs' =>
      (∀ j, out.2.1 j < regs'.length) ∧ (∀ i j, out.2.2 i j < regs'.length) ∧
      out.1 = maxWeightMatching (fun i j => G i j = true) (fun i j => evalReg regs (TR i j)) ∧
      MatchingCreditsFacts G (fun i j => evalReg regs (TR i j)) out.1
        (fun j => evalReg regs' (out.2.1 j)) (fun i j => evalReg regs' (out.2.2 i j)) :=
  (solveMaxMatchingCreditsM_spec G TR hTR hopen).mono le_rfl (matchCreditsOps_le k)
    fun _ _ _ h => h

end MatchingProg

/-! ### Marking the trial edges -/

section Marks

variable {k : ℕ}

/-- Mark the open edges `(i, j)` whose slack is at least the threshold `u` held by `uReg`: one
comparison per open edge. The argument `sol` is the output `(M, pReg, slackReg)` of
`solveMaxMatchingCreditsM`. -/
def markTrialEdgesM (G : Fin k → Fin k → Bool)
    (sol : Equiv.Perm (Fin k) × (Fin k → Reg) × (Fin k → Fin k → Reg)) (uReg : Reg) :
    ProgM n (Finset (Fin k × Fin k)) :=
  (List.finRange k ×ˢ List.finRange k).foldlM (fun marks e =>
    if G e.1 e.2 then do
      let b ← emitLe uReg (sol.2.2 e.1 e.2)
      pure (if b then insert e marks else marks)
    else pure marks) ∅

lemma toFinset_finRange_product :
    (List.finRange k ×ˢ List.finRange k).toFinset = (univ : Finset (Fin k × Fin k)) := by
  ext ⟨i, j⟩
  simp [List.mem_product]

theorem markTrialEdgesM_spec (G : Fin k → Fin k → Bool)
    (sol : Equiv.Perm (Fin k) × (Fin k → Reg) × (Fin k → Fin k → Reg)) {uReg : Reg}
    {regs : List ℝ} (hu : uReg < regs.length) (hs : ∀ i j, sol.2.2 i j < regs.length) :
    ProgSpec (markTrialEdgesM G sol uReg) V regs 0 (k * k) fun marks regs' =>
      regs' = regs ∧ marks = univ.filter fun e : Fin k × Fin k =>
        G e.1 e.2 = true ∧ evalReg regs uReg ≤ evalReg regs (sol.2.2 e.1 e.2) := by
  unfold markTrialEdgesM
  set P : Fin k × Fin k → Prop := fun e =>
    G e.1 e.2 = true ∧ evalReg regs uReg ≤ evalReg regs (sol.2.2 e.1 e.2) with hPdef
  have h := foldlM_sim (V := V)
    (fM := fun (marks : Finset (Fin k × Fin k)) e =>
      if G e.1 e.2 then do
        let b ← emitLe uReg (sol.2.2 e.1 e.2)
        pure (if b then insert e marks else marks)
      else pure marks)
    (f := fun (marks : Finset (Fin k × Fin k)) e => if P e then insert e marks else marks)
    (fun marksR regs' marks => regs' = regs ∧ marksR = marks) (opStep := 1) (regs := regs) ?_
    (List.finRange k ×ˢ List.finRange k) ∅ ∅ regs (List.prefix_refl _) ⟨rfl, rfl⟩
  · rw [List.length_product, List.length_finRange, mul_one] at h
    refine h.weaken fun marks regs' _ hm => ⟨hm.1, ?_⟩
    rw [hm.2, foldl_insert_filter P, toFinset_finRange_product, Finset.empty_union]
  · rintro e marksR marks regsCur - ⟨rfl, rfl⟩
    refine ProgSpec.ite' (fun hG => ?_) (fun hG => ?_)
    · refine progSpec_bind0 (emitLe_spec hu (hs _ _)) le_rfl
        fun b regs₁ _ ⟨hregs₁, hle, hgt⟩ => ProgSpec.pure_le ⟨hregs₁, ?_⟩
      cases b
      · have hn : ¬ P e := fun h => absurd h.2 (not_le.mpr (hgt.mp rfl))
        simp only [Bool.false_eq_true, ↓reduceIte, hn]
      · have hy : P e := ⟨hG, hle.mp rfl⟩
        simp only [↓reduceIte, hy]
    · refine ProgSpec.pure_le ⟨rfl, ?_⟩
      have hn : ¬ P e := fun h => hG h.1
      simp only [hn, ↓reduceIte]

/-- With a positive threshold, no matched edge is marked, since its slack is zero. -/
theorem markTrialEdgesM_spec_matched (G : Fin k → Fin k → Bool)
    (sol : Equiv.Perm (Fin k) × (Fin k → Reg) × (Fin k → Fin k → Reg)) {uReg : Reg}
    {regs : List ℝ} (hu : uReg < regs.length) (hs : ∀ i j, sol.2.2 i j < regs.length)
    (hdiag : ∀ i, evalReg regs (sol.2.2 i (sol.1 i)) = 0) :
    ProgSpec (markTrialEdgesM G sol uReg) V regs 0 (k * k) fun marks regs' =>
      regs' = regs ∧ (marks = univ.filter fun e : Fin k × Fin k =>
        G e.1 e.2 = true ∧ evalReg regs uReg ≤ evalReg regs (sol.2.2 e.1 e.2)) ∧
      (0 < evalReg regs uReg → ∀ i, (i, sol.1 i) ∉ marks) :=
  (markTrialEdgesM_spec G sol hu hs).weaken fun marks _ _ ⟨hregs, hm⟩ =>
    ⟨hregs, hm, fun hpos i hi => by
      rw [hm, Finset.mem_filter] at hi
      have := hi.2.2
      rw [hdiag] at this
      linarith⟩

end Marks

/-! ### Subtractive prices on a complete table -/

section Subtractive

variable {p : ℕ}

/-- The largest credit is the credit of the label that `argmaxLabel` finds. -/
lemma topCredit_eq_argmaxLabel (c : Fin p → ℝ) (j₀ : Fin p) :
    topCredit c = c (argmaxLabel c j₀) := by
  obtain ⟨j₁, hj₁⟩ := exists_eq_topCredit (Nat.zero_lt_of_lt j₀.2) c
  refine le_antisymm ?_ (le_topCredit c _)
  rw [← hj₁]
  exact le_argmaxLabel c j₀ j₁

/-- The least credits depend only on which edges are open. -/
lemma leastCredits_congr_graph {G₁ G₂ : Fin p → Fin p → Prop} [DecidableRel G₁] [DecidableRel G₂]
    {T : Fin p → Fin p → ℝ} {M : Equiv.Perm (Fin p)} (hG : ∀ i j, G₁ i j ↔ G₂ i j) :
    leastCredits G₁ T M = leastCredits G₂ T M := by
  obtain rfl : G₁ = G₂ := funext fun i => funext fun j => propext (hG i j)
  congr

/-- What `solveCompleteSubtractiveMatchingM` establishes about the matching `M`, the credits
`cred`, the subtractive prices `price`, and the best net values `bestNet`, for the complete
table `T`. -/
structure SubtractiveMatchingFacts (T : Fin p → Fin p → ℝ) (M : Equiv.Perm (Fin p))
    (cred price bestNet : Fin p → ℝ) : Prop where
  isMax : IsMaxPerm T M
  credits_eq : cred = leastCredits (fun _ _ => True) T M
  price_eq : price = subtractivePrices cred
  price_nonneg : ∀ j, 0 ≤ price j
  exists_price_zero : ∃ j₀, price j₀ = 0
  net_le : ∀ i j, T i j - price j ≤ bestNet i
  bestNet_eq : ∀ i, bestNet i = T i (M i) - price (M i)
  bestNet_mem_range : ∀ i, univ.inf' ⟨i, mem_univ i⟩ (T i) ≤ bestNet i ∧
    bestNet i ≤ univ.sup' ⟨i, mem_univ i⟩ (T i)
  price_le_of_spread : ∀ W : ℝ, (∀ i j₁ j₂, |T i j₁ - T i j₂| ≤ W) → ∀ j, price j ≤ W

theorem SubtractiveMatchingFacts.of_credits (hp : 1 ≤ p) {T : Fin p → Fin p → ℝ}
    {M : Equiv.Perm (Fin p)} {cred price bestNet : Fin p → ℝ} {slack : Fin p → Fin p → ℝ}
    (h : MatchingCreditsFacts (fun _ _ => true) T M cred slack)
    (hprice : ∀ j, price j = subtractivePrices cred j)
    (hnet : ∀ i, bestNet i = T i (M i) - price (M i)) :
    SubtractiveMatchingFacts T M cred price bestNet := by
  obtain rfl : price = subtractivePrices cred := funext hprice
  have hsup : SupportsMatching (fun _ _ => True) T M cred := fun i j _ => h.supported i j rfl
  have hG : ∀ i j : Fin p, (fun _ _ => True : Fin p → Fin p → Prop) i j := fun _ _ => trivial
  exact
    { isMax := fun M' => h.maximizes M' fun _ => rfl
      credits_eq := h.credits_eq.trans (leastCredits_congr_graph fun _ _ => iff_of_true rfl trivial)
      price_eq := rfl
      price_nonneg := subtractivePrices_nonneg cred
      exists_price_zero := exists_subtractivePrices_eq_zero hp cred
      net_le := fun i j => by
        rw [hnet]
        exact subtractivePrices_supported hsup (hG i j)
      bestNet_eq := hnet
      bestNet_mem_range := fun i => by
        rw [hnet]
        exact netValue_mem_row_range hp hG hsup i
      price_le_of_spread := fun _ hW j => subtractivePrices_le_of_spread hp hG hsup hW j }

/-- On a complete table: the maximum-weight matching, the least credits, the subtractive prices
`price j = max_ℓ cred ℓ - cred j`, and the best net values `T i (M i) - price (M i)`. -/
def solveCompleteSubtractiveMatchingM (p : ℕ) (hp : 1 ≤ p) (TR : Fin p → Fin p → Reg) :
    ProgM n (Equiv.Perm (Fin p) × (Fin p → Reg) × (Fin p → Reg) × (Fin p → Reg)) := do
  let sol ← solveMaxMatchingCreditsM p (fun _ _ => true) TR
  let jtop ← argmaxLabelM sol.2.1 ⟨0, hp⟩
  let priceR ← tabulateM p fun j => emitSub (sol.2.1 jtop) (sol.2.1 j)
  let netR ← tabulateM p fun i => emitSub (TR i (sol.1 i)) (priceR (sol.1 i))
  pure (sol.1, sol.2.1, priceR, netR)

/-- The operations of `solveCompleteSubtractiveMatchingM`. -/
def subtractiveOps (p : ℕ) : ℕ := matchCreditsOps p + p + p * 1 + p * 1

/-- The constant of the `O(p⁴)` bound for `solveCompleteSubtractiveMatchingM`. -/
def C_subtractive : ℕ := 6

theorem subtractiveOps_le (p : ℕ) : subtractiveOps p ≤ C_subtractive * (p + 1) ^ 4 := by
  have h := matchCreditsOps_le p
  have h1 : 3 * p ≤ (p + 1) ^ 4 := by
    have : (p + 1) ^ 4 = p ^ 4 + 4 * p ^ 3 + 6 * p ^ 2 + 4 * p + 1 := by ring
    omega
  unfold subtractiveOps C_subtractive
  unfold C_match at h
  omega

/-- **Subtractive prices on a complete table, on registers.** Given registers `TR` that hold a
complete table `T`, the program uses no queries and `subtractiveOps p ≤ C_subtractive (p + 1)⁴`
operations. It returns a maximum-weight matching `M`, registers that hold its least credits,
registers that hold the subtractive prices, and registers that hold the best net values. -/
theorem solveCompleteSubtractiveMatchingM_spec (p : ℕ) (hp : 1 ≤ p) (TR : Fin p → Fin p → Reg)
    {regs : List ℝ} (hTR : ∀ i j, TR i j < regs.length) :
    ProgSpec (solveCompleteSubtractiveMatchingM p hp TR) V regs 0 (subtractiveOps p)
      fun out regs' =>
        (∀ j, out.2.1 j < regs'.length) ∧ (∀ j, out.2.2.1 j < regs'.length) ∧
        (∀ i, out.2.2.2 i < regs'.length) ∧
        SubtractiveMatchingFacts (fun i j => evalReg regs (TR i j)) out.1
          (fun j => evalReg regs' (out.2.1 j)) (fun j => evalReg regs' (out.2.2.1 j))
          (fun i => evalReg regs' (out.2.2.2 i)) := by
  unfold solveCompleteSubtractiveMatchingM subtractiveOps
  refine progSpec_bind0 (solveMaxMatchingCreditsM_spec (fun _ _ => true) TR hTR ⟨1, fun _ => rfl⟩)
    (by omega) fun sol regs₁ hp₁ ⟨hpl, _, _, hfacts⟩ => ?_
  have hcred : ∀ j, RegHolds regs₁ (sol.2.1 j) (evalReg regs₁ (sol.2.1 j)) :=
    fun j => ⟨hpl j, rfl⟩
  -- The label with the largest credit.
  refine progSpec_bind0 (argmaxLabelM_spec hcred ⟨0, hp⟩) (by omega)
    fun jtop regs₂ hp₂ hjtop => ?_
  -- The prices.
  refine progSpec_bind0 (tabulateM_spec (op := 1)
      (fun j r regs' => RegHolds regs' r
        (evalReg regs₁ (sol.2.1 jtop) - evalReg regs₁ (sol.2.1 j)))
      (fun _ _ _ _ h hr => hr.mono h) fun j regsCur hpc => ?_) (by omega)
    fun priceR regs₃ hp₃ hprice => ?_
  · have h₁ := (hcred jtop).mono (hp₂.trans hpc)
    have h₂ := (hcred j).mono (hp₂.trans hpc)
    exact (emitSub_spec h₁.1 h₂.1).weaken fun r regs' _ h => ⟨h.1, by rw [h.2, h₁.2, h₂.2]⟩
  -- The best net values.
  refine progSpec_bind0 (tabulateM_spec (op := 1)
      (fun i r regs' => RegHolds regs' r (evalReg regs (TR i (sol.1 i)) -
        (evalReg regs₁ (sol.2.1 jtop) - evalReg regs₁ (sol.2.1 (sol.1 i)))))
      (fun _ _ _ _ h hr => hr.mono h) fun i regsCur hpc => ?_) (by omega)
    fun netR regs₄ hp₄ hnet => ?_
  · have h₁ : RegHolds regsCur (TR i (sol.1 i)) (evalReg regs (TR i (sol.1 i))) :=
      RegHolds.mono (hp₁.trans (hp₂.trans (hp₃.trans hpc))) ⟨hTR _ _, rfl⟩
    have h₂ := (hprice (sol.1 i)).mono hpc
    exact (emitSub_spec h₁.1 h₂.1).weaken fun r regs' _ h => ⟨h.1, by rw [h.2, h₁.2, h₂.2]⟩
  have hp₂₄ : regs₁.IsPrefix regs₄ := hp₂.trans (hp₃.trans hp₄)
  have hc₄ : ∀ j, evalReg regs₄ (sol.2.1 j) = evalReg regs₁ (sol.2.1 j) :=
    fun j => evalReg_of_isPrefix hp₂₄ (hpl j)
  have hargmax : argmaxLabel (fun j => evalReg regs₄ (sol.2.1 j)) ⟨0, hp⟩ = jtop := by
    rw [hjtop]
    congr 1
    funext j
    exact hc₄ j
  have hpr₄ : ∀ j, evalReg regs₄ (priceR j) =
      subtractivePrices (fun j => evalReg regs₄ (sol.2.1 j)) j := by
    intro j
    rw [((hprice j).mono hp₄).2, subtractivePrices,
      topCredit_eq_argmaxLabel (fun j => evalReg regs₄ (sol.2.1 j)) ⟨0, hp⟩, hargmax]
    simp only [hc₄]
  refine ProgSpec.pure_le ⟨fun j => lt_length_of_isPrefix hp₂₄ (hpl j),
    fun j => ((hprice j).mono hp₄).1, fun i => (hnet i).1,
    SubtractiveMatchingFacts.of_credits hp (hfacts.congr hc₄ fun _ _ => rfl) hpr₄ fun i => ?_⟩
  rw [(hnet i).2, ((hprice _).mono hp₄).2]

/-- `solveCompleteSubtractiveMatchingM_spec` within the budget `C_subtractive (p + 1)⁴`. -/
theorem solveCompleteSubtractiveMatchingM_spec' (p : ℕ) (hp : 1 ≤ p)
    (TR : Fin p → Fin p → Reg) {regs : List ℝ} (hTR : ∀ i j, TR i j < regs.length) :
    ProgSpec (solveCompleteSubtractiveMatchingM p hp TR) V regs 0 (C_subtractive * (p + 1) ^ 4)
      fun out regs' =>
        (∀ j, out.2.1 j < regs'.length) ∧ (∀ j, out.2.2.1 j < regs'.length) ∧
        (∀ i, out.2.2.2 i < regs'.length) ∧
        SubtractiveMatchingFacts (fun i j => evalReg regs (TR i j)) out.1
          (fun j => evalReg regs' (out.2.1 j)) (fun j => evalReg regs' (out.2.2.1 j))
          (fun i => evalReg regs' (out.2.2.2 i)) :=
  (solveCompleteSubtractiveMatchingM_spec p hp TR hTR).mono le_rfl (subtractiveOps_le p)
    fun _ _ _ h => h

end Subtractive

end LeanAlmostCubic.Section1
