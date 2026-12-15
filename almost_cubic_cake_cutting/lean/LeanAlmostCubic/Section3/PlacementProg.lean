import LeanAlmostCubic.ProgM
import LeanAlmostCubic.ProgDeterminant
import LeanAlmostCubic.Section1.MatchingProg
import LeanAlmostCubic.Section3.ElementaryAndZ
import LeanAlmostCubic.Section3.FourTrialsAndProps

/-!
# Section 3.4 on registers: finding a successful placement

This file runs the searches of Propositions 1 and 2 (`good_docs/near_cubic.tex`, lines 398–446)
as register programs in `ProgM n`, and proves with `ProgSpec` that they always find a successful
trial, with no queries and polynomially many operations.

First we connect Lemma 1 to the trials of Section 3.3. `FourTrialsAndProps.lean` sees the weight
`Z(G)` only through `Trials.GoodWeightHyp`, and `goodWeightHyp_subWeight` shows that the weight
`L_*^{|H|} det (A_H A_Hᵀ)` of `ElementaryAndZ.lean` satisfies it on every elementary graph, with
`Trials.Z_of (subWeight n t) = Z_val n t` (`Z_of_subWeight`). The two files define the same good
sets (`isGoodFinset_trials_iff`). `Cycles.lean` cannot be imported next to `ElementaryAndZ.lean`,
since both declare `Section3.IsBipConnectedWithoutLabel`, so the cycle of Section 3.1 enters
through its copy `Trials.exists_cycle_of_good` in `FourTrialsAndProps.lean`.

A trial on the table registers `TR` (`runTrialM`) runs `solveMaxMatchingCreditsM`,
`markTrialEdgesM` and `checkTrialSucceedsM`. Its matching and credits are pure functions of the
table (`trialMatching`, `trialCredits`), so every trial that the program may run is also a
`Trials.TrialData` (`trialOf`), and the program's test agrees with `TrialData.Succeeds`
(`trialOf_succeeds_iff`). This lets us apply Propositions 1 and 2 to all candidate trials at
once, although the program runs them one at a time and stops at the first success
(`placementSearchM`).

## Main results

* `goodWeightHyp_subWeight`, `Z_of_subWeight`, `lemma1_goodWeightHyp`: Lemma 1 as
  `Trials.GoodWeightHyp`.
* `runTrialM_spec`: one trial uses no queries and `trialOps k = O(k⁴)` operations.
* `findOnePairPlacementM_spec`: **Proposition 1 on registers**, with the `1 + 2k(k-1)` trials on
  given table registers. `findOnePairPhysicalM_spec` builds the tables of the swap model of
  `Trials.prop1_one_pair_physical` from the registers of the whole parents and the subpieces.
* `findManyPairsPlacementM_spec`: **Proposition 2 on registers**, with the at most `16k³`
  placements of `Trials.prop2Candidates`, each table built with `2k²` additions.
* The primed versions state the budgets `C_onePair (k+1)⁶`, `C_onePairPhys (k+1)⁶` and
  `C_manyPairs (k+1)⁷`.

Each search returns the chosen candidate together with a `TrialOut`: the table registers, the
matching `M`, the credit registers `pReg`, the slack registers and the marks. `TrialSucceeds`
collects what holds for them: deleting the marks leaves at most `63/64` of `Z(G)`, `(M, p)`
supports the chosen table, every mark has supported slack at least `u`, and no matched edge is
marked.
-/

open Finset

namespace LeanAlmostCubic.Section3

noncomputable section

/-! ### Lemma 1 as a good weight -/

section GoodWeight

/-- `ElementaryAndZ.lean` and `FourTrialsAndProps.lean` define the same good sets. -/
theorem isGoodFinset_trials_iff {k : ℕ} (E : Finset (Fin k × Fin k)) :
    Trials.IsGoodFinset k E ↔ IsGoodFinset k E := Iff.rfl

/-- The weight `Z(G) = ∑_{H ⊆ G} w(H)` of Section 3.3 is `Z_val` (Cauchy–Binet). -/
theorem Z_of_subWeight {k : ℕ} (n : ℕ) (t : Fin k → ℕ) (H : Finset (Fin k × Fin k)) :
    Trials.Z_of (subWeight n t) H = Z_val n t H :=
  (Z_val_eq_sum_subWeight n t H).symm

/-- **Lemma 1** (`good_weight_gt_63_64`) gives `Trials.GoodWeightHyp` for `subWeight n t`. -/
theorem goodWeightHyp_subWeight {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (t : Fin k → ℕ)
    (ht_inj : Function.Injective t) (ht_range : ∀ ℓ, 1 ≤ t ℓ ∧ t ℓ ≤ n)
    {G : Finset (Fin k × Fin k)} (hElem : IsElementary k G) :
    Trials.GoodWeightHyp k G (subWeight n t) := by
  classical
  refine ⟨fun H _ => subWeight_nonneg n t H, ?_, ?_⟩
  · rw [← Z_val_eq_sum_subWeight]
    exact Z_val_pos n t G
  · have h := good_weight_gt_63_64 hk hkn t ht_inj ht_range G hElem
    rw [Z_val_eq_sum_subWeight] at h
    rwa [Finset.filter_congr (p := Trials.IsGoodFinset k) (q := IsGoodFinset k)
      (fun H _ => Iff.rfl)]

/-- **Lemma 1 for the trials.** For an elementary open graph `G` and injective label numbers
`1 ≤ t ℓ ≤ n`, the weight `subWeight n t` satisfies `Trials.GoodWeightHyp`, and its total over
the subsets of any `H` is `Z_val n t H`. -/
theorem lemma1_goodWeightHyp {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (t : Fin k → ℕ)
    (ht_inj : Function.Injective t) (ht_range : ∀ ℓ, 1 ≤ t ℓ ∧ t ℓ ≤ n)
    {G : Finset (Fin k × Fin k)} (hElem : IsElementary k G) :
    Trials.GoodWeightHyp k G (subWeight n t) ∧
      ∀ H, Trials.Z_of (subWeight n t) H = Z_val n t H :=
  ⟨goodWeightHyp_subWeight (by omega) hkn t ht_inj ht_range hElem, Z_of_subWeight n t⟩

end GoodWeight

/-! ### The trial on a table, as pure functions -/

section Trial

variable {k : ℕ}

/-- The open graph `G` as a Boolean table, the form that `MatchingProg` takes. -/
def openRel (G : Finset (Fin k × Fin k)) (i j : Fin k) : Bool := decide ((i, j) ∈ G)

lemma openRel_eq_true {G : Finset (Fin k × Fin k)} {i j : Fin k} :
    openRel G i j = true ↔ (i, j) ∈ G := decide_eq_true_iff

/-- The maximum-weight open matching that a trial on the table `T` computes. -/
def trialMatching (G : Finset (Fin k × Fin k)) (T : Fin k → Fin k → ℝ) : Equiv.Perm (Fin k) :=
  Section1.maxWeightMatching (fun i j => openRel G i j = true) T

/-- The least nonnegative credits of `trialMatching G T`. -/
def trialCredits (G : Finset (Fin k × Fin k)) (T : Fin k → Fin k → ℝ) : Fin k → ℝ :=
  Section1.leastCredits (fun i j => openRel G i j = true) T (trialMatching G T)

/-- The marks of a trial on `T` at threshold `u`: the open edges with supported slack at least
`u`. -/
def trialMarks (G : Finset (Fin k × Fin k)) (T : Fin k → Fin k → ℝ) (u : ℝ) :
    Finset (Fin k × Fin k) :=
  G.filter fun e => u ≤ Section1.supportedSlack T (trialMatching G T) (trialCredits G T) e.1 e.2

variable {G : Finset (Fin k × Fin k)}

/-- An open matching of `G`, on the Boolean table. -/
lemma exists_openRel_matching (hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, (i, M₀ i) ∈ G) :
    ∃ M₀ : Equiv.Perm (Fin k), ∀ i, openRel G i (M₀ i) = true := by
  obtain ⟨M₀, hM₀⟩ := hopen
  exact ⟨M₀, fun i => openRel_eq_true.2 (hM₀ i)⟩

/-- The matching of a trial is a maximum-weight open matching. -/
theorem trialMatching_isMax (hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, (i, M₀ i) ∈ G)
    (T : Fin k → Fin k → ℝ) :
    Section1.IsMaxOpenMatching (fun i j => openRel G i j = true) T (trialMatching G T) :=
  Section1.maxWeightMatching_spec (exists_openRel_matching hopen)

/-- The trial on `T` as a `TrialData` of Section 3.3, with `r_i = T_{iM(i)} + p_{M(i)}` and
`c_j = -p_j`. -/
def trialOf (hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, (i, M₀ i) ∈ G) (T : Fin k → Fin k → ℝ)
    (u : ℝ) : Trials.TrialData k G T u :=
  Trials.TrialData.ofMatching (trialMatching G T) (trialCredits G T) fun e he =>
    (Section1.leastCredits_spec (trialMatching_isMax hopen T)).2.2.1 e.1 e.2
      (openRel_eq_true.2 he)

lemma trialOf_marks (hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, (i, M₀ i) ∈ G)
    (T : Fin k → Fin k → ℝ) (u : ℝ) : (trialOf hopen T u).marks = trialMarks G T u := by
  unfold Trials.TrialData.marks trialMarks
  refine Finset.filter_congr fun e _ => ?_
  simp only [Trials.TrialData.slack, trialOf, Trials.TrialData.ofMatching, Trials.supSlack,
    Section1.supportedSlack]
  constructor <;> intro h <;> linarith

/-- With the weight of Lemma 1, a trial succeeds exactly when deleting its marks leaves at most
`63/64` of `Z_val n t G`. -/
lemma trialOf_succeeds_iff (n : ℕ) (t : Fin k → ℕ)
    (hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, (i, M₀ i) ∈ G) (T : Fin k → Fin k → ℝ) (u : ℝ) :
    (trialOf hopen T u).Succeeds (subWeight n t) ↔
      Z_val n t (G \ trialMarks G T u) ≤ (63 / 64 : ℝ) * Z_val n t G := by
  unfold Trials.TrialData.Succeeds
  rw [trialOf_marks, Z_of_subWeight, Z_of_subWeight]

end Trial

/-! ### One trial on registers -/

/-- What a trial returns: the registers of its table, the matching, the registers of the credits
and of the supported slacks, and the marks. -/
structure TrialOut (k : ℕ) where
  table : Fin k → Fin k → Reg
  M : Equiv.Perm (Fin k)
  pReg : Fin k → Reg
  slackReg : Fin k → Fin k → Reg
  marks : Finset (Fin k × Fin k)

section TrialProg

variable {n : ℕ} {V : Fin n → CakeValuation} {k : ℕ}

/-- **One trial.** On the table registers `TR`, compute the maximum-weight open matching `M` of
`G` with its least credits and supported slacks, mark the open edges whose slack is at least the
threshold in `uReg`, and test whether deleting the marks leaves at most `63/64` of `Z(G)`. -/
def runTrialM (k : ℕ) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k)) (uReg : Reg)
    (TR : Fin k → Fin k → Reg) : ProgM n (TrialOut k × Bool) := do
  let sol ← Section1.solveMaxMatchingCreditsM k (openRel G) TR
  let marks ← Section1.markTrialEdgesM (openRel G) sol uReg
  let ok ← checkTrialSucceedsM k t G marks
  pure (⟨TR, sol.1, sol.2.1, sol.2.2, marks⟩, ok)

/-- The operations of one trial: the matching with credits and slacks, the marks, and the
determinant test. -/
def trialOps (k : ℕ) : ℕ := Section1.C_match * (k + 1) ^ 4 + k * k + C_det * (k + 1) ^ 3

/-- What a trial on the table `T` at threshold `u` returns, read at the register file `regs`:
the table registers hold `T`, and the matching, the credit registers, the slack registers and
the marks are those of `trialMatching`, `trialCredits` and `trialMarks`. -/
structure TrialPost (G : Finset (Fin k × Fin k)) (T : Fin k → Fin k → ℝ) (u : ℝ)
    (out : TrialOut k) (regs : List ℝ) : Prop where
  table : Section1.TabRep regs out.table T
  matching_eq : out.M = trialMatching G T
  credits : ∀ j, Section1.RegHolds regs (out.pReg j) (trialCredits G T j)
  slacks : ∀ i j, Section1.RegHolds regs (out.slackReg i j)
    (Section1.supportedSlack T (trialMatching G T) (trialCredits G T) i j)
  marks_eq : out.marks = trialMarks G T u

theorem TrialPost.mono {G : Finset (Fin k × Fin k)} {T : Fin k → Fin k → ℝ} {u : ℝ}
    {out : TrialOut k} {regs regs' : List ℝ} (h : TrialPost G T u out regs)
    (hp : regs.IsPrefix regs') : TrialPost G T u out regs' :=
  ⟨Section1.TabRep.mono hp h.table, h.matching_eq, fun j => (h.credits j).mono hp,
    fun i j => (h.slacks i j).mono hp, h.marks_eq⟩

/-- **One trial on registers.** It uses no queries and `trialOps k` operations, returns the facts
of `TrialPost`, and reports success exactly when deleting the marks leaves at most `63/64` of
`Z(G)`. -/
theorem runTrialM_spec (t : Fin k → ℕ) {G : Finset (Fin k × Fin k)} {uReg : Reg}
    {TR : Fin k → Fin k → Reg} {T : Fin k → Fin k → ℝ} {u : ℝ} {regs : List ℝ}
    (hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, (i, M₀ i) ∈ G)
    (hT : Section1.TabRep regs TR T) (hu : Section1.RegHolds regs uReg u) :
    ProgSpec (runTrialM k t G uReg TR) V regs 0 (trialOps k) fun r regs' =>
      TrialPost G T u r.1 regs' ∧
        (r.2 = true ↔ Z_val n t (G \ trialMarks G T u) ≤ (63 / 64 : ℝ) * Z_val n t G) := by
  have hTv : (fun i j => evalReg regs (TR i j)) = T := funext fun i => funext fun j => (hT i j).2
  unfold runTrialM trialOps
  refine Section1.progSpec_bind0 (Section1.solveMaxMatchingCreditsM_spec' (openRel G) TR
    (fun i j => (hT i j).1) (exists_openRel_matching hopen)) (by omega)
    fun sol regs₁ hp₁ ⟨hpl, hsl, hM, hfacts⟩ => ?_
  rw [hTv] at hM hfacts
  have hM' : sol.1 = trialMatching G T := hM
  have hcred : ∀ j, evalReg regs₁ (sol.2.1 j) = trialCredits G T j := by
    intro j
    have h := congrFun hfacts.credits_eq j
    rw [hM'] at h
    exact h
  have hslack : ∀ i j, evalReg regs₁ (sol.2.2 i j) =
      Section1.supportedSlack T (trialMatching G T) (trialCredits G T) i j := by
    intro i j
    rw [hfacts.slack_eq i j, hcred, hcred, hM']
    rfl
  have hu₁ := hu.mono hp₁
  refine Section1.progSpec_bind0 (Section1.markTrialEdgesM_spec (openRel G) sol hu₁.1 hsl)
    (by omega) fun marks regs₂ _ ⟨hregs₂, hmarks⟩ => ?_
  subst regs₂
  have hmarks' : marks = trialMarks G T u := by
    rw [hmarks]
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, trialMarks, openRel_eq_true,
      hu₁.2, hslack]
  refine Section1.progSpec_bind0 (checkTrialSucceedsM_spec k t G marks) (by omega)
    fun ok regs₃ hp₃ hok => ProgSpec.pure_le ⟨?_, ?_⟩
  · exact ⟨Section1.TabRep.mono (hp₁.trans hp₃) hT, hM',
      fun j => ⟨lt_length_of_isPrefix hp₃ (hpl j), by rw [evalReg_of_isPrefix hp₃ (hpl j), hcred]⟩,
      fun i j => ⟨lt_length_of_isPrefix hp₃ (hsl i j),
        by rw [evalReg_of_isPrefix hp₃ (hsl i j), hslack]⟩, hmarks'⟩
  · rw [← hmarks']
    exact hok.1

end TrialProg

section Search

variable {n : ℕ} {V : Fin n → CakeValuation}

/-- Run the candidates in order and stop at the first one that succeeds. -/
def firstSuccessM {α β : Type} (run : α → ProgM n (β × Bool)) : List α → ProgM n (Option (α × β))
  | [] => pure none
  | a :: l => do
    let r ← run a
    if r.2 then pure (some (a, r.1)) else firstSuccessM run l

/-- If each run establishes `P` and reports whether `S` holds, the search returns the first
candidate with `S`, or `none` if no candidate has `S`. -/
theorem firstSuccessM_spec {α β : Type} {run : α → ProgM n (β × Bool)}
    (P : α → β → List ℝ → Prop) (S : α → Prop) {op : ℕ} :
    ∀ (l : List α) (regs : List ℝ),
      (∀ a ∈ l, ∀ regsCur, regs.IsPrefix regsCur →
        ProgSpec (run a) V regsCur 0 op fun r regs' => P a r.1 regs' ∧ (r.2 = true ↔ S a)) →
      ProgSpec (firstSuccessM run l) V regs 0 (l.length * op) fun res regs' =>
        (∀ a b, res = some (a, b) → a ∈ l ∧ S a ∧ P a b regs') ∧
        (res = none → ∀ a ∈ l, ¬ S a)
  | [], regs, _ => by
    refine ProgSpec.pure_le ⟨fun _ _ h => ?_, fun _ _ h => ?_⟩
    · cases h
    · cases h
  | a :: l, regs, hrun => by
    rw [firstSuccessM]
    refine ProgSpec.bind_sub (hrun a List.mem_cons_self regs (List.prefix_refl _)) le_rfl
      (by rw [List.length_cons, Nat.succ_mul]; omega) fun r regs₁ hp₁ ⟨hP, hS⟩ => ?_
    refine ProgSpec.ite' (fun hr => ProgSpec.pure_le ⟨fun a' b' h => ?_, fun h => by cases h⟩)
      (fun hr => ?_)
    · cases h
      exact ⟨List.mem_cons_self, hS.1 hr, hP⟩
    · have hnS : ¬ S a := fun h => hr (hS.2 h)
      refine ((firstSuccessM_spec P S l regs₁ fun a' ha' regsCur hp =>
        hrun a' (List.mem_cons_of_mem a ha') regsCur (hp₁.trans hp)).mono le_rfl
        (by rw [List.length_cons, Nat.succ_mul, Nat.add_sub_cancel]) ?_)
      rintro res regs' - ⟨h1, h2⟩
      refine ⟨fun a' b' h => ?_, fun h a' ha' => ?_⟩
      · obtain ⟨hm, hs, hp⟩ := h1 a' b' h
        exact ⟨List.mem_cons_of_mem a hm, hs, hp⟩
      · rcases List.mem_cons.1 ha' with rfl | ha'
        · exact hnS
        · exact h2 h a' ha'

variable {k : ℕ}

/-- The search over a list of candidate placements: for each candidate, build its table
registers with `mkTab`, run the trial, and stop at the first trial that succeeds. -/
def placementSearchM {α : Type} (k : ℕ) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k))
    (uReg : Reg) (mkTab : α → ProgM n (Fin k → Fin k → Reg)) (cands : List α) :
    ProgM n (Option (α × TrialOut k)) :=
  firstSuccessM (fun c => do
    let TR ← mkTab c
    runTrialM k t G uReg TR) cands

/-- The search returns a successful candidate with the facts of its trial, or `none` if no
candidate's trial succeeds. -/
theorem placementSearchM_spec {α : Type} (t : Fin k → ℕ) {G : Finset (Fin k × Fin k)}
    {uReg : Reg} {mkTab : α → ProgM n (Fin k → Fin k → Reg)} (Tab : α → Fin k → Fin k → ℝ)
    {opTab : ℕ} {u : ℝ} {regs : List ℝ}
    (hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, (i, M₀ i) ∈ G)
    (hu : Section1.RegHolds regs uReg u)
    (hTab : ∀ c regsCur, regs.IsPrefix regsCur →
      ProgSpec (mkTab c) V regsCur 0 opTab fun TR regs' => Section1.TabRep regs' TR (Tab c))
    (cands : List α) :
    ProgSpec (placementSearchM k t G uReg mkTab cands) V regs 0
      (cands.length * (opTab + trialOps k)) fun res regs' =>
        (∀ c out, res = some (c, out) → c ∈ cands ∧
          Z_val n t (G \ trialMarks G (Tab c) u) ≤ (63 / 64 : ℝ) * Z_val n t G ∧
          TrialPost G (Tab c) u out regs') ∧
        (res = none → ∀ c ∈ cands,
          ¬ Z_val n t (G \ trialMarks G (Tab c) u) ≤ (63 / 64 : ℝ) * Z_val n t G) :=
  firstSuccessM_spec (fun c out regs' => TrialPost G (Tab c) u out regs')
    (fun c => Z_val n t (G \ trialMarks G (Tab c) u) ≤ (63 / 64 : ℝ) * Z_val n t G) cands regs
    fun c _ regsCur hp => ProgSpec.bind (hTab c regsCur hp) fun _ _ hp₁ hTR =>
      runTrialM_spec t hopen hTR ((hu.mono hp).mono hp₁)

/-- If some candidate's trial succeeds, the search returns a successful candidate. -/
theorem placementSearchM_spec_found {α : Type} (t : Fin k → ℕ) {G : Finset (Fin k × Fin k)}
    {uReg : Reg} {mkTab : α → ProgM n (Fin k → Fin k → Reg)} (Tab : α → Fin k → Fin k → ℝ)
    {opTab : ℕ} {u : ℝ} {regs : List ℝ}
    (hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, (i, M₀ i) ∈ G)
    (hu : Section1.RegHolds regs uReg u)
    (hTab : ∀ c regsCur, regs.IsPrefix regsCur →
      ProgSpec (mkTab c) V regsCur 0 opTab fun TR regs' => Section1.TabRep regs' TR (Tab c))
    (cands : List α)
    (hex : ∃ c ∈ cands, Z_val n t (G \ trialMarks G (Tab c) u) ≤ (63 / 64 : ℝ) * Z_val n t G) :
    ProgSpec (placementSearchM k t G uReg mkTab cands) V regs 0
      (cands.length * (opTab + trialOps k)) fun res regs' =>
        ∃ c out, res = some (c, out) ∧ c ∈ cands ∧
          Z_val n t (G \ trialMarks G (Tab c) u) ≤ (63 / 64 : ℝ) * Z_val n t G ∧
          TrialPost G (Tab c) u out regs' := by
  refine (placementSearchM_spec t Tab hopen hu hTab cands).weaken ?_
  rintro res regs' - ⟨h1, h2⟩
  cases res with
  | none =>
    obtain ⟨c, hc, hs⟩ := hex
    exact absurd hs (h2 rfl c hc)
  | some r =>
    obtain ⟨c, out⟩ := r
    exact ⟨c, out, rfl, h1 c out rfl⟩

end Search

section Success

variable {k : ℕ}

/-- What a successful trial gives the caller, read at the register file `regs`: the trial's facts,
success, and the properties of the matching `M`, the credits `p` and the marks that the stage
needs. -/
structure TrialSucceeds (n : ℕ) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k))
    (T : Fin k → Fin k → ℝ) (u : ℝ) (out : TrialOut k) (regs : List ℝ) : Prop where
  post : TrialPost G T u out regs
  succeeds : Z_val n t (G \ out.marks) ≤ (63 / 64 : ℝ) * Z_val n t G
  isOpen : ∀ i, (i, out.M i) ∈ G
  isMax : ∀ M' : Equiv.Perm (Fin k), (∀ i, (i, M' i) ∈ G) →
    ∑ i, T i (M' i) ≤ ∑ i, T i (out.M i)
  credits_nonneg : ∀ j, 0 ≤ evalReg regs (out.pReg j)
  supports : Section1.SupportsMatching (fun i j => (i, j) ∈ G) T out.M
    (fun j => evalReg regs (out.pReg j))
  marks_subset : out.marks ⊆ G
  marks_slack : ∀ e ∈ out.marks,
    u ≤ Section1.supportedSlack T out.M (fun j => evalReg regs (out.pReg j)) e.1 e.2
  unmarked_slack : ∀ e ∈ G, e ∉ out.marks →
    Section1.supportedSlack T out.M (fun j => evalReg regs (out.pReg j)) e.1 e.2 < u
  matched_unmarked : ∀ i, (i, out.M i) ∉ out.marks

/-- A successful trial at a positive threshold gives the facts of `TrialSucceeds`. -/
theorem TrialPost.toSucceeds {n : ℕ} {t : Fin k → ℕ} {G : Finset (Fin k × Fin k)}
    {T : Fin k → Fin k → ℝ} {u : ℝ} {out : TrialOut k} {regs : List ℝ}
    (hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, (i, M₀ i) ∈ G) (hu : 0 < u)
    (h : TrialPost G T u out regs)
    (hZ : Z_val n t (G \ trialMarks G T u) ≤ (63 / 64 : ℝ) * Z_val n t G) :
    TrialSucceeds n t G T u out regs := by
  have hp : (fun j => evalReg regs (out.pReg j)) = trialCredits G T :=
    funext fun j => (h.credits j).2
  have hmax := trialMatching_isMax hopen T
  obtain ⟨-, h0, hsup, -, hdiag, -, -⟩ := Section1.leastCredits_spec hmax
  have hM := h.matching_eq
  have hm := h.marks_eq
  refine ⟨h, by rw [hm]; exact hZ, fun i => ?_, fun M' hM' => ?_, fun j => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM]
    exact openRel_eq_true.1 (hmax.1 i)
  · rw [hM]
    exact hmax.2 M' fun i => openRel_eq_true.2 (hM' i)
  · rw [(h.credits j).2]
    exact h0 j
  · rw [hp, hM]
    exact fun i j hij => hsup i j (openRel_eq_true.2 hij)
  · rw [hm]
    exact Finset.filter_subset _ _
  · rw [hp, hM, hm]
    exact fun e he => (Finset.mem_filter.1 he).2
  · rw [hp, hM, hm]
    exact fun e he hne => not_le.1 fun hle => hne (Finset.mem_filter.2 ⟨he, hle⟩)
  · intro i hi
    rw [hm, hM] at hi
    have h1 : u ≤ Section1.supportedSlack T (trialMatching G T) (trialCredits G T) i
        (trialMatching G T i) := (Finset.mem_filter.1 hi).2
    have h2 : Section1.supportedSlack T (trialMatching G T) (trialCredits G T) i
        (trialMatching G T i) = 0 := hdiag i
    linarith

end Success

/-! ### Proposition 1: one pair -/

section OnePair

variable {n : ℕ} {V : Fin n → CakeValuation} {k : ℕ}

/-- The pairs `(j, ℓ)` of distinct labels. -/
def offDiagPairs (k : ℕ) : List (Fin k × Fin k) :=
  (List.finRange k ×ˢ List.finRange k).filter fun p => p.1 ≠ p.2

theorem length_offDiagPairs (k : ℕ) : (offDiagPairs k).length = k * (k - 1) := by
  have hnd : (offDiagPairs k).Nodup :=
    ((List.nodup_finRange k).product (List.nodup_finRange k)).filter _
  rw [← List.toFinset_card_of_nodup hnd, offDiagPairs, List.toFinset_filter,
    Section1.toFinset_finRange_product]
  have : (Finset.univ.filter fun p : Fin k × Fin k => decide (p.1 ≠ p.2) = true) =
      (Finset.univ : Finset (Fin k)).offDiag := by
    ext p
    simp [Finset.mem_offDiag]
  rw [this, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

/-- The trials of Proposition 1: the baseline `none`, and for each pair `j ≠ ℓ` of distinct
labels the exchange `some (j, ℓ, false)` that keeps the resulting parents in place and the
exchange `some (j, ℓ, true)` that interchanges them. -/
def onePairCands (k : ℕ) : List (Option (Fin k × Fin k × Bool)) :=
  none :: (offDiagPairs k).flatMap fun p => [some (p.1, p.2, false), some (p.1, p.2, true)]

theorem length_onePairCands (k : ℕ) : (onePairCands k).length = 1 + 2 * k * (k - 1) := by
  simp only [onePairCands, List.length_cons, List.length_flatMap, List.length_nil,
    List.map_const', List.sum_replicate, length_offDiagPairs, smul_eq_mul]
  ring

lemma none_mem_onePairCands (k : ℕ) : none ∈ onePairCands k := List.mem_cons_self

lemma some_mem_onePairCands {j ℓ : Fin k} (h : j ≠ ℓ) (b : Bool) :
    some (j, ℓ, b) ∈ onePairCands k := by
  refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨(j, ℓ), ?_, ?_⟩)
  · simp [offDiagPairs, List.mem_product, h]
  · cases b <;> simp

/-- The table registers of a trial of Proposition 1. -/
def onePairTableReg (BReg : Fin k → Fin k → Reg)
    (candTableReg : Fin k → Fin k → Bool → Fin k → Fin k → Reg) :
    Option (Fin k × Fin k × Bool) → Fin k → Fin k → Reg
  | none => BReg
  | some (j, ℓ, b) => candTableReg j ℓ b

/-- **The search of Proposition 1.** Try the baseline table `BReg` and the `2k(k-1)` exchanged
tables `candTableReg j ℓ b`, and stop at the first trial that succeeds. -/
def findOnePairPlacementM (k : ℕ) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k)) (uReg : Reg)
    (BReg : Fin k → Fin k → Reg) (candTableReg : Fin k → Fin k → Bool → Fin k → Fin k → Reg) :
    ProgM n (Option (Option (Fin k × Fin k × Bool) × TrialOut k)) :=
  placementSearchM k t G uReg (fun c => pure (onePairTableReg BReg candTableReg c))
    (onePairCands k)

/-- **Proposition 1 on registers.** Let `z` have range at least `g > 0`, and let the exchanged
tables in the registers be `B + V + E⁺` (kept, `b = false`) and `B - V + E⁻` (interchanged,
`b = true`) on `G`, where `V` adds `z` to column `j` and `-z` to column `ℓ` and the column
errors are at most `6e`. At threshold `0 < u ≤ g/(128k³)` with `0 ≤ e ≤ g/(80k²)`, the search
uses no queries and `(1 + 2k(k-1)) trialOps k` operations, and it always returns a candidate
whose trial succeeds. -/
theorem findOnePairPlacementM_spec (hk : 2 ≤ k) (hkn : k ≤ n) {t : Fin k → ℕ}
    (ht_inj : Function.Injective t) (ht_range : ∀ ℓ, 1 ≤ t ℓ ∧ t ℓ ≤ n)
    {G : Finset (Fin k × Fin k)} (hElem : IsElementary k G) {uReg : Reg}
    {BReg : Fin k → Fin k → Reg} {candTableReg : Fin k → Fin k → Bool → Fin k → Fin k → Reg}
    {regs : List ℝ} (huReg : uReg < regs.length) (hBReg : ∀ i x, BReg i x < regs.length)
    (hcand : ∀ j ℓ b i x, candTableReg j ℓ b i x < regs.length)
    {z : Fin k → ℝ} {g e : ℝ} (hg : 0 < g) (hz : ∃ i₁ i₂, g ≤ z i₁ - z i₂)
    (hu : 0 < evalReg regs uReg) (hug : evalReg regs uReg ≤ g / (128 * (k : ℝ) ^ 3))
    (he : 0 ≤ e) (heg : e ≤ g / (80 * (k : ℝ) ^ 2))
    {Epos Eneg : Fin k → Fin k → Fin k → Fin k → ℝ}
    (hFp : ∀ j ℓ, j ≠ ℓ → ∀ x ∈ G, evalReg regs (candTableReg j ℓ false x.1 x.2) =
      evalReg regs (BReg x.1 x.2) + Trials.colTransfer j ℓ z x.1 x.2 + Epos j ℓ x.1 x.2)
    (hFm : ∀ j ℓ, j ≠ ℓ → ∀ x ∈ G, evalReg regs (candTableReg j ℓ true x.1 x.2) =
      evalReg regs (BReg x.1 x.2) - Trials.colTransfer j ℓ z x.1 x.2 + Eneg j ℓ x.1 x.2)
    (hEp : ∀ j ℓ, j ≠ ℓ → Trials.colErr G (Epos j ℓ) ≤ 6 * e)
    (hEm : ∀ j ℓ, j ≠ ℓ → Trials.colErr G (Eneg j ℓ) ≤ 6 * e) :
    ProgSpec (findOnePairPlacementM k t G uReg BReg candTableReg) V regs 0
      ((1 + 2 * k * (k - 1)) * trialOps k) fun res regs' =>
        ∃ c out, res = some (c, out) ∧ c ∈ onePairCands k ∧
          TrialSucceeds n t G (fun i x => evalReg regs (onePairTableReg BReg candTableReg c i x))
            (evalReg regs uReg) out regs' := by
  have hw := goodWeightHyp_subWeight (by omega) hkn t ht_inj ht_range hElem
  have hopen := hElem.1
  set u := evalReg regs uReg with hudef
  set Tab : Option (Fin k × Fin k × Bool) → Fin k → Fin k → ℝ :=
    fun c i x => evalReg regs (onePairTableReg BReg candTableReg c i x) with hTab
  have hex : ∃ c ∈ onePairCands k,
      Z_val n t (G \ trialMarks G (Tab c) u) ≤ (63 / 64 : ℝ) * Z_val n t G := by
    rcases Trials.prop1_one_pair hk hw hg hz hu hug he heg (trialOf hopen (Tab none) u)
      (fun j ℓ _ => trialOf hopen (Tab (some (j, ℓ, false))) u)
      (fun j ℓ _ => trialOf hopen (Tab (some (j, ℓ, true))) u) hFp hFm hEp hEm
      with hB | ⟨j, ℓ, h, hF | hF⟩
    · exact ⟨none, none_mem_onePairCands k, (trialOf_succeeds_iff n t hopen _ u).1 hB⟩
    · exact ⟨_, some_mem_onePairCands h false, (trialOf_succeeds_iff n t hopen _ u).1 hF⟩
    · exact ⟨_, some_mem_onePairCands h true, (trialOf_succeeds_iff n t hopen _ u).1 hF⟩
  have hTabSpec : ∀ c regsCur, regs.IsPrefix regsCur →
      ProgSpec (pure (onePairTableReg BReg candTableReg c) : ProgM n (Fin k → Fin k → Reg)) V
        regsCur 0 0 fun TR regs' => Section1.TabRep regs' TR (Tab c) := by
    intro c regsCur hp
    refine ProgSpec.pure fun i x => ?_
    cases c with
    | none => exact ⟨lt_length_of_isPrefix hp (hBReg i x), evalReg_of_isPrefix hp (hBReg i x)⟩
    | some c =>
      obtain ⟨j, ℓ, b⟩ := c
      exact ⟨lt_length_of_isPrefix hp (hcand j ℓ b i x),
        evalReg_of_isPrefix hp (hcand j ℓ b i x)⟩
  have hspec := placementSearchM_spec_found t Tab hopen ⟨huReg, rfl⟩ hTabSpec (onePairCands k) hex
  rw [length_onePairCands, zero_add] at hspec
  refine hspec.weaken ?_
  rintro res regs' - ⟨c, out, hres, hc, hZ, hpost⟩
  exact ⟨c, out, hres, hc, hpost.toSucceeds hopen hu hZ⟩

end OnePair

/-! ### Proposition 1 with the tables built from the parents and the subpieces -/

section OnePairPhysical

variable {n : ℕ} {V : Fin n → CakeValuation} {k : ℕ} {ι : Type*}

/-- The table registers of the placement `σ` of whole pieces: one addition per entry. -/
def placeTableM (backReg : Fin k → Fin k → Reg) (valReg : Fin k → ι → Reg) (σ : Fin k → ι) :
    ProgM n (Fin k → Fin k → Reg) :=
  Section1.tabulateM k fun i => Section1.tabulateM k fun ℓ => emitAdd (backReg i ℓ) (valReg i (σ ℓ))

/-- The table registers of `Trials.exchTable`: with the parents `σ₁ j` at `j` and `σ₁ ℓ` at `ℓ`,
exchange the subpieces of values `w₁` and `w₂`, and keep the parents in place (`inter = false`)
or interchange them (`inter = true`). At most three operations per entry. -/
def exchTableM (backReg : Fin k → Fin k → Reg) (valReg : Fin k → ι → Reg) (σ₁ : Fin k → ι)
    (j ℓ : Fin k) (w₁Reg w₂Reg : Fin k → Reg) (inter : Bool) : ProgM n (Fin k → Fin k → Reg) :=
  Section1.tabulateM k fun i => Section1.tabulateM k fun ℓ' =>
    if ℓ' = j then do
      let a ← emitSub (valReg i (if inter then σ₁ ℓ else σ₁ j))
        (if inter then w₂Reg i else w₁Reg i)
      let b ← emitAdd a (if inter then w₁Reg i else w₂Reg i)
      emitAdd (backReg i ℓ') b
    else if ℓ' = ℓ then do
      let a ← emitSub (valReg i (if inter then σ₁ j else σ₁ ℓ))
        (if inter then w₁Reg i else w₂Reg i)
      let b ← emitAdd a (if inter then w₂Reg i else w₁Reg i)
      emitAdd (backReg i ℓ') b
    else emitAdd (backReg i ℓ') (valReg i (σ₁ ℓ'))

/-- `placeTableM` holds `Trials.placeTable`. -/
theorem placeTableM_spec {backReg : Fin k → Fin k → Reg} {valReg : Fin k → ι → Reg}
    {regs : List ℝ} (hback : ∀ i ℓ, backReg i ℓ < regs.length)
    (hval : ∀ i p, valReg i p < regs.length) (σ : Fin k → ι) {regsCur : List ℝ}
    (hp : regs.IsPrefix regsCur) :
    ProgSpec (placeTableM backReg valReg σ) V regsCur 0 (k * (k * 1)) fun TR regs' =>
      Section1.TabRep regs' TR (Trials.placeTable (fun i ℓ => evalReg regs (backReg i ℓ))
        (fun i p => evalReg regs (valReg i p)) σ) := by
  unfold placeTableM
  refine Section1.tabulateM_spec (fun i (f : Fin k → Reg) regs' => ∀ ℓ, Section1.RegHolds regs'
      (f ℓ) (Trials.placeTable (fun i ℓ => evalReg regs (backReg i ℓ))
        (fun i p => evalReg regs (valReg i p)) σ i ℓ))
    (fun _ _ _ _ hpr h ℓ => (h ℓ).mono hpr) fun i regs₀ hp₀ => ?_
  refine Section1.tabulateM_spec (fun ℓ r regs' => Section1.RegHolds regs' r
      (Trials.placeTable (fun i ℓ => evalReg regs (backReg i ℓ))
        (fun i p => evalReg regs (valReg i p)) σ i ℓ))
    (fun _ _ _ _ hpr h => h.mono hpr) fun ℓ regs₁ hp₁ => ?_
  have hp' := hp.trans (hp₀.trans hp₁)
  refine (emitAdd_spec (lt_length_of_isPrefix hp' (hback i ℓ))
    (lt_length_of_isPrefix hp' (hval i (σ ℓ)))).weaken fun r regs₂ _ hr => ⟨hr.1, ?_⟩
  rw [hr.2, evalReg_of_isPrefix hp' (hback i ℓ), evalReg_of_isPrefix hp' (hval i (σ ℓ))]
  rfl

/-- `exchTableM` holds `Trials.exchTable`. -/
theorem exchTableM_spec {backReg : Fin k → Fin k → Reg} {valReg : Fin k → ι → Reg}
    {w₁Reg w₂Reg : Fin k → Reg} {regs : List ℝ} (hback : ∀ i ℓ, backReg i ℓ < regs.length)
    (hval : ∀ i p, valReg i p < regs.length) (hw₁ : ∀ i, w₁Reg i < regs.length)
    (hw₂ : ∀ i, w₂Reg i < regs.length) (σ₁ : Fin k → ι) (j ℓ : Fin k) (inter : Bool)
    {regsCur : List ℝ} (hp : regs.IsPrefix regsCur) :
    ProgSpec (exchTableM backReg valReg σ₁ j ℓ w₁Reg w₂Reg inter) V regsCur 0 (k * (k * 3))
      fun TR regs' => Section1.TabRep regs' TR (Trials.exchTable
        (fun i ℓ => evalReg regs (backReg i ℓ)) (fun i p => evalReg regs (valReg i p)) σ₁ j ℓ
        (fun i => evalReg regs (w₁Reg i)) (fun i => evalReg regs (w₂Reg i)) inter) := by
  set T := Trials.exchTable (fun i ℓ => evalReg regs (backReg i ℓ))
    (fun i p => evalReg regs (valReg i p)) σ₁ j ℓ (fun i => evalReg regs (w₁Reg i))
    (fun i => evalReg regs (w₂Reg i)) inter with hT
  have hold : ∀ r, r < regs.length → ∀ regs', regs.IsPrefix regs' →
      Section1.RegHolds regs' r (evalReg regs r) :=
    fun r hr regs' hp' => ⟨lt_length_of_isPrefix hp' hr, evalReg_of_isPrefix hp' hr⟩
  -- one exchanged entry: `back + ((val - w) + w')`
  have hentry : ∀ (i ℓ' : Fin k) (p : ι) (rw rw' : Reg), rw < regs.length → rw' < regs.length →
      ∀ regs₁, regs.IsPrefix regs₁ →
      ProgSpec (do
          let a ← emitSub (valReg i p) rw
          let b ← emitAdd a rw'
          emitAdd (backReg i ℓ') b : ProgM n Reg) V regs₁ 0 3 fun r regs' =>
        Section1.RegHolds regs' r (evalReg regs (backReg i ℓ') +
          (evalReg regs (valReg i p) - evalReg regs rw + evalReg regs rw')) := by
    intro i ℓ' p rw rw' hrw hrw' regs₁ hp₁
    refine Section1.progSpec_bind0 (emitSub_spec (hold _ (hval i p) _ hp₁).1
      (hold _ hrw _ hp₁).1) (by norm_num) fun a regs₂ hp₂ ha => ?_
    have hp₁₂ := hp₁.trans hp₂
    refine Section1.progSpec_bind0 (emitAdd_spec ha.1 (hold _ hrw' _ hp₁₂).1) (by norm_num)
      fun b regs₃ hp₃ hb => ?_
    have hp₁₃ := hp₁₂.trans hp₃
    refine (emitAdd_spec (hold _ (hback i ℓ') _ hp₁₃).1 hb.1).weaken fun r regs₄ _ hr =>
      ⟨hr.1, ?_⟩
    rw [hr.2, hb.2, ha.2, (hold _ (hback i ℓ') _ hp₁₃).2, (hold _ hrw' _ hp₁₂).2,
      (hold _ (hval i p) _ hp₁).2, (hold _ hrw _ hp₁).2]
  unfold exchTableM
  refine Section1.tabulateM_spec
    (fun i (f : Fin k → Reg) regs' => ∀ ℓ', Section1.RegHolds regs' (f ℓ') (T i ℓ'))
    (fun _ _ _ _ hpr h ℓ' => (h ℓ').mono hpr) fun i regs₀ hp₀ => ?_
  refine Section1.tabulateM_spec (fun ℓ' r regs' => Section1.RegHolds regs' r (T i ℓ'))
    (fun _ _ _ _ hpr h => h.mono hpr) fun ℓ' regs₁ hp₁ => ?_
  have hp' := hp.trans (hp₀.trans hp₁)
  refine ProgSpec.ite' (fun h₁ => ?_) (fun h₁ => ProgSpec.ite' (fun h₂ => ?_) (fun h₂ => ?_))
  · refine (hentry i ℓ' _ _ _ (by cases inter <;> simp [hw₁, hw₂])
      (by cases inter <;> simp [hw₁, hw₂]) regs₁ hp').weaken fun r regs' _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, hT]
    subst h₁
    cases inter <;> simp [Trials.exchTable]
  · refine (hentry i ℓ' _ _ _ (by cases inter <;> simp [hw₁, hw₂])
      (by cases inter <;> simp [hw₁, hw₂]) regs₁ hp').weaken fun r regs' _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, hT]
    subst h₂
    cases inter <;> simp [Trials.exchTable, h₁]
  · refine ((emitAdd_spec (hold _ (hback i ℓ') _ hp').1 (hold _ (hval i (σ₁ ℓ')) _ hp').1).mono
      le_rfl (by norm_num) fun r regs' _ hr => ⟨hr.1, ?_⟩)
    rw [hr.2, (hold _ (hback i ℓ') _ hp').2, (hold _ (hval i (σ₁ ℓ')) _ hp').2, hT]
    simp [Trials.exchTable, h₁, h₂]

/-- The table registers of the trials of Proposition 1 in the swap model. -/
def onePairPhysTableM (backReg : Fin k → Fin k → Reg) (valReg : Fin k → ι → Reg)
    (σ : Fin k → ι) (a₁ b₁ a₂ b₂ : Fin k → Fin k → Fin k) (w₁Reg w₂Reg : Fin k → Reg) :
    Option (Fin k × Fin k × Bool) → ProgM n (Fin k → Fin k → Reg)
  | none => placeTableM backReg valReg σ
  | some (j, ℓ, inter) => exchTableM backReg valReg
      (Trials.twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ)) j ℓ w₁Reg w₂Reg inter

/-- The tables of the trials of Proposition 1 in the swap model. -/
def onePairPhysTable (back : Fin k → Fin k → ℝ) (val : Fin k → ι → ℝ) (σ : Fin k → ι)
    (a₁ b₁ a₂ b₂ : Fin k → Fin k → Fin k) (w₁ w₂ : Fin k → ℝ) :
    Option (Fin k × Fin k × Bool) → Fin k → Fin k → ℝ
  | none => Trials.placeTable back val σ
  | some (j, ℓ, inter) => Trials.exchTable back val
      (Trials.twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ)) j ℓ w₁ w₂ inter

/-- **The search of Proposition 1 in the swap model.** The baseline places the whole pieces by
`σ`. For a pair `j ≠ ℓ`, the swaps `(a₁, b₁)` and `(a₂, b₂)` bring the two parents to `j` and
`ℓ`, the two subpieces are exchanged, and the parents are kept in place or interchanged. Each
table is built in registers just before its trial. -/
def findOnePairPhysicalM (k : ℕ) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k)) (uReg : Reg)
    (backReg : Fin k → Fin k → Reg) (valReg : Fin k → ι → Reg) (σ : Fin k → ι)
    (a₁ b₁ a₂ b₂ : Fin k → Fin k → Fin k) (w₁Reg w₂Reg : Fin k → Reg) :
    ProgM n (Option (Option (Fin k × Fin k × Bool) × TrialOut k)) :=
  placementSearchM k t G uReg (onePairPhysTableM backReg valReg σ a₁ b₁ a₂ b₂ w₁Reg w₂Reg)
    (onePairCands k)

/-- **Proposition 1 in the swap model, on registers.** Let the subpieces have values `w₁` and
`w₂` with `w₂ - w₁` of range at least `g > 0`, and let all parents used have value diameter at
most `e ≤ g/(80k²)` in each row. At threshold `0 < u ≤ g/(128k³)`, the search uses no queries
and `(1 + 2k(k-1)) (3k² + trialOps k)` operations, and it always returns a candidate whose trial
succeeds. -/
theorem findOnePairPhysicalM_spec (hk : 2 ≤ k) (hkn : k ≤ n) {t : Fin k → ℕ}
    (ht_inj : Function.Injective t) (ht_range : ∀ ℓ, 1 ≤ t ℓ ∧ t ℓ ≤ n)
    {G : Finset (Fin k × Fin k)} (hElem : IsElementary k G) {uReg : Reg}
    {backReg : Fin k → Fin k → Reg} {valReg : Fin k → ι → Reg} {w₁Reg w₂Reg : Fin k → Reg}
    {regs : List ℝ} (huReg : uReg < regs.length) (hback : ∀ i ℓ, backReg i ℓ < regs.length)
    (hval : ∀ i p, valReg i p < regs.length) (hw₁ : ∀ i, w₁Reg i < regs.length)
    (hw₂ : ∀ i, w₂Reg i < regs.length)
    (σ : Fin k → ι) (a₁ b₁ a₂ b₂ : Fin k → Fin k → Fin k) (Par : Set ι) {g e : ℝ} (hg : 0 < g)
    (hz : ∃ i₁ i₂, g ≤ (evalReg regs (w₂Reg i₁) - evalReg regs (w₁Reg i₁)) -
      (evalReg regs (w₂Reg i₂) - evalReg regs (w₁Reg i₂)))
    (hu : 0 < evalReg regs uReg) (hug : evalReg regs uReg ≤ g / (128 * (k : ℝ) ^ 3))
    (he : 0 ≤ e) (heg : e ≤ g / (80 * (k : ℝ) ^ 2))
    (hdiam : ∀ i, ∀ p ∈ Par, ∀ p' ∈ Par,
      |evalReg regs (valReg i p) - evalReg regs (valReg i p')| ≤ e)
    (hpar : ∀ j ℓ, j ≠ ℓ → ∀ x, x = a₁ j ℓ ∨ x = b₁ j ℓ ∨ x = a₂ j ℓ ∨ x = b₂ j ℓ → σ x ∈ Par)
    (hj : ∀ j ℓ, j ≠ ℓ → Trials.twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ) j ∈ Par)
    (hℓ : ∀ j ℓ, j ≠ ℓ → Trials.twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ) ℓ ∈ Par) :
    ProgSpec (findOnePairPhysicalM k t G uReg backReg valReg σ a₁ b₁ a₂ b₂ w₁Reg w₂Reg) V regs 0
      ((1 + 2 * k * (k - 1)) * (k * (k * 3) + trialOps k)) fun res regs' =>
        ∃ c out, res = some (c, out) ∧ c ∈ onePairCands k ∧
          TrialSucceeds n t G (onePairPhysTable (fun i ℓ => evalReg regs (backReg i ℓ))
            (fun i p => evalReg regs (valReg i p)) σ a₁ b₁ a₂ b₂
            (fun i => evalReg regs (w₁Reg i)) (fun i => evalReg regs (w₂Reg i)) c)
            (evalReg regs uReg) out regs' := by
  have hw := goodWeightHyp_subWeight (by omega) hkn t ht_inj ht_range hElem
  have hopen := hElem.1
  set u := evalReg regs uReg with hudef
  set Tab := onePairPhysTable (fun i ℓ => evalReg regs (backReg i ℓ))
    (fun i p => evalReg regs (valReg i p)) σ a₁ b₁ a₂ b₂
    (fun i => evalReg regs (w₁Reg i)) (fun i => evalReg regs (w₂Reg i)) with hTab
  have hex : ∃ c ∈ onePairCands k,
      Z_val n t (G \ trialMarks G (Tab c) u) ≤ (63 / 64 : ℝ) * Z_val n t G := by
    rcases Trials.prop1_one_pair_physical hk hw _ _ Par σ _ _ hg hz hu hug he heg hdiam
      a₁ b₁ a₂ b₂ hpar hj hℓ (trialOf hopen (Tab none) u)
      (fun j ℓ _ inter => trialOf hopen (Tab (some (j, ℓ, inter))) u)
      with hB | ⟨j, ℓ, h, inter, hF⟩
    · exact ⟨none, none_mem_onePairCands k, (trialOf_succeeds_iff n t hopen _ u).1 hB⟩
    · exact ⟨_, some_mem_onePairCands h inter, (trialOf_succeeds_iff n t hopen _ u).1 hF⟩
  have hTabSpec : ∀ c regsCur, regs.IsPrefix regsCur →
      ProgSpec (onePairPhysTableM backReg valReg σ a₁ b₁ a₂ b₂ w₁Reg w₂Reg c) V regsCur 0
        (k * (k * 3)) fun TR regs' => Section1.TabRep regs' TR (Tab c) := by
    intro c regsCur hp
    cases c with
    | none =>
      exact (placeTableM_spec (V := V) hback hval σ hp).mono le_rfl
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by norm_num))) fun _ _ _ h => h
    | some c =>
      obtain ⟨j, ℓ, inter⟩ := c
      exact exchTableM_spec (V := V) hback hval hw₁ hw₂ _ j ℓ inter hp
  have hspec := placementSearchM_spec_found t Tab hopen ⟨huReg, rfl⟩ hTabSpec (onePairCands k) hex
  rw [length_onePairCands] at hspec
  refine hspec.weaken ?_
  rintro res regs' - ⟨c, out, hres, hc, hZ, hpost⟩
  exact ⟨c, out, hres, hc, hpost.toSucceeds hopen hu hZ⟩

end OnePairPhysical

/-! ### Proposition 2: several pairs -/

section ManyPairs

variable {n : ℕ} {V : Fin n → CakeValuation} {k : ℕ}

/-- Each label `ℓ` receives exactly two pieces in a placement: the first piece of pair
`π₁⁻¹ ℓ` and the second piece of pair `π₂⁻¹ ℓ`. -/
theorem pairTable_eq (B₀ valA valB : Fin k → Fin k → ℝ) (P : Trials.Placement k) (i ℓ : Fin k) :
    Trials.pairTable B₀ valA valB P i ℓ = B₀ i ℓ +
      (if P.orient (P.π₁.symm ℓ) then valA (P.π₁.symm ℓ) i else valB (P.π₁.symm ℓ) i) +
      (if P.orient (P.π₂.symm ℓ) then valB (P.π₂.symm ℓ) i else valA (P.π₂.symm ℓ) i) := by
  unfold Trials.pairTable Trials.pairTerm
  rw [Finset.sum_add_distrib, add_assoc]
  simp only [← Equiv.eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma regHolds_ite {regs : List ℝ} {o : Bool} {r₁ r₂ : Reg} {a₁ a₂ : ℝ}
    (h₁ : Section1.RegHolds regs r₁ a₁) (h₂ : Section1.RegHolds regs r₂ a₂) :
    Section1.RegHolds regs (if o then r₁ else r₂) (if o then a₁ else a₂) := by
  cases o
  · exact h₂
  · exact h₁

/-- The table registers of a placement: label `ℓ` gets the background entry plus the two pieces
that the placement puts there, which takes two additions per entry. -/
def placementTableM (bgReg pairValA pairValB : Fin k → Fin k → Reg) (P : Trials.Placement k) :
    ProgM n (Fin k → Fin k → Reg) :=
  Section1.tabulateM k fun i => Section1.tabulateM k fun ℓ => do
    let a ← emitAdd (bgReg i ℓ)
      (if P.orient (P.π₁.symm ℓ) then pairValA (P.π₁.symm ℓ) i else pairValB (P.π₁.symm ℓ) i)
    emitAdd a
      (if P.orient (P.π₂.symm ℓ) then pairValB (P.π₂.symm ℓ) i else pairValA (P.π₂.symm ℓ) i)

/-- `placementTableM` holds `Trials.pairTable`. -/
theorem placementTableM_spec {bgReg pairValA pairValB : Fin k → Fin k → Reg} {regs : List ℝ}
    (hbg : ∀ i ℓ, bgReg i ℓ < regs.length) (hA : ∀ s i, pairValA s i < regs.length)
    (hB : ∀ s i, pairValB s i < regs.length) (P : Trials.Placement k) {regsCur : List ℝ}
    (hp : regs.IsPrefix regsCur) :
    ProgSpec (placementTableM bgReg pairValA pairValB P) V regsCur 0 (k * (k * 2))
      fun TR regs' => Section1.TabRep regs' TR (Trials.pairTable
        (fun i ℓ => evalReg regs (bgReg i ℓ)) (fun s i => evalReg regs (pairValA s i))
        (fun s i => evalReg regs (pairValB s i)) P) := by
  set T := Trials.pairTable (fun i ℓ => evalReg regs (bgReg i ℓ))
    (fun s i => evalReg regs (pairValA s i)) (fun s i => evalReg regs (pairValB s i)) P with hT
  have hold : ∀ r, r < regs.length → ∀ regs', regs.IsPrefix regs' →
      Section1.RegHolds regs' r (evalReg regs r) :=
    fun r hr regs' hp' => ⟨lt_length_of_isPrefix hp' hr, evalReg_of_isPrefix hp' hr⟩
  unfold placementTableM
  refine Section1.tabulateM_spec
    (fun i (f : Fin k → Reg) regs' => ∀ ℓ, Section1.RegHolds regs' (f ℓ) (T i ℓ))
    (fun _ _ _ _ hpr h ℓ => (h ℓ).mono hpr) fun i regs₀ hp₀ => ?_
  refine Section1.tabulateM_spec (fun ℓ r regs' => Section1.RegHolds regs' r (T i ℓ))
    (fun _ _ _ _ hpr h => h.mono hpr) fun ℓ regs₁ hp₁ => ?_
  have hp' := hp.trans (hp₀.trans hp₁)
  have h₁ := regHolds_ite (o := P.orient (P.π₁.symm ℓ)) (hold _ (hA (P.π₁.symm ℓ) i) _ hp')
    (hold _ (hB (P.π₁.symm ℓ) i) _ hp')
  refine Section1.progSpec_bind0 (emitAdd_spec (hold _ (hbg i ℓ) _ hp').1 h₁.1) (by norm_num)
    fun a regs₂ hp₂ ha => ?_
  have h₂ := regHolds_ite (o := P.orient (P.π₂.symm ℓ))
    (hold _ (hB (P.π₂.symm ℓ) i) _ (hp'.trans hp₂)) (hold _ (hA (P.π₂.symm ℓ) i) _ (hp'.trans hp₂))
  refine (emitAdd_spec ha.1 h₂.1).weaken fun r regs₃ _ hr => ⟨hr.1, ?_⟩
  rw [hr.2, ha.2, h₂.2, h₁.2, (hold _ (hbg i ℓ) _ hp').2, hT, pairTable_eq]

/-- **The search of Proposition 2.** For each of the `≤ 16k³` candidate placements of
`prop2Candidates`, build its table registers and run the trial; stop at the first trial that
succeeds. -/
def findManyPairsPlacementM (k : ℕ) (hk : 2 ≤ k) (t : Fin k → ℕ) (G : Finset (Fin k × Fin k))
    (uReg : Reg) (bgReg pairValA pairValB : Fin k → Fin k → Reg) :
    ProgM n (Option (Trials.Placement k × TrialOut k)) :=
  placementSearchM k t G uReg (placementTableM bgReg pairValA pairValB)
    (Trials.prop2Candidates k hk)

/-- **Proposition 2 on registers.** Let each of the `k` pairs have a value-difference vector
`z s i = valA s i - valB s i` of range at least `g > 0`. At threshold `0 < u ≤ g/(128k³)`, the
search uses no queries and at most `16k³ (2k² + trialOps k)` operations, and it always returns a
candidate placement whose trial succeeds. -/
theorem findManyPairsPlacementM_spec (hk : 2 ≤ k) (hkn : k ≤ n) {t : Fin k → ℕ}
    (ht_inj : Function.Injective t) (ht_range : ∀ ℓ, 1 ≤ t ℓ ∧ t ℓ ≤ n)
    {G : Finset (Fin k × Fin k)} (hElem : IsElementary k G) {uReg : Reg}
    {bgReg pairValA pairValB : Fin k → Fin k → Reg} {regs : List ℝ}
    (huReg : uReg < regs.length) (hbg : ∀ i ℓ, bgReg i ℓ < regs.length)
    (hA : ∀ s i, pairValA s i < regs.length) (hB : ∀ s i, pairValB s i < regs.length)
    {g : ℝ} (hg : 0 < g)
    (hz : ∀ s, ∃ i₁ i₂, g ≤ (evalReg regs (pairValA s i₁) - evalReg regs (pairValB s i₁)) -
      (evalReg regs (pairValA s i₂) - evalReg regs (pairValB s i₂)))
    (hu : 0 < evalReg regs uReg) (hug : evalReg regs uReg ≤ g / (128 * (k : ℝ) ^ 3)) :
    ProgSpec (findManyPairsPlacementM k hk t G uReg bgReg pairValA pairValB) V regs 0
      (16 * k ^ 3 * (k * (k * 2) + trialOps k)) fun res regs' =>
        ∃ P out, res = some (P, out) ∧ P ∈ Trials.prop2Candidates k hk ∧
          TrialSucceeds n t G (Trials.pairTable (fun i ℓ => evalReg regs (bgReg i ℓ))
            (fun s i => evalReg regs (pairValA s i)) (fun s i => evalReg regs (pairValB s i)) P)
            (evalReg regs uReg) out regs' := by
  have hw := goodWeightHyp_subWeight (by omega) hkn t ht_inj ht_range hElem
  have hopen := hElem.1
  set u := evalReg regs uReg with hudef
  set Tab : Trials.Placement k → Fin k → Fin k → ℝ := Trials.pairTable
    (fun i ℓ => evalReg regs (bgReg i ℓ)) (fun s i => evalReg regs (pairValA s i))
    (fun s i => evalReg regs (pairValB s i)) with hTab
  have hex : ∃ P ∈ Trials.prop2Candidates k hk,
      Z_val n t (G \ trialMarks G (Tab P) u) ≤ (63 / 64 : ℝ) * Z_val n t G := by
    obtain ⟨P, hP, hs⟩ := Trials.prop2_several_pairs hk hw _ _ _ hg hz hu hug
      (fun P _ => trialOf hopen (Tab P) u)
    exact ⟨P, hP, (trialOf_succeeds_iff n t hopen _ u).1 hs⟩
  have hspec := placementSearchM_spec_found t Tab hopen ⟨huReg, rfl⟩
    (fun P regsCur hp => placementTableM_spec (V := V) hbg hA hB P hp)
    (Trials.prop2Candidates k hk) hex
  refine (hspec.mono le_rfl (Nat.mul_le_mul_right _ (Trials.length_prop2Candidates_le k hk))
    fun _ _ _ h => h).weaken ?_
  rintro res regs' - ⟨P, out, hres, hP, hZ, hpost⟩
  exact ⟨P, out, hres, hP, hpost.toSucceeds hopen hu hZ⟩

end ManyPairs

/-! ### Polynomial budgets -/

section Budgets

/-- One trial uses `O(k⁴)` operations. -/
theorem trialOps_le (k : ℕ) : trialOps k ≤ 114 * (k + 1) ^ 4 := by
  have h1 : k * k ≤ (k + 1) ^ 4 :=
    calc k * k ≤ (k + 1) ^ 2 := by nlinarith
      _ ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (k + 1) ^ 3 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold trialOps Section1.C_match C_det
  omega

theorem onePairCount_le (k : ℕ) : 1 + 2 * k * (k - 1) ≤ 2 * (k + 1) ^ 2 := by
  have : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left _ (Nat.sub_le k 1)
  nlinarith

/-- The constant of the `O(k⁶)` budget of Proposition 1. -/
def C_onePair : ℕ := 228

/-- The constant of the `O(k⁶)` budget of Proposition 1 in the swap model. -/
def C_onePairPhys : ℕ := 234

/-- The constant of the `O(k⁷)` budget of Proposition 2. -/
def C_manyPairs : ℕ := 1856

theorem onePairOps_le (k : ℕ) :
    (1 + 2 * k * (k - 1)) * trialOps k ≤ C_onePair * (k + 1) ^ 6 := by
  calc (1 + 2 * k * (k - 1)) * trialOps k ≤ (2 * (k + 1) ^ 2) * (114 * (k + 1) ^ 4) :=
        Nat.mul_le_mul (onePairCount_le k) (trialOps_le k)
    _ = C_onePair * (k + 1) ^ 6 := by unfold C_onePair; ring

theorem onePairPhysOps_le (k : ℕ) :
    (1 + 2 * k * (k - 1)) * (k * (k * 3) + trialOps k) ≤ C_onePairPhys * (k + 1) ^ 6 := by
  have h1 : k * (k * 3) ≤ 3 * (k + 1) ^ 4 := by
    have : k * k ≤ (k + 1) ^ 4 :=
      calc k * k ≤ (k + 1) ^ 2 := by nlinarith
        _ ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  calc (1 + 2 * k * (k - 1)) * (k * (k * 3) + trialOps k)
      ≤ (2 * (k + 1) ^ 2) * (3 * (k + 1) ^ 4 + 114 * (k + 1) ^ 4) :=
        Nat.mul_le_mul (onePairCount_le k) (Nat.add_le_add h1 (trialOps_le k))
    _ = C_onePairPhys * (k + 1) ^ 6 := by unfold C_onePairPhys; ring

theorem manyPairsOps_le (k : ℕ) :
    16 * k ^ 3 * (k * (k * 2) + trialOps k) ≤ C_manyPairs * (k + 1) ^ 7 := by
  have h1 : k * (k * 2) ≤ 2 * (k + 1) ^ 4 := by
    have : k * k ≤ (k + 1) ^ 4 :=
      calc k * k ≤ (k + 1) ^ 2 := by nlinarith
        _ ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h3 : k ^ 3 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc 16 * k ^ 3 * (k * (k * 2) + trialOps k)
      ≤ 16 * (k + 1) ^ 3 * (2 * (k + 1) ^ 4 + 114 * (k + 1) ^ 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) (Nat.add_le_add h1 (trialOps_le k))
    _ = C_manyPairs * (k + 1) ^ 7 := by unfold C_manyPairs; ring

end Budgets

/-! ### The searches within polynomial budgets -/

section Polynomial

variable {n : ℕ} {V : Fin n → CakeValuation} {k : ℕ} {ι : Type*}

/-- `findOnePairPlacementM_spec` within the budget `C_onePair (k + 1)^6`. -/
theorem findOnePairPlacementM_spec' (hk : 2 ≤ k) (hkn : k ≤ n) {t : Fin k → ℕ}
    (ht_inj : Function.Injective t) (ht_range : ∀ ℓ, 1 ≤ t ℓ ∧ t ℓ ≤ n)
    {G : Finset (Fin k × Fin k)} (hElem : IsElementary k G) {uReg : Reg}
    {BReg : Fin k → Fin k → Reg} {candTableReg : Fin k → Fin k → Bool → Fin k → Fin k → Reg}
    {regs : List ℝ} (huReg : uReg < regs.length) (hBReg : ∀ i x, BReg i x < regs.length)
    (hcand : ∀ j ℓ b i x, candTableReg j ℓ b i x < regs.length)
    {z : Fin k → ℝ} {g e : ℝ} (hg : 0 < g) (hz : ∃ i₁ i₂, g ≤ z i₁ - z i₂)
    (hu : 0 < evalReg regs uReg) (hug : evalReg regs uReg ≤ g / (128 * (k : ℝ) ^ 3))
    (he : 0 ≤ e) (heg : e ≤ g / (80 * (k : ℝ) ^ 2))
    {Epos Eneg : Fin k → Fin k → Fin k → Fin k → ℝ}
    (hFp : ∀ j ℓ, j ≠ ℓ → ∀ x ∈ G, evalReg regs (candTableReg j ℓ false x.1 x.2) =
      evalReg regs (BReg x.1 x.2) + Trials.colTransfer j ℓ z x.1 x.2 + Epos j ℓ x.1 x.2)
    (hFm : ∀ j ℓ, j ≠ ℓ → ∀ x ∈ G, evalReg regs (candTableReg j ℓ true x.1 x.2) =
      evalReg regs (BReg x.1 x.2) - Trials.colTransfer j ℓ z x.1 x.2 + Eneg j ℓ x.1 x.2)
    (hEp : ∀ j ℓ, j ≠ ℓ → Trials.colErr G (Epos j ℓ) ≤ 6 * e)
    (hEm : ∀ j ℓ, j ≠ ℓ → Trials.colErr G (Eneg j ℓ) ≤ 6 * e) :
    ProgSpec (findOnePairPlacementM k t G uReg BReg candTableReg) V regs 0
      (C_onePair * (k + 1) ^ 6) fun res regs' =>
        ∃ c out, res = some (c, out) ∧ c ∈ onePairCands k ∧
          TrialSucceeds n t G (fun i x => evalReg regs (onePairTableReg BReg candTableReg c i x))
            (evalReg regs uReg) out regs' :=
  (findOnePairPlacementM_spec hk hkn ht_inj ht_range hElem huReg hBReg hcand hg hz hu hug he heg
    hFp hFm hEp hEm).mono le_rfl (onePairOps_le k) fun _ _ _ h => h

/-- `findOnePairPhysicalM_spec` within the budget `C_onePairPhys (k + 1)^6`. -/
theorem findOnePairPhysicalM_spec' (hk : 2 ≤ k) (hkn : k ≤ n) {t : Fin k → ℕ}
    (ht_inj : Function.Injective t) (ht_range : ∀ ℓ, 1 ≤ t ℓ ∧ t ℓ ≤ n)
    {G : Finset (Fin k × Fin k)} (hElem : IsElementary k G) {uReg : Reg}
    {backReg : Fin k → Fin k → Reg} {valReg : Fin k → ι → Reg} {w₁Reg w₂Reg : Fin k → Reg}
    {regs : List ℝ} (huReg : uReg < regs.length) (hback : ∀ i ℓ, backReg i ℓ < regs.length)
    (hval : ∀ i p, valReg i p < regs.length) (hw₁ : ∀ i, w₁Reg i < regs.length)
    (hw₂ : ∀ i, w₂Reg i < regs.length)
    (σ : Fin k → ι) (a₁ b₁ a₂ b₂ : Fin k → Fin k → Fin k) (Par : Set ι) {g e : ℝ} (hg : 0 < g)
    (hz : ∃ i₁ i₂, g ≤ (evalReg regs (w₂Reg i₁) - evalReg regs (w₁Reg i₁)) -
      (evalReg regs (w₂Reg i₂) - evalReg regs (w₁Reg i₂)))
    (hu : 0 < evalReg regs uReg) (hug : evalReg regs uReg ≤ g / (128 * (k : ℝ) ^ 3))
    (he : 0 ≤ e) (heg : e ≤ g / (80 * (k : ℝ) ^ 2))
    (hdiam : ∀ i, ∀ p ∈ Par, ∀ p' ∈ Par,
      |evalReg regs (valReg i p) - evalReg regs (valReg i p')| ≤ e)
    (hpar : ∀ j ℓ, j ≠ ℓ → ∀ x, x = a₁ j ℓ ∨ x = b₁ j ℓ ∨ x = a₂ j ℓ ∨ x = b₂ j ℓ → σ x ∈ Par)
    (hj : ∀ j ℓ, j ≠ ℓ → Trials.twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ) j ∈ Par)
    (hℓ : ∀ j ℓ, j ≠ ℓ → Trials.twoSwaps σ (a₁ j ℓ) (b₁ j ℓ) (a₂ j ℓ) (b₂ j ℓ) ℓ ∈ Par) :
    ProgSpec (findOnePairPhysicalM k t G uReg backReg valReg σ a₁ b₁ a₂ b₂ w₁Reg w₂Reg) V regs 0
      (C_onePairPhys * (k + 1) ^ 6) fun res regs' =>
        ∃ c out, res = some (c, out) ∧ c ∈ onePairCands k ∧
          TrialSucceeds n t G (onePairPhysTable (fun i ℓ => evalReg regs (backReg i ℓ))
            (fun i p => evalReg regs (valReg i p)) σ a₁ b₁ a₂ b₂
            (fun i => evalReg regs (w₁Reg i)) (fun i => evalReg regs (w₂Reg i)) c)
            (evalReg regs uReg) out regs' :=
  (findOnePairPhysicalM_spec hk hkn ht_inj ht_range hElem huReg hback hval hw₁ hw₂ σ a₁ b₁ a₂ b₂
    Par hg hz hu hug he heg hdiam hpar hj hℓ).mono le_rfl (onePairPhysOps_le k) fun _ _ _ h => h

/-- `findManyPairsPlacementM_spec` within the budget `C_manyPairs (k + 1)^7`. -/
theorem findManyPairsPlacementM_spec' (hk : 2 ≤ k) (hkn : k ≤ n) {t : Fin k → ℕ}
    (ht_inj : Function.Injective t) (ht_range : ∀ ℓ, 1 ≤ t ℓ ∧ t ℓ ≤ n)
    {G : Finset (Fin k × Fin k)} (hElem : IsElementary k G) {uReg : Reg}
    {bgReg pairValA pairValB : Fin k → Fin k → Reg} {regs : List ℝ}
    (huReg : uReg < regs.length) (hbg : ∀ i ℓ, bgReg i ℓ < regs.length)
    (hA : ∀ s i, pairValA s i < regs.length) (hB : ∀ s i, pairValB s i < regs.length)
    {g : ℝ} (hg : 0 < g)
    (hz : ∀ s, ∃ i₁ i₂, g ≤ (evalReg regs (pairValA s i₁) - evalReg regs (pairValB s i₁)) -
      (evalReg regs (pairValA s i₂) - evalReg regs (pairValB s i₂)))
    (hu : 0 < evalReg regs uReg) (hug : evalReg regs uReg ≤ g / (128 * (k : ℝ) ^ 3)) :
    ProgSpec (findManyPairsPlacementM k hk t G uReg bgReg pairValA pairValB) V regs 0
      (C_manyPairs * (k + 1) ^ 7) fun res regs' =>
        ∃ P out, res = some (P, out) ∧ P ∈ Trials.prop2Candidates k hk ∧
          TrialSucceeds n t G (Trials.pairTable (fun i ℓ => evalReg regs (bgReg i ℓ))
            (fun s i => evalReg regs (pairValA s i)) (fun s i => evalReg regs (pairValB s i)) P)
            (evalReg regs uReg) out regs' :=
  (findManyPairsPlacementM_spec hk hkn ht_inj ht_range hElem huReg hbg hA hB hg hz hu
    hug).mono le_rfl (manyPairsOps_le k) fun _ _ _ h => h

end Polynomial

end

end LeanAlmostCubic.Section3
