import LeanAlmostCubic.Model
import LeanAlmostCubic.ProgM
import LeanAlmostCubic.Section1.WitnessDomination
import LeanAlmostCubic.Section1.ChartsProg
import LeanAlmostCubic.Section2.RoundingProg
import LeanAlmostCubic.Section4.SplitsAndPayProg
import LeanAlmostCubic.Section5.Potentials

/-!
# Section 5: the protocol and its total cost

This file runs the protocol of Section 5 of `good_docs/near_cubic.tex` (lines 804–847, PDF
p. 14) as one register program and proves Theorem 1 for it, given an ordinary stage and a
division. We keep these two procedures behind interfaces, so that the final wiring only has to
supply them.

* **The two interfaces.** `OrdinaryStageRunner` packages an ordinary stage of Section 4: on a
  group of `2 ≤ k` buyers that are all positive on the bank it uses `C_ord_q k²` queries and
  polynomially many operations, and it ends in `terminalDone`, `retired` or `split`
  (`StagePost`). `DivisionRunner` packages the division of Section 2: on a valid plan
  (`PlanOK`) it returns child groups (`DivPost`) and pays `C k² (s + 1) J(k)` queries after a
  first-attempt success and `C k² u J(k)` after restarts (`divCost`), as a `ProgSpecR`.
* **The groups.** A physical group (`GroupData`) holds its buyers and labels as embeddings into
  the `n` original ones, its label charts, its bank chart, its open graph and its matching. Its
  image on the board of Section 1 is `GroupData.gs`, and `GroupOK` collects the physical
  invariants, among them the entry shortfall `τ_k` and the fact that all buyers are positive on
  the bank or all are null.
* **The board steps.** A stage replaces one group by one group (`phys_step`, `finish_board`),
  and a division replaces it by its children (`divide_board`). Both keep the board valid and
  witness domination, through `ReplaceOK` and `DivideOK` of Section 1.
* **The program.** `protocolM` evaluates the cake once per buyer, gives the whole cake to buyer
  `0` if all totals are zero, and otherwise solves the group of positive-total buyers with
  `solveM`. A group with a prescribed plan divides at once. Otherwise a sole buyer takes her label
  and the bank, an all-null group gives its bank to one matched label, and a positive group runs
  ordinary stages until it finishes or divides (`groupLoopM`). A finished group hands out its
  labels under a matching that gives every buyer an open favorite (`favMatchingM`). The recursion
  is structural, with a static number `F = fuelF n` of retirements per group and `n` levels of
  divisions.
* **The queries.** We pay with a potential (`phi`): a positive group of `k` buyers holds
  `A k³ + R_c ⌊log Z / log(64/63)⌋` minus a debt, and an all-null group holds nothing. A
  retirement uses one unit of `log Z` (`retCount_retire`). At a division the cube drops by
  `k² s`, which pays for the stage and a first attempt, the determinant factors
  (`DivPost.Z_prod_le`), and after restarts the rounding cost becomes the debt of the child with
  the prescribed plan, whose own division pays for it (`div_accounting`). The total is
  `O(n³ log(2n))` (`qTot_le`).
* **The operations.** Every group runs at most `F + 1` steps, and a division into children of
  sizes `k_c` leaves room for `∑ (2 k_c - 1) ≤ 2k - 2` further groups. The charts grow by a
  polynomial amount per step (`bMax`, `lMax`), so every step costs `stepW n = n^{O(1)}`
  operations (`oTot_poly`).

## Main results

* `solveM_spec`: the solver meets `RecSpec` at every depth.
* `protocolM_spec`: the protocol uses at most `qTot n` queries and `oTot n` operations and outputs
  a complete, exactly envy-free allocation.
* `near_cubic_protocol_of_runners`: Theorem 1 from an `OrdinaryStageRunner` and a
  `DivisionRunner`.

## Deviations from the plan of the task

* The division is an interface (`DivisionRunner`), not a direct call of
  `Section2.ExecInput.executeDivisionM`. The program text must build an `ExecInput`, whose field
  `D : DivisionInput` holds the true real values of the plan with proofs. A program cannot know
  them, and the equality of `executeDivisionM` for two inputs that differ only in these values
  does not close by `rfl`. Moreover `RestartFacts.toSecondDivFacts` returns
  `Nonempty (SecondDivFacts …)`, which hides the buyer map `pb` of the restart facts.
* Mixed groups (some buyers positive on the bank and some null) never occur: the first attempt
  and the second division put the null buyers into a group of their own, and a retirement keeps
  every buyer positive. So the program reads only the first buyer's value of the bank, and the
  invariant `GroupOK.pos_or_null` decides for the whole group. No null-separation plan is needed.
* The stage reports two chart bounds, one for the bank (`bB`) and one for the labels (`lB`),
  since a label grows by a piece of the bank at every step. A single bound would double at every
  step.
* `Section1.tau` does not exist; the entry shortfall uses `Section2.tau`, which equals
  `Section4.tau`.
* A finished stage may give every buyer an open favorite under an open matching other than the
  one of the group, since an Identical-stock finish of Section 4.5 rematches the group before it
  ends with an empty bank. `StagePost` allows this, but `StageOutcome.terminalDone` carries only
  the label charts. So the program finds such a matching itself (`favMatchingM`). It compares the
  recorded values of the label charts, which costs no query and `O(k³)` chart reads
  (`favW` in `stepW`).
-/

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

/-! ## The valuation profile and the physical groups -/

/-- The profile of the valuations `V`, as the witness argument of Section 1 reads it. -/
noncomputable def profOf (V : Fin n → CakeValuation) : ValProfile n where
  v i S := (V i).val S
  map_empty i := (V i).val_empty
  nonneg i S := (V i).val_nonneg S
  mono i _ _ h := (V i).val_mono h
  add_of_disjoint i _ _ hd _ hT := (V i).val_union_disjoint hd hT

@[simp] lemma profOf_v (V : Fin n → CakeValuation) (i : Fin n) (S : Set ℝ) :
    (profOf V).v i S = (V i).val S := rfl

/-- An active group as the program holds it. Its `k` buyers are `buyer a`, and its `k` labels
are `lab b`, with global label numbers. Label `b` holds the cake of the chart `labCh b`, the
bank is the chart `bank`, buyer `a` still compares her share with label `b` when `(a, b) ∈ G`,
and buyer `a` holds label `M a`. -/
structure GroupData (n k : ℕ) where
  buyer : Fin k ↪ Fin n
  lab : Fin k ↪ Fin n
  labCh : Fin k → Chart n
  bank : Chart n
  G : Finset (Fin k × Fin k)
  M : Equiv.Perm (Fin k)

namespace GroupData

variable {k : ℕ} (d : GroupData n k)

/-- The buyers of the group, who read every chart of the group. -/
def readers : Finset (Fin n) := Section4.grpSet d.buyer

lemma buyer_mem_readers (a : Fin k) : d.buyer a ∈ d.readers := Section4.mem_grpSet _ a

open Classical in
/-- The group on the board of Section 1, with bank `bankSet`. -/
noncomputable def gs (bankSet : Set ℝ) : GroupState n where
  buyers := Finset.univ.map d.buyer
  labels := Finset.univ.map d.lab
  openEdge i ℓ := ∃ a b, (a, b) ∈ d.G ∧ d.buyer a = i ∧ d.lab b = ℓ
  matching i := if h : ∃ a, d.buyer a = i then d.lab (d.M h.choose) else i
  bank := bankSet
  isTerminal := false

variable {d}

lemma mem_gs_buyers {S : Set ℝ} {i : Fin n} : i ∈ (d.gs S).buyers ↔ ∃ a, d.buyer a = i := by
  simp [gs]

lemma mem_gs_labels {S : Set ℝ} {ℓ : Fin n} : ℓ ∈ (d.gs S).labels ↔ ∃ b, d.lab b = ℓ := by
  simp [gs]

lemma buyer_mem_gs (S : Set ℝ) (a : Fin k) : d.buyer a ∈ (d.gs S).buyers :=
  mem_gs_buyers.2 ⟨a, rfl⟩

lemma lab_mem_gs (S : Set ℝ) (b : Fin k) : d.lab b ∈ (d.gs S).labels :=
  mem_gs_labels.2 ⟨b, rfl⟩

lemma gs_matching (S : Set ℝ) (a : Fin k) : (d.gs S).matching (d.buyer a) = d.lab (d.M a) := by
  have h : ∃ a', d.buyer a' = d.buyer a := ⟨a, rfl⟩
  simp only [gs, h, dite_true]
  rw [d.buyer.injective h.choose_spec]

lemma gs_openEdge {S : Set ℝ} {a b : Fin k} :
    (d.gs S).openEdge (d.buyer a) (d.lab b) ↔ (a, b) ∈ d.G := by
  constructor
  · rintro ⟨a', b', h, ha, hb⟩
    rw [d.buyer.injective ha, d.lab.injective hb] at h
    exact h
  · exact fun h => ⟨a, b, h, rfl, rfl⟩

lemma gs_bank (S : Set ℝ) : (d.gs S).bank = S := rfl

lemma gs_isTerminal (S : Set ℝ) : (d.gs S).isTerminal = false := rfl

lemma card_gs_buyers (S : Set ℝ) : (d.gs S).buyers.card = k := by simp [gs]

/-- The board group of a physical group is valid when its matching is open. -/
theorem gs_valid (hk : 1 ≤ k) (hM : ∀ a, (a, d.M a) ∈ d.G) {S : Set ℝ} (hS : MeasurableSet S) :
    (d.gs S).Valid := by
  refine ⟨⟨d.buyer ⟨0, hk⟩, buyer_mem_gs S _⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, hS⟩
  · rintro i ℓ ⟨a, b, -, rfl, rfl⟩
    exact ⟨buyer_mem_gs S a, lab_mem_gs S b⟩
  · intro i hi
    obtain ⟨a, rfl⟩ := mem_gs_buyers.1 hi
    rw [gs_matching]
    exact lab_mem_gs S _
  · intro i hi i' hi' h
    obtain ⟨a, rfl⟩ := mem_gs_buyers.1 (Finset.mem_coe.1 hi)
    obtain ⟨a', rfl⟩ := mem_gs_buyers.1 (Finset.mem_coe.1 hi')
    rw [gs_matching, gs_matching] at h
    rw [d.M.injective (d.lab.injective h)]
  · intro ℓ hℓ
    obtain ⟨b, rfl⟩ := mem_gs_labels.1 (Finset.mem_coe.1 hℓ)
    refine ⟨d.buyer (d.M.symm b), buyer_mem_gs S _, ?_⟩
    rw [gs_matching, Equiv.apply_symm_apply]
  · intro i hi
    obtain ⟨a, rfl⟩ := mem_gs_buyers.1 hi
    rw [gs_matching]
    exact gs_openEdge.2 (hM a)

end GroupData

/-! ## One group replaced by one group -/

namespace Board

variable {P : ValProfile n} {B : GlobalBoard n}

/-- **A step inside one group.** The group `g` is replaced by `g'` with the same buyers and
labels and fewer open edges. The labels of `g` gain cake from the bank of `g` only, the new bank
`g'.bank` is what they leave of the old bank, and every edge that closes is settled by the new
matched label of its buyer. This covers a retirement, the grants before a split, and a group that
finishes. -/
theorem replaceOK_single {g : GroupState n} (hB : B.Valid P) (hg : g ∈ B.groups) {g' : GroupState n}
    {bundle' : Fin n → Set ℝ} (hv : g'.Valid) (hbuy : g'.buyers = g.buyers)
    (hlab : g'.labels = g.labels)
    (hout : ∀ ℓ ∉ g.labels, bundle' ℓ = B.bundle ℓ)
    (hle : ∀ ℓ ∈ g.labels, B.bundle ℓ ⊆ bundle' ℓ)
    (hsub : ∀ ℓ ∈ g.labels, bundle' ℓ ⊆ B.bundle ℓ ∪ g.bank)
    (hmeas : ∀ ℓ ∈ g.labels, MeasurableSet (bundle' ℓ))
    (hpw : ∀ ℓ ∈ g.labels, ∀ ℓ' ∈ g.labels, ℓ ≠ ℓ' → Disjoint (bundle' ℓ) (bundle' ℓ'))
    (hbank : g'.bank ⊆ g.bank) (hbb : ∀ ℓ ∈ g.labels, Disjoint g'.bank (bundle' ℓ))
    (hcover : g.bank ⊆ (⋃ ℓ ∈ g.labels, bundle' ℓ) ∪ g'.bank)
    (hterm : g'.TerminalOK P bundle')
    (hclosed : ∀ i ∈ g.buyers, ∀ ℓ ∈ g.labels, g.openEdge i ℓ → ¬ g'.openEdge i ℓ →
      P.v i (bundle' ℓ) + P.v i g'.bank ≤ P.v i (bundle' (g'.matching i))) :
    GlobalBoard.ReplaceOK P B g [g'] bundle' := by
  have hgV := hB.group_valid g hg
  refine
    { valid := by simpa using hv
      buyers_pw := List.pairwise_singleton _ _
      labels_pw := List.pairwise_singleton _ _
      bank_pw := List.pairwise_singleton _ _
      buyers_iff := fun i => by simp [hbuy]
      labels_iff := fun ℓ => by simp [hlab]
      bundle_out := hout
      bundle_le := hle
      bundle_sub := hsub
      bundle_meas := hmeas
      bundle_pw := hpw
      bank_sub := by simpa using hbank
      bank_bundle := by simpa using hbb
      bank_cover := by simpa using hcover
      terminal := by simpa using hterm
      upgrade := ?_
      closed := ?_ }
  · intro c hc i hi w hw hopen
    rw [List.mem_singleton] at hc
    subst c
    by_cases h' : g'.openEdge i w
    · exact ⟨w, hlab ▸ hw, h', P.mono i (hle w hw)⟩
    · refine ⟨g'.matching i, hv.match_mem hi, hv.match_open i hi, ?_⟩
      have hi' : i ∈ g.buyers := hbuy ▸ hi
      have := hclosed i hi' w hw hopen h'
      calc P.v i (B.bundle w) ≤ P.v i (bundle' w) := P.mono i (hle w hw)
        _ ≤ P.v i (bundle' w) + P.v i g'.bank := le_add_of_nonneg_right (P.nonneg i _)
        _ ≤ _ := this
  · intro c hc c' hc' i hi ℓ hℓ hopen hne
    rw [List.mem_singleton] at hc hc'
    subst c c'
    have hno : ¬ g'.openEdge i ℓ := fun h => hne ⟨rfl, h⟩
    exact ⟨g'.matching i, hv.match_mem hi, hv.match_open i hi,
      hclosed i (hbuy ▸ hi) ℓ (hlab ▸ hℓ) hopen hno⟩

/-- The single-group step preserves the board invariants. -/
theorem single_valid (hB : B.Valid P) (hW : WitnessInvariant P B) {pre post : List (GroupState n)}
    {g g' : GroupState n} (hsplit : B.groups = pre ++ g :: post) {bundle' : Fin n → Set ℝ}
    (hR : GlobalBoard.ReplaceOK P B g [g'] bundle') :
    (B.replace pre post [g'] bundle').Valid P ∧
      WitnessInvariant P (B.replace pre post [g'] bundle') :=
  ⟨GlobalBoard.replace_valid hB hsplit hR, GlobalBoard.replace_witness hB hW hsplit hR⟩

end Board

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

/-! ## The invariants of a physical group -/

section Invariants

variable {k : ℕ}

/-- The determinant `Z` of Section 3 for the open graph of a group, with the label numbers
`t_ℓ = ℓ + 1 ∈ {1, …, n}` of the original labels. -/
noncomputable def GroupData.Z (d : GroupData n k) : ℝ :=
  Section3.Z_val n (fun b => (d.lab b : ℕ) + 1) d.G

/-- Buyer `a`'s value of the cake of a chart. -/
noncomputable def GroupData.vc (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k)
    (a : Fin k) (C : Chart n) : ℝ :=
  (V (d.buyer a)).val (chartSet regs C)

/-- The physical invariants of an active group: valid charts read by its buyers, pairwise
disjoint labels outside the bank, an open matching, all buyers positive on the bank or all null,
and the entry shortfall `τ_k` in units of the bank. For a buyer who is null on the bank, the
entry bound says that her matched label is already an actual open favorite. -/
structure GroupOK (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k) : Prop where
  one_le : 1 ≤ k
  lab_valid : ∀ b, ChartValid regs V d.readers (d.labCh b)
  bank_valid : ChartValid regs V d.readers d.bank
  lab_disj : ∀ b b', b ≠ b' → Disjoint (chartSet regs (d.labCh b)) (chartSet regs (d.labCh b'))
  lab_bank : ∀ b, Disjoint (chartSet regs (d.labCh b)) (chartSet regs d.bank)
  M_open : ∀ a, (a, d.M a) ∈ d.G
  pos_or_null : (∀ a, 0 < d.vc V regs a d.bank) ∨ (∀ a, d.vc V regs a d.bank = 0)
  entry : ∀ a b, (a, b) ∈ d.G →
    d.vc V regs a (d.labCh b) - d.vc V regs a (d.labCh (d.M a)) ≤
      Section2.tau k * d.vc V regs a d.bank

/-- The lengths of the charts of a group: at most `bB` intervals in the bank and at most `lB` in
every label. -/
def LenOK (d : GroupData n k) (bB lB : ℕ) : Prop :=
  d.bank.length ≤ bB ∧ ∀ b, (d.labCh b).length ≤ lB

/-- The group sits on the board between `pre` and `post`, and the board bundles of its labels are
the cake of its label charts. -/
structure Placed (B : GlobalBoard n) (pre post : List (GroupState n)) (regs : List ℝ)
    (d : GroupData n k) : Prop where
  split : B.groups = pre ++ d.gs (chartSet regs d.bank) :: post
  bundle : ∀ b, B.bundle (d.lab b) = chartSet regs (d.labCh b)

end Invariants

/-! ## The ordinary stage (Section 4), as an interface -/

/-- The outcome of an ordinary stage of a group of `k` buyers.
* `terminalDone labCh`: the labels take the whole bank, and under some open matching every buyer
  holds an open favorite.
* `retired labCh bank G M`: the slacks are paid, the marked edges are deleted (`G ⊆` the old
  graph), and the group continues with the new bank and matching.
* `split labCh bank c plan`: after the grants `labCh`, the stage returns a measured split `plan`
  of the new bank into `c` cells for a division of Section 2. -/
inductive StageOutcome (n k : ℕ) where
  | terminalDone (labCh : Fin k → Chart n)
  | retired (labCh : Fin k → Chart n) (bank : Chart n) (G : Finset (Fin k × Fin k))
      (M : Equiv.Perm (Fin k))
  | split (labCh : Fin k → Chart n) (bank : Chart n) (c : ℕ) (plan : Section4.DivPlanInput n k c)

section Stage

variable {k : ℕ}

/-- What an ordinary stage may assume: at least two buyers, the physical invariants of the group,
all buyers positive on the bank, and chart lengths at most `bB` (bank) and `lB` (labels). -/
structure StageIn (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k)
    (bB lB : ℕ) : Prop where
  two_le : 2 ≤ k
  ok : GroupOK V regs d
  pos : ∀ a, 0 < d.vc V regs a d.bank
  len : LenOK d bB lB

/-- The labels `L` and the bank `U` after the grants of a stage of the group `d`, which started
in the register file `regs`. They are valid charts in `regs'` read by the group, every label keeps
its old cake and gains cake from the old bank only, the labels are pairwise disjoint and
disjoint from the new bank, which lies in the old bank, and together they cover the old bank. The
bank grows by at most `Δ` intervals, and every label by at most the old bank and `Δ`. -/
structure GrantFacts (V : Fin n → CakeValuation) (regs regs' : List ℝ) (d : GroupData n k)
    (L : Fin k → Chart n) (U : Chart n) (bB lB Δ : ℕ) : Prop where
  lab_valid : ∀ b, ChartValid regs' V d.readers (L b)
  bank_valid : ChartValid regs' V d.readers U
  lab_ge : ∀ b, chartSet regs (d.labCh b) ⊆ chartSet regs' (L b)
  lab_le : ∀ b, chartSet regs' (L b) ⊆ chartSet regs (d.labCh b) ∪ chartSet regs d.bank
  lab_disj : ∀ b b', b ≠ b' → Disjoint (chartSet regs' (L b)) (chartSet regs' (L b'))
  lab_bank : ∀ b, Disjoint (chartSet regs' (L b)) (chartSet regs' U)
  bank_le : chartSet regs' U ⊆ chartSet regs d.bank
  cover : chartSet regs d.bank ⊆ (⋃ b, chartSet regs' (L b)) ∪ chartSet regs' U
  bank_len : U.length ≤ bB + Δ
  lab_len : ∀ b, (L b).length ≤ lB + bB + Δ

/-- Buyer `a`'s value of the labels `L` in units of the bank `U`, the table `pre` of a
measured split. -/
noncomputable def unitTable (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k)
    (L : Fin k → Chart n) (U : Chart n) (a b : Fin k) : ℝ :=
  Section4.unitVal V d.buyer (chartSet regs U) (chartSet regs (L b)) a

/-- What an ordinary stage guarantees, by outcome. Here `Δ = C_ord_seg (k + 1)^5`. -/
def StagePost (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k) (bB lB Δ : ℕ) :
    StageOutcome n k → List ℝ → Prop
  | .terminalDone L, regs' =>
      GrantFacts V regs regs' d L [] bB lB Δ ∧
      ∃ M : Equiv.Perm (Fin k), (∀ a, (a, M a) ∈ d.G) ∧
        ∀ a b, (a, b) ∈ d.G → d.vc V regs' a (L b) ≤ d.vc V regs' a (L (M a))
  | .retired L U G M, regs' =>
      GrantFacts V regs regs' d L U bB lB Δ ∧ G ⊆ d.G ∧
      Section3.Z_val n (fun b => (d.lab b : ℕ) + 1) G ≤
        (63 / 64 : ℝ) * Section3.Z_val n (fun b => (d.lab b : ℕ) + 1) d.G ∧
      (∀ a, (a, M a) ∈ G) ∧ (∀ a, 0 < d.vc V regs' a U) ∧
      (∀ a b, (a, b) ∈ G →
        d.vc V regs' a (L b) - d.vc V regs' a (L (M a)) ≤ Section2.tau k * d.vc V regs' a U) ∧
      ∀ a b, (a, b) ∈ d.G → (a, b) ∉ G →
        d.vc V regs' a (L b) + d.vc V regs' a U ≤ d.vc V regs' a (L (M a))
  | .split L U c plan, regs' =>
      GrantFacts V regs regs' d L U bB lB Δ ∧ c ≤ 4 ∧ (∀ a, (a, plan.M a) ∈ d.G) ∧
      (∀ a, a ∈ plan.pos ↔ 0 < d.vc V regs' a U) ∧
      (∀ a ∉ plan.pos, ∀ b, (a, b) ∈ d.G → d.vc V regs' a (L b) ≤ d.vc V regs' a (L (plan.M a))) ∧
      (∑ x, (plan.cells x).length ≤ bB + Δ) ∧
      ∃ S β : ℝ, ((1000 * k : ℕ) : ℝ)⁻¹ ^ 5100 ≤ β ∧
        plan.Valid regs' V d.buyer (chartSet regs' U) (fun a b => (a, b) ∈ d.G)
          (unitTable V regs' d L U) S β

end Stage

/-- **An ordinary stage (Section 4)**, packaged for Section 5. For every group of `2 ≤ k ≤ n`
buyers that are all positive on the bank, `run` uses at most `C_ord_q k²` queries and at most
`C_ord_a (k + bB + lB + 1)^d_ord` operations, where `bB` and `lB` bound the numbers of intervals
of the bank and of the labels, and its outcome satisfies `StagePost` with
`Δ = C_ord_seg (k + 1)^5`. -/
structure OrdinaryStageRunner where
  C_ord_q : ℕ
  C_ord_a : ℕ
  d_ord : ℕ
  C_ord_seg : ℕ
  run : ∀ {n k : ℕ}, GroupData n k → ProgM n (StageOutcome n k)
  spec : ∀ {n k : ℕ} (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k) (bB lB : ℕ),
    StageIn V regs d bB lB →
    ProgSpec (run d) V regs (C_ord_q * k ^ 2) (C_ord_a * (k + bB + lB + 1) ^ d_ord)
      (StagePost V regs d bB lB (C_ord_seg * (k + 1) ^ 5))

/-! ## The division (Section 2), as an interface -/

/-- A child group of a division of a group of `k` buyers, described inside the parent: its buyers
are the parent buyers `eB a`, its labels the parent labels `eL b`, with new label charts, a child
bank, a matching, and possibly a prescribed division plan. -/
structure DivChild (n k : ℕ) where
  k' : ℕ
  eB : Fin k' ↪ Fin k
  eL : Fin k' ↪ Fin k
  labCh : Fin k' → Chart n
  bank : Chart n
  M : Equiv.Perm (Fin k')
  pres : Option (Section4.DivPlanInput n k' 1)

/-- The kind of a division: success on the first attempt, or after restarts with `u` designated
pairs. -/
inductive DivKind where
  | first
  | restart (u : ℕ)

/-- The result of a division: the child groups, the kind, and the gap `s`, i.e., every positive
child has at most `k - s` buyers. -/
structure DivResult (n k : ℕ) where
  children : List (DivChild n k)
  kind : DivKind
  s : ℕ

section Division

variable {k : ℕ}

/-- The group of a child, with the open edges of the parent between its buyers and labels. -/
def DivChild.data (d : GroupData n k) (c : DivChild n k) : GroupData n c.k' where
  buyer := c.eB.trans d.buyer
  lab := c.eL.trans d.lab
  labCh := c.labCh
  bank := c.bank
  G := Finset.univ.filter fun e => (c.eB e.1, c.eL e.2) ∈ d.G
  M := c.M

/-- The table `pre` of a group: the values of the labels in units of the bank. -/
noncomputable def GroupData.preTable (V : Fin n → CakeValuation) (regs : List ℝ)
    (d : GroupData n k) : Fin k → Fin k → ℝ :=
  unitTable V regs d d.labCh d.bank

/-- A valid division plan for the group `d`: the measured split in units of the bank, in the
regime of Section 2, with the matching of the group and the positive buyers exactly those who
value the bank. -/
structure PlanOK {c : ℕ} (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k)
    (plan : Section4.DivPlanInput n k c) : Prop where
  c_le : c ≤ 4
  M_eq : plan.M = d.M
  pos_iff : ∀ a, a ∈ plan.pos ↔ 0 < d.vc V regs a d.bank
  valid : ∃ S β : ℝ, plan.Valid regs V d.buyer (chartSet regs d.bank) (fun a b => (a, b) ∈ d.G)
    (d.preTable V regs) S β ∧ Section2.ValidDivRegime k S β

/-- What a division may assume, besides `PlanOK`: valid disjoint charts, an open matching, null
buyers that already hold actual open favorites, and the chart lengths. -/
structure DivIn (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k) (bB lB : ℕ) :
    Prop where
  two_le : 2 ≤ k
  lab_valid : ∀ b, ChartValid regs V d.readers (d.labCh b)
  bank_valid : ChartValid regs V d.readers d.bank
  lab_disj : ∀ b b', b ≠ b' → Disjoint (chartSet regs (d.labCh b)) (chartSet regs (d.labCh b'))
  lab_bank : ∀ b, Disjoint (chartSet regs (d.labCh b)) (chartSet regs d.bank)
  M_open : ∀ a, (a, d.M a) ∈ d.G
  null_fav : ∀ a, d.vc V regs a d.bank = 0 → ∀ b, (a, b) ∈ d.G →
    d.vc V regs a (d.labCh b) ≤ d.vc V regs a (d.labCh (d.M a))
  len : LenOK d bB lB

/-- The prescribed plan of a child `C` after restarts with `u` designated pairs: every buyer of
`C` is positive on its bank, `C` holds more than half of the parent's buyers, the plan is valid for
`C`, it divides all of `C`, and each side holds more than `3u/8` buyers. -/
structure PresOK (V : Fin n → CakeValuation) (regs : List ℝ) {k' : ℕ} (d : GroupData n k')
    (plan : Section4.DivPlanInput n k' 1) (k u : ℕ) : Prop where
  pos : ∀ a, 0 < d.vc V regs a d.bank
  half : k < 2 * k'
  plan_ok : PlanOK V regs d plan
  pos_univ : plan.pos = Finset.univ
  sides : ∀ b : Bool, 3 * u < 8 * (Finset.univ.filter fun i => plan.side i = b).card
  cell_len : (plan.cells 0).length ≤ d.bank.length

/-- What a division guarantees: the children partition the buyers and the labels of the
parent, keep the open edges of the parent inside each child with an open matching, and share out
the bank with the grants to the labels. Across children every buyer's margin covers the rival
label together with the rival bank. Every child satisfies the invariants of `GroupOK`, every
positive child has at most `k - s` buyers, and a restart leaves a child with a prescribed plan.
Here `L` is the number of intervals of the cells of the plan and `Δ = C_div_seg (k + 1)^5`. -/
structure DivPost {c : ℕ} (V : Fin n → CakeValuation) (regs regs' : List ℝ) (d : GroupData n k)
    (plan : Section4.DivPlanInput n k c) (lB L Δ : ℕ) (res : DivResult n k) : Prop where
  pre : regs <+: regs'
  one_le : ∀ ch ∈ res.children, 1 ≤ ch.k'
  buyer_cover : ∀ a, ∃ ch ∈ res.children, ∃ a', ch.eB a' = a
  buyer_pw : res.children.Pairwise fun ch ch' => ∀ a a', ch.eB a ≠ ch'.eB a'
  lab_cover : ∀ b, ∃ ch ∈ res.children, ∃ b', ch.eL b' = b
  lab_pw : res.children.Pairwise fun ch ch' => ∀ b b', ch.eL b ≠ ch'.eL b'
  M_open : ∀ ch ∈ res.children, ∀ a, (ch.eB a, ch.eL (ch.M a)) ∈ d.G
  lab_valid : ∀ ch ∈ res.children, ∀ b, ChartValid regs' V d.readers (ch.labCh b)
  bank_valid : ∀ ch ∈ res.children, ChartValid regs' V d.readers ch.bank
  lab_ge : ∀ ch ∈ res.children, ∀ b,
    chartSet regs (d.labCh (ch.eL b)) ⊆ chartSet regs' (ch.labCh b)
  lab_le : ∀ ch ∈ res.children, ∀ b,
    chartSet regs' (ch.labCh b) ⊆ chartSet regs (d.labCh (ch.eL b)) ∪ chartSet regs d.bank
  lab_disj : ∀ ch ∈ res.children, ∀ ch' ∈ res.children, ∀ b b', ch.eL b ≠ ch'.eL b' →
    Disjoint (chartSet regs' (ch.labCh b)) (chartSet regs' (ch'.labCh b'))
  bank_le : ∀ ch ∈ res.children, chartSet regs' ch.bank ⊆ chartSet regs d.bank
  bank_pw : res.children.Pairwise fun ch ch' =>
    Disjoint (chartSet regs' ch.bank) (chartSet regs' ch'.bank)
  bank_lab : ∀ ch ∈ res.children, ∀ ch' ∈ res.children, ∀ b,
    Disjoint (chartSet regs' ch.bank) (chartSet regs' (ch'.labCh b))
  cover : chartSet regs d.bank ⊆
    (⋃ ch ∈ res.children, ⋃ b, chartSet regs' (ch.labCh b)) ∪
      ⋃ ch ∈ res.children, chartSet regs' ch.bank
  cross : ∀ ch ∈ res.children, ∀ ch' ∈ res.children, ∀ a b', (ch.eB a, ch'.eL b') ∈ d.G →
    (∀ b, ch.eL b ≠ ch'.eL b') →
    d.vc V regs' (ch.eB a) (ch'.labCh b') + d.vc V regs' (ch.eB a) ch'.bank ≤
      d.vc V regs' (ch.eB a) (ch.labCh (ch.M a))
  pos_or_null : ∀ ch ∈ res.children,
    (∀ a, 0 < d.vc V regs' (ch.eB a) ch.bank) ∨ (∀ a, d.vc V regs' (ch.eB a) ch.bank = 0)
  entry : ∀ ch ∈ res.children, ∀ a b, (ch.eB a, ch.eL b) ∈ d.G →
    d.vc V regs' (ch.eB a) (ch.labCh b) - d.vc V regs' (ch.eB a) (ch.labCh (ch.M a)) ≤
      Section2.tau ch.k' * d.vc V regs' (ch.eB a) ch.bank
  size_lt : ∀ ch ∈ res.children, ch.k' < k
  s_pos : 1 ≤ res.s
  s_le : res.s + 1 ≤ k
  gap : ∀ ch ∈ res.children, (∀ a, 0 < d.vc V regs' (ch.eB a) ch.bank) → ch.k' + res.s ≤ k
  side_le : plan.pos = Finset.univ →
    ∃ b : Bool, (Finset.univ.filter fun i => plan.side i = b).card ≤ res.s
  first_pres : res.kind = .first → ∀ ch ∈ res.children, ch.pres = none
  restart_pres : ∀ u, res.kind = .restart u →
    (∃ ch ∈ res.children, ch.pres.isSome) ∧
    ∀ ch ∈ res.children, ∀ q, ch.pres = some q → PresOK V regs' (ch.data d) q k u
  bank_len : ∀ ch ∈ res.children, ch.bank.length ≤ L + Δ
  lab_len : ∀ ch ∈ res.children, ∀ b, (ch.labCh b).length ≤ lB + 3 * (L + Δ)

/-- The query cost of a division, by kind: `C k² (s + 1) J(k)` after a first-attempt success and
`C k² u J(k)` after restarts with `u` designated pairs, where `J(k) = rounds_J k = O(log(2k))`. -/
def divCost (C k : ℕ) (res : DivResult n k) : ℕ :=
  match res.kind with
  | .first => C * k ^ 2 * (res.s + 1) * Section2.rounds_J k
  | .restart u => C * k ^ 2 * u * Section2.rounds_J k

end Division

/-- **A division (Section 2)**, packaged for Section 5. For a valid plan on a group of `k`
buyers, `run` uses at most `divCost` queries on the paths that end in each result (within the
uniform budget `C_div_q k³ J(k)`), at most `C_div_a (k + bB + lB + L + 1)^d_div` operations,
where `L` is the number of intervals of the cells of the plan, and its result satisfies
`DivPost`. -/
structure DivisionRunner where
  C_div_q : ℕ
  C_div_a : ℕ
  d_div : ℕ
  C_div_seg : ℕ
  run : ∀ {n k c : ℕ}, GroupData n k → Section4.DivPlanInput n k c → ProgM n (DivResult n k)
  spec : ∀ {n k c : ℕ} (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k)
    (plan : Section4.DivPlanInput n k c) (bB lB : ℕ),
    DivIn V regs d bB lB → PlanOK V regs d plan →
    Section2.ProgSpecR (run d plan) V regs (C_div_q * k ^ 3 * Section2.rounds_J k)
      (divCost C_div_q k)
      (C_div_a * (k + bB + lB + (∑ x, (plan.cells x).length) + 1) ^ d_div)
      (fun res regs' =>
        DivPost V regs regs' d plan lB (∑ x, (plan.cells x).length) (C_div_seg * (k + 1) ^ 5) res)

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

/-! ## The program of Section 5 -/

/-- A group to be solved: its size, its data, and possibly a prescribed division plan. -/
structure Job (n : ℕ) where
  k : ℕ
  d : GroupData n k
  pres : Option (Section4.DivPlanInput n k 1)

/-- The output of a solved group: the bundle of every buyer of the group (`[]` for the others). -/
abbrev Out (n : ℕ) := Fin n → List RegInterval

/-- No bundles. -/
def nilOut : Out n := fun _ => []

/-- The outputs of two groups with disjoint buyers, joined. -/
def joinOut (o₁ o₂ : Out n) : Out n := fun x => o₁ x ++ o₂ x

section Finish

variable {k : ℕ}

open Classical in
/-- The bundles of a finished group: buyer `buyer a` takes the chart of her label `M a`. -/
noncomputable def outOf (d : GroupData n k) (L : Fin k → Chart n) : Out n :=
  fun x => if h : ∃ a, d.buyer a = x then chartSegs (L (d.M h.choose)) else []

/-- Label `b₀` takes the whole bank. -/
def giveLabels (d : GroupData n k) (b₀ : Fin k) : Fin k → Chart n :=
  fun b => if b = b₀ then d.labCh b ++ d.bank else d.labCh b

/-- A group finishes by giving its bank to the label of its first buyer. -/
noncomputable def finishOut (d : GroupData n k) (hk : k ≠ 0) : Out n :=
  outOf d (giveLabels d (d.M ⟨0, Nat.pos_of_ne_zero hk⟩))

end Finish

/-- The job of a child of a division of the group `d`. -/
def childJob {k : ℕ} (d : GroupData n k) (ch : DivChild n k) : Job n :=
  ⟨ch.k', ch.data d, ch.pres⟩

/-- Solve the jobs one after the other with `rec`, and join their outputs. -/
noncomputable def jobsM (rec : Job n → ProgM n (Out n)) : List (Job n) → ProgM n (Out n)
  | [] => pure nilOut
  | j :: js => do
    let o₁ ← rec j
    let o₂ ← jobsM rec js
    pure (joinOut o₁ o₂)

/-- Divide the group `d` with `plan` and solve the children with `rec`. -/
noncomputable def divideM (divR : DivisionRunner) (rec : Job n → ProgM n (Out n)) {k c : ℕ}
    (d : GroupData n k) (plan : Section4.DivPlanInput n k c) : ProgM n (Out n) := do
  let res ← divR.run d plan
  jobsM rec (res.children.map (childJob d))

/-- The group after the grants of a stage that ends in a split: the new labels and bank, and the
matching of the plan. -/
def splitData {k c : ℕ} (d : GroupData n k) (L : Fin k → Chart n) (U : Chart n)
    (plan : Section4.DivPlanInput n k c) : GroupData n k :=
  ⟨d.buyer, d.lab, L, U, d.G, plan.M⟩

/-- The group after a retirement. -/
def retiredData {k : ℕ} (d : GroupData n k) (L : Fin k → Chart n) (U : Chart n)
    (G : Finset (Fin k × Fin k)) (M : Equiv.Perm (Fin k)) : GroupData n k :=
  ⟨d.buyer, d.lab, L, U, G, M⟩

/-! ### The matching of a finished group -/

/-- All triples `(a, b, b')` of buyers and labels of a group of `k` buyers. -/
noncomputable def favTriples (k : ℕ) : List (Fin k × Fin k × Fin k) := Finset.univ.toList

/-- Whether buyer `a` values label `b'` more than label `b`, for `x = (a, b, b')`. We read both
values off the recorded readings of the charts `L`. -/
noncomputable def beatsM {k : ℕ} (d : GroupData n k) (L : Fin k → Chart n)
    (x : Fin k × Fin k × Fin k) : ProgM n Bool := do
  let v ← Section1.totalChartValM (L x.2.1) (d.buyer x.1)
  let w ← Section1.totalChartValM (L x.2.2) (d.buyer x.1)
  emitLt v w

/-- The open edges `(a, b)` for which buyer `a` values another open label more than `b`. -/
noncomputable def beatenM {k : ℕ} (d : GroupData n k) (L : Fin k → Chart n) :
    ProgM n (Finset (Fin k × Fin k)) :=
  (favTriples k).foldlM (fun acc x => do
    let c ← beatsM d L x
    pure (if c = true ∧ (x.1, x.2.1) ∈ d.G ∧ (x.1, x.2.2) ∈ d.G then insert (x.1, x.2.1) acc
      else acc)) ∅

open Classical in
/-- A matching inside the edges `F` if there is one, and `M₀` otherwise. -/
noncomputable def pickM {k : ℕ} (F : Finset (Fin k × Fin k)) (M₀ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k) :=
  if h : ∃ M : Equiv.Perm (Fin k), ∀ a, (a, M a) ∈ F then h.choose else M₀

/-- **The matching of a finished group.** A finished stage may leave every buyer an open favorite
under a matching other than `d.M`, and it does not tell us which one. So we keep the open edges
`(a, b)` whose label `b` is a favorite of buyer `a` among her open labels, by comparing recorded
values without any query, and we pick a matching inside these edges. -/
noncomputable def favMatchingM {k : ℕ} (d : GroupData n k) (L : Fin k → Chart n) :
    ProgM n (Equiv.Perm (Fin k)) := do
  let bad ← beatenM d L
  pure (pickM (d.G \ bad) d.M)

/-- **The life of a group without a prescribed plan** (lines 806–815), with `fuel` retirements
left. A sole buyer takes her label and the bank. Otherwise the first buyer reads the bank. If she
is null on it, the whole group is null (an invariant), and the group finishes by giving the bank
to her label. Otherwise all buyers are positive, and we run an ordinary stage: the group finishes
with a matching that gives every buyer an open favorite (`favMatchingM`), retires and continues,
or divides with the plan of the stage. -/
noncomputable def groupLoopM (runner : OrdinaryStageRunner) (divR : DivisionRunner)
    (rec : Job n → ProgM n (Out n)) : ℕ → (k : ℕ) → GroupData n k → ProgM n (Out n)
  | fuel, k, d =>
    if hk0 : k = 0 then pure nilOut
    else if k = 1 then pure (finishOut d hk0)
    else do
      let tot ← Section1.totalChartValM d.bank (d.buyer ⟨0, Nat.pos_of_ne_zero hk0⟩)
      let z ← emitConst 0
      let b ← emitLt z tot
      if b then
        match fuel with
        | 0 => pure nilOut
        | f + 1 => do
          let out ← runner.run d
          match out with
          | .terminalDone L => do
            let M ← favMatchingM d L
            pure (outOf { d with M := M } L)
          | .retired L U G M => groupLoopM runner divR rec f k (retiredData d L U G M)
          | .split L U _ plan => divideM divR rec (splitData d L U plan) plan
      else pure (finishOut d hk0)

/-- **Solving a group** (lines 806–815), with `depth` levels of divisions left and `F`
retirements per group. A prescribed division is applied immediately. -/
noncomputable def solveM (runner : OrdinaryStageRunner) (divR : DivisionRunner) (F : ℕ) :
    ℕ → Job n → ProgM n (Out n)
  | 0, _ => pure nilOut
  | depth + 1, j =>
    match j.pres with
    | some plan => divideM divR (solveM runner divR F depth) j.d plan
    | none => groupLoopM runner divR (solveM runner divR F depth) F j.k j.d

/-! ### Initialization (lines 805–807) -/

/-- The positive-total buyers, read off the comparisons `0 < v_i([0, 1])`. -/
def posSetOf (flags : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun i => flags i = true

/-- The whole cake as a chart, with the readings `vals`. -/
def cakeChartOf (z one : Reg) (vals : Fin n → Reg) : Chart n :=
  Section1.cakeChart z one vals

/-- The initial group of the positive-total buyers `S`: empty labels, the whole cake as bank,
the complete open graph and the identity matching. -/
def rootData (S : Finset (Fin n)) (U : Chart n) : GroupData n S.card where
  buyer := (S.orderEmbOfFin rfl).toEmbedding
  lab := (S.orderEmbOfFin rfl).toEmbedding
  labCh := fun _ => []
  bank := U
  G := Finset.univ
  M := Equiv.refl _

/-- The allocation when all totals are zero: buyer `0` takes the whole cake. -/
def zeroOut (z one : Reg) : Out n := fun x => if x.val = 0 then [⟨.Icc, z, one⟩] else []

/-- **The protocol** (lines 805–815). Every buyer evaluates the cake once. Zero-total buyers get
empty shares. If all totals are zero, buyer `0` takes the whole cake. Otherwise the
positive-total buyers form one group with the whole cake as bank, and we solve it. -/
noncomputable def protocolM (runner : OrdinaryStageRunner) (divR : DivisionRunner) (F : ℕ) :
    ProgM n (Out n) := do
  let z ← emitConst 0
  let one ← emitConst 1
  let vals ← ofFnM n fun i => emitEval i z one
  let flags ← ofFnM n fun i => emitLt z (vals i)
  let S := posSetOf flags
  if S.card = 0 then pure (zeroOut z one)
  else solveM runner divR F n ⟨S.card, rootData S (cakeChartOf z one vals), none⟩

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

/-! ## Board steps of a physical group -/

section Steps

variable {k : ℕ} {V : Fin n → CakeValuation}

open Classical in
/-- The board bundles after the labels of the group `d` receive the charts `L`. -/
noncomputable def newBundle (B : GlobalBoard n) (d : GroupData n k) (regs : List ℝ)
    (L : Fin k → Chart n) : Fin n → Set ℝ :=
  fun ℓ => if h : ∃ b, d.lab b = ℓ then chartSet regs (L h.choose) else B.bundle ℓ

lemma newBundle_lab (B : GlobalBoard n) (d : GroupData n k) (regs : List ℝ) (L : Fin k → Chart n)
    (b : Fin k) : newBundle B d regs L (d.lab b) = chartSet regs (L b) := by
  have h : ∃ b', d.lab b' = d.lab b := ⟨b, rfl⟩
  simp only [newBundle, h, dite_true]
  rw [d.lab.injective h.choose_spec]

lemma newBundle_out (B : GlobalBoard n) (d : GroupData n k) (regs : List ℝ) (L : Fin k → Chart n)
    {ℓ : Fin n} (h : ∀ b, d.lab b ≠ ℓ) : newBundle B d regs L ℓ = B.bundle ℓ := by
  have h' : ¬ ∃ b, d.lab b = ℓ := fun ⟨b, hb⟩ => h b hb
  simp only [newBundle, h', dite_false]

/-- The open-favorite condition on the board, from the physical one. -/
lemma openFavorites_gs {d : GroupData n k} {S : Set ℝ} {bundle : Fin n → Set ℝ}
    (h : ∀ a b, (a, b) ∈ d.G → (V (d.buyer a)).val (bundle (d.lab b)) ≤
      (V (d.buyer a)).val (bundle (d.lab (d.M a)))) :
    (d.gs S).OpenFavorites (profOf V) bundle := by
  intro i hi ℓ _ hopen
  obtain ⟨a, b, hab, rfl, rfl⟩ := hopen
  rw [GroupData.gs_matching]
  exact h a b hab

/-- **A step inside one physical group.** The group `d`, placed on the board, is replaced by the
board group `g'` with the same buyers and labels. Its labels receive the charts `L` (read in
`regs'`), and `U` is the new bank. -/
theorem phys_step {d : GroupData n k} {B : GlobalBoard n} {pre post : List (GroupState n)}
    {regs regs' : List ℝ} (hB : B.Valid (profOf V)) (hW : WitnessInvariant (profOf V) B)
    (hpl : Placed B pre post regs d)
    (L : Fin k → Chart n) (U : Set ℝ) {g' : GroupState n}
    (hbuy : g'.buyers = Finset.univ.map d.buyer) (hlab : g'.labels = Finset.univ.map d.lab)
    (hv : g'.Valid) (hbank : g'.bank = U)
    (hLm : ∀ b, MeasurableSet (chartSet regs' (L b)))
    (hge : ∀ b, chartSet regs (d.labCh b) ⊆ chartSet regs' (L b))
    (hle : ∀ b, chartSet regs' (L b) ⊆ chartSet regs (d.labCh b) ∪ chartSet regs d.bank)
    (hdisj : ∀ b b', b ≠ b' → Disjoint (chartSet regs' (L b)) (chartSet regs' (L b')))
    (hLU : ∀ b, Disjoint U (chartSet regs' (L b)))
    (hU : U ⊆ chartSet regs d.bank)
    (hcover : chartSet regs d.bank ⊆ (⋃ b, chartSet regs' (L b)) ∪ U)
    (hterm : g'.TerminalOK (profOf V) (newBundle B d regs' L))
    (hclosed : ∀ a b, (a, b) ∈ d.G → ¬ g'.openEdge (d.buyer a) (d.lab b) →
      (V (d.buyer a)).val (chartSet regs' (L b)) + (V (d.buyer a)).val U ≤
        (V (d.buyer a)).val (newBundle B d regs' L (g'.matching (d.buyer a)))) :
    (B.replace pre post [g'] (newBundle B d regs' L)).Valid (profOf V) ∧
      WitnessInvariant (profOf V) (B.replace pre post [g'] (newBundle B d regs' L)) := by
  set g := d.gs (chartSet regs d.bank) with hg
  have hgmem : g ∈ B.groups := by
    rw [hpl.split]; exact List.mem_append_right _ List.mem_cons_self
  refine Board.single_valid hB hW hpl.split (Board.replaceOK_single hB hgmem hv ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ hterm ?_)
  · rw [hbuy]; rfl
  · rw [hlab]; rfl
  · intro ℓ hℓ
    refine newBundle_out B d regs' L fun b hb => hℓ ?_
    rw [← hb]; exact GroupData.lab_mem_gs _ b
  · intro ℓ hℓ
    obtain ⟨b, rfl⟩ := GroupData.mem_gs_labels.1 hℓ
    rw [newBundle_lab, hpl.bundle]
    exact hge b
  · intro ℓ hℓ
    obtain ⟨b, rfl⟩ := GroupData.mem_gs_labels.1 hℓ
    rw [newBundle_lab, hpl.bundle]
    exact hle b
  · intro ℓ hℓ
    obtain ⟨b, rfl⟩ := GroupData.mem_gs_labels.1 hℓ
    rw [newBundle_lab]
    exact hLm b
  · intro ℓ hℓ ℓ' hℓ' hne
    obtain ⟨b, rfl⟩ := GroupData.mem_gs_labels.1 hℓ
    obtain ⟨b', rfl⟩ := GroupData.mem_gs_labels.1 hℓ'
    rw [newBundle_lab, newBundle_lab]
    exact hdisj b b' fun h => hne (by rw [h])
  · rw [hbank]; exact hU
  · intro ℓ hℓ
    obtain ⟨b, rfl⟩ := GroupData.mem_gs_labels.1 hℓ
    rw [hbank, newBundle_lab]
    exact hLU b
  · rw [hbank]
    intro x hx
    rcases hcover hx with hx | hx
    · obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hx
      refine Or.inl (Set.mem_iUnion₂.2 ⟨d.lab b, GroupData.lab_mem_gs _ b, ?_⟩)
      rw [newBundle_lab]; exact hb
    · exact Or.inr hx
  · intro i hi ℓ hℓ hopen hno
    obtain ⟨a, b, hab, rfl, rfl⟩ := hopen
    have := hclosed a b hab hno
    rw [hbank]
    simpa [newBundle_lab] using this

/-- The finished group: the same buyers, labels, edges and matching, an empty bank, terminal. -/
noncomputable def finGS (d : GroupData n k) : GroupState n :=
  { d.gs ∅ with isTerminal := true }

lemma finGS_valid {d : GroupData n k} (hk : 1 ≤ k) (hM : ∀ a, (a, d.M a) ∈ d.G) :
    (finGS d).Valid := by
  have h := d.gs_valid hk hM (S := ∅) MeasurableSet.empty
  exact ⟨h.nonempty, h.edge_mem, h.bijOn, h.match_open, h.bank_meas⟩

/-- A group finishes when its labels take the charts `L` that cover the bank, and every buyer
holds an open favorite under an open matching `M`. The finished group keeps the buyers, labels and
edges of `d`, and it takes the matching `M`. -/
theorem finish_board {d : GroupData n k} {B : GlobalBoard n} {pre post : List (GroupState n)}
    {regs regs' : List ℝ} (hB : B.Valid (profOf V)) (hW : WitnessInvariant (profOf V) B)
    (hpl : Placed B pre post regs d) (hok : GroupOK V regs d) (L : Fin k → Chart n)
    (hLm : ∀ b, MeasurableSet (chartSet regs' (L b)))
    (hge : ∀ b, chartSet regs (d.labCh b) ⊆ chartSet regs' (L b))
    (hle : ∀ b, chartSet regs' (L b) ⊆ chartSet regs (d.labCh b) ∪ chartSet regs d.bank)
    (hdisj : ∀ b b', b ≠ b' → Disjoint (chartSet regs' (L b)) (chartSet regs' (L b')))
    (hcover : chartSet regs d.bank ⊆ ⋃ b, chartSet regs' (L b))
    (M : Equiv.Perm (Fin k)) (hM : ∀ a, (a, M a) ∈ d.G)
    (hfav : ∀ a b, (a, b) ∈ d.G → (V (d.buyer a)).val (chartSet regs' (L b)) ≤
      (V (d.buyer a)).val (chartSet regs' (L (M a)))) :
    (B.replace pre post [finGS { d with M := M }] (newBundle B d regs' L)).Valid (profOf V) ∧
      WitnessInvariant (profOf V)
        (B.replace pre post [finGS { d with M := M }] (newBundle B d regs' L)) := by
  refine phys_step hB hW hpl L ∅ rfl rfl (finGS_valid (d := { d with M := M }) hok.one_le hM) rfl
    hLm hge hle hdisj (fun _ => Set.empty_disjoint _) (Set.empty_subset _) (by simpa using hcover)
    (fun _ => ⟨rfl, ?_⟩) ?_
  · show (({ d with M := M } : GroupData n k).gs ∅).OpenFavorites (profOf V)
      (newBundle B d regs' L)
    refine openFavorites_gs fun a b hab => ?_
    rw [newBundle_lab B d regs' L b, newBundle_lab B d regs' L (M a)]
    exact hfav a b hab
  · intro a b hab hno
    exact absurd ((GroupData.gs_openEdge (d := { d with M := M }) (S := ∅)).2 hab) hno

end Steps

/-! ## Facts about the outputs -/

section Outputs

variable {k : ℕ}

lemma outOf_buyer (d : GroupData n k) (L : Fin k → Chart n) (a : Fin k) :
    outOf d L (d.buyer a) = chartSegs (L (d.M a)) := by
  have h : ∃ a', d.buyer a' = d.buyer a := ⟨a, rfl⟩
  simp only [outOf, h, dite_true]
  rw [d.buyer.injective h.choose_spec]

lemma outOf_out (d : GroupData n k) (L : Fin k → Chart n) {x : Fin n} (h : ∀ a, d.buyer a ≠ x) :
    outOf d L x = [] := by
  have h' : ¬ ∃ a, d.buyer a = x := fun ⟨a, ha⟩ => h a ha
  simp only [outOf, h', dite_false]

lemma outOf_valid {V : Fin n → CakeValuation} {B : Finset (Fin n)} {regs : List ℝ}
    (d : GroupData n k) (L : Fin k → Chart n) (hL : ∀ b, ChartValid regs V B (L b)) (x : Fin n) :
    ∀ I ∈ outOf d L x, ValidRegInterval regs I := by
  by_cases h : ∃ a, d.buyer a = x
  · obtain ⟨a, rfl⟩ := h
    rw [outOf_buyer]
    intro I hI
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hI
    exact ((hL _).seg_valid s hs).valid
  · rw [outOf_out d L fun a ha => h ⟨a, ha⟩]
    simp

lemma joinOut_apply (o₁ o₂ : Out n) (x : Fin n) : joinOut o₁ o₂ x = o₁ x ++ o₂ x := rfl

lemma evalBundle_joinOut (regs : List ℝ) (o₁ o₂ : Out n) (x : Fin n) :
    evalBundle regs (joinOut o₁ o₂ x) = evalBundle regs (o₁ x) ∪ evalBundle regs (o₂ x) :=
  Section4.evalBundle_append regs _ _

end Outputs

/-! ## The matching of a finished group -/

section FavMatching

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma favTriples_length (k : ℕ) : (favTriples k).length = k ^ 3 := by
  simp only [favTriples, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  ring

lemma mem_favTriples (x : Fin k × Fin k × Fin k) : x ∈ favTriples k := by
  simp [favTriples]

/-- For `x = (a, b, b')`, buyer `a` holds open edges to `b` and `b'` and values `b'` more. -/
def Beats (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k) (L : Fin k → Chart n)
    (x : Fin k × Fin k × Fin k) : Prop :=
  (x.1, x.2.1) ∈ d.G ∧ (x.1, x.2.2) ∈ d.G ∧ d.vc V regs x.1 (L x.2.1) < d.vc V regs x.1 (L x.2.2)

/-- `beatsM` uses no query and at most `2 lenB + 3` operations, and it compares the values of
buyer `a` for `b` and `b'`. -/
theorem beatsM_spec {d : GroupData n k} {L : Fin k → Chart n} {regs₀ regs : List ℝ}
    (hL : ∀ b, ChartValid regs₀ V d.readers (L b)) (hp : regs₀ <+: regs) {lenB : ℕ}
    (hlen : ∀ b, (L b).length ≤ lenB) (x : Fin k × Fin k × Fin k) :
    ProgSpec (beatsM d L x) V regs 0 (2 * lenB + 3) fun c _ =>
      (c = true ↔ d.vc V regs₀ x.1 (L x.2.1) < d.vc V regs₀ x.1 (L x.2.2)) := by
  have h1 := hlen x.2.1
  have h2 := hlen x.2.2
  refine ProgSpec.bind_sub (Section1.totalChartValM_spec ((hL x.2.1).of_isPrefix hp)
    (d.buyer_mem_readers x.1)) (Nat.zero_le _) (by omega) fun v regs₁ hp₁ hv => ?_
  refine ProgSpec.bind_sub (Section1.totalChartValM_spec ((hL x.2.2).of_isPrefix (hp.trans hp₁))
    (d.buyer_mem_readers x.1)) (Nat.zero_le _) (by omega) fun w regs₂ hp₂ hw => ?_
  refine (emitLt_spec (lt_length_of_isPrefix hp₂ hv.1) hw.1).mono (Nat.zero_le _) (by omega)
    fun c regs₃ _ hc => ?_
  obtain ⟨-, hct, -⟩ := hc
  unfold GroupData.vc
  rw [hct, evalReg_of_isPrefix hp₂ hv.1, hv.2, hw.2, (hL x.2.1).chartSet_of_isPrefix hp,
    (hL x.2.2).chartSet_of_isPrefix (hp.trans hp₁)]

/-- `beatenM` uses no query and at most `k³ (2 lenB + 3)` operations. It returns the open edges
`(a, b)` for which buyer `a` values another open label more than `b`. -/
theorem beatenM_spec {d : GroupData n k} {L : Fin k → Chart n} {regs : List ℝ}
    (hL : ∀ b, ChartValid regs V d.readers (L b)) {lenB : ℕ} (hlen : ∀ b, (L b).length ≤ lenB) :
    ProgSpec (beatenM d L) V regs 0 (k ^ 3 * (2 * lenB + 3)) fun bad _ =>
      ∀ a b, (a, b) ∈ bad ↔ (a, b) ∈ d.G ∧ ∃ b', (a, b') ∈ d.G ∧
        d.vc V regs a (L b) < d.vc V regs a (L b') := by
  unfold beatenM
  refine (ProgSpec.foldlM (fun i acc _ => ∀ p, p ∈ acc ↔
      ∃ x ∈ (favTriples k).take i, Beats V regs d L x ∧ (x.1, x.2.1) = p) 0 (2 * lenB + 3)
      (by simp) ?_).mono (by simp) (by rw [favTriples_length]) ?_
  · intro i hi acc regsCur hp hinv
    refine ProgSpec.bind_sub (beatsM_spec hL hp hlen _) le_rfl le_rfl
      fun c regs₁ _ hc => ProgSpec.pure_le ?_
    set x₀ := (favTriples k)[i]
    have hB : Beats V regs d L x₀ ↔ c = true ∧ (x₀.1, x₀.2.1) ∈ d.G ∧ (x₀.1, x₀.2.2) ∈ d.G := by
      rw [hc]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨h1, h2, h3⟩⟩
    have htake : ∀ q, (∃ x ∈ (favTriples k).take (i + 1), Beats V regs d L x ∧ (x.1, x.2.1) = q) ↔
        (∃ x ∈ (favTriples k).take i, Beats V regs d L x ∧ (x.1, x.2.1) = q) ∨
          (Beats V regs d L x₀ ∧ (x₀.1, x₀.2.1) = q) := by
      intro q
      rw [List.take_add_one, List.getElem?_eq_getElem hi]
      simp only [Option.toList_some, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨x, hx | rfl, hb⟩
        · exact Or.inl ⟨x, hx, hb⟩
        · exact Or.inr hb
      · rintro (⟨x, hx, hb⟩ | hb)
        · exact ⟨x, Or.inl hx, hb⟩
        · exact ⟨x₀, Or.inr rfl, hb⟩
    intro q
    rw [htake, ← hinv q]
    split_ifs with hcond
    · have hb := hB.2 hcond
      rw [Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inr ⟨hb, h.symm⟩
        · exact Or.inl h
      · rintro (h | ⟨-, h⟩)
        · exact Or.inr h
        · exact Or.inl h.symm
    · have hnb : ¬ Beats V regs d L x₀ := fun h => hcond (hB.1 h)
      simp [hnb]
  · intro bad regs' _ hbad a b
    rw [hbad, List.take_length]
    constructor
    · rintro ⟨⟨a', b', b''⟩, -, ⟨h1, h2, h3⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨h1, b'', h2, h3⟩
    · rintro ⟨h1, b', h2, h3⟩
      exact ⟨(a, b, b'), mem_favTriples _, ⟨h1, h2, h3⟩, rfl⟩

/-- **The matching of a finished group.** If some open matching gives every buyer an open
favorite, then `favMatchingM` returns such a matching, with no query and at most
`k³ (2 lenB + 3)` operations. -/
theorem favMatchingM_spec {d : GroupData n k} {L : Fin k → Chart n} {regs : List ℝ}
    (hL : ∀ b, ChartValid regs V d.readers (L b)) {lenB : ℕ} (hlen : ∀ b, (L b).length ≤ lenB)
    (hex : ∃ M : Equiv.Perm (Fin k), (∀ a, (a, M a) ∈ d.G) ∧
      ∀ a b, (a, b) ∈ d.G → d.vc V regs a (L b) ≤ d.vc V regs a (L (M a))) :
    ProgSpec (favMatchingM d L) V regs 0 (k ^ 3 * (2 * lenB + 3)) fun M _ =>
      (∀ a, (a, M a) ∈ d.G) ∧
        ∀ a b, (a, b) ∈ d.G → d.vc V regs a (L b) ≤ d.vc V regs a (L (M a)) := by
  unfold favMatchingM
  refine ProgSpec.bind_sub (beatenM_spec hL hlen) le_rfl le_rfl
    fun bad _ _ hbad => ProgSpec.pure_le ?_
  -- the matching of the stage lies inside the favorite edges
  obtain ⟨M₀, hM₀, hfav₀⟩ := hex
  have hex' : ∃ M : Equiv.Perm (Fin k), ∀ a, (a, M a) ∈ d.G \ bad :=
    ⟨M₀, fun a => Finset.mem_sdiff.2 ⟨hM₀ a, fun h => by
      obtain ⟨-, b', hb', hlt⟩ := (hbad a (M₀ a)).1 h
      exact absurd (hfav₀ a b' hb') (not_le.2 hlt)⟩⟩
  -- so we pick a matching inside them, and every buyer holds an open favorite
  unfold pickM
  rw [dite_eq_left hex']
  have hM := hex'.choose_spec
  refine ⟨fun a => (Finset.mem_sdiff.1 (hM a)).1, fun a b hab => ?_⟩
  have h := Finset.mem_sdiff.1 (hM a)
  by_contra hlt
  exact h.2 ((hbad a _).2 ⟨h.1, b, hab, not_le.1 hlt⟩)

end FavMatching

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

/-- A symmetric relation that holds pairwise along a list holds for any two distinct members. -/
theorem pw_of_mem {α : Type*} {R : α → α → Prop} (hsymm : ∀ a b, R a b → R b a) {l : List α}
    (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha]; exact h.1 _ hb
    · rw [hb]; exact hsymm _ _ (h.1 _ ha)
    · exact ih h.2 ha hb

/-! ## The division on the board -/

section DivideBoard

variable {k c : ℕ} {V : Fin n → CakeValuation}

/-- The board group of a child. -/
noncomputable def childGS (d : GroupData n k) (regs : List ℝ) (ch : DivChild n k) :
    GroupState n :=
  (ch.data d).gs (chartSet regs ch.bank)

lemma childData_buyer (d : GroupData n k) (ch : DivChild n k) (a : Fin ch.k') :
    (ch.data d).buyer a = d.buyer (ch.eB a) := rfl

lemma childData_lab (d : GroupData n k) (ch : DivChild n k) (b : Fin ch.k') :
    (ch.data d).lab b = d.lab (ch.eL b) := rfl

lemma mem_childData_G (d : GroupData n k) (ch : DivChild n k) (a b : Fin ch.k') :
    (a, b) ∈ (ch.data d).G ↔ (ch.eB a, ch.eL b) ∈ d.G := by
  simp [DivChild.data]

/-- The cake that the label `ℓ` of the parent gains at a division. -/
noncomputable def divGrant (B : GlobalBoard n) (d : GroupData n k) (regs' : List ℝ)
    (res : DivResult n k) (ℓ : Fin n) : Set ℝ :=
  ⋃ ch ∈ res.children, ⋃ b, ⋃ (_ : d.lab (ch.eL b) = ℓ), chartSet regs' (ch.labCh b) \ B.bundle ℓ

variable {regs regs' : List ℝ} {d : GroupData n k} {plan : Section4.DivPlanInput n k c}
  {lB L Δ : ℕ} {res : DivResult n k}

/-- Two children that share a parent label are the same child. -/
lemma DivPost.child_eq_of_lab (hp : DivPost V regs regs' d plan lB L Δ res)
    {ch ch' : DivChild n k} (hch : ch ∈ res.children) (hch' : ch' ∈ res.children)
    {b : Fin ch.k'} {b' : Fin ch'.k'} (h : ch.eL b = ch'.eL b') : ch = ch' := by
  by_contra hne
  exact pw_of_mem (R := fun ch ch' : DivChild n k => ∀ b b', ch.eL b ≠ ch'.eL b')
    (fun _ _ h b b' e => h b' b e.symm) hp.lab_pw hch hch' hne b b' h

lemma DivPost.child_eq_of_buyer (hp : DivPost V regs regs' d plan lB L Δ res)
    {ch ch' : DivChild n k} (hch : ch ∈ res.children) (hch' : ch' ∈ res.children)
    {a : Fin ch.k'} {a' : Fin ch'.k'} (h : ch.eB a = ch'.eB a') : ch = ch' := by
  by_contra hne
  exact pw_of_mem (R := fun ch ch' : DivChild n k => ∀ a a', ch.eB a ≠ ch'.eB a')
    (fun _ _ h a a' e => h a' a e.symm) hp.buyer_pw hch hch' hne a a' h

lemma divGrant_lab (hp : DivPost V regs regs' d plan lB L Δ res) {B : GlobalBoard n}
    {ch : DivChild n k} (hch : ch ∈ res.children) (b : Fin ch.k') :
    divGrant B d regs' res (d.lab (ch.eL b)) =
      chartSet regs' (ch.labCh b) \ B.bundle (d.lab (ch.eL b)) := by
  apply Set.Subset.antisymm
  · intro x hx
    simp only [divGrant, Set.mem_iUnion] at hx
    obtain ⟨ch', hch', b', hb', hx⟩ := hx
    have he : ch'.eL b' = ch.eL b := d.lab.injective hb'
    obtain rfl := hp.child_eq_of_lab hch' hch he
    obtain rfl := ch'.eL.injective he
    exact hx
  · intro x hx
    simp only [divGrant, Set.mem_iUnion]
    exact ⟨ch, hch, b, rfl, hx⟩

lemma divGrant_out {B : GlobalBoard n} {ℓ : Fin n}
    (h : ∀ ch ∈ res.children, ∀ b, d.lab (ch.eL b) ≠ ℓ) : divGrant B d regs' res ℓ = ∅ := by
  ext x
  simp only [divGrant, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ch, hch, b, hb, -⟩
  exact h ch hch b hb

/-- The board bundle of a child label after the division. -/
theorem grantBundle_child (hp : DivPost V regs regs' d plan lB L Δ res) {B : GlobalBoard n}
    (hbund : ∀ b, B.bundle (d.lab b) = chartSet regs (d.labCh b)) {S : Set ℝ}
    {ch : DivChild n k} (hch : ch ∈ res.children) (b : Fin ch.k') :
    Section1.grantBundle B.bundle (d.gs S).labels (divGrant B d regs' res) (d.lab (ch.eL b)) =
      chartSet regs' (ch.labCh b) := by
  rw [Section1.grantBundle_of_mem (GroupData.lab_mem_gs S _), divGrant_lab hp hch,
    Set.union_sdiff_self, hbund]
  exact Set.union_eq_right.2 (hp.lab_ge ch hch b)

/-- **The division on the board.** A division with the guarantees `DivPost` replaces the group
by its children and preserves the board invariants and witness domination. -/
theorem divide_board {B : GlobalBoard n} {pre post : List (GroupState n)} {bB : ℕ}
    (hB : B.Valid (profOf V)) (hW : WitnessInvariant (profOf V) B)
    (hpl : Placed B pre post regs d) (hin : DivIn V regs d bB lB)
    (hp : DivPost V regs regs' d plan lB L Δ res) :
    (B.replace pre post (res.children.map (childGS d regs'))
        (Section1.grantBundle B.bundle (d.gs (chartSet regs d.bank)).labels
          (divGrant B d regs' res))).Valid (profOf V) ∧
      WitnessInvariant (profOf V) (B.replace pre post (res.children.map (childGS d regs'))
        (Section1.grantBundle B.bundle (d.gs (chartSet regs d.bank)).labels
          (divGrant B d regs' res))) := by
  set g := d.gs (chartSet regs d.bank) with hg
  have hbank_meas : MeasurableSet (chartSet regs d.bank) := hin.bank_valid.measurableSet
  have hlab_meas : ∀ ch ∈ res.children, ∀ b, MeasurableSet (chartSet regs' (ch.labCh b)) :=
    fun ch hch b => (hp.lab_valid ch hch b).measurableSet
  -- the old bundle of a parent label lies outside the bank
  have hold : ∀ b, B.bundle (d.lab b) = chartSet regs (d.labCh b) := hpl.bundle
  refine GlobalBoard.divide_valid hB hW hpl.split ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- valid
    intro c hc
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hc
    exact (ch.data d).gs_valid (hp.one_le ch hch)
      (fun a => (mem_childData_G d ch a _).2 (hp.M_open ch hch a))
      (hp.bank_valid ch hch).measurableSet
  · -- edge_iff
    intro c hc i ℓ
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hc
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨⟨ch.eB a, ch.eL b, (mem_childData_G d ch a b).1 hab, rfl, rfl⟩,
        GroupData.buyer_mem_gs _ a, GroupData.lab_mem_gs _ b⟩
    · rintro ⟨⟨a₀, b₀, hab, rfl, rfl⟩, hi, hℓ⟩
      obtain ⟨a, ha⟩ := GroupData.mem_gs_buyers.1 hi
      obtain ⟨b, hb⟩ := GroupData.mem_gs_labels.1 hℓ
      have ha' : ch.eB a = a₀ := d.buyer.injective ha
      have hb' : ch.eL b = b₀ := d.lab.injective hb
      refine ⟨a, b, (mem_childData_G d ch a b).2 (by rw [ha', hb']; exact hab), ha, hb⟩
  · -- buyers_pw
    refine (List.pairwise_map).2 (hp.buyer_pw.imp fun {ch ch'} h => ?_)
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨a, rfl⟩ := GroupData.mem_gs_buyers.1 hi
    obtain ⟨a', ha'⟩ := GroupData.mem_gs_buyers.1 hi'
    exact h a a' (d.buyer.injective ha').symm
  · -- labels_pw
    refine (List.pairwise_map).2 (hp.lab_pw.imp fun {ch ch'} h => ?_)
    rw [Finset.disjoint_left]
    intro ℓ hℓ hℓ'
    obtain ⟨b, rfl⟩ := GroupData.mem_gs_labels.1 hℓ
    obtain ⟨b', hb'⟩ := GroupData.mem_gs_labels.1 hℓ'
    exact h b b' (d.lab.injective hb').symm
  · -- bank_pw
    exact (List.pairwise_map).2 hp.bank_pw
  · -- buyers_iff
    intro i
    constructor
    · intro hi
      obtain ⟨a, rfl⟩ := GroupData.mem_gs_buyers.1 hi
      obtain ⟨ch, hch, a', ha'⟩ := hp.buyer_cover a
      exact ⟨childGS d regs' ch, List.mem_map.2 ⟨ch, hch, rfl⟩,
        GroupData.mem_gs_buyers.2 ⟨a', by rw [childData_buyer, ha']⟩⟩
    · rintro ⟨c, hc, hi⟩
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hc
      obtain ⟨a, rfl⟩ := GroupData.mem_gs_buyers.1 hi
      exact GroupData.buyer_mem_gs _ _
  · -- labels_iff
    intro ℓ
    constructor
    · intro hℓ
      obtain ⟨b, rfl⟩ := GroupData.mem_gs_labels.1 hℓ
      obtain ⟨ch, hch, b', hb'⟩ := hp.lab_cover b
      exact ⟨childGS d regs' ch, List.mem_map.2 ⟨ch, hch, rfl⟩,
        GroupData.mem_gs_labels.2 ⟨b', by rw [childData_lab, hb']⟩⟩
    · rintro ⟨c, hc, hℓ⟩
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hc
      obtain ⟨b, rfl⟩ := GroupData.mem_gs_labels.1 hℓ
      exact GroupData.lab_mem_gs _ _
  · -- grantOK.sub
    intro ℓ hℓ
    obtain ⟨b, rfl⟩ := GroupData.mem_gs_labels.1 hℓ
    obtain ⟨ch, hch, b', rfl⟩ := hp.lab_cover b
    rw [divGrant_lab hp hch, hold]
    intro x ⟨hx, hxo⟩
    rcases hp.lab_le ch hch b' hx with h | h
    · exact absurd h hxo
    · exact h
  · -- grantOK.meas
    intro ℓ hℓ
    obtain ⟨b, rfl⟩ := GroupData.mem_gs_labels.1 hℓ
    obtain ⟨ch, hch, b', rfl⟩ := hp.lab_cover b
    rw [divGrant_lab hp hch]
    exact (hlab_meas ch hch b').diff (hB.bundle_meas _)
  · -- grantOK.pw
    intro ℓ hℓ ℓ' hℓ' hne
    obtain ⟨b, rfl⟩ := GroupData.mem_gs_labels.1 hℓ
    obtain ⟨ch, hch, b₁, rfl⟩ := hp.lab_cover b
    obtain ⟨b', rfl⟩ := GroupData.mem_gs_labels.1 hℓ'
    obtain ⟨ch', hch', b₁', rfl⟩ := hp.lab_cover b'
    rw [divGrant_lab hp hch, divGrant_lab hp hch']
    exact (hp.lab_disj ch hch ch' hch' b₁ b₁' fun h => hne (by rw [h])).mono Set.sdiff_subset
      Set.sdiff_subset
  · -- bank_sub
    intro c hc
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hc
    exact hp.bank_le ch hch
  · -- bank_grant
    intro c hc ℓ hℓ
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hc
    obtain ⟨b, rfl⟩ := GroupData.mem_gs_labels.1 hℓ
    obtain ⟨ch', hch', b', rfl⟩ := hp.lab_cover b
    rw [divGrant_lab hp hch']
    exact (hp.bank_lab ch hch ch' hch' b').mono_right Set.sdiff_subset
  · -- bank_cover
    intro x hx
    rcases hp.cover hx with h | h
    · simp only [Set.mem_iUnion] at h
      obtain ⟨ch, hch, b, hxb⟩ := h
      refine Or.inl (Set.mem_iUnion₂.2 ⟨d.lab (ch.eL b), GroupData.lab_mem_gs _ _, ?_⟩)
      rw [divGrant_lab hp hch, hold]
      exact ⟨hxb, fun h' => Set.disjoint_left.1 (hin.lab_bank _) h' hx⟩
    · simp only [Set.mem_iUnion] at h
      obtain ⟨ch, hch, hxb⟩ := h
      exact Or.inr (Set.mem_iUnion₂.2 ⟨childGS d regs' ch, List.mem_map.2 ⟨ch, hch, rfl⟩, hxb⟩)
  · -- terminal
    intro c hc h
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hc
    exact absurd h (by simp [childGS, GroupData.gs])
  · -- cross
    intro c hc c' hc' hne i hi ℓ hℓ hopen
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hc
    obtain ⟨ch', hch', rfl⟩ := List.mem_map.1 hc'
    obtain ⟨a, rfl⟩ := GroupData.mem_gs_buyers.1 hi
    obtain ⟨b', rfl⟩ := GroupData.mem_gs_labels.1 hℓ
    obtain ⟨a₀, b₀, hab, ha₀, hb₀⟩ := hopen
    rw [childData_buyer] at ha₀
    rw [childData_lab] at hb₀
    rw [d.buyer.injective ha₀, d.lab.injective hb₀] at hab
    have hdiff : ∀ b, ch.eL b ≠ ch'.eL b' := by
      intro b hb
      exact hne (by rw [hp.child_eq_of_lab hch hch' hb])
    have := hp.cross ch hch ch' hch' a b' hab hdiff
    have hm : (childGS d regs' ch).matching ((ch.data d).buyer a) = d.lab (ch.eL (ch.M a)) :=
      GroupData.gs_matching _ a
    show (V (d.buyer (ch.eB a))).val _ + (V (d.buyer (ch.eB a))).val _ ≤
      (V (d.buyer (ch.eB a))).val _
    rw [hm, childData_lab, grantBundle_child hp hold hch, grantBundle_child hp hold hch']
    exact this

end DivideBoard

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

/-! ## The determinant across divisions -/

section Determinant

variable {k : ℕ}

lemma mem_foldr_union {α : Type*} [DecidableEq α] : ∀ (Gs : List (Finset α)) {e : α},
    e ∈ Gs.foldr (· ∪ ·) ∅ → ∃ G' ∈ Gs, e ∈ G'
  | [], e, he => by simp at he
  | G :: Gs, e, he => by
    rw [List.foldr_cons, Finset.mem_union] at he
    rcases he with he | he
    · exact ⟨G, List.mem_cons_self, he⟩
    · obtain ⟨G', hG', he'⟩ := mem_foldr_union Gs he
      exact ⟨G', List.mem_cons_of_mem _ hG', he'⟩

theorem Z_val_empty (t : Fin k → ℕ) : Section3.Z_val n t ∅ = 1 := by
  rw [Section3.Z_val_eq_sum_subWeight, Finset.powerset_empty, Finset.sum_singleton,
    Section3.subWeight_empty]

/-- Edge sets with pairwise distinct buyers and labels multiply their determinants. -/
theorem Z_val_foldr_union (t : Fin k → ℕ) : ∀ Gs : List (Finset (Fin k × Fin k)),
    Gs.Pairwise (fun G₁ G₂ => ∀ e₁ ∈ G₁, ∀ e₂ ∈ G₂, e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) →
    Section3.Z_val n t (Gs.foldr (· ∪ ·) ∅) = (Gs.map (Section3.Z_val n t)).prod
  | [], _ => by simpa using Z_val_empty t
  | G :: Gs, h => by
    rw [List.pairwise_cons] at h
    have hrest : ∀ e₂ ∈ Gs.foldr (· ∪ ·) ∅, ∃ G' ∈ Gs, e₂ ∈ G' :=
      fun e₂ he₂ => mem_foldr_union Gs he₂
    rw [List.foldr_cons, List.map_cons, List.prod_cons, Section3.Z_val_union,
      Z_val_foldr_union t Gs h.2]
    · rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨G', hG', he'⟩ := hrest e he'
      exact (h.1 G' hG' e he e he').1 rfl
    · intro e₁ he₁ e₂ he₂
      obtain ⟨G', hG', he₂'⟩ := hrest e₂ he₂
      obtain ⟨h1, h2⟩ := h.1 G' hG' e₁ he₁ e₂ he₂'
      rw [Section3.edgeRow_dot_edgeRow]
      simp [h1, h2]

/-- The open graph of a child, inside the parent. -/
def childEdges (d : GroupData n k) (ch : DivChild n k) : Finset (Fin k × Fin k) :=
  (ch.data d).G.map (ch.eB.prodMap ch.eL)

lemma childEdges_sub (d : GroupData n k) (ch : DivChild n k) : childEdges d ch ⊆ d.G := by
  intro e he
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_map.1 he
  exact (mem_childData_G d ch a b).1 hab

lemma Z_childEdges (d : GroupData n k) (ch : DivChild n k) :
    Section3.Z_val n (fun b => (d.lab b : ℕ) + 1) (childEdges d ch) = (ch.data d).Z := by
  rw [childEdges, Section3.Z_val_map]
  rfl

variable {c : ℕ} {V : Fin n → CakeValuation} {regs regs' : List ℝ} {d : GroupData n k}
  {plan : Section4.DivPlanInput n k c} {lB L Δ : ℕ} {res : DivResult n k}

/-- **The determinant factors across a division.** The product of the child determinants is at
most the determinant of the parent. -/
theorem DivPost.Z_prod_le (hp : DivPost V regs regs' d plan lB L Δ res) :
    (res.children.map fun ch => (ch.data d).Z).prod ≤ d.Z := by
  have hpw : (res.children.map (childEdges d)).Pairwise
      (fun G₁ G₂ => ∀ e₁ ∈ G₁, ∀ e₂ ∈ G₂, e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by
    refine (List.pairwise_map).2 ((hp.buyer_pw.and hp.lab_pw).imp fun {ch ch'} h => ?_)
    intro e₁ he₁ e₂ he₂
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_map.1 he₁
    obtain ⟨⟨a', b'⟩, -, rfl⟩ := Finset.mem_map.1 he₂
    exact ⟨h.1 a a', h.2 b b'⟩
  have hsub : (res.children.map (childEdges d)).foldr (· ∪ ·) ∅ ⊆ d.G := by
    intro e he
    have : ∀ l : List (DivChild n k), e ∈ (l.map (childEdges d)).foldr (· ∪ ·) ∅ →
        e ∈ d.G := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons ch l ih =>
        rw [List.map_cons, List.foldr_cons, Finset.mem_union] at hl
        rcases hl with hl | hl
        · exact childEdges_sub d ch hl
        · exact ih hl
    exact this _ he
  calc (res.children.map fun ch => (ch.data d).Z).prod
      = ((res.children.map (childEdges d)).map
          (Section3.Z_val n (fun b => (d.lab b : ℕ) + 1))).prod := by
        rw [List.map_map]
        congr 1
        exact List.map_congr_left fun ch _ => (Z_childEdges d ch).symm
    _ = Section3.Z_val n (fun b => (d.lab b : ℕ) + 1)
          ((res.children.map (childEdges d)).foldr (· ∪ ·) ∅) :=
        (Z_val_foldr_union _ _ hpw).symm
    _ ≤ d.Z := Section3.Z_val_mono _ _ hsub

lemma GroupData.one_le_Z (d : GroupData n k) : 1 ≤ d.Z := Section3.one_le_Z_val _ _ _

end Determinant

/-! ## Counting retirements with `log Z` -/

section Retirements

/-- The number of retirements that a determinant `z` still allows, `⌊log z / log(64/63)⌋`. -/
noncomputable def retCount (z : ℝ) : ℕ := ⌊Real.log z / Real.log (64 / 63)⌋₊

lemma retCount_retire {z z' : ℝ} (hz' : 1 ≤ z') (h : z' ≤ 63 / 64 * z) :
    retCount z' + 1 ≤ retCount z := by
  have hc := log_64_63_pos
  have hz : 0 < z := by linarith
  have hlog := log_retire_le hz (by linarith) h
  have h0 : 0 ≤ Real.log z' / Real.log (64 / 63) := div_nonneg (Real.log_nonneg hz') hc.le
  have h1 : Real.log z' / Real.log (64 / 63) + 1 ≤ Real.log z / Real.log (64 / 63) := by
    rw [div_add_one hc.ne', div_le_div_iff_of_pos_right hc]
    linarith
  unfold retCount
  rw [← Nat.floor_add_one h0]
  exact Nat.floor_le_floor h1

/-- The retirements of the children are at most those of the parent. -/
lemma retCount_sum_le (zs : List ℝ) (hzs : ∀ x ∈ zs, 1 ≤ x) {z : ℝ} (h : zs.prod ≤ z) :
    (zs.map retCount).sum ≤ retCount z := by
  have hc := log_64_63_pos
  have hpos : ∀ x ∈ zs, 0 < x := fun x hx => by linarith [hzs x hx]
  have hlogsum : (zs.map Real.log).sum ≤ Real.log z := by
    have e : (zs.map Real.log).sum = Real.log zs.prod := by
      clear h
      induction zs with
      | nil => simp
      | cons x zs ih =>
        rw [List.map_cons, List.sum_cons, List.prod_cons,
          Real.log_mul (hpos x List.mem_cons_self).ne'
            (List.prod_pos fun y hy => hpos y (List.mem_cons_of_mem _ hy)).ne',
          ih (fun y hy => hzs y (List.mem_cons_of_mem _ hy))
            (fun y hy => hpos y (List.mem_cons_of_mem _ hy))]
    rw [e]
    exact Real.log_le_log (List.prod_pos hpos) h
  unfold retCount
  apply Nat.le_floor
  rw [Nat.cast_list_sum, List.map_map]
  calc ((zs.map (Nat.cast ∘ fun x => ⌊Real.log x / Real.log (64 / 63)⌋₊)).sum : ℝ)
      ≤ (zs.map fun x => Real.log x / Real.log (64 / 63)).sum := by
        apply List.sum_le_sum
        intro x hx
        exact Nat.floor_le (div_nonneg (Real.log_nonneg (hzs x hx)) hc.le)
    _ = (zs.map Real.log).sum / Real.log (64 / 63) := by
        simp only [div_eq_mul_inv]
        rw [List.sum_map_mul_right]
    _ ≤ Real.log z / Real.log (64 / 63) := div_le_div_of_nonneg_right hlogsum hc.le

end Retirements

/-! ## The sizes of the children -/

section Sizes

variable {k c : ℕ} {V : Fin n → CakeValuation} {regs regs' : List ℝ} {d : GroupData n k}
  {plan : Section4.DivPlanInput n k c} {lB L Δ : ℕ} {res : DivResult n k}

/-- The buyers of the children, inside the parent. -/
def buyerSet (l : List (DivChild n k)) : Finset (Fin k) :=
  l.foldr (fun ch S => Finset.univ.map ch.eB ∪ S) ∅

lemma mem_buyerSet {l : List (DivChild n k)} {a : Fin k} :
    a ∈ buyerSet l ↔ ∃ ch ∈ l, ∃ a', ch.eB a' = a := by
  induction l with
  | nil => simp [buyerSet]
  | cons ch l ih =>
    simp only [buyerSet, List.foldr_cons, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      true_and, List.mem_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro (⟨a', h⟩ | ⟨ch', hch', a', h⟩)
      · exact ⟨ch, Or.inl rfl, a', h⟩
      · exact ⟨ch', Or.inr hch', a', h⟩
    · rintro ⟨ch', hch' | hch', a', h⟩
      · subst hch'; exact Or.inl ⟨a', h⟩
      · exact Or.inr ⟨ch', hch', a', h⟩

lemma card_buyerSet : ∀ l : List (DivChild n k),
    l.Pairwise (fun ch ch' => ∀ a a', ch.eB a ≠ ch'.eB a') →
    (buyerSet l).card = (l.map DivChild.k').sum
  | [], _ => by simp [buyerSet]
  | ch :: l, h => by
    rw [List.pairwise_cons] at h
    simp only [buyerSet, List.foldr_cons, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · exact congrArg _ (card_buyerSet l h.2)
    · rw [Finset.disjoint_left]
      intro a ha ha'
      obtain ⟨a₁, -, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨ch', hch', a₂, h₂⟩ := mem_buyerSet.1 ha'
      exact h.1 ch' hch' a₁ a₂ h₂.symm

/-- The children of a division share out the `k` buyers. -/
theorem DivPost.sum_sizes (hp : DivPost V regs regs' d plan lB L Δ res) :
    (res.children.map DivChild.k').sum = k := by
  rw [← card_buyerSet _ hp.buyer_pw]
  have : buyerSet res.children = Finset.univ := by
    ext a
    simp only [Finset.mem_univ, iff_true]
    exact mem_buyerSet.2 (hp.buyer_cover a)
  rw [this, Finset.card_univ, Fintype.card_fin]

/-- A list of sizes, each at least one and smaller than their sum `k`, has at least two members,
so `∑ (2 k_c - 1) ≤ 2 k - 2`. -/
lemma sum_two_mul_sub_le (l : List ℕ) {k : ℕ} (hk : 1 ≤ k) (hsum : l.sum = k)
    (hlt : ∀ x ∈ l, x < k) (hpos : ∀ x ∈ l, 1 ≤ x) : (l.map fun x => 2 * x - 1).sum + 2 ≤ 2 * k := by
  have key : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → (l.map fun x => 2 * x - 1).sum + l.length = 2 * l.sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      have hx := hl x List.mem_cons_self
      omega
  have h := key l hpos
  have hlen : 2 ≤ l.length := by
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp at hsum; omega
    · simp at hsum; exact absurd (hlt x (by simp)) (by omega)
    · simp
  rw [hsum] at h
  omega

end Sizes

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

/-! ## What solving a group achieves -/

/-- **Solved.** Started on the board `B`, in which the groups between `pre` and `post` have the
buyers `gb` and the labels `gl`, the program returned the bundles `out` in the register file
`regs'`. There is a new valid board with witness domination, in which these groups are replaced by
terminal groups `cs`, the bundles of all other labels are unchanged, and every buyer of `gb`
receives the bundle of her matched label in her terminal group. -/
def Solved (V : Fin n → CakeValuation) (B : GlobalBoard n) (pre post : List (GroupState n))
    (gb gl : Finset (Fin n)) (out : Out n) (regs' : List ℝ) : Prop :=
  (∀ x, ∀ I ∈ out x, ValidRegInterval regs' I) ∧ (∀ x ∉ gb, out x = []) ∧
  ∃ (B' : GlobalBoard n) (cs : List (GroupState n)),
    B'.Valid (profOf V) ∧ WitnessInvariant (profOf V) B' ∧ B'.posBuyers = B.posBuyers ∧
    B'.groups = pre ++ cs ++ post ∧
    (∀ c ∈ cs, c.isTerminal = true ∧ c.buyers ⊆ gb ∧ c.labels ⊆ gl) ∧
    (∀ ℓ ∉ gl, B'.bundle ℓ = B.bundle ℓ) ∧
    ∀ x ∈ gb, ∃ c ∈ cs, x ∈ c.buyers ∧ evalBundle regs' (out x) = B'.bundle (c.matching x)

section SolvedLemmas

variable {V : Fin n → CakeValuation}

lemma evalBundle_of_valid {regs regs' : List ℝ} (h : regs <+: regs') {L : List RegInterval}
    (hL : ∀ I ∈ L, ValidRegInterval regs I) : evalBundle regs' L = evalBundle regs L := by
  unfold evalBundle
  exact Set.iUnion₂_congr fun I hI => RegInterval.toSet_of_isPrefix h (hL I hI)

lemma Solved.mono {B : GlobalBoard n} {pre post : List (GroupState n)} {gb gl : Finset (Fin n)}
    {out : Out n} {regs' regs'' : List ℝ} (h : Solved V B pre post gb gl out regs')
    (hp : regs' <+: regs'') : Solved V B pre post gb gl out regs'' := by
  obtain ⟨hv, hnil, B', cs, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun x I hI => (hv x I hI).of_isPrefix hp, hnil, B', cs, h1, h2, h3, h4, h5, h6,
    fun x hx => ?_⟩
  obtain ⟨c, hc, hxc, he⟩ := h7 x hx
  exact ⟨c, hc, hxc, by rw [evalBundle_of_valid hp (hv x), he]⟩

/-- A step that keeps the positive buyers and the bundles outside `gl` can be prepended. -/
lemma Solved.of_step {B B₁ : GlobalBoard n} {pre post : List (GroupState n)}
    {gb gl : Finset (Fin n)} {out : Out n} {regs' : List ℝ}
    (h : Solved V B₁ pre post gb gl out regs') (hpos : B₁.posBuyers = B.posBuyers)
    (hb : ∀ ℓ ∉ gl, B₁.bundle ℓ = B.bundle ℓ) : Solved V B pre post gb gl out regs' := by
  obtain ⟨hv, hnil, B', cs, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨hv, hnil, B', cs, h1, h2, h3.trans hpos, h4, h5, fun ℓ hℓ => (h6 ℓ hℓ).trans (hb ℓ hℓ),
    h7⟩

lemma Solved.congr_sets {B : GlobalBoard n} {pre post : List (GroupState n)}
    {gb gl gb' gl' : Finset (Fin n)} {out : Out n} {regs' : List ℝ}
    (h : Solved V B pre post gb gl out regs') (hb : gb = gb') (hl : gl = gl') :
    Solved V B pre post gb' gl' out regs' := by
  subst hb hl; exact h

/-- **Two solves one after the other.** The first solve, with its new board `B₁` and terminal
groups `cs₁`, is followed by a solve that starts on `B₁`. -/
lemma Solved.join {B B₁ : GlobalBoard n} {pre post : List (GroupState n)}
    {g₂s cs₁ : List (GroupState n)} {gb₁ gl₁ gb₂ gl₂ : Finset (Fin n)} {o₁ o₂ : Out n}
    {regs₁ regs₂ : List ℝ} (hb : Disjoint gb₁ gb₂) (hl : Disjoint gl₁ gl₂) (hp : regs₁ <+: regs₂)
    (hv₁ : ∀ x, ∀ I ∈ o₁ x, ValidRegInterval regs₁ I) (hnil₁ : ∀ x ∉ gb₁, o₁ x = [])
    (h1 : B₁.Valid (profOf V)) (h3 : B₁.posBuyers = B.posBuyers)
    (h4 : B₁.groups = pre ++ cs₁ ++ (g₂s ++ post))
    (h5 : ∀ c ∈ cs₁, c.isTerminal = true ∧ c.buyers ⊆ gb₁ ∧ c.labels ⊆ gl₁)
    (h6 : ∀ ℓ ∉ gl₁, B₁.bundle ℓ = B.bundle ℓ)
    (h7 : ∀ x ∈ gb₁, ∃ c ∈ cs₁, x ∈ c.buyers ∧ evalBundle regs₁ (o₁ x) = B₁.bundle (c.matching x))
    (h₂ : Solved V B₁ (pre ++ cs₁) post gb₂ gl₂ o₂ regs₂) :
    Solved V B pre post (gb₁ ∪ gb₂) (gl₁ ∪ gl₂) (joinOut o₁ o₂) regs₂ := by
  obtain ⟨hv₂, hnil₂, B₂, cs₂, k1, k2, k3, k4, k5, k6, k7⟩ := h₂
  refine ⟨fun x I hI => ?_, fun x hx => ?_, B₂, cs₁ ++ cs₂, k1, k2, k3.trans h3, ?_, ?_, ?_, ?_⟩
  · rw [joinOut_apply, List.mem_append] at hI
    rcases hI with hI | hI
    · exact (hv₁ x I hI).of_isPrefix hp
    · exact hv₂ x I hI
  · rw [Finset.mem_union, not_or] at hx
    rw [joinOut_apply, hnil₁ x hx.1, hnil₂ x hx.2]; rfl
  · rw [k4]; simp
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨t, hb', hl'⟩ := h5 c hc
      exact ⟨t, hb'.trans Finset.subset_union_left, hl'.trans Finset.subset_union_left⟩
    · obtain ⟨t, hb', hl'⟩ := k5 c hc
      exact ⟨t, hb'.trans Finset.subset_union_right, hl'.trans Finset.subset_union_right⟩
  · intro ℓ hℓ
    rw [Finset.mem_union, not_or] at hℓ
    rw [k6 ℓ hℓ.2, h6 ℓ hℓ.1]
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨c, hc, hxc, he⟩ := h7 x hx
      have hx2 : x ∉ gb₂ := Finset.disjoint_left.1 hb hx
      refine ⟨c, List.mem_append_left _ hc, hxc, ?_⟩
      have hcv : c.Valid := h1.group_valid c (by rw [h4]; simp [hc])
      have hm : c.matching x ∈ gl₁ := (h5 c hc).2.2 (hcv.match_mem hxc)
      rw [joinOut_apply, hnil₂ x hx2, List.append_nil, evalBundle_of_valid hp (hv₁ x), he,
        k6 _ (Finset.disjoint_left.1 hl hm)]
    · obtain ⟨c, hc, hxc, he⟩ := k7 x hx
      have hx1 : x ∉ gb₁ := Finset.disjoint_right.1 hb hx
      refine ⟨c, List.mem_append_right _ hc, hxc, ?_⟩
      rw [joinOut_apply, hnil₁ x hx1, List.nil_append, he]

end SolvedLemmas

/-! ## Outcome-dependent costs followed by uniform ones -/

/-- A fragment whose queries depend on its outcome `a`, followed by a fragment that fits in what
is left of a common budget `Q`. -/
theorem ProgSpecR.bind_spec {V : Fin n → CakeValuation} {regs : List ℝ} {α β : Type}
    {m : ProgM n α} {f : α → ProgM n β} {Qm Q op₁ op₂ : ℕ} {cost : α → ℕ}
    {Post₁ : α → List ℝ → Prop} {Post₂ : β → List ℝ → Prop}
    (hm : Section2.ProgSpecR m V regs Qm cost op₁ Post₁) (hQ : Qm ≤ Q)
    (hf : ∀ a regs₁, regs <+: regs₁ → Post₁ a regs₁ →
      ProgSpec (f a) V regs₁ (Q - cost a) op₂ Post₂) :
    ProgSpec (m >>= f) V regs Q (op₁ + op₂) Post₂ := by
  intro k qRem opRem hk
  have := hm (fun a s' => (f a).build s' k) (Q - Qm + qRem) (op₂ + opRem)
    fun a regs₁ hp h₁ => ((hf a regs₁ hp h₁) k qRem opRem fun b regs₂ hp₂ h₂ =>
      hk b regs₂ (hp.trans hp₂) h₂).mono (by omega) le_rfl
  refine this.mono (by omega) (by omega)

/-! ## The static parameters -/

section Params

variable (runner : OrdinaryStageRunner) (divR : DivisionRunner) (n : ℕ)

/-- The cubic coefficient of the potential. -/
def potA : ℕ := runner.C_ord_q + 13 * divR.C_div_q * Section2.rounds_J n

/-- The query cost charged per remaining retirement. -/
def potR : ℕ := runner.C_ord_q * n ^ 2

/-- The growth of the charts per step. -/
def segΔ : ℕ := (runner.C_ord_seg + divR.C_div_seg) * (n + 1) ^ 5

/-- The retirements per group: `(64/63)^F > Z₀`, since `log Z₀ ≤ 80 n²`. -/
def fuelF : ℕ := 5120 * n ^ 2 + 1

/-- The steps on any path of the execution. -/
def stepsT : ℕ := n * (fuelF n + 1)

/-- The bound on the bank intervals after `t` steps. -/
def bMax (t : ℕ) : ℕ := 1 + t * segΔ runner divR n

/-- The bound on the label intervals after `t` steps. -/
def lMax (t : ℕ) : ℕ := t * (4 * bMax runner divR n t + 4 * segΔ runner divR n)

/-- The operations of the matching of a finished group (`favMatchingM`). -/
def favW : ℕ :=
  n ^ 3 * (2 * (lMax runner divR n (stepsT n) + bMax runner divR n (stepsT n) +
    segΔ runner divR n) + 3)

/-- The operations of one step: reading a bank, an ordinary stage, the matching of a finished
group, and a division. -/
def stepW : ℕ :=
  (bMax runner divR n (stepsT n) + 3) +
    runner.C_ord_a * (n + bMax runner divR n (stepsT n) + lMax runner divR n (stepsT n) + 1) ^
      runner.d_ord +
    favW runner divR n +
    divR.C_div_a * (n + 3 * bMax runner divR n (stepsT n) + 3 * lMax runner divR n (stepsT n) +
      1) ^ divR.d_div

/-- The operations of a group of `k` buyers and all its descendants. -/
def opsJ (k : ℕ) : ℕ := (2 * k - 1) * (fuelF n + 1) * stepW runner divR n

/-- The operations of a group of `k` buyers with `f` retirements left. -/
def opsL (k f : ℕ) : ℕ :=
  (f + 1) * stepW runner divR n + (2 * k - 2) * (fuelF n + 1) * stepW runner divR n

lemma bMax_mono {t t' : ℕ} (h : t ≤ t') : bMax runner divR n t ≤ bMax runner divR n t' := by
  unfold bMax; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

lemma lMax_mono {t t' : ℕ} (h : t ≤ t') : lMax runner divR n t ≤ lMax runner divR n t' := by
  unfold lMax
  exact Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bMax_mono runner divR n h)) _)

lemma bMax_succ (t : ℕ) :
    bMax runner divR n t + segΔ runner divR n = bMax runner divR n (t + 1) := by
  unfold bMax; ring

lemma lMax_succ (t : ℕ) :
    lMax runner divR n t + 4 * bMax runner divR n t + 4 * segΔ runner divR n ≤
      lMax runner divR n (t + 1) := by
  have h := bMax_mono runner divR n (Nat.le_add_right t 1)
  unfold lMax
  have : t * (4 * bMax runner divR n t + 4 * segΔ runner divR n) ≤
      t * (4 * bMax runner divR n (t + 1) + 4 * segΔ runner divR n) := by
    apply Nat.mul_le_mul_left; omega
  calc t * (4 * bMax runner divR n t + 4 * segΔ runner divR n) + 4 * bMax runner divR n t +
        4 * segΔ runner divR n
      ≤ t * (4 * bMax runner divR n (t + 1) + 4 * segΔ runner divR n) +
          (4 * bMax runner divR n (t + 1) + 4 * segΔ runner divR n) := by omega
    _ = (t + 1) * (4 * bMax runner divR n (t + 1) + 4 * segΔ runner divR n) := by ring

lemma opsL_retire (k f : ℕ) :
    stepW runner divR n + opsL runner divR n k f = opsL runner divR n k (f + 1) := by
  unfold opsL; ring

lemma opsL_F {k : ℕ} (hk : 1 ≤ k) : opsL runner divR n k (fuelF n) = opsJ runner divR n k := by
  unfold opsL opsJ
  have : 2 * k - 1 = 1 + (2 * k - 2) := by omega
  rw [this]; ring

end Params

/-! ## The potential -/

section Potential

variable (runner : OrdinaryStageRunner) (divR : DivisionRunner) {k : ℕ}

open Classical in
/-- **The potential** of a group with a debt: `A k³ + R_c ⌊log Z / log(64/63)⌋ - debt` if its
buyers are positive on the bank, and `0` for an all-null group, which finishes without queries. -/
noncomputable def phi (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k)
    (debt : ℕ) : ℕ :=
  if ∀ a, 0 < d.vc V regs a d.bank then
    potA runner divR n * k ^ 3 + potR runner n * retCount d.Z - debt
  else 0

lemma phi_pos {V : Fin n → CakeValuation} {regs : List ℝ} {d : GroupData n k} {debt : ℕ}
    (h : ∀ a, 0 < d.vc V regs a d.bank) :
    phi runner divR V regs d debt =
      potA runner divR n * k ^ 3 + potR runner n * retCount d.Z - debt := by
  simp only [phi, h, implies_true, ite_true]

lemma phi_null {V : Fin n → CakeValuation} {regs : List ℝ} {d : GroupData n k} {debt : ℕ}
    (h : ¬ ∀ a, 0 < d.vc V regs a d.bank) : phi runner divR V regs d debt = 0 := by
  simp only [phi, h, ite_false]

lemma phi_le_term (V : Fin n → CakeValuation) (regs : List ℝ) (d : GroupData n k) (debt : ℕ) :
    phi runner divR V regs d debt ≤
      if ∀ a, 0 < d.vc V regs a d.bank then
        potA runner divR n * k ^ 3 + potR runner n * retCount d.Z
      else 0 := by
  by_cases h : ∀ a, 0 < d.vc V regs a d.bank
  · rw [phi_pos runner divR h]; simp only [h, implies_true, ite_true]; omega
  · rw [phi_null runner divR h]; exact Nat.zero_le _

end Potential

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

/-! ## Prefix stability of the invariants -/

section Mono

variable {k : ℕ} {V : Fin n → CakeValuation} {regs regs' : List ℝ}

lemma GroupData.vc_of_isPrefix (d : GroupData n k) {B : Finset (Fin n)} {C : Chart n}
    (hC : ChartValid regs V B C) (hp : regs <+: regs') (a : Fin k) :
    d.vc V regs' a C = d.vc V regs a C := by
  unfold GroupData.vc; rw [hC.chartSet_of_isPrefix hp]

lemma GroupOK.mono {d : GroupData n k} (h : GroupOK V regs d) (hp : regs <+: regs') :
    GroupOK V regs' d := by
  have hl := fun b => (h.lab_valid b).chartSet_of_isPrefix hp
  have hb := h.bank_valid.chartSet_of_isPrefix hp
  refine ⟨h.one_le, fun b => (h.lab_valid b).of_isPrefix hp, h.bank_valid.of_isPrefix hp,
    fun b b' hne => by rw [hl, hl]; exact h.lab_disj b b' hne,
    fun b => by rw [hl, hb]; exact h.lab_bank b, h.M_open, ?_, fun a b hab => ?_⟩
  · simp only [GroupData.vc, hb]; exact h.pos_or_null
  · simp only [GroupData.vc, hl, hb]; exact h.entry a b hab

lemma unitTable_of_isPrefix {d : GroupData n k} {B : Finset (Fin n)} {L : Fin k → Chart n}
    {U : Chart n} (hL : ∀ b, ChartValid regs V B (L b)) (hU : ChartValid regs V B U)
    (hp : regs <+: regs') : unitTable V regs' d L U = unitTable V regs d L U := by
  funext a b
  simp only [unitTable, (hL b).chartSet_of_isPrefix hp, hU.chartSet_of_isPrefix hp]

lemma planValid_mono {c : ℕ} {buyer : Fin k → Fin n} {bank : Set ℝ}
    {G : Fin k → Fin k → Prop} {pre : Fin k → Fin k → ℝ} {plan : Section4.DivPlanInput n k c}
    {S β : ℝ} (h : plan.Valid regs V buyer bank G pre S β) (hp : regs <+: regs') :
    plan.Valid regs' V buyer bank G pre S β := by
  have hc := fun a => (h.cells_valid a).chartSet_of_isPrefix hp
  refine ⟨fun a => (h.cells_valid a).of_isPrefix hp, fun a b hab => by
    rw [hc, hc]; exact h.cells_disjoint a b hab, fun x => by simp only [hc]; exact h.cells_cover x,
    fun a ℓ => lt_length_of_isPrefix hp (h.rate_lt a ℓ), h.S_holds.mono hp, h.beta_holds.mono hp,
    h.split.congr (fun _ _ => Iff.rfl) (fun i _ a => by simp only [hc]) (fun a ℓ => ?_)⟩
  exact evalReg_of_isPrefix hp (h.rate_lt a ℓ)

lemma PlanOK.mono {c : ℕ} {d : GroupData n k} {plan : Section4.DivPlanInput n k c}
    (h : PlanOK V regs d plan) (hlab : ∀ b, ChartValid regs V d.readers (d.labCh b))
    (hbank : ChartValid regs V d.readers d.bank) (hp : regs <+: regs') :
    PlanOK V regs' d plan := by
  obtain ⟨S, β, hv, hreg⟩ := h.valid
  refine ⟨h.c_le, h.M_eq, fun a => by rw [d.vc_of_isPrefix hbank hp]; exact h.pos_iff a,
    ⟨S, β, ?_, hreg⟩⟩
  have e1 : GroupData.preTable V regs' d = GroupData.preTable V regs d :=
    unitTable_of_isPrefix hlab hbank hp
  rw [e1, hbank.chartSet_of_isPrefix hp]
  exact planValid_mono hv hp

lemma PresOK.mono {k' : ℕ} {d : GroupData n k'} {plan : Section4.DivPlanInput n k' 1} {kp u : ℕ}
    (h : PresOK V regs d plan kp u) (hlab : ∀ b, ChartValid regs V d.readers (d.labCh b))
    (hbank : ChartValid regs V d.readers d.bank) (hp : regs <+: regs') :
    PresOK V regs' d plan kp u :=
  ⟨fun a => by rw [d.vc_of_isPrefix hbank hp]; exact h.pos a, h.half,
    h.plan_ok.mono hlab hbank hp, h.pos_univ, h.sides, h.cell_len⟩

end Mono

/-! ## Jobs and their invariants -/

section Jobs

variable (runner : OrdinaryStageRunner) (divR : DivisionRunner) (V : Fin n → CakeValuation)

/-- The prescribed plan of a job and its debt: no plan and no debt, or a prescribed plan after a
restart of a parent with `kp` buyers and `u` designated pairs, whose rounding cost is the debt. -/
def PresCond (regs : List ℝ) (j : Job n) (debt : ℕ) : Prop :=
  match j.pres with
  | none => debt = 0
  | some q => ∃ kp u, kp ≤ n ∧ PresOK V regs j.d q kp u ∧
      debt ≤ divR.C_div_q * kp ^ 2 * u * Section2.rounds_J kp

/-- The invariant of a job after `t` steps: the physical invariants, the chart lengths, the
determinant within the retirement fuel, and the prescribed plan with its debt. -/
structure JobOK (regs : List ℝ) (j : Job n) (t debt : ℕ) : Prop where
  ok : GroupOK V regs j.d
  len : LenOK j.d (bMax runner divR n t) (lMax runner divR n t)
  zf : j.d.Z < (64 / 63 : ℝ) ^ fuelF n
  pres : PresCond divR V regs j debt

/-- The buyers of a job. -/
def jobBuyers (j : Job n) : Finset (Fin n) := Finset.univ.map j.d.buyer

/-- The labels of a job. -/
def jobLabels (j : Job n) : Finset (Fin n) := Finset.univ.map j.d.lab

/-- **The specification of a solver** for jobs of at most `depth` buyers: it fits in the
potential of the job and in `opsJ` operations, and it solves the group on the board. -/
def RecSpec (rec : Job n → ProgM n (Out n)) (depth : ℕ) : Prop :=
  ∀ (j : Job n) (B : GlobalBoard n) (pre post : List (GroupState n)) (regs : List ℝ)
    (t debt : ℕ), B.Valid (profOf V) → WitnessInvariant (profOf V) B → Placed B pre post regs j.d →
    JobOK runner divR V regs j t debt → j.k ≤ depth → t + depth * (fuelF n + 1) ≤ stepsT n →
    ProgSpec (rec j) V regs (phi runner divR V regs j.d debt) (opsJ runner divR n j.k)
      (Solved V B pre post (jobBuyers j) (jobLabels j))

variable {runner divR V}

lemma PresCond.mono {regs regs' : List ℝ} {j : Job n} {debt : ℕ}
    (h : PresCond divR V regs j debt) (hok : GroupOK V regs j.d) (hp : regs <+: regs') :
    PresCond divR V regs' j debt := by
  unfold PresCond at h ⊢
  cases hj : j.pres with
  | none => rw [hj] at h; exact h
  | some q =>
    rw [hj] at h
    obtain ⟨kp, u, hkp, hq, hdebt⟩ := h
    exact ⟨kp, u, hkp, hq.mono hok.lab_valid hok.bank_valid hp, hdebt⟩

lemma JobOK.mono {regs regs' : List ℝ} {j : Job n} {t debt : ℕ}
    (h : JobOK runner divR V regs j t debt) (hp : regs <+: regs') :
    JobOK runner divR V regs' j t debt :=
  ⟨h.ok.mono hp, h.len, h.zf, h.pres.mono h.ok hp⟩

lemma phi_of_isPrefix {k : ℕ} {regs regs' : List ℝ} {d : GroupData n k} (h : GroupOK V regs d)
    (hp : regs <+: regs') (debt : ℕ) :
    phi runner divR V regs' d debt = phi runner divR V regs d debt := by
  unfold phi
  simp only [d.vc_of_isPrefix h.bank_valid hp]

lemma gs_of_isPrefix {k : ℕ} {regs regs' : List ℝ} {d : GroupData n k} (h : GroupOK V regs d)
    (hp : regs <+: regs') :
    d.gs (chartSet regs' d.bank) = d.gs (chartSet regs d.bank) := by
  rw [h.bank_valid.chartSet_of_isPrefix hp]

/-- **Solving jobs one after the other.** -/
theorem jobsM_spec (rec : Job n → ProgM n (Out n)) (depth : ℕ)
    (hrec : RecSpec runner divR V rec depth) :
    ∀ (js : List (Job n)) (B : GlobalBoard n) (pre post : List (GroupState n)) (regs : List ℝ)
      (t : ℕ) (debtF : Job n → ℕ), B.Valid (profOf V) → WitnessInvariant (profOf V) B →
      B.groups = pre ++ js.map (fun j => j.d.gs (chartSet regs j.d.bank)) ++ post →
      (∀ j ∈ js, ∀ b, B.bundle (j.d.lab b) = chartSet regs (j.d.labCh b)) →
      (∀ j ∈ js, JobOK runner divR V regs j t (debtF j) ∧ j.k ≤ depth) →
      t + depth * (fuelF n + 1) ≤ stepsT n →
      js.Pairwise (fun j j' => Disjoint (jobBuyers j) (jobBuyers j') ∧
        Disjoint (jobLabels j) (jobLabels j')) →
      ProgSpec (jobsM rec js) V regs ((js.map fun j => phi runner divR V regs j.d (debtF j)).sum)
        ((js.map fun j => opsJ runner divR n j.k).sum)
        (Solved V B pre post (js.foldr (fun j S => jobBuyers j ∪ S) ∅)
          (js.foldr (fun j S => jobLabels j ∪ S) ∅))
  | [], B, pre, post, regs, t, debtF, hB, hW, hgroups, _, _, _, _ => by
    refine ProgSpec.pure_le ⟨fun x I hI => by simp [nilOut] at hI, fun x _ => rfl, B, [], hB, hW,
      rfl, by simpa using hgroups, by simp, fun _ _ => rfl, by simp⟩
  | j :: js, B, pre, post, regs, t, debtF, hB, hW, hgroups, hbund, hjobs, hsteps, hpw => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨hj, hjk⟩ := hjobs j List.mem_cons_self
    have hrest : ∀ j' ∈ js, JobOK runner divR V regs j' t (debtF j') ∧ j'.k ≤ depth :=
      fun j' hj' => hjobs j' (List.mem_cons_of_mem _ hj')
    have hpl : Placed B pre (js.map (fun j => j.d.gs (chartSet regs j.d.bank)) ++ post) regs j.d :=
      ⟨by rw [hgroups]; simp, hbund j List.mem_cons_self⟩
    simp only [List.map_cons, List.sum_cons]
    unfold jobsM
    refine ProgSpec.bind_le (hrec j B pre _ regs t (debtF j) hB hW hpl hj hjk hsteps)
      (fun o₁ regs₁ hp₁ h₁ => ?_) le_rfl le_rfl
    obtain ⟨hv₁, hnil₁, B₁, cs₁, h1, h2, h3, h4, h5, h6, h7⟩ := h₁
    -- the remaining jobs on the new board
    have hrest₁ : ∀ j' ∈ js, JobOK runner divR V regs₁ j' t (debtF j') ∧ j'.k ≤ depth :=
      fun j' hj' => ⟨(hrest j' hj').1.mono hp₁, (hrest j' hj').2⟩
    have hmap : js.map (fun j => j.d.gs (chartSet regs₁ j.d.bank)) =
        js.map (fun j => j.d.gs (chartSet regs j.d.bank)) :=
      List.map_congr_left fun j' hj' => gs_of_isPrefix (hrest j' hj').1.ok hp₁
    have hgroups₁ : B₁.groups = (pre ++ cs₁) ++
        js.map (fun j => j.d.gs (chartSet regs₁ j.d.bank)) ++ post := by
      rw [h4, hmap]; simp
    have hbund₁ : ∀ j' ∈ js, ∀ b, B₁.bundle (j'.d.lab b) = chartSet regs₁ (j'.d.labCh b) := by
      intro j' hj' b
      have hnot : j'.d.lab b ∉ jobLabels j := fun h =>
        Finset.disjoint_left.1 (hpw.1 j' hj').2 h (Finset.mem_map_of_mem _ (Finset.mem_univ b))
      rw [h6 _ hnot, hbund j' (List.mem_cons_of_mem _ hj') b,
        ((hrest j' hj').1.ok.lab_valid b).chartSet_of_isPrefix hp₁]
    have hphi : (js.map fun j => phi runner divR V regs₁ j.d (debtF j)).sum =
        (js.map fun j => phi runner divR V regs j.d (debtF j)).sum := by
      congr 1
      exact List.map_congr_left fun j' hj' => phi_of_isPrefix (hrest j' hj').1.ok hp₁ _
    have hspec := jobsM_spec rec depth hrec js B₁ (pre ++ cs₁) post regs₁ t debtF h1 h2
      hgroups₁ hbund₁ hrest₁ hsteps hpw.2
    rw [hphi] at hspec
    refine ProgSpec.bind_le hspec (fun o₂ regs₂ hp₂ h₂ => ProgSpec.pure ?_) (Nat.add_zero _).le
      (Nat.add_zero _).le
    -- joining the two solves
    have hdb : Disjoint (jobBuyers j) (js.foldr (fun j S => jobBuyers j ∪ S) ∅) := by
      rw [Finset.disjoint_right]
      intro x hx hxj
      have : ∀ l : List (Job n), (∀ j' ∈ l, Disjoint (jobBuyers j) (jobBuyers j')) →
          x ∈ l.foldr (fun j S => jobBuyers j ∪ S) ∅ → False := by
        intro l hl hxl
        induction l with
        | nil => simp at hxl
        | cons j' l ih =>
          rw [List.foldr_cons, Finset.mem_union] at hxl
          rcases hxl with h | h
          · exact Finset.disjoint_left.1 (hl j' List.mem_cons_self) hxj h
          · exact ih (fun j'' hj'' => hl j'' (List.mem_cons_of_mem _ hj'')) h
      exact this js (fun j' hj' => (hpw.1 j' hj').1) hx
    have hdl : Disjoint (jobLabels j) (js.foldr (fun j S => jobLabels j ∪ S) ∅) := by
      rw [Finset.disjoint_right]
      intro x hx hxj
      have : ∀ l : List (Job n), (∀ j' ∈ l, Disjoint (jobLabels j) (jobLabels j')) →
          x ∈ l.foldr (fun j S => jobLabels j ∪ S) ∅ → False := by
        intro l hl hxl
        induction l with
        | nil => simp at hxl
        | cons j' l ih =>
          rw [List.foldr_cons, Finset.mem_union] at hxl
          rcases hxl with h | h
          · exact Finset.disjoint_left.1 (hl j' List.mem_cons_self) hxj h
          · exact ih (fun j'' hj'' => hl j'' (List.mem_cons_of_mem _ hj'')) h
      exact this js (fun j' hj' => (hpw.1 j' hj').2) hx
    exact Solved.join hdb hdl hp₂ hv₁ hnil₁ h1 h3 h4 h5 h6 h7 h₂

end Jobs

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

lemma le_list_prod_of_one_le {l : List ℝ} (hl : ∀ x ∈ l, 1 ≤ x) {x : ℝ} (hx : x ∈ l) :
    x ≤ l.prod := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.prod_cons]
    have hy := hl y List.mem_cons_self
    have hl' : ∀ z ∈ l, 1 ≤ z := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have hprod : 1 ≤ l.prod := by
      clear ih hx
      induction l with
      | nil => simp
      | cons z l ih' =>
        rw [List.prod_cons]
        exact one_le_mul_of_one_le_of_one_le (hl' z List.mem_cons_self)
          (ih' (fun w hw => hl (w) (by simp at hw ⊢; tauto))
            fun w hw => hl' w (List.mem_cons_of_mem _ hw))
    rcases List.mem_cons.1 hx with rfl | hx
    · nlinarith
    · have := ih hl' hx
      nlinarith

/-! ## The children of a division as jobs -/

section Children

variable {k c : ℕ} {V : Fin n → CakeValuation} {regs regs' : List ℝ} {d : GroupData n k}
  {plan : Section4.DivPlanInput n k c} {lB L Δ : ℕ} {res : DivResult n k}

lemma childData_readers (d : GroupData n k) (ch : DivChild n k) :
    (ch.data d).readers ⊆ d.readers := by
  intro x hx
  simp only [GroupData.readers, Section4.grpSet, Finset.mem_image, Finset.mem_univ,
    true_and] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  exact ⟨ch.eB a, rfl⟩

/-- Every child of a division satisfies the physical invariants. -/
theorem DivPost.child_ok (hp : DivPost V regs regs' d plan lB L Δ res) {ch : DivChild n k}
    (hch : ch ∈ res.children) : GroupOK V regs' (ch.data d) := by
  refine ⟨hp.one_le ch hch, fun b => (hp.lab_valid ch hch b).mono (childData_readers d ch),
    (hp.bank_valid ch hch).mono (childData_readers d ch), fun b b' hne => ?_,
    fun b => (hp.bank_lab ch hch ch hch b).symm,
    fun a => (mem_childData_G d ch a _).2 (hp.M_open ch hch a), hp.pos_or_null ch hch,
    fun a b hab => hp.entry ch hch a b ((mem_childData_G d ch a b).1 hab)⟩
  exact hp.lab_disj ch hch ch hch b b' fun h => hne (ch.eL.injective h)

/-- The determinant of a child is at most that of the parent. -/
theorem DivPost.child_Z_le (hp : DivPost V regs regs' d plan lB L Δ res) {ch : DivChild n k}
    (hch : ch ∈ res.children) : (ch.data d).Z ≤ d.Z :=
  (le_list_prod_of_one_le (fun x hx => by
      obtain ⟨ch', -, rfl⟩ := List.mem_map.1 hx
      exact (ch'.data d).one_le_Z)
    (List.mem_map.2 ⟨ch, hch, rfl⟩)).trans hp.Z_prod_le

/-- The debt of a child job: the rounding cost of the division for a child with a prescribed
plan, and nothing otherwise. -/
def childDebt (C k : ℕ) (res : DivResult n k) (j : Job n) : ℕ :=
  if j.pres.isSome then divCost C k res else 0

end Children

section DivideSpec

variable {runner : OrdinaryStageRunner} {divR : DivisionRunner} {V : Fin n → CakeValuation}

/-- **A division followed by its children.** Given the budget for the division and, for every
possible result, for the children, `divideM` solves the group. -/
theorem divideM_spec (rec : Job n → ProgM n (Out n)) (depth : ℕ)
    (hrec : RecSpec runner divR V rec depth) {k c : ℕ} (d : GroupData n k)
    (plan : Section4.DivPlanInput n k c) (B : GlobalBoard n) (pre post : List (GroupState n))
    (regs : List ℝ) (t bB lB Q OpD : ℕ) (hB : B.Valid (profOf V))
    (hW : WitnessInvariant (profOf V) B) (hpl : Placed B pre post regs d)
    (hin : DivIn V regs d bB lB) (hplan : PlanOK V regs d plan) (hk : k ≤ depth + 1)
    (hkn : k ≤ n) (hsteps : t + 1 + depth * (fuelF n + 1) ≤ stepsT n)
    (hZ : d.Z < (64 / 63 : ℝ) ^ fuelF n)
    (hLb : (∑ x, (plan.cells x).length) + divR.C_div_seg * (k + 1) ^ 5 ≤
      bMax runner divR n (t + 1))
    (hLl : lB + 3 * ((∑ x, (plan.cells x).length) + divR.C_div_seg * (k + 1) ^ 5) ≤
      lMax runner divR n (t + 1))
    (hQ1 : divR.C_div_q * k ^ 3 * Section2.rounds_J k ≤ Q)
    (hQ2 : ∀ res regs', DivPost V regs regs' d plan lB (∑ x, (plan.cells x).length)
        (divR.C_div_seg * (k + 1) ^ 5) res →
      ((res.children.map (childJob d)).map fun j =>
          phi runner divR V regs' j.d (childDebt divR.C_div_q k res j)).sum +
        divCost divR.C_div_q k res ≤ Q)
    (hOp : divR.C_div_a * (k + bB + lB + (∑ x, (plan.cells x).length) + 1) ^ divR.d_div ≤ OpD) :
    ProgSpec (divideM divR rec d plan) V regs Q
      (OpD + (2 * k - 2) * (fuelF n + 1) * stepW runner divR n)
      (Solved V B pre post (Finset.univ.map d.buyer) (Finset.univ.map d.lab)) := by
  unfold divideM
  refine (ProgSpecR.bind_spec (divR.spec V regs d plan bB lB hin hplan) hQ1
    (fun res regs' hp hpost => ?_)).mono le_rfl (Nat.add_le_add_right hOp _) fun _ _ _ h => h
  set L := ∑ x, (plan.cells x).length
  obtain ⟨hB₂, hW₂⟩ := divide_board hB hW hpl hin hpost
  set B₂ := B.replace pre post (res.children.map (childGS d regs'))
    (Section1.grantBundle B.bundle (d.gs (chartSet regs d.bank)).labels
      (divGrant B d regs' res)) with hB₂def
  -- the children as jobs
  set js := res.children.map (childJob d) with hjs
  have hmemjs : ∀ j ∈ js, ∃ ch ∈ res.children, j = childJob d ch := by
    intro j hj
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hj
    exact ⟨ch, hch, rfl⟩
  have hgroups : B₂.groups = pre ++ js.map (fun j => j.d.gs (chartSet regs' j.d.bank)) ++ post := by
    show pre ++ res.children.map (childGS d regs') ++ post = _
    rw [hjs, List.map_map]; rfl
  have hbund : ∀ j ∈ js, ∀ b, B₂.bundle (j.d.lab b) = chartSet regs' (j.d.labCh b) := by
    intro j hj b
    obtain ⟨ch, hch, rfl⟩ := hmemjs j hj
    exact grantBundle_child hpost hpl.bundle hch b
  have hjobs : ∀ j ∈ js, JobOK runner divR V regs' j (t + 1)
      (childDebt divR.C_div_q k res j) ∧ j.k ≤ depth := by
    intro j hj
    obtain ⟨ch, hch, rfl⟩ := hmemjs j hj
    refine ⟨⟨hpost.child_ok hch, ⟨?_, fun b => ?_⟩, (hpost.child_Z_le hch).trans_lt hZ, ?_⟩, ?_⟩
    · exact (hpost.bank_len ch hch).trans hLb
    · exact (hpost.lab_len ch hch b).trans hLl
    · have e1 : (childJob d ch).pres = ch.pres := rfl
      unfold PresCond childDebt
      rw [e1]
      cases hq : ch.pres with
      | none => rfl
      | some q =>
        show ∃ kp u, kp ≤ n ∧ PresOK V regs' (ch.data d) q kp u ∧
          divCost divR.C_div_q k res ≤ divR.C_div_q * kp ^ 2 * u * Section2.rounds_J kp
        cases hkind : res.kind with
        | first => exact absurd hq (by rw [hpost.first_pres hkind ch hch]; simp)
        | restart u =>
          refine ⟨k, u, hkn, (hpost.restart_pres u hkind).2 ch hch q hq, ?_⟩
          rw [divCost, hkind]
    · have := hpost.size_lt ch hch
      show ch.k' ≤ depth
      omega
  have hpw : js.Pairwise (fun j j' => Disjoint (jobBuyers j) (jobBuyers j') ∧
      Disjoint (jobLabels j) (jobLabels j')) := by
    refine (List.pairwise_map).2 ((hpost.buyer_pw.and hpost.lab_pw).imp fun {ch ch'} h => ?_)
    constructor
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨a', -, ha'⟩ := Finset.mem_map.1 hx'
      exact h.1 a a' (d.buyer.injective ha').symm
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨b', -, hb'⟩ := Finset.mem_map.1 hx'
      exact h.2 b b' (d.lab.injective hb').symm
  have hspec := jobsM_spec rec depth hrec js B₂ pre post regs' (t + 1)
    (childDebt divR.C_div_q k res) hB₂ hW₂ hgroups hbund hjobs (by omega) hpw
  -- the operations of the children
  have hops : (js.map fun j => opsJ runner divR n j.k).sum ≤
      (2 * k - 2) * (fuelF n + 1) * stepW runner divR n := by
    have hsizes := hpost.sum_sizes
    have h2 := sum_two_mul_sub_le (res.children.map DivChild.k') (by
      have := hin.two_le; omega) hsizes
      (fun x hx => by obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hx; exact hpost.size_lt ch hch)
      (fun x hx => by obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hx; exact hpost.one_le ch hch)
    have e : (js.map fun j => opsJ runner divR n j.k).sum =
        ((res.children.map DivChild.k').map fun x => 2 * x - 1).sum *
          ((fuelF n + 1) * stepW runner divR n) := by
      rw [hjs, List.map_map, List.map_map, ← List.sum_map_mul_right]
      congr 1
      apply List.map_congr_left
      intro ch _
      simp [opsJ, childJob, mul_assoc]
    rw [e]
    calc ((res.children.map DivChild.k').map fun x => 2 * x - 1).sum *
          ((fuelF n + 1) * stepW runner divR n)
        ≤ (2 * k - 2) * ((fuelF n + 1) * stepW runner divR n) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (2 * k - 2) * (fuelF n + 1) * stepW runner divR n := by ring
  refine (hspec.mono (by have := hQ2 res regs' hpost; rw [← hjs] at this; omega) hops
    fun out regs'' _ h => ?_)
  -- back to the board before the division
  have hbuy : js.foldr (fun j S => jobBuyers j ∪ S) ∅ = Finset.univ.map d.buyer := by
    ext x
    have key : ∀ l : List (DivChild n k), x ∈ (l.map (childJob d)).foldr
        (fun j S => jobBuyers j ∪ S) ∅ ↔ ∃ ch ∈ l, ∃ a, d.buyer (ch.eB a) = x := by
      intro l
      induction l with
      | nil => simp
      | cons ch l ih =>
        rw [List.map_cons, List.foldr_cons, Finset.mem_union, ih]
        have hm : x ∈ jobBuyers (childJob d ch) ↔ ∃ a, d.buyer (ch.eB a) = x := by
          simp only [jobBuyers, childJob, DivChild.data, Finset.mem_map,
            Function.Embedding.trans_apply]
          exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, Finset.mem_univ _, h⟩⟩
        rw [hm]
        constructor
        · rintro (⟨a, ha⟩ | ⟨ch', hch', a, ha⟩)
          · exact ⟨ch, List.mem_cons_self, a, ha⟩
          · exact ⟨ch', List.mem_cons_of_mem _ hch', a, ha⟩
        · rintro ⟨ch', hch', a, ha⟩
          rcases List.mem_cons.1 hch' with rfl | hch'
          · exact Or.inl ⟨a, ha⟩
          · exact Or.inr ⟨ch', hch', a, ha⟩
    rw [hjs, key]
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ch, -, a, ha⟩; exact ⟨ch.eB a, ha⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨ch, hch, a', ha'⟩ := hpost.buyer_cover a
      exact ⟨ch, hch, a', by rw [ha']⟩
  have hlab : js.foldr (fun j S => jobLabels j ∪ S) ∅ = Finset.univ.map d.lab := by
    ext x
    have key : ∀ l : List (DivChild n k), x ∈ (l.map (childJob d)).foldr
        (fun j S => jobLabels j ∪ S) ∅ ↔ ∃ ch ∈ l, ∃ b, d.lab (ch.eL b) = x := by
      intro l
      induction l with
      | nil => simp
      | cons ch l ih =>
        rw [List.map_cons, List.foldr_cons, Finset.mem_union, ih]
        have hm : x ∈ jobLabels (childJob d ch) ↔ ∃ b, d.lab (ch.eL b) = x := by
          simp only [jobLabels, childJob, DivChild.data, Finset.mem_map,
            Function.Embedding.trans_apply]
          exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, Finset.mem_univ _, h⟩⟩
        rw [hm]
        constructor
        · rintro (⟨b, hb⟩ | ⟨ch', hch', b, hb⟩)
          · exact ⟨ch, List.mem_cons_self, b, hb⟩
          · exact ⟨ch', List.mem_cons_of_mem _ hch', b, hb⟩
        · rintro ⟨ch', hch', b, hb⟩
          rcases List.mem_cons.1 hch' with rfl | hch'
          · exact Or.inl ⟨b, hb⟩
          · exact Or.inr ⟨ch', hch', b, hb⟩
    rw [hjs, key]
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ch, -, b, hb⟩; exact ⟨ch.eL b, hb⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨ch, hch, b', hb'⟩ := hpost.lab_cover b
      exact ⟨ch, hch, b', by rw [hb']⟩
  refine (h.congr_sets hbuy hlab).of_step rfl fun ℓ hℓ => ?_
  show Section1.grantBundle B.bundle (d.gs (chartSet regs d.bank)).labels _ ℓ = B.bundle ℓ
  exact Section1.grantBundle_of_not_mem hℓ

end DivideSpec

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

lemma rounds_J_mono {k k' : ℕ} (h : k ≤ k') : Section2.rounds_J k ≤ Section2.rounds_J k' := by
  rw [Section2.rounds_J_eq, Section2.rounds_J_eq]
  apply Nat.mul_le_mul_left
  apply Nat.clog_mono_right
  unfold Section2.P_scale
  exact Nat.mul_le_mul_left _ (by omega)

/-- One member pays an extra `c` within its bound. -/
lemma list_sum_add_le {α : Type*} (l : List α) (f g : α → ℕ) (c : ℕ)
    (hle : ∀ x ∈ l, f x ≤ g x) (hex : ∃ x ∈ l, f x + c ≤ g x) :
    (l.map f).sum + c ≤ (l.map g).sum := by
  induction l with
  | nil => simp at hex
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨x, hx, hxc⟩ := hex
    rcases List.mem_cons.1 hx with rfl | hx
    · have := List.sum_le_sum (l := l) (f := f) (g := g)
        (fun z hz => hle z (List.mem_cons_of_mem _ hz))
      omega
    · have := ih (fun z hz => hle z (List.mem_cons_of_mem _ hz)) ⟨x, hx, hxc⟩
      have := hle y List.mem_cons_self
      omega

section Accounting

variable {runner : OrdinaryStageRunner} {divR : DivisionRunner} {V : Fin n → CakeValuation}

/-- **The queries at a division.** A group of `k` buyers, all positive on its bank, with a debt
and a stage behind it, can pay for the division and for the potentials of all children. The
cubic potential drops by at least `k² s`, which pays for the stage, a first-attempt success,
and the debt. After restarts, the rounding cost becomes the debt of the child with the
prescribed plan. The retirements of the children are bounded by those of the parent, since the
determinant factors. -/
theorem div_accounting {k c : ℕ} (d : GroupData n k) (plan : Section4.DivPlanInput n k c)
    (regs : List ℝ) (debt stage lB L Δ : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hstage : stage ≤ runner.C_ord_q * k ^ 2)
    (hdebt1 : 3 * debt ≤ 32 * (divR.C_div_q * Section2.rounds_J n) * k ^ 3)
    (hdebt2 : ∀ res regs', DivPost V regs regs' d plan lB L Δ res →
      3 * debt ≤ 32 * (divR.C_div_q * Section2.rounds_J n) * (k ^ 2 * res.s)) :
    divR.C_div_q * k ^ 3 * Section2.rounds_J k ≤
        potA runner divR n * k ^ 3 + potR runner n * retCount d.Z - debt - stage ∧
      ∀ res regs', DivPost V regs regs' d plan lB L Δ res →
        ((res.children.map (childJob d)).map fun j =>
            phi runner divR V regs' j.d (childDebt divR.C_div_q k res j)).sum +
          divCost divR.C_div_q k res ≤
        potA runner divR n * k ^ 3 + potR runner n * retCount d.Z - debt - stage := by
  set J := Section2.rounds_J n with hJ
  set Cd := divR.C_div_q with hCd
  set Cq := runner.C_ord_q with hCq
  set A := potA runner divR n with hA
  have hAeq : A = Cq + 13 * Cd * J := rfl
  have hJk : Section2.rounds_J k ≤ J := rounds_J_mono hkn
  have hk3 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  set CJ := Cd * J with hCJ
  constructor
  · -- the uniform budget of the division
    have e1 : A * k ^ 3 = Cq * k ^ 3 + 13 * (CJ * k ^ 3) := by rw [hAeq, hCJ]; ring
    have e2 : Cd * k ^ 3 * Section2.rounds_J k ≤ CJ * k ^ 3 := by
      rw [hCJ]
      calc Cd * k ^ 3 * Section2.rounds_J k = Cd * Section2.rounds_J k * k ^ 3 := by ring
        _ ≤ Cd * J * k ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hJk)
    have e3 : Cq * k ^ 2 ≤ Cq * k ^ 3 := Nat.mul_le_mul_left _ hk3
    have e4 : 32 * CJ * k ^ 3 = 32 * (CJ * k ^ 3) := by ring
    rw [e4] at hdebt1
    omega
  · intro res regs' hp
    have hs1 := hp.s_pos
    have hsk := hp.s_le
    have hdebt := hdebt2 res regs' hp
    set s := res.s with hs
    set P := k ^ 2 * s with hP
    -- the cubic drop
    set X := (res.children.map fun ch =>
      if ∀ a, 0 < (ch.data d).vc V regs' a (ch.data d).bank then ch.k' ^ 3 else 0).sum with hX
    have hXle : X + P ≤ k ^ 3 := by
      have h1 : X ≤ (k - s) ^ 2 * k := by
        calc X ≤ (res.children.map fun ch => (k - s) ^ 2 * ch.k').sum := by
              apply List.sum_le_sum
              intro ch hch
              split_ifs with hpos
              · exact pow_three_le _ _ (by have := hp.gap ch hch hpos; omega)
              · exact Nat.zero_le _
          _ = (k - s) ^ 2 * (res.children.map DivChild.k').sum := by
              rw [List.sum_map_mul_left]
          _ = (k - s) ^ 2 * k := by rw [hp.sum_sizes]
      have h2 := sq_mul_add_le_cube k s (by omega)
      rw [hP]
      calc X + k ^ 2 * s ≤ (k - s) ^ 2 * k + k ^ 2 * s := Nat.add_le_add_right h1 _
        _ ≤ k ^ 3 := by rw [add_comm]; exact h2
    -- the retirements of the children
    have hR : (res.children.map fun ch => retCount (ch.data d).Z).sum ≤ retCount d.Z := by
      have := retCount_sum_le (res.children.map fun ch => (ch.data d).Z)
        (fun x hx => by
          obtain ⟨ch, -, rfl⟩ := List.mem_map.1 hx
          exact (ch.data d).one_le_Z) hp.Z_prod_le
      rwa [List.map_map] at this
    -- the potential of the children before debts
    set term := fun ch : DivChild n k =>
      if ∀ a, 0 < (ch.data d).vc V regs' a (ch.data d).bank then
        A * ch.k' ^ 3 + potR runner n * retCount (ch.data d).Z
      else 0 with hterm
    have hterm_le : (res.children.map term).sum ≤
        A * X + potR runner n * (res.children.map fun ch => retCount (ch.data d).Z).sum := by
      rw [hX, ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
      apply List.sum_le_sum
      intro ch _
      simp only [hterm]
      split_ifs <;> simp
    have hphi_le : ∀ ch ∈ res.children,
        phi runner divR V regs' (childJob d ch).d (childDebt Cd k res (childJob d ch)) ≤
          term ch := by
      intro ch _
      exact phi_le_term runner divR V regs' (ch.data d) _
    -- common bounds
    have e1 : A * k ^ 3 = A * X + A * (k ^ 3 - X) := by
      rw [← Nat.mul_add]; congr 1; omega
    have e2 : A * P ≤ A * (k ^ 3 - X) := Nat.mul_le_mul_left _ (by omega)
    have e3 : A * P = Cq * P + 13 * (CJ * P) := by rw [hAeq, hCJ]; ring
    have e4 : stage ≤ Cq * P := hstage.trans (Nat.mul_le_mul_left _ (by
      rw [hP]; exact Nat.le_mul_of_pos_right _ hs1))
    have e5 : 32 * CJ * P = 32 * (CJ * P) := by ring
    rw [e5] at hdebt
    have hRle : potR runner n * (res.children.map fun ch => retCount (ch.data d).Z).sum ≤
        potR runner n * retCount d.Z := Nat.mul_le_mul_left _ hR
    rw [List.map_map]
    cases hkind : res.kind with
    | first =>
      have hcost : divCost Cd k res ≤ 2 * (CJ * P) := by
        simp only [divCost, hkind]
        rw [hCJ, hP]
        calc Cd * k ^ 2 * (s + 1) * Section2.rounds_J k ≤ Cd * k ^ 2 * (2 * s) * J :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hJk
          _ = 2 * (Cd * J * (k ^ 2 * s)) := by ring
      have hsum : (res.children.map ((fun j => phi runner divR V regs' j.d
          (childDebt Cd k res j)) ∘ childJob d)).sum ≤ (res.children.map term).sum :=
        List.sum_le_sum fun ch hch => hphi_le ch hch
      omega
    | restart u =>
      obtain ⟨⟨chC, hchC, hsome⟩, hpres⟩ := hp.restart_pres u hkind
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hsome
      have hok := hpres chC hchC q hq
      have hcostC : divCost Cd k res ≤ A * chC.k' ^ 3 := by
        simp only [divCost, hkind]
        have hside := hok.sides true
        have hcard : (Finset.univ.filter fun i => q.side i = true).card ≤ chC.k' :=
          (Finset.card_filter_le _ _).trans (by simp)
        have hu : 3 * u ≤ 8 * chC.k' := by omega
        have hkC : k ^ 2 ≤ 4 * chC.k' ^ 2 := by
          have := hok.half
          nlinarith
        have : 3 * (Cd * k ^ 2 * u * Section2.rounds_J k) ≤ 32 * (Cd * J * chC.k' ^ 3) := by
          calc 3 * (Cd * k ^ 2 * u * Section2.rounds_J k)
              = Cd * k ^ 2 * (3 * u) * Section2.rounds_J k := by ring
            _ ≤ Cd * (4 * chC.k' ^ 2) * (8 * chC.k') * J :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hkC) hu) hJk
            _ = 32 * (Cd * J * chC.k' ^ 3) := by ring
        have e6 : A * chC.k' ^ 3 = Cq * chC.k' ^ 3 + 13 * (Cd * J * chC.k' ^ 3) := by
          rw [hAeq]; ring
        omega
      have hposC : ∀ a, 0 < (chC.data d).vc V regs' a (chC.data d).bank := hok.pos
      have hsum : (res.children.map ((fun j => phi runner divR V regs' j.d
          (childDebt Cd k res j)) ∘ childJob d)).sum + divCost Cd k res ≤
          (res.children.map term).sum := by
        refine list_sum_add_le _ _ _ _ (fun ch hch => hphi_le ch hch) ⟨chC, hchC, ?_⟩
        have hdC : childDebt Cd k res (childJob d chC) = divCost Cd k res := by
          simp [childDebt, childJob, hq]
        simp only [Function.comp, hdC]
        show phi runner divR V regs' (chC.data d) (divCost Cd k res) + divCost Cd k res ≤ term chC
        rw [phi_pos runner divR hposC, ← hA]
        simp only [hterm, hposC, implies_true, ite_true]
        omega
      omega

end Accounting

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

/-! ## Finishing a group -/

section Finish

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- **A group finishes.** Its labels take the charts `L`, which cover the bank, and every buyer
holds an open favorite under an open matching `M`. Then every buyer receives the chart of her
label under `M`. -/
theorem finish_solved {d : GroupData n k} {B : GlobalBoard n} {pre post : List (GroupState n)}
    {regs regs' : List ℝ} (hB : B.Valid (profOf V)) (hW : WitnessInvariant (profOf V) B)
    (hpl : Placed B pre post regs d) (hok : GroupOK V regs d) (L : Fin k → Chart n)
    (hLv : ∀ b, ChartValid regs' V d.readers (L b))
    (hge : ∀ b, chartSet regs (d.labCh b) ⊆ chartSet regs' (L b))
    (hle : ∀ b, chartSet regs' (L b) ⊆ chartSet regs (d.labCh b) ∪ chartSet regs d.bank)
    (hdisj : ∀ b b', b ≠ b' → Disjoint (chartSet regs' (L b)) (chartSet regs' (L b')))
    (hcover : chartSet regs d.bank ⊆ ⋃ b, chartSet regs' (L b))
    (M : Equiv.Perm (Fin k)) (hM : ∀ a, (a, M a) ∈ d.G)
    (hfav : ∀ a b, (a, b) ∈ d.G → (V (d.buyer a)).val (chartSet regs' (L b)) ≤
      (V (d.buyer a)).val (chartSet regs' (L (M a)))) :
    Solved V B pre post (Finset.univ.map d.buyer) (Finset.univ.map d.lab)
      (outOf { d with M := M } L) regs' := by
  obtain ⟨hB', hW'⟩ := finish_board hB hW hpl hok L (fun b => (hLv b).measurableSet) hge hle hdisj
    hcover M hM hfav
  refine ⟨outOf_valid _ L hLv, fun x hx => outOf_out _ L fun a ha => hx (by
    rw [← ha]; exact Finset.mem_map_of_mem _ (Finset.mem_univ a)), _, [finGS { d with M := M }],
    hB', hW', rfl, rfl, ?_, fun ℓ hℓ => newBundle_out B d regs' L fun b hb => hℓ (by
      rw [← hb]; exact Finset.mem_map_of_mem _ (Finset.mem_univ b)), ?_⟩
  · intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact ⟨rfl, subset_rfl, subset_rfl⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    refine ⟨finGS { d with M := M }, List.mem_singleton_self _,
      Finset.mem_map_of_mem _ (Finset.mem_univ a), ?_⟩
    have hm : (finGS { d with M := M }).matching (d.buyer a) = d.lab (M a) :=
      GroupData.gs_matching (d := { d with M := M }) (S := ∅) a
    show evalBundle regs' (outOf { d with M := M } L (d.buyer a)) = newBundle B d regs' L _
    rw [outOf_buyer { d with M := M } L a, hm, newBundle_lab, Section1.evalBundle_chartSegs]

lemma chartSet_giveLabels (regs : List ℝ) (d : GroupData n k) (b₀ b : Fin k) :
    chartSet regs (giveLabels d b₀ b) =
      if b = b₀ then chartSet regs (d.labCh b) ∪ chartSet regs d.bank
      else chartSet regs (d.labCh b) := by
  unfold giveLabels
  split_ifs <;> simp [Section1.chartSet_append]

lemma giveLabels_valid {regs : List ℝ} {d : GroupData n k} (hok : GroupOK V regs d)
    (b₀ b : Fin k) : ChartValid regs V d.readers (giveLabels d b₀ b) := by
  unfold giveLabels
  split_ifs
  · exact (hok.lab_valid b).append hok.bank_valid (hok.lab_bank b)
  · exact hok.lab_valid b

/-- **Finishing by giving the bank to one label**, when every buyer already holds an open
favorite in actual values and nobody values the bank except possibly a sole buyer. -/
theorem give_solved {d : GroupData n k} {B : GlobalBoard n} {pre post : List (GroupState n)}
    {regs : List ℝ} (hB : B.Valid (profOf V)) (hW : WitnessInvariant (profOf V) B)
    (hpl : Placed B pre post regs d) (hok : GroupOK V regs d) (b₀ : Fin k)
    (hfav : ∀ a b, (a, b) ∈ d.G →
      (V (d.buyer a)).val (chartSet regs (giveLabels d b₀ b)) ≤
        (V (d.buyer a)).val (chartSet regs (giveLabels d b₀ (d.M a)))) :
    Solved V B pre post (Finset.univ.map d.buyer) (Finset.univ.map d.lab)
      (outOf d (giveLabels d b₀)) regs := by
  refine finish_solved hB hW hpl hok _ (giveLabels_valid hok b₀) (fun b => ?_) (fun b => ?_)
    (fun b b' hne => ?_) ?_ d.M hok.M_open hfav
  · rw [chartSet_giveLabels]; split_ifs <;> simp
  · rw [chartSet_giveLabels]; split_ifs <;> simp
  · rw [chartSet_giveLabels, chartSet_giveLabels]
    have h1 := hok.lab_disj b b' hne
    split_ifs with hb hb'
    · exact absurd (hb.trans hb'.symm) hne
    · exact Disjoint.union_left h1 (hok.lab_bank b').symm
    · exact Disjoint.union_right h1 (hok.lab_bank b)
    · exact h1
  · intro x hx
    refine Set.mem_iUnion.2 ⟨b₀, ?_⟩
    rw [chartSet_giveLabels, ite_eq_left rfl]
    exact Or.inr hx

/-- A sole buyer takes her label and the bank. -/
theorem single_solved {d : GroupData n k} {B : GlobalBoard n} {pre post : List (GroupState n)}
    {regs : List ℝ} (hB : B.Valid (profOf V)) (hW : WitnessInvariant (profOf V) B)
    (hpl : Placed B pre post regs d) (hok : GroupOK V regs d) (hk : k = 1) (hk0 : k ≠ 0) :
    Solved V B pre post (Finset.univ.map d.buyer) (Finset.univ.map d.lab) (finishOut d hk0)
      regs := by
  refine give_solved hB hW hpl hok _ fun a b _ => ?_
  have : ∀ x y : Fin k, x = y := fun x y => Fin.ext (by have := x.2; have := y.2; omega)
  rw [this b (d.M a)]

/-- An all-null group finishes by giving the bank to the label of its first buyer. -/
theorem null_solved {d : GroupData n k} {B : GlobalBoard n} {pre post : List (GroupState n)}
    {regs : List ℝ} (hB : B.Valid (profOf V)) (hW : WitnessInvariant (profOf V) B)
    (hpl : Placed B pre post regs d) (hok : GroupOK V regs d)
    (hnull : ∀ a, d.vc V regs a d.bank = 0) (hk0 : k ≠ 0) :
    Solved V B pre post (Finset.univ.map d.buyer) (Finset.univ.map d.lab) (finishOut d hk0)
      regs := by
  refine give_solved hB hW hpl hok _ fun a b hab => ?_
  have hent := hok.entry a b hab
  have h0 := hnull a
  unfold GroupData.vc at hent h0
  rw [h0, mul_zero] at hent
  have hval : ∀ b', (V (d.buyer a)).val (chartSet regs (giveLabels d (d.M ⟨0, by omega⟩) b')) =
      (V (d.buyer a)).val (chartSet regs (d.labCh b')) := by
    intro b'
    rw [chartSet_giveLabels]
    split_ifs
    · exact Section1.ValProfile.union_eq_of_null (profOf V) _ (hok.lab_bank b')
        (hok.lab_valid b').measurableSet hok.bank_valid.measurableSet h0
    · rfl
  rw [hval, hval]
  linarith

end Finish

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

/-! ## Auxiliary facts for the loop -/

section Aux

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma Placed.mono {B : GlobalBoard n} {pre post : List (GroupState n)} {regs regs' : List ℝ}
    {d : GroupData n k} (h : Placed B pre post regs d) (hok : GroupOK V regs d)
    (hp : regs <+: regs') : Placed B pre post regs' d :=
  ⟨by rw [hok.bank_valid.chartSet_of_isPrefix hp]; exact h.split,
    fun b => by rw [(hok.lab_valid b).chartSet_of_isPrefix hp]; exact h.bundle b⟩

/-- The regime of an ordinary division: a measured split with `β ≥ (1000 k)^{-5100}`. -/
theorem regime_of_split {c : ℕ} (hk : 2 ≤ k) {G : Fin k → Fin k → Prop} {M : Equiv.Perm (Fin k)}
    {pos : Finset (Fin k)} {side : Fin k → Bool} {pre : Fin k → Fin k → ℝ} {w : Fin k → Fin c → ℝ}
    {rate : Fin c → Fin k → ℝ} {S β : ℝ}
    (hms : Section4.MeasuredSplit G M pos side pre w rate S β)
    (hβ : ((1000 * k : ℕ) : ℝ)⁻¹ ^ 5100 ≤ β) : Section2.ValidDivRegime k S β := by
  refine ⟨hk, hms.beta_le, ?_, Or.inl ?_⟩
  · obtain ⟨i, hi, -⟩ := hms.two_groups
    have hsum := hms.cell_sum i hi
    have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · simp at hsum
      · exact h
    have := hms.unspent ⟨0, hc⟩
    have h0 : 0 ≤ ∑ ℓ, rate ⟨0, hc⟩ ℓ := Finset.sum_nonneg fun ℓ _ => hms.rate_nonneg _ ℓ
    linarith
  · have hb0 : Section2.b0 = 5100 := by unfold Section2.b0; rfl
    have hgen : ∀ e : ℕ, ((Section2.P_scale k : ℕ) : ℝ)⁻¹ ^ e ≤ ((1000 * k : ℕ) : ℝ)⁻¹ ^ e := by
      intro e
      have hk0 : (0 : ℝ) < ((1000 * k : ℕ) : ℝ) := by
        have : 0 < 1000 * k := by omega
        exact_mod_cast this
      have hle : ((1000 * k : ℕ) : ℝ) ≤ ((Section2.P_scale k : ℕ) : ℝ) := by
        have := Section2.thousand_k_le_P k
        push_cast
        exact this
      exact pow_le_pow_left₀ (inv_nonneg.2 (Nat.cast_nonneg _)) (inv_anti₀ hk0 hle) e
    rw [← hb0] at hβ
    exact (hgen Section2.b0).trans hβ

lemma segΔ_ge (runner : OrdinaryStageRunner) (divR : DivisionRunner) (hkn : k ≤ n) :
    runner.C_ord_seg * (k + 1) ^ 5 + divR.C_div_seg * (k + 1) ^ 5 ≤ segΔ runner divR n := by
  unfold segΔ
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)

end Aux

/-! ## The life of a group -/

section Loop

variable {runner : OrdinaryStageRunner} {divR : DivisionRunner} {V : Fin n → CakeValuation}

/-- **The life of a group without a prescribed plan**, by induction on the retirements left. -/
theorem groupLoopM_spec (rec : Job n → ProgM n (Out n)) (depth : ℕ)
    (hrec : RecSpec runner divR V rec depth) :
    ∀ (fuel : ℕ) {k : ℕ} (d : GroupData n k) (B : GlobalBoard n)
      (pre post : List (GroupState n)) (regs : List ℝ) (t : ℕ),
      B.Valid (profOf V) → WitnessInvariant (profOf V) B → Placed B pre post regs d →
      GroupOK V regs d → LenOK d (bMax runner divR n t) (lMax runner divR n t) →
      d.Z < (64 / 63 : ℝ) ^ fuel → fuel ≤ fuelF n → k ≤ depth + 1 → k ≤ n →
      t + (fuel + 1) + depth * (fuelF n + 1) ≤ stepsT n →
      ProgSpec (groupLoopM runner divR rec fuel k d) V regs (phi runner divR V regs d 0)
        (opsL runner divR n k fuel)
        (Solved V B pre post (Finset.univ.map d.buyer) (Finset.univ.map d.lab)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k d B pre post regs t _ _ _ _ _ hZ
    have := d.one_le_Z
    rw [pow_zero] at hZ
    exact absurd hZ (not_lt.2 this)
  | succ f ih =>
    intro k d B pre post regs t hB hW hpl hok hlen hZ hfuel hk hkn hsteps
    rw [groupLoopM.eq_2]
    refine ProgSpec.dite' (fun hk0 => absurd hk0 (by have := hok.one_le; omega))
      (fun hk0 => ?_)
    refine ProgSpec.ite' (fun hk1 => ProgSpec.pure_le (single_solved hB hW hpl hok hk1 hk0))
      (fun hk1 => ?_)
    have hk2 : 2 ≤ k := by have := hok.one_le; omega
    set a₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩ with ha₀
    -- the static operation budget
    set W := stepW runner divR n with hW'
    set T := stepsT n
    have htT : t + 1 ≤ T := by omega
    have hbT : bMax runner divR n t ≤ bMax runner divR n T := bMax_mono runner divR n (by omega)
    have hb1T : bMax runner divR n (t + 1) ≤ bMax runner divR n T := bMax_mono runner divR n htT
    have hlT : lMax runner divR n t ≤ lMax runner divR n T := lMax_mono runner divR n (by omega)
    have hl1T : lMax runner divR n (t + 1) ≤ lMax runner divR n T := lMax_mono runner divR n htT
    set Wo := bMax runner divR n T + 3 with hWo
    set Wr := runner.C_ord_a * (n + bMax runner divR n T + lMax runner divR n T + 1) ^
      runner.d_ord with hWr
    set Wm := favW runner divR n with hWm
    set Wd := divR.C_div_a * (n + 3 * bMax runner divR n T + 3 * lMax runner divR n T + 1) ^
      divR.d_div with hWd
    have hWsum : W = Wo + Wr + Wm + Wd := rfl
    have hopsL : opsL runner divR n k (f + 1) = W + opsL runner divR n k f :=
      (opsL_retire runner divR n k f).symm
    have hopsLf : (2 * k - 2) * (fuelF n + 1) * W ≤ opsL runner divR n k f := by
      show _ ≤ (f + 1) * W + (2 * k - 2) * (fuelF n + 1) * W
      omega
    have hlen0 : d.bank.length + 3 ≤ Wo := by have := hlen.1; omega
    have hRo : runner.C_ord_a * (k + bMax runner divR n t + lMax runner divR n t + 1) ^
        runner.d_ord ≤ Wr :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    -- reading the first buyer's value of the bank
    refine ProgSpec.bind_sub (Section1.totalChartValM_spec hok.bank_valid
      (d.buyer_mem_readers a₀)) (Nat.zero_le _) (by omega) fun tot regs₁ hp₁ htot => ?_
    refine ProgSpec.bind_sub (emitConst_spec (n := n) (V := V) (regs := regs₁) 0) (Nat.zero_le _)
      (by omega) fun z regs₂ hp₂ hz => ?_
    refine ProgSpec.bind_sub (emitLt_spec hz.1 (lt_length_of_isPrefix hp₂ htot.1))
      (Nat.zero_le _) (by omega) fun b regs₃ hp₃ hb => ?_
    obtain ⟨hr₃, hbt, hbf⟩ := hb
    subst regs₃
    have hp : regs <+: regs₂ := hp₁.trans hp₂
    have hval : evalReg regs₂ tot = d.vc V regs a₀ d.bank := by
      rw [evalReg_of_isPrefix hp₂ htot.1, htot.2]; rfl
    have hz0 : evalReg regs₂ z = 0 := by rw [hz.2]; simp
    have hok₂ := hok.mono hp
    have hpl₂ := hpl.mono hok hp
    have hphi₂ : phi runner divR V regs₂ d 0 = phi runner divR V regs d 0 :=
      phi_of_isPrefix hok hp 0
    rw [← hphi₂]
    refine ProgSpec.ite' (fun hbtrue => ?_) (fun hbfalse => ?_)
    swap
    · -- the first buyer is null on the bank, so the whole group is null
      have hle0 : d.vc V regs a₀ d.bank ≤ 0 := by
        have := hbf.1 (by simpa using hbfalse)
        rwa [hval, hz0] at this
      have hnull : ∀ a, d.vc V regs₂ a d.bank = 0 := by
        rcases hok₂.pos_or_null with hpos | hnull
        · exact absurd (hpos a₀) (by rw [d.vc_of_isPrefix hok.bank_valid hp]; linarith)
        · exact hnull
      exact ProgSpec.pure_le (null_solved hB hW hpl₂ hok₂ hnull hk0)
    -- all buyers are positive on the bank: an ordinary stage
    have hpos : ∀ a, 0 < d.vc V regs₂ a d.bank := by
      have hlt : 0 < d.vc V regs a₀ d.bank := by
        have := hbt.1 hbtrue
        rwa [hval, hz0] at this
      rcases hok₂.pos_or_null with hpos | hnull
      · exact hpos
      · exact absurd (hnull a₀) (by rw [d.vc_of_isPrefix hok.bank_valid hp]; linarith)
    have hphi : phi runner divR V regs₂ d 0 =
        potA runner divR n * k ^ 3 + potR runner n * retCount d.Z := by
      rw [phi_pos runner divR hpos]; rfl
    rw [hphi]
    have hk3 : runner.C_ord_q * k ^ 2 ≤ potA runner divR n * k ^ 3 := by
      unfold potA
      calc runner.C_ord_q * k ^ 2 ≤ runner.C_ord_q * k ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    refine ProgSpec.bind_sub (runner.spec V regs₂ d (bMax runner divR n t) (lMax runner divR n t)
      ⟨hk2, hok₂, hpos, hlen⟩) (by omega) (by omega) fun out regs₄ hp₄ hpost => ?_
    have hΔ := segΔ_ge runner divR hkn
    have hbsucc := bMax_succ runner divR n t
    have hlsucc := lMax_succ runner divR n t
    cases out with
    | terminalDone L =>
      obtain ⟨hgf, M, hM, hfav⟩ := hpost
      -- every buyer holds an open favorite under `M`, so the program finds such a matching
      have hWm' : k ^ 3 * (2 * (lMax runner divR n t + bMax runner divR n t +
          runner.C_ord_seg * (k + 1) ^ 5) + 3) ≤ Wm := by
        show _ ≤ n ^ 3 * (2 * (lMax runner divR n T + bMax runner divR n T +
          segΔ runner divR n) + 3)
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hkn 3) (by omega)
      refine ProgSpec.bind_sub (favMatchingM_spec hgf.lab_valid hgf.lab_len ⟨M, hM, hfav⟩)
        (Nat.zero_le _) (by omega) fun M' regs₅ hp₅ hM' => ProgSpec.pure_le ?_
      obtain ⟨hM'G, hfav'⟩ := hM'
      refine (finish_solved hB hW hpl₂ hok₂ L hgf.lab_valid hgf.lab_ge hgf.lab_le hgf.lab_disj
        (fun x hx => ?_) M' hM'G hfav').mono hp₅
      rcases hgf.cover hx with h | h
      · exact h
      · simp [Section1.chartSet_nil] at h
    | retired L U G M =>
      obtain ⟨hgf, hGsub, hZG, hMG, hposU, hentry, hwit⟩ := hpost
      set d' := retiredData d L U G M with hd'
      -- the board after the retirement
      have hv' : (d'.gs (chartSet regs₄ U)).Valid :=
        d'.gs_valid hok.one_le hMG hgf.bank_valid.measurableSet
      obtain ⟨hB', hW''⟩ := phys_step (g' := d'.gs (chartSet regs₄ U)) hB hW hpl₂ L
        (chartSet regs₄ U) rfl rfl hv' rfl (fun b => (hgf.lab_valid b).measurableSet) hgf.lab_ge
        hgf.lab_le hgf.lab_disj (fun b => (hgf.lab_bank b).symm) hgf.bank_le hgf.cover
        (fun h => absurd h (by simp [GroupData.gs])) (fun a b hab hno => by
          have hnot : (a, b) ∉ G := fun h => hno (GroupData.gs_openEdge.2 h)
          have hm : (d'.gs (chartSet regs₄ U)).matching (d.buyer a) = d.lab (M a) :=
            GroupData.gs_matching (d := d') _ a
          rw [hm, newBundle_lab]
          exact hwit a b hab hnot)
      set B' := B.replace pre post [d'.gs (chartSet regs₄ U)] (newBundle B d regs₄ L)
      have hpl' : Placed B' pre post regs₄ d' :=
        ⟨by
          show pre ++ [d'.gs (chartSet regs₄ U)] ++ post = pre ++ d'.gs (chartSet regs₄ U) :: post
          simp, fun b => newBundle_lab B d regs₄ L b⟩
      have hok' : GroupOK V regs₄ d' :=
        ⟨hok.one_le, hgf.lab_valid, hgf.bank_valid, hgf.lab_disj, hgf.lab_bank, hMG,
          Or.inl hposU, hentry⟩
      have hlen' : LenOK d' (bMax runner divR n (t + 1)) (lMax runner divR n (t + 1)) := by
        refine ⟨?_, fun b => ?_⟩
        · have := hgf.bank_len
          show U.length ≤ _
          omega
        · have := hgf.lab_len b
          show (L b).length ≤ _
          omega
      have hZ1 : (1 : ℝ) ≤ d'.Z := d'.one_le_Z
      have hZ' : d'.Z < (64 / 63 : ℝ) ^ f := by
        have : d'.Z ≤ 63 / 64 * d.Z := hZG
        have h64 : (63 / 64 : ℝ) * (64 / 63) ^ (f + 1) = (64 / 63) ^ f := by
          rw [pow_succ]; ring
        nlinarith
      have hret : retCount d'.Z + 1 ≤ retCount d.Z := retCount_retire hZ1 hZG
      have hphi' : phi runner divR V regs₄ d' 0 =
          potA runner divR n * k ^ 3 + potR runner n * retCount d'.Z := by
        rw [phi_pos runner divR hposU]; rfl
      have hRc : runner.C_ord_q * k ^ 2 ≤ potR runner n := by
        unfold potR; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkn 2)
      have hRc' : potR runner n * retCount d'.Z + runner.C_ord_q * k ^ 2 ≤
          potR runner n * retCount d.Z := by
        calc potR runner n * retCount d'.Z + runner.C_ord_q * k ^ 2
            ≤ potR runner n * retCount d'.Z + potR runner n := Nat.add_le_add_left hRc _
          _ = potR runner n * (retCount d'.Z + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hret
      have hspec := ih d' B' pre post regs₄ (t + 1) hB' hW'' hpl' hok' hlen' hZ' (by omega) hk hkn
        (by omega)
      rw [hphi'] at hspec
      refine (hspec.mono (by omega) (by omega) fun out regs₅ _ h => ?_)
      exact h.of_step rfl fun ℓ hℓ => newBundle_out B d regs₄ L fun b hb => hℓ (by
        rw [← hb]; exact Finset.mem_map_of_mem _ (Finset.mem_univ b))
    | split L U c plan =>
      obtain ⟨hgf, hc4, hMG, hposiff, hnullfav, hcells, S, β, hβ, hvalid⟩ := hpost
      set d' := splitData d L U plan with hd'
      have hv' : (d'.gs (chartSet regs₄ U)).Valid :=
        d'.gs_valid hok.one_le hMG hgf.bank_valid.measurableSet
      obtain ⟨hB', hW''⟩ := phys_step (g' := d'.gs (chartSet regs₄ U)) hB hW hpl₂ L
        (chartSet regs₄ U) rfl rfl hv' rfl (fun b => (hgf.lab_valid b).measurableSet) hgf.lab_ge
        hgf.lab_le hgf.lab_disj (fun b => (hgf.lab_bank b).symm) hgf.bank_le hgf.cover
        (fun h => absurd h (by simp [GroupData.gs]))
        (fun a b hab hno => absurd (GroupData.gs_openEdge (d := d').2 hab) hno)
      set B' := B.replace pre post [d'.gs (chartSet regs₄ U)] (newBundle B d regs₄ L)
      have hpl' : Placed B' pre post regs₄ d' :=
        ⟨by
          show pre ++ [d'.gs (chartSet regs₄ U)] ++ post = pre ++ d'.gs (chartSet regs₄ U) :: post
          simp, fun b => newBundle_lab B d regs₄ L b⟩
      set L₀ := ∑ x, (plan.cells x).length
      set Δo := runner.C_ord_seg * (k + 1) ^ 5
      set Δd := divR.C_div_seg * (k + 1) ^ 5
      have hin : DivIn V regs₄ d' (bMax runner divR n t + Δo)
          (lMax runner divR n t + bMax runner divR n t + Δo) :=
        ⟨hk2, hgf.lab_valid, hgf.bank_valid, hgf.lab_disj, hgf.lab_bank, hMG,
          fun a ha b hab => hnullfav a (fun h => by
            have := (hposiff a).1 h
            change 0 < d.vc V regs₄ a U at this
            change d.vc V regs₄ a U = 0 at ha
            linarith) b hab, hgf.bank_len, hgf.lab_len⟩
      have hplan : PlanOK V regs₄ d' plan :=
        ⟨hc4, rfl, hposiff, S, β, hvalid, regime_of_split hk2 hvalid.split hβ⟩
      obtain ⟨hQ1, hQ2⟩ := div_accounting (runner := runner) (divR := divR) (V := V) d' plan
        regs₄ 0 (runner.C_ord_q * k ^ 2) (lMax runner divR n t + bMax runner divR n t + Δo) L₀
        Δd hk2 hkn le_rfl (by simp) (fun _ _ _ => by simp)
      have hZd' : d'.Z = d.Z := rfl
      rw [hZd'] at hQ1 hQ2
      have hspec := divideM_spec rec depth hrec d' plan B' pre post regs₄ t
        (bMax runner divR n t + Δo) (lMax runner divR n t + bMax runner divR n t + Δo) _ Wd hB'
        hW'' hpl' hin hplan hk hkn (by omega) (by rw [hZd']; exact hZ.trans_le (pow_le_pow_right₀
          (by norm_num) hfuel)) (by omega) (by omega) hQ1 hQ2
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hk1W : (2 * k - 2) * (fuelF n + 1) * stepW runner divR n =
          (2 * k - 2) * (fuelF n + 1) * W := rfl
      refine (hspec.mono (by omega) (by omega) fun out regs₅ _ h => ?_)
      exact h.of_step rfl fun ℓ hℓ => newBundle_out B d regs₄ L fun b hb => hℓ (by
        rw [← hb]; exact Finset.mem_map_of_mem _ (Finset.mem_univ b))

end Loop

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

section Solve

variable {runner : OrdinaryStageRunner} {divR : DivisionRunner} {V : Fin n → CakeValuation}

/-- The debt of a prescribed plan is at most `(32/3) C_div J k² s` for every division of the
child, since the sides of the plan hold more than `3u/8` buyers and the child holds more than half
of the parent. -/
lemma debt_bounds {k kp u debt : ℕ} {d : GroupData n k} {q : Section4.DivPlanInput n k 1}
    {regs : List ℝ} (hq : PresOK V regs d q kp u) (hkp : kp ≤ n)
    (hdebt : debt ≤ divR.C_div_q * kp ^ 2 * u * Section2.rounds_J kp) (s : ℕ)
    (hs : ∃ b : Bool, (Finset.univ.filter fun i => q.side i = b).card ≤ s) :
    3 * debt ≤ 32 * (divR.C_div_q * Section2.rounds_J n) * (k ^ 2 * s) := by
  obtain ⟨b, hb⟩ := hs
  have hside := hq.sides b
  have hu : 3 * u ≤ 8 * s := by omega
  have hkk : kp ^ 2 ≤ 4 * k ^ 2 := by have := hq.half; nlinarith
  have hJ : Section2.rounds_J kp ≤ Section2.rounds_J n := rounds_J_mono hkp
  calc 3 * debt ≤ 3 * (divR.C_div_q * kp ^ 2 * u * Section2.rounds_J kp) := by omega
    _ = divR.C_div_q * kp ^ 2 * (3 * u) * Section2.rounds_J kp := by ring
    _ ≤ divR.C_div_q * (4 * k ^ 2) * (8 * s) * Section2.rounds_J n :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hkk) hu) hJ
    _ = 32 * (divR.C_div_q * Section2.rounds_J n) * (k ^ 2 * s) := by ring

/-- **The solver of Section 5**: `solveM` with `depth` levels meets `RecSpec` at `depth`. -/
theorem solveM_spec : ∀ depth : ℕ,
    RecSpec runner divR V (solveM runner divR (fuelF n) depth) depth
  | 0 => by
    intro j _ _ _ _ _ _ _ _ _ hjob hk _
    exact absurd hjob.ok.one_le (by omega)
  | depth + 1 => by
    intro j B pre post regs t debt hB hW hpl hjob hk hsteps
    have IH := solveM_spec depth
    have hdn : depth + 1 ≤ n := by
      have : (depth + 1) * (fuelF n + 1) ≤ n * (fuelF n + 1) := by
        unfold stepsT at hsteps; omega
      exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos _)
    have hkn : j.k ≤ n := hk.trans hdn
    have hpres := hjob.pres
    unfold PresCond at hpres
    simp only [solveM]
    cases hj : j.pres with
    | none =>
      rw [hj] at hpres
      subst hpres
      have h := groupLoopM_spec (solveM runner divR (fuelF n) depth) depth IH (fuelF n) j.d B pre
        post regs t hB hW hpl hjob.ok hjob.len hjob.zf le_rfl hk hkn (by
          have : (depth + 1) * (fuelF n + 1) = (fuelF n + 1) + depth * (fuelF n + 1) := by ring
          omega)
      rw [opsL_F runner divR n hjob.ok.one_le] at h
      exact h
    | some q =>
      rw [hj] at hpres
      obtain ⟨kp, u, hkp, hq, hdebt⟩ := hpres
      obtain ⟨S, β, hvalid, hreg⟩ := hq.plan_ok.valid
      have hk2 : 2 ≤ j.k := hreg.two_le
      have hpos := hq.pos
      set W := stepW runner divR n with hW'
      set T := stepsT n
      have htT : t + 1 ≤ T := by
        have : (depth + 1) * (fuelF n + 1) = (fuelF n + 1) + depth * (fuelF n + 1) := by ring
        omega
      have hin : DivIn V regs j.d (bMax runner divR n t) (lMax runner divR n t) :=
        ⟨hk2, hjob.ok.lab_valid, hjob.ok.bank_valid, hjob.ok.lab_disj, hjob.ok.lab_bank,
          hjob.ok.M_open, fun a ha => absurd ha (hpos a).ne', hjob.len⟩
      have hL : (∑ x : Fin 1, (q.cells x).length) ≤ bMax runner divR n t := by
        rw [Fin.sum_univ_one]; exact hq.cell_len.trans hjob.len.1
      have hΔ := segΔ_ge runner divR hkn
      have hbsucc := bMax_succ runner divR n t
      have hlsucc := lMax_succ runner divR n t
      have hbT : bMax runner divR n t ≤ bMax runner divR n T := bMax_mono runner divR n (by omega)
      have hlT : lMax runner divR n t ≤ lMax runner divR n T := lMax_mono runner divR n (by omega)
      have hdebt1 : 3 * debt ≤ 32 * (divR.C_div_q * Section2.rounds_J n) * j.k ^ 3 := by
        have := debt_bounds (divR := divR) hq hkp hdebt j.k ⟨true, (Finset.card_filter_le _ _).trans
          (by simp)⟩
        calc 3 * debt ≤ 32 * (divR.C_div_q * Section2.rounds_J n) * (j.k ^ 2 * j.k) := this
          _ = 32 * (divR.C_div_q * Section2.rounds_J n) * j.k ^ 3 := by ring
      obtain ⟨hQ1, hQ2⟩ := div_accounting (runner := runner) (divR := divR) (V := V) j.d q regs
        debt 0 (lMax runner divR n t) (∑ x, (q.cells x).length)
        (divR.C_div_seg * (j.k + 1) ^ 5) hk2 hkn (Nat.zero_le _) hdebt1
        (fun res regs' hp => debt_bounds hq hkp hdebt res.s (hp.side_le hq.pos_univ))
      have hphi : phi runner divR V regs j.d debt =
          potA runner divR n * j.k ^ 3 + potR runner n * retCount j.d.Z - debt - 0 := by
        rw [phi_pos runner divR hpos]; rfl
      have hspec := divideM_spec (solveM runner divR (fuelF n) depth) depth IH j.d q B pre post
        regs t (bMax runner divR n t) (lMax runner divR n t) _
        (divR.C_div_a * (n + 3 * bMax runner divR n T + 3 * lMax runner divR n T + 1) ^
          divR.d_div) hB hW hpl hin hq.plan_ok hk hkn (by
          have : (depth + 1) * (fuelF n + 1) = (fuelF n + 1) + depth * (fuelF n + 1) := by ring
          omega) hjob.zf (by omega) (by omega) hQ1 hQ2
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      rw [← hphi] at hspec
      refine hspec.mono le_rfl ?_ fun _ _ _ h => h
      have hWd : divR.C_div_a * (n + 3 * bMax runner divR n T + 3 * lMax runner divR n T + 1) ^
          divR.d_div ≤ W := Nat.le_add_left _ _
      have hFW : W ≤ (fuelF n + 1) * W := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have e : opsJ runner divR n j.k =
          (fuelF n + 1) * W + (2 * j.k - 2) * (fuelF n + 1) * W := by
        unfold opsJ
        have : 2 * j.k - 1 = 1 + (2 * j.k - 2) := by omega
        rw [this]; ring
      rw [e]
      have hk1W : (2 * j.k - 2) * (fuelF n + 1) * stepW runner divR n =
          (2 * j.k - 2) * (fuelF n + 1) * W := rfl
      omega

end Solve

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

/-! ## The final allocation -/

section Final

variable {V : Fin n → CakeValuation}

/-- **Exact envy-freeness at the end** (lines 812–814). Once the root group is solved, every
buyer holds the bundle of her matched label in her terminal group, and the zero-total buyers hold
nothing. By the witness argument of Section 1 this allocation is complete and exactly
envy-free. -/
theorem final_alloc {S : Finset (Fin n)} (hne : S.Nonempty) {out : Out n} {regs' : List ℝ}
    (h : Solved V (Section1.initBoard S) [] [] S S out regs') :
    ValidRegBundles regs' out ∧ IsCompleteEnvyFree V (evalAlloc regs' out) := by
  obtain ⟨hv, hnil, B', cs, h1, h2, h3, h4, h5, -, h7⟩ := h
  have hgroups : B'.groups = cs := by rw [h4]; simp
  have hT : ∀ g ∈ B'.groups, g.isTerminal = true := fun g hg => (h5 g (hgroups ▸ hg)).1
  have hpos : B'.posBuyers = S := h3
  have halloc : ∀ i, evalAlloc regs' out i = B'.finalAlloc i := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨c, hc, hic, he⟩ := h7 i hi
      rw [Section1.GlobalBoard.finalAlloc_eq h1 (hgroups ▸ hc) hic]
      exact he
    · rw [Section1.GlobalBoard.finalAlloc_of_not_mem h1 (by rw [hpos]; exact hi)]
      show evalBundle regs' (out i) = ∅
      rw [hnil i hi]
      simp [evalBundle]
  have hX : evalAlloc regs' out = B'.finalAlloc := funext halloc
  refine ⟨fun i I hI => hv i I hI, ⟨⟨ValidRegBundles.isCakeBundle fun i I hI => hv i I hI, ?_⟩,
    ?_, ?_⟩⟩
  · intro i j hij
    rw [hX]
    exact Section1.GlobalBoard.finalAlloc_pairwiseDisjoint h1 hij
  · show (⋃ i, evalAlloc regs' out i) = Cake
    rw [hX, Section1.GlobalBoard.iUnion_finalAlloc h1 hT (by rw [hpos]; exact hne)]
    rfl
  · intro i j
    rw [hX]
    exact Section1.GlobalBoard.finalAlloc_envyFree h1 h2 hT i j

/-- The allocation when all totals are zero: buyer `0` takes the whole cake. -/
theorem zero_alloc (hn : 1 ≤ n) {regs : List ℝ} {z one : Reg} (hz : z < regs.length)
    (hone : one < regs.length) (hz0 : evalReg regs z = 0) (hone1 : evalReg regs one = 1)
    (hzero : ∀ i, (V i).val (Set.Icc 0 1) = 0) :
    ValidRegBundles regs (zeroOut (n := n) z one) ∧
      IsCompleteEnvyFree V (evalAlloc regs (zeroOut z one)) := by
  have : NeZero n := ⟨by omega⟩
  have hI : ValidRegInterval regs ⟨.Icc, z, one⟩ :=
    ⟨hz, hone, by simp [hz0], by simp [hz0, hone1], by simp [hone1]⟩
  have hvalid : ValidRegBundles regs (zeroOut (n := n) z one) := by
    intro i I hI'
    unfold zeroOut at hI'
    split_ifs at hI'
    · rw [List.mem_singleton] at hI'; subst hI'; exact hI
    · simp at hI'
  have hX : evalAlloc regs (zeroOut (n := n) z one) = Section1.zeroAlloc (n := n) := by
    funext i
    unfold evalAlloc zeroOut Section1.zeroAlloc
    by_cases hi : i = 0
    · have : i.val = 0 := by rw [hi]; rfl
      simp only [this, ite_true]
      simp [evalBundle, RegInterval.toSet, IntervalKind.toSet, hz0, hone1, hi]
    · have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp only [this, hi, ite_false]
      simp [evalBundle]
  refine ⟨hvalid, ⟨⟨ValidRegBundles.isCakeBundle hvalid, ?_⟩, ?_, ?_⟩⟩
  · rw [hX]; exact Section1.zeroAlloc_pairwiseDisjoint
  · show (⋃ i, evalAlloc regs (zeroOut z one) i) = Cake
    rw [hX, Section1.iUnion_zeroAlloc]; rfl
  · intro i j
    rw [hX]
    exact Section1.zeroAlloc_envyFree (profOf V) hzero i j

end Final

/-! ## The initial group -/

section Root

variable {V : Fin n → CakeValuation}

lemma rootData_buyer_range (S : Finset (Fin n)) (U : Chart n) :
    Finset.univ.map (rootData S U).buyer = S := by
  ext x
  simp only [rootData, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩; exact S.orderEmbOfFin_mem rfl a
  · intro hx
    obtain ⟨a, ha⟩ := (Finset.range_orderEmbOfFin S rfl ▸ hx : x ∈ Set.range (S.orderEmbOfFin rfl))
    exact ⟨a, ha⟩

/-- The initial group on the board is the group of Theorem A. -/
theorem root_gs (S : Finset (Fin n)) (U : Chart n) :
    (rootData S U).gs (Set.Icc 0 1) = Section1.initGroup S := by
  have hb := rootData_buyer_range S U
  unfold GroupData.gs Section1.initGroup
  congr 1
  · funext i ℓ
    apply propext
    constructor
    · rintro ⟨a, b, -, rfl, rfl⟩
      have h1 : (rootData S U).buyer a ∈ Finset.univ.map (rootData S U).buyer :=
        Finset.mem_map_of_mem _ (Finset.mem_univ a)
      have h2 : (rootData S U).lab b ∈ Finset.univ.map (rootData S U).buyer :=
        Finset.mem_map_of_mem _ (Finset.mem_univ b)
      rw [hb] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨hi, hℓ⟩
      rw [← hb] at hi hℓ
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hi
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hℓ
      exact ⟨a, b, Finset.mem_univ _, rfl, rfl⟩
  · funext i
    split_ifs with h
    · exact h.choose_spec
    · rfl

end Root

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

variable {n : ℕ}

/-! ## The whole protocol -/

section Protocol

variable (runner : OrdinaryStageRunner) (divR : DivisionRunner)

/-- The query budget of the protocol: `n` evaluations and the potential of the root group,
whose retirements are at most `64 · 40 n log(2n)`. -/
noncomputable def qTot (n : ℕ) : ℕ :=
  n + potA runner divR n * n ^ 3 + potR runner n * ⌊2560 * (n : ℝ) * Real.log (2 * n)⌋₊

/-- The operation budget of the protocol. -/
def oTot (n : ℕ) : ℕ := n + 2 + opsJ runner divR n n

variable {runner divR}

/-- The initial determinant fits the retirement fuel, and its retirements fit the budget. -/
lemma root_Z_bounds {k : ℕ} (d : GroupData n k) (hk : 1 ≤ k) (hkn : k ≤ n) :
    d.Z < (64 / 63 : ℝ) ^ fuelF n ∧
      retCount d.Z ≤ ⌊2560 * (n : ℝ) * Real.log (2 * n)⌋₊ := by
  have hlog := Section3.log_Z_val_le hk hkn (fun b => (d.lab b : ℕ) + 1)
    (fun b => by have := (d.lab b).2; omega) d.G
  change Real.log d.Z ≤ _ at hlog
  have hZ1 := d.one_le_Z
  have hlog0 : 0 ≤ Real.log d.Z := Real.log_nonneg hZ1
  have hc := log_64_63_ge
  have hcpos := log_64_63_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn
  have hl2 := log_two_mul_le n
  have hlogn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  constructor
  · have hF : Real.log d.Z < (fuelF n : ℝ) * Real.log (64 / 63) := by
      unfold fuelF
      push_cast
      have h1 : 40 * (n : ℝ) * Real.log (2 * n) ≤ 80 * (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    rw [← Real.log_lt_log_iff (by linarith) (by positivity), Real.log_pow]
    exact hF
  · unfold retCount
    apply Nat.floor_le_floor
    rw [div_le_iff₀ hcpos]
    nlinarith

/-- **The protocol** uses at most `qTot n` queries and `oTot n` operations, and outputs a
complete, exactly envy-free allocation. -/
theorem protocolM_spec (hn : 1 ≤ n) (V : Fin n → CakeValuation) :
    ProgSpec (protocolM runner divR (fuelF n)) V [] (qTot runner divR n) (oTot runner divR n)
      fun out regs' => ValidRegBundles regs' out ∧ IsCompleteEnvyFree V (evalAlloc regs' out) := by
  unfold protocolM
  refine ProgSpec.bind_sub (emitConst_spec (n := n) (V := V) (regs := []) 0) (Nat.zero_le _)
    (by unfold oTot; omega) fun z regs₁ _ hz => ?_
  refine ProgSpec.bind_sub (emitConst_spec (n := n) (V := V) (regs := regs₁) 1) (Nat.zero_le _)
    (by unfold oTot; omega) fun one regs₂ hp₂ hone => ?_
  have hz₂ : z < regs₂.length ∧ evalReg regs₂ z = 0 :=
    ⟨lt_length_of_isPrefix hp₂ hz.1, by rw [evalReg_of_isPrefix hp₂ hz.1, hz.2]; simp⟩
  have hone₂ : one < regs₂.length ∧ evalReg regs₂ one = 1 := ⟨hone.1, by rw [hone.2]; simp⟩
  -- every buyer evaluates the cake
  have hzC : ∀ regsCur, regs₂ <+: regsCur → z < regsCur.length ∧ evalReg regsCur z = 0 :=
    fun regsCur hp => ⟨lt_length_of_isPrefix hp hz₂.1, by rw [evalReg_of_isPrefix hp hz₂.1, hz₂.2]⟩
  have hoC : ∀ regsCur, regs₂ <+: regsCur → one < regsCur.length ∧ evalReg regsCur one = 1 :=
    fun regsCur hp => ⟨lt_length_of_isPrefix hp hone₂.1,
      by rw [evalReg_of_isPrefix hp hone₂.1, hone₂.2]⟩
  have hstep : ∀ (i : Fin n) regsCur, regs₂ <+: regsCur →
      ProgSpec (emitEval i z one) V regsCur 1 0
        (fun r regs' => r < regs'.length ∧ evalReg regs' r = (V i).val (Set.Icc 0 1)) := by
    intro i regsCur hp
    obtain ⟨hz', hz0⟩ := hzC regsCur hp
    obtain ⟨ho', ho1⟩ := hoC regsCur hp
    refine (emitEval_spec i hz' ho' (by rw [hz0]) (by rw [hz0, ho1]; norm_num)
      (by rw [ho1])).weaken fun r regs' _ ⟨hr, hv⟩ => ⟨hr, ?_⟩
    rw [hv, hz0, ho1]
  refine ProgSpec.bind_sub (Section2.ofFnM_specQ (L := n)
    (fun i r regs' => r < regs'.length ∧ evalReg regs' r = (V i).val (Set.Icc 0 1))
    (q := 1) (c := 0)
    (fun i r regs₁ regs₂ hp ⟨hr, hv⟩ => ⟨lt_length_of_isPrefix hp hr,
      by rw [evalReg_of_isPrefix hp hr, hv]⟩) hstep)
    (by unfold qTot; omega) (by omega) fun vals regs₃ hp₃ hvals => ?_
  -- and compares it with zero
  have hz₃ : z < regs₃.length ∧ evalReg regs₃ z = 0 :=
    ⟨lt_length_of_isPrefix hp₃ hz₂.1, by rw [evalReg_of_isPrefix hp₃ hz₂.1, hz₂.2]⟩
  refine ProgSpec.bind_sub (ofFnM_spec (L := n)
    (fun i b regs' => (b = true ↔ 0 < (V i).val (Set.Icc 0 1))) (c := 1)
    (fun _ _ _ _ _ h => h)
    (fun i regsCur hp => (emitLt_spec (lt_length_of_isPrefix hp hz₃.1)
      (lt_length_of_isPrefix hp (hvals i).1)).weaken fun b regs' _ ⟨_, hb, _⟩ => by
        rw [hb, evalReg_of_isPrefix hp hz₃.1, hz₃.2, evalReg_of_isPrefix hp (hvals i).1,
          (hvals i).2]))
    (Nat.zero_le _) (by unfold oTot; omega) fun flags regs₄ hp₄ hflags => ?_
  set S := posSetOf flags with hS
  have hmemS : ∀ i, i ∈ S ↔ 0 < (V i).val (Set.Icc 0 1) := by
    intro i; rw [hS, posSetOf, Finset.mem_filter]; simp [hflags i]
  have hz₄ : z < regs₄.length ∧ evalReg regs₄ z = 0 :=
    ⟨lt_length_of_isPrefix (hp₃.trans hp₄) hz₂.1,
      by rw [evalReg_of_isPrefix (hp₃.trans hp₄) hz₂.1, hz₂.2]⟩
  have hone₄ : one < regs₄.length ∧ evalReg regs₄ one = 1 :=
    ⟨lt_length_of_isPrefix (hp₃.trans hp₄) hone₂.1,
      by rw [evalReg_of_isPrefix (hp₃.trans hp₄) hone₂.1, hone₂.2]⟩
  have hvals₄ : ∀ i, vals i < regs₄.length ∧ evalReg regs₄ (vals i) = (V i).val Cake :=
    fun i => ⟨lt_length_of_isPrefix hp₄ (hvals i).1,
      by rw [evalReg_of_isPrefix hp₄ (hvals i).1, (hvals i).2]; rfl⟩
  dsimp only
  refine ProgSpec.ite' (fun hS0 => ProgSpec.pure_le ?_) (fun hS0 => ?_)
  · -- all totals are zero
    refine zero_alloc hn hz₄.1 hone₄.1 hz₄.2 hone₄.2 fun i => ?_
    have : i ∉ S := by rw [Finset.card_eq_zero] at hS0; rw [hS0]; simp
    rw [hmemS] at this
    exact le_antisymm (not_lt.1 this) ((V i).val_nonneg _)
  -- the positive-total buyers form the root group
  have hne : S.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hS0)
  have hkn : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
  set U := cakeChartOf z one vals with hU
  set d := rootData S U with hd
  have hUset : chartSet regs₄ U = Set.Icc 0 1 :=
    Section1.chartSet_cakeChart vals hz₄.2 hone₄.2
  have hbuy := rootData_buyer_range S U
  have hbS : ∀ a, d.buyer a ∈ S := fun a => by
    have := Finset.mem_map_of_mem d.buyer (Finset.mem_univ a)
    rwa [hbuy] at this
  have hok : GroupOK V regs₄ d := by
    refine ⟨Finset.card_pos.2 hne, fun _ => Section1.ChartValid.nil,
      Section1.chartValid_cakeChart hz₄.1 hone₄.1 hz₄.2 hone₄.2 fun i _ => hvals₄ i,
      fun _ _ _ => by simp [d, rootData], fun _ => by simp [d, rootData],
      fun _ => Finset.mem_univ _, Or.inl fun a => ?_, fun a b _ => ?_⟩
    · show 0 < (V (d.buyer a)).val (chartSet regs₄ U)
      rw [hUset]; exact (hmemS _).1 (hbS a)
    · show (V (d.buyer a)).val (chartSet regs₄ []) - (V (d.buyer a)).val (chartSet regs₄ []) ≤
        Section2.tau S.card * (V (d.buyer a)).val (chartSet regs₄ U)
      rw [sub_self]
      exact mul_nonneg (Section2.tau_pos (Finset.card_pos.2 hne)).le ((V _).val_nonneg _)
  obtain ⟨hZF, hZR⟩ := root_Z_bounds d (Finset.card_pos.2 hne) hkn
  have hjob : JobOK runner divR V regs₄ ⟨S.card, d, none⟩ 0 0 :=
    ⟨hok, ⟨by simp [d, rootData, U, cakeChartOf, Section1.cakeChart, bMax],
      fun b => by simp [d, rootData, lMax]⟩, hZF, rfl⟩
  have hB := Section1.initBoard_valid (profOf V) hne
    (fun i hi => le_antisymm (not_lt.1 (fun h => hi ((hmemS i).2 h))) ((V i).val_nonneg _))
    (fun i hi => (hmemS i).1 hi)
  have hW := Section1.initBoard_witness (profOf V) S
  have hpl : Placed (Section1.initBoard S) [] [] regs₄ d := by
    refine ⟨?_, fun b => ?_⟩
    · show [Section1.initGroup S] = [] ++ d.gs (chartSet regs₄ U) :: []
      rw [hUset, hd, root_gs]; rfl
    · show (∅ : Set ℝ) = chartSet regs₄ []
      simp
  have hspec := solveM_spec (runner := runner) (divR := divR) (V := V) n ⟨S.card, d, none⟩
    (Section1.initBoard S) [] [] regs₄ 0 0 hB hW hpl hjob hkn (by unfold stepsT; omega)
  have hphi : phi runner divR V regs₄ d 0 ≤
      potA runner divR n * n ^ 3 + potR runner n * ⌊2560 * (n : ℝ) * Real.log (2 * n)⌋₊ := by
    refine (phi_le_term runner divR V regs₄ d 0).trans ?_
    split_ifs
    · exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkn 3))
        (Nat.mul_le_mul_left _ hZR)
    · exact Nat.zero_le _
  have hops : opsJ runner divR n S.card ≤ opsJ runner divR n n := by
    unfold opsJ
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have e1 : phi runner divR V regs₄ (⟨S.card, d, none⟩ : Job n).d 0 =
      phi runner divR V regs₄ d 0 := rfl
  have e2 : opsJ runner divR n (⟨S.card, d, none⟩ : Job n).k = opsJ runner divR n S.card := rfl
  refine hspec.mono (by unfold qTot; omega) (by unfold oTot; omega) fun out regs' _ h => ?_
  have hb : jobBuyers (⟨S.card, d, none⟩ : Job n) = S := hbuy
  have hl : jobLabels (⟨S.card, d, none⟩ : Job n) = S := hbuy
  rw [hb, hl] at h
  exact final_alloc hne h

end Protocol

end LeanAlmostCubic.Section5

namespace LeanAlmostCubic.Section5

open Section1 (Chart ChartValid chartSet chartSegs ValProfile GroupState GlobalBoard
  WitnessInvariant)

/-! ## The bounds of Theorem 1 -/

/-- `f` is bounded by a monomial `K n^e` for `n ≥ 1`. -/
def PolyB (f : ℕ → ℕ) : Prop := ∃ K e : ℕ, ∀ n, 1 ≤ n → f n ≤ K * n ^ e

namespace PolyB

lemma const (c : ℕ) : PolyB fun _ => c := ⟨c, 0, fun n _ => by simp⟩

lemma id : PolyB fun n => n := ⟨1, 1, fun n _ => by simp⟩

lemma add {f g : ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) : PolyB fun n => f n + g n := by
  obtain ⟨K₁, e₁, h₁⟩ := hf
  obtain ⟨K₂, e₂, h₂⟩ := hg
  refine ⟨K₁ + K₂, e₁ + e₂, fun n hn => ?_⟩
  have p1 : n ^ e₁ ≤ n ^ (e₁ + e₂) := Nat.pow_le_pow_right hn (by omega)
  have p2 : n ^ e₂ ≤ n ^ (e₁ + e₂) := Nat.pow_le_pow_right hn (by omega)
  calc f n + g n ≤ K₁ * n ^ e₁ + K₂ * n ^ e₂ := Nat.add_le_add (h₁ n hn) (h₂ n hn)
    _ ≤ K₁ * n ^ (e₁ + e₂) + K₂ * n ^ (e₁ + e₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ p1) (Nat.mul_le_mul_left _ p2)
    _ = (K₁ + K₂) * n ^ (e₁ + e₂) := by ring

lemma mul {f g : ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) : PolyB fun n => f n * g n := by
  obtain ⟨K₁, e₁, h₁⟩ := hf
  obtain ⟨K₂, e₂, h₂⟩ := hg
  refine ⟨K₁ * K₂, e₁ + e₂, fun n hn => ?_⟩
  calc f n * g n ≤ (K₁ * n ^ e₁) * (K₂ * n ^ e₂) := Nat.mul_le_mul (h₁ n hn) (h₂ n hn)
    _ = K₁ * K₂ * n ^ (e₁ + e₂) := by ring

lemma pow {f : ℕ → ℕ} (hf : PolyB f) (p : ℕ) : PolyB fun n => f n ^ p := by
  obtain ⟨K, e, h⟩ := hf
  refine ⟨K ^ p, e * p, fun n hn => ?_⟩
  calc f n ^ p ≤ (K * n ^ e) ^ p := Nat.pow_le_pow_left (h n hn) p
    _ = K ^ p * n ^ (e * p) := by rw [mul_pow, ← pow_mul]

lemma mono {f g : ℕ → ℕ} (hg : PolyB g) (h : ∀ n, 1 ≤ n → f n ≤ g n) : PolyB f := by
  obtain ⟨K, e, hK⟩ := hg
  exact ⟨K, e, fun n hn => (h n hn).trans (hK n hn)⟩

end PolyB

section Bounds

variable (runner : OrdinaryStageRunner) (divR : DivisionRunner)

/-- **The operations are polynomial.** -/
theorem oTot_poly : PolyB (oTot runner divR) := by
  have hΔ : PolyB fun n => segΔ runner divR n :=
    (PolyB.const _).mul ((PolyB.id.add (PolyB.const 1)).pow 5)
  have hF : PolyB fun n => fuelF n + 1 :=
    (((PolyB.const 5120).mul (PolyB.id.pow 2)).add (PolyB.const 1)).add (PolyB.const 1)
  have hT : PolyB fun n => stepsT n := PolyB.id.mul hF
  have hb : PolyB fun n => bMax runner divR n (stepsT n) := (PolyB.const 1).add (hT.mul hΔ)
  have hl : PolyB fun n => lMax runner divR n (stepsT n) :=
    hT.mul (((PolyB.const 4).mul hb).add ((PolyB.const 4).mul hΔ))
  have hm : PolyB fun n => favW runner divR n :=
    (PolyB.id.pow 3).mul (((PolyB.const 2).mul ((hl.add hb).add hΔ)).add (PolyB.const 3))
  have hW : PolyB fun n => stepW runner divR n :=
    (((hb.add (PolyB.const 3)).add ((PolyB.const _).mul
      ((((PolyB.id.add hb).add hl).add (PolyB.const 1)).pow _))).add hm).add
      ((PolyB.const _).mul (((((PolyB.id.add ((PolyB.const 3).mul hb)).add
        ((PolyB.const 3).mul hl)).add (PolyB.const 1))).pow _))
  have hJ : PolyB fun n => opsJ runner divR n n :=
    PolyB.mono (((PolyB.const 2).mul PolyB.id).mul (hF.mul hW)) fun n _ => by
      unfold opsJ
      calc (2 * n - 1) * (fuelF n + 1) * stepW runner divR n
          ≤ (2 * n) * (fuelF n + 1) * stepW runner divR n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        _ = 2 * n * ((fuelF n + 1) * stepW runner divR n) := by ring
  exact (PolyB.id.add (PolyB.const 2)).add hJ

/-- The constant of the query bound. -/
def queryC : ℕ := 2 + 2562 * runner.C_ord_q + 2418008060 * divR.C_div_q

lemma rounds_J_le_log {n : ℕ} (hn : 1 ≤ n) :
    (Section2.rounds_J n : ℝ) ≤ 2 * 93000310 * Real.log (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : Real.log 2 ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases Nat.lt_or_ge n 2 with h | h
  · have h1 : n = 1 := by omega
    subst h1
    have hJ := rounds_J_mono (k := 1) (k' := 2) (by norm_num)
    have := Section2.rounds_J_le_log_explicit (k := 2) le_rfl
    have hJ' : (Section2.rounds_J 1 : ℝ) ≤ Section2.rounds_J 2 := by exact_mod_cast hJ
    have e : Real.log (2 * ((2 : ℕ) : ℝ)) = 2 * Real.log 2 := by
      rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [e] at this
    have e1 : Real.log (2 * ((1 : ℕ) : ℝ)) = Real.log 2 := by norm_num
    rw [e1]
    linarith
  · have := Section2.rounds_J_le_log_explicit h
    have hl : 0 ≤ Real.log (2 * (n : ℝ)) := by linarith
    linarith

/-- **The queries are `O(n³ log(2n))`.** -/
theorem qTot_le {n : ℕ} (hn : 1 ≤ n) :
    qTot runner divR n ≤ Nat.floor ((queryC runner divR : ℝ) * (n : ℝ) ^ 3 * Real.log (2 * n)) := by
  apply Nat.le_floor
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log (2 * (n : ℝ)) with hL
  have hL1 : 1 ≤ 2 * L := ExecTree.one_le_two_mul_log hn
  have hL0 : 0 ≤ L := by linarith
  have hJ := rounds_J_le_log hn
  have hfl : (⌊2560 * (n : ℝ) * L⌋₊ : ℝ) ≤ 2560 * n * L := Nat.floor_le (by positivity)
  have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc (n : ℝ) = n * 1 := by ring
      _ ≤ n * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (n : ℝ) ^ 3 := by ring
  have hcube : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  have hCq : (0 : ℝ) ≤ runner.C_ord_q := Nat.cast_nonneg _
  have hCd : (0 : ℝ) ≤ divR.C_div_q := Nat.cast_nonneg _
  unfold qTot queryC potA potR
  push_cast
  -- the terms, one by one
  have t1 : (n : ℝ) ≤ 2 * ((n : ℝ) ^ 3 * L) := by nlinarith
  have t2 : (runner.C_ord_q : ℝ) * (n : ℝ) ^ 3 ≤ 2 * runner.C_ord_q * ((n : ℝ) ^ 3 * L) := by
    nlinarith [mul_nonneg hCq hcube]
  have t3 : 13 * (divR.C_div_q : ℝ) * (Section2.rounds_J n : ℝ) * (n : ℝ) ^ 3 ≤
      2418008060 * divR.C_div_q * ((n : ℝ) ^ 3 * L) := by
    have := mul_le_mul_of_nonneg_left hJ (mul_nonneg hCd hcube)
    nlinarith
  have t4 : (runner.C_ord_q : ℝ) * (n : ℝ) ^ 2 * (⌊2560 * (n : ℝ) * L⌋₊ : ℝ) ≤
      2560 * runner.C_ord_q * ((n : ℝ) ^ 3 * L) := by
    have := mul_le_mul_of_nonneg_left hfl (mul_nonneg hCq (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 2))
    calc (runner.C_ord_q : ℝ) * (n : ℝ) ^ 2 * (⌊2560 * (n : ℝ) * L⌋₊ : ℝ)
        ≤ (runner.C_ord_q : ℝ) * (n : ℝ) ^ 2 * (2560 * n * L) := this
      _ = 2560 * runner.C_ord_q * ((n : ℝ) ^ 3 * L) := by ring
  nlinarith

end Bounds

/-! ## Theorem 1, relative to the two interfaces -/

/-- **Theorem 1 from an ordinary stage and a division.** Given an implementation of the ordinary
stage of Section 4 (`OrdinaryStageRunner`) and of the division of Section 2 (`DivisionRunner`),
the protocol of Section 5 runs within `C_q n³ log(2n)` queries and `C_a n^d` exact operations
and comparisons and outputs a complete, exactly envy-free allocation, for every `n ≥ 1`, every
profile of valuations and every legal choice of cut replies. -/
theorem near_cubic_protocol_of_runners (runner : OrdinaryStageRunner) (divR : DivisionRunner) :
    ∃ (C_q C_a d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ∃ P : RWProg n,
        RunsWithinQueriesAndOps P
          (Nat.floor ((C_q : ℝ) * (n : ℝ) ^ 3 * Real.log (2 * (n : ℝ))))
          (C_a * n ^ d) := by
  obtain ⟨K, e, hK⟩ := oTot_poly runner divR
  refine ⟨queryC runner divR, K, e, fun n hn => ⟨(protocolM runner divR (fuelF n)).toRWProg, ?_⟩⟩
  exact ProgSpec.runsWithinQueriesAndOps fun V =>
    (protocolM_spec hn V).mono (qTot_le runner divR hn) (hK n hn) fun _ _ _ h => h

end LeanAlmostCubic.Section5
