import LeanAlmostCubic.Section4.StagePreFinanceProg
import LeanAlmostCubic.Section4.FinanceProg
import LeanAlmostCubic.Section5.ProtocolCore

/-!
# Section 4: an ordinary stage, as Section 5 runs it

This file joins the stage before financing (Section 4.5, `StagePreFinanceProg.lean`) and the
financing of a single exchange (Section 4.4, `FinanceProg.lean`) into the ordinary stage that
`Section5.OrdinaryStageRunner` asks for.

## The program

`ordinaryStageM d` reads the entry registers, namely `u_i = v_i(U)` and the entry table in units of
`U` (`entryM`, no queries), runs `runOrdinaryStagePreFinanceM` on the entry state, and passes every
outcome that ends the stage to Section 5 (`preToStage`). A ticket for Section 4.4 takes two more
steps (`finStepM`).
* Section 4.4 assumes that every recorded witness was read for everyone (`FinHyps.wit_all`), so
  every row reads both pieces of all recorded and new witnesses (`poolM`), and we take the caps
  `D_i` of these pools. If one of them exceeds `F N⁻⁶⁵⁰`, a piece of one of its witnesses is far
  from its reference value, and we split `U` on it with the entry labels (`capSplitM`), as
  `capTailM` does.
* Otherwise we hand Section 4.4 the physical state of the ticket (`physOf`). Its parents are the
  payment and backup parents, cut into what remains and the prefix, the template, the spare, and
  the withdrawal and the two filler layers. Every label keeps its entry chart and the other cells
  of its stock as its static part. We read the base table and the payments, and the paid table is
  `payRow` of them (`financeCallM`).

## What we prove

* `physOf_valid`, `label_eq`, `cake_eq`, `stat_part_len`: the physical state is valid, its payment
  layout has exactly the labels of the ticket, its cake is the cake of the ticket, and a label with
  all the parts has at most the segments of its entry chart, of `U`, and `N + 5 k + 4` more. We
  check disjointness by the cells of the stock (`statOwn`, `pOwn`).
* `finHyps_mk`: all hypotheses of Section 4.4, from the ticket, the pool and the registers.
* `preToStage_post`, `finToStage_post`, `capSplitM_spec`: every outcome is a grant of Section 5
  (`GrantFacts`, from `ChartOK` and `ChartStOK`).
* `ordinaryStageM_spec`: at most `C_ord_q k² = 3220 k²` queries and
  `C_ord_a (k + bB + lB + 1)^7` operations, and the outcome satisfies `StagePostR`.

## What the imported files do not export

We cannot change the imported files, so the three facts that they do not export appear here as
hypotheses or in a weaker post.
* A finished identical stage holds open favorites under the priced matching `po.M`
  (`TerminalOK.favorite`), while `Section5.StagePost` asks for them under the entry matching `d.M`,
  and `StageOutcome.terminalDone` carries no matching. So we prove `StagePostR`, which allows a new
  open matching, and `ordinaryStageM_spec_of_terminal` gives `StagePost` where the two agree.
* `TicketPost.cap` hides the register file at the start of the witness cap, without the validity
  of the stock there, so the template and spare intervals of the checked caps cannot be carried to
  later register files. `PreCapSpec` is `runOrdinaryStagePreFinanceM_spec'` with this fact (`CapAt`).
  In `capTailM_spec`, both `hS.parts.slot_valid` and the payment cuts `hpc` are in scope.
* `FinPost` does not record that the matching of a paid split is open, although `exchangeM_spec`
  proves it (`hsucc.isOpen`). `FinOpenSpec` is `financeSingleExchangeM_spec` with this fact
  (`PaidOpen`).
-/

set_option maxRecDepth 100000

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

/-! ## The physical state handed to Section 4.4 -/

section Owners

/-- The chart of a cell of the stock: the leftover, or the slot of a layer and a label. -/
def cellChart (res : StockResult n k) : Option (Fin 1000 × Fin k) → Chart n
  | none => res.leftover
  | some x => res.layer x.1 x.2

lemma cellR_eq (regs : List ℝ) (res : StockResult n k) (o : Option (Fin 1000 × Fin k)) :
    cellR regs res o = chartSet regs (cellChart res o) := by
  cases o <;> rfl

lemma length_cellChart (res : StockResult n k) (o : Option (Fin 1000 × Fin k)) :
    (cellChart res o).length = cellLen res o := by
  cases o <;> rfl

/-- The cells of the static part of label `x`: the body layers after the six dedicated layers that
Section 4.4 may touch, the leftover for label `0`, the first dedicated parent for the labels other
than `0` and `1`, and the foreground of the placement. -/
def statOwn (res : StockResult n k) (P : Option (Section3.Trials.Placement k)) (x : Fin k) :
    List (Option (Fin 1000 × Fin k)) :=
  (bodyLayers (fgLOf res + 4)).map (fun l => some (l, x)) ++
    (if x.val = 0 then [none] else []) ++
    (if 2 ≤ x.val then [some (layIdx (fgLOf res), x)] else []) ++ fgOwners P x

/-- The cell of a parent of Section 4.4. -/
def pOwn (hk : 2 ≤ k) (res : StockResult n k) : FinanceProg.PId k → Option (Fin 1000 × Fin k)
  | .pc j => some (layIdx (fgLOf res + 1), j)
  | .bc j => some (layIdx (fgLOf res + 2), j)
  | .ct => some (layIdx (fgLOf res), lab0 hk)
  | .cs => some (layIdx (fgLOf res), lab1 hk)
  | .wd ℓ => some (layIdx (fgLOf res + 3), ℓ)
  | .fa ℓ => some (layIdx (fgLOf res + 4), ℓ)
  | .fb ℓ => some (layIdx (fgLOf res + 5), ℓ)

lemma layIdx_inj {a b : ℕ} (ha : a < 1000) (hb : b < 1000) : layIdx a = layIdx b ↔ a = b := by
  constructor
  · intro h
    have := congrArg Fin.val h
    rwa [layIdx_val ha, layIdx_val hb] at this
  · rintro rfl; rfl

lemma ownerLayer_pOwn (hk : 2 ≤ k) (res : StockResult n k) (p : FinanceProg.PId k) :
    fgLOf res ≤ ownerLayer (pOwn hk res p) ∧ ownerLayer (pOwn hk res p) ≤ fgLOf res + 5 := by
  have := fgLOf_le res
  cases p <;> simp only [pOwn] <;> rw [ownerLayer_layIdx (by omega)] <;> omega

lemma pOwn_injective (hk : 2 ≤ k) (res : StockResult n k) : Function.Injective (pOwn hk res) := by
  have h2 := fgLOf_le res
  have e0 := layIdx_val (show fgLOf res < 1000 by omega)
  have e1 := layIdx_val (show fgLOf res + 1 < 1000 by omega)
  have e2 := layIdx_val (show fgLOf res + 2 < 1000 by omega)
  have e3 := layIdx_val (show fgLOf res + 3 < 1000 by omega)
  have e4 := layIdx_val (show fgLOf res + 4 < 1000 by omega)
  have e5 := layIdx_val (show fgLOf res + 5 < 1000 by omega)
  intro p q h
  have hl := congrArg (fun o => o.map fun x => x.1.val) h
  have hj := congrArg (fun o => o.map fun x => x.2) h
  cases p <;> cases q <;>
    simp only [pOwn, Option.map_some, Option.some.injEq, e0, e1, e2, e3, e4, e5] at hl hj <;>
    first
    | omega
    | (subst hj; rfl)
    | rfl
    | (simp [lab0, lab1, Fin.ext_iff] at hj)

lemma mem_bodyLayers {g : ℕ} {l : Fin 1000} : l ∈ bodyLayers g ↔ g + 2 ≤ l.val := by
  simp [bodyLayers]

lemma mem_statOwn {res : StockResult n k} {P : Option (Section3.Trials.Placement k)} {x : Fin k}
    {o : Option (Fin 1000 × Fin k)} :
    o ∈ statOwn res P x ↔ (∃ l : Fin 1000, fgLOf res + 6 ≤ l.val ∧ o = some (l, x)) ∨
      (x.val = 0 ∧ o = none) ∨ (2 ≤ x.val ∧ o = some (layIdx (fgLOf res), x)) ∨
      o ∈ fgOwners P x := by
  unfold statOwn
  simp only [List.mem_append, List.mem_map, mem_bodyLayers]
  constructor
  · rintro (((⟨l, hl, rfl⟩ | h) | h) | h)
    · exact Or.inl ⟨l, by omega, rfl⟩
    · split_ifs at h with h0
      · exact Or.inr (Or.inl ⟨h0, List.mem_singleton.mp h⟩)
      · exact absurd h List.not_mem_nil
    · split_ifs at h with h0
      · exact Or.inr (Or.inr (Or.inl ⟨h0, List.mem_singleton.mp h⟩))
      · exact absurd h List.not_mem_nil
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (⟨l, hl, rfl⟩ | ⟨h0, rfl⟩ | ⟨h2, rfl⟩ | h)
    · exact Or.inl (Or.inl (Or.inl ⟨l, by omega, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr (by simp [h0])))
    · exact Or.inl (Or.inr (by simp [h2]))
    · exact Or.inr h

/-- The cells of the static part of a label are held by that label (`holderOf`, with the first
dedicated parents at home). -/
lemma statOwn_holder (hk : 2 ≤ k) {res : StockResult n k} {P : Option (Section3.Trials.Placement k)}
    (hP : P.isSome → fgLOf res = 2) {x : Fin k} {o : Option (Fin 1000 × Fin k)}
    (ho : o ∈ statOwn res P x) : holderOf hk res (Equiv.refl _) P (.inl o) = x := by
  refine holderOf_mem hk res (Equiv.refl _) P hP x _ ?_
  simp only [labelOwnersR, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false]
  rcases mem_statOwn.mp ho with ⟨l, hl, rfl⟩ | ⟨h0, rfl⟩ | ⟨h2, rfl⟩ | h
  · refine Or.inl (Or.inl ⟨some (l, x), ?_, rfl⟩)
    unfold bodyOwners
    exact List.mem_append_left _ (List.mem_map.mpr ⟨l, mem_bodyLayers.mpr (by omega), rfl⟩)
  · refine Or.inl (Or.inl ⟨none, ?_, rfl⟩)
    unfold bodyOwners
    exact List.mem_append_right _ (by simp [h0])
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inr ⟨o, h, rfl⟩

lemma statOwn_label (hk : 2 ≤ k) {res : StockResult n k} {P : Option (Section3.Trials.Placement k)}
    (hP : P.isSome → fgLOf res = 2) {x y : Fin k} {o : Option (Fin 1000 × Fin k)}
    (hx : o ∈ statOwn res P x) (hy : o ∈ statOwn res P y) : x = y := by
  rw [← statOwn_holder hk hP hx, statOwn_holder hk hP hy]

lemma pOwn_not_mem_statOwn (hk : 2 ≤ k) {res : StockResult n k}
    {P : Option (Section3.Trials.Placement k)} (hP : P.isSome → fgLOf res = 2)
    (p : FinanceProg.PId k) (x : Fin k) : pOwn hk res p ∉ statOwn res P x := by
  intro h
  have hb := ownerLayer_pOwn hk res p
  have h2 := fgLOf_le res
  rcases mem_statOwn.mp h with ⟨l, hl, he⟩ | ⟨-, he⟩ | ⟨hx2, he⟩ | hfg
  · rw [he] at hb; simp only [ownerLayer] at hb; omega
  · cases p <;> simp [pOwn] at he
  · have e0 := layIdx_val (show fgLOf res < 1000 by omega)
    have e1 := layIdx_val (show fgLOf res + 1 < 1000 by omega)
    have e2 := layIdx_val (show fgLOf res + 2 < 1000 by omega)
    have e3 := layIdx_val (show fgLOf res + 3 < 1000 by omega)
    have e4 := layIdx_val (show fgLOf res + 4 < 1000 by omega)
    have e5 := layIdx_val (show fgLOf res + 5 < 1000 by omega)
    have hl := congrArg (fun o => o.map fun x => x.1.val) he
    have hj := congrArg (fun o => o.map fun x => x.2) he
    cases p <;> simp only [pOwn, Option.map_some, Option.some.injEq, e0, e1, e2, e3, e4, e5] at hl hj <;>
      first | omega | (subst hj; simp [lab0, lab1] at hx2)
  · have := fgOwners_layer hfg
    cases P with
    | none => exact absurd hfg List.not_mem_nil
    | some P =>
      have hg := hP rfl
      omega

lemma statOwn_nodup (res : StockResult n k) (P : Option (Section3.Trials.Placement k))
    (hP : P.isSome → fgLOf res = 2) (x : Fin k) : (statOwn res P x).Nodup := by
  have h2 := fgLOf_le res
  have hg0 : (layIdx (fgLOf res)).val = fgLOf res := layIdx_val (by omega)
  unfold statOwn
  refine List.Nodup.append (List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_)
    (fgOwners_nodup P x) ?_
  · refine ((List.nodup_finRange _).filter _).map fun a b h => ?_
    simpa using h
  · split_ifs <;> simp
  · intro a ha hb
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp ha
    split_ifs at hb <;> simp at hb
  · split_ifs <;> simp
  · intro a ha hb
    split_ifs at hb with h2'
    · rw [List.mem_singleton] at hb
      subst hb
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨l, hl, he⟩ := List.mem_map.mp ha
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        rw [mem_bodyLayers, he.1, hg0] at hl
        omega
      · split_ifs at ha <;> simp at ha
    · exact absurd hb List.not_mem_nil
  · intro a ha hb
    have hlt := fgOwners_layer hb
    cases P with
    | none => exact absurd hb List.not_mem_nil
    | some P =>
      have hg := hP rfl
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
          rw [mem_bodyLayers] at hl
          simp only [ownerLayer] at hlt
          omega
        · split_ifs at ha
          · rw [List.mem_singleton] at ha; subst ha; simp [ownerLayer] at hlt
          · exact absurd ha List.not_mem_nil
      · split_ifs at ha
        · rw [List.mem_singleton] at ha; subst ha
          simp only [ownerLayer] at hlt
          omega
        · exact absurd ha List.not_mem_nil

end Owners

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section Phys

/-- The `pre` part of a parent: what remains of a payment or backup parent, or the whole parent. -/
def preOf (hk : 2 ≤ k) (tk : FinTicket n k) : FinanceProg.PId k → Chart n
  | .pc j => tk.po.rest j
  | .bc j => tk.cap.backupRest j
  | .ct => cellChart tk.res (pOwn hk tk.res .ct)
  | .cs => cellChart tk.res (pOwn hk tk.res .cs)
  | .wd ℓ => cellChart tk.res (pOwn hk tk.res (.wd ℓ))
  | .fa ℓ => cellChart tk.res (pOwn hk tk.res (.fa ℓ))
  | .fb ℓ => cellChart tk.res (pOwn hk tk.res (.fb ℓ))

/-- The `sub` part of a parent: the payment prefix or the backup prefix. -/
def subOf (tk : FinTicket n k) : FinanceProg.PId k → Chart n
  | .pc j => tk.po.pay j
  | .bc j => tk.cap.backup j
  | .ct => []
  | .cs => []
  | .wd _ => []
  | .fa _ => []
  | .fb _ => []

/-- **The physical state of the ticket.** The bank is `B`, every label holds its entry chart and
the cells of its static part, and the parents are the payment and backup parents (cut into what
remains and the prefix), the template, the spare, and the withdrawal and the two filler layers. -/
def physOf (hk : 2 ≤ k) (lab : Fin k → Chart n) (tk : FinTicket n k) : FinanceProg.Phys n k where
  bank := tk.res.bChart
  stat := fun x => lab x ++ ((statOwn tk.res tk.P x).map (cellChart tk.res)).flatten
  pre := preOf hk tk
  sub := subOf tk
  post := fun _ => []

/-- The geometric facts about a ticket at a register file. -/
structure GeoOK (hk : 2 ≤ k) (regs : List ℝ) (V : Fin n → CakeValuation) (grp : Finset (Fin n))
    (Uset : Set ℝ) (L : ℕ) (lab : Fin k → Chart n) (tk : FinTicket n k) : Prop where
  parts : StockParts regs V grp Uset tk.res L
  link : ∃ (D : StockData k) (regsL : List ℝ), StockLink D tk.res regsL
  pay : PayCuts regs V grp tk.res tk.po
  pay_len : ∀ j, (tk.po.pay j).length + (tk.po.rest j).length ≤ (payC tk.res j).length + 1
  bk_valid : ∀ j, ChartValid regs V grp (tk.cap.backup j) ∧
    ChartValid regs V grp (tk.cap.backupRest j)
  bk_disj : ∀ j, Disjoint (chartSet regs (tk.cap.backup j)) (chartSet regs (tk.cap.backupRest j))
  bk_union : ∀ j, chartSet regs (tk.cap.backup j) ∪ chartSet regs (tk.cap.backupRest j) =
    chartSet regs (bkC tk.res j)
  bk_len : ∀ j, (tk.cap.backup j).length + (tk.cap.backupRest j).length ≤
    (bkC tk.res j).length + 1
  lab_valid : ∀ x, ChartValid regs V grp (lab x)
  lab_disj : ∀ x y, x ≠ y → Disjoint (chartSet regs (lab x)) (chartSet regs (lab y))
  lab_U : ∀ x, Disjoint (chartSet regs (lab x)) Uset
  fg : (tk.P.isSome → fgLOf tk.res = 2) ∧ (tk.P = none → fgLOf tk.res = 0)

variable {hk : 2 ≤ k} {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ} {L : ℕ}
  {lab : Fin k → Chart n} {tk : FinTicket n k}

theorem GeoOK.mono (h : GeoOK hk regs V grp Uset L lab tk) {regs' : List ℝ} (hp : regs <+: regs') :
    GeoOK hk regs' V grp Uset L lab tk := by
  have hPt' := h.parts.mono hp
  have hsl : ∀ s, chartSet regs' (tk.res.slot s) = chartSet regs (tk.res.slot s) :=
    fun s => (h.parts.slot_valid s).chartSet_of_isPrefix hp
  have hb1 := fun j => (h.bk_valid j).1.chartSet_of_isPrefix hp
  have hb2 := fun j => (h.bk_valid j).2.chartSet_of_isPrefix hp
  refine ⟨hPt', h.link, PayCuts.mono h.pay hp fun j => h.parts.slot_valid _, h.pay_len,
    fun j => ⟨(h.bk_valid j).1.of_isPrefix hp, (h.bk_valid j).2.of_isPrefix hp⟩,
    fun j => by rw [hb1, hb2]; exact h.bk_disj j, fun j => ?_, h.bk_len,
    fun x => (h.lab_valid x).of_isPrefix hp, fun x y hxy => ?_, fun x => ?_, h.fg⟩
  · rw [hb1, hb2, h.bk_union j]
    exact (hsl _).symm
  · rw [(h.lab_valid x).chartSet_of_isPrefix hp, (h.lab_valid y).chartSet_of_isPrefix hp]
    exact h.lab_disj x y hxy
  · rw [(h.lab_valid x).chartSet_of_isPrefix hp]; exact h.lab_U x

/-! ### The cells -/

lemma cellChart_valid (h : GeoOK hk regs V grp Uset L lab tk) (o : Option (Fin 1000 × Fin k)) :
    ChartValid regs V grp (cellChart tk.res o) := by
  cases o with
  | none => exact h.parts.left_valid
  | some x => exact h.parts.slot_valid _

lemma cellR_sub_U (h : GeoOK hk regs V grp Uset L lab tk) (o : Option (Fin 1000 × Fin k)) :
    cellR regs tk.res o ⊆ Uset := by
  rw [← h.parts.cover]
  cases o with
  | none => exact Set.subset_union_right
  | some x =>
    exact Set.subset_union_left.trans' (Set.subset_union_right.trans'
      (Set.subset_iUnion (fun s => chartSet regs (tk.res.slot s)) _))

lemma cellR_disj' (h : GeoOK hk regs V grp Uset L lab tk) {o o' : Option (Fin 1000 × Fin k)}
    (hne : o ≠ o') : Disjoint (cellR regs tk.res o) (cellR regs tk.res o') := by
  obtain ⟨D, regsL, hl⟩ := h.link
  exact cellR_disj h.parts hl o o' hne

lemma bank_cellR (h : GeoOK hk regs V grp Uset L lab tk) (o : Option (Fin 1000 × Fin k)) :
    Disjoint (chartSet regs tk.res.bChart) (cellR regs tk.res o) := by
  cases o with
  | none => exact h.parts.B_left
  | some x => exact h.parts.B_slot _

lemma bank_sub_U (h : GeoOK hk regs V grp Uset L lab tk) : chartSet regs tk.res.bChart ⊆ Uset := by
  rw [← h.parts.cover]
  exact Set.subset_union_left.trans' Set.subset_union_left

lemma chartSet_statCells (regs : List ℝ) (res : StockResult n k)
    (P : Option (Section3.Trials.Placement k)) (x : Fin k) :
    chartSet regs ((statOwn res P x).map (cellChart res)).flatten =
      ⋃ o ∈ statOwn res P x, cellR regs res o := by
  rw [chartSet_flatten]
  ext y
  simp only [Set.mem_iUnion, List.mem_map, exists_prop, cellR_eq]
  constructor
  · rintro ⟨C, ⟨o, ho, rfl⟩, hy⟩; exact ⟨o, ho, hy⟩
  · rintro ⟨o, ho, hy⟩; exact ⟨_, ⟨o, ho, rfl⟩, hy⟩

lemma chartSet_stat (regs : List ℝ) (x : Fin k) :
    chartSet regs ((physOf hk lab tk).stat x) =
      chartSet regs (lab x) ∪ ⋃ o ∈ statOwn tk.res tk.P x, cellR regs tk.res o := by
  show chartSet regs (lab x ++ _) = _
  rw [chartSet_append, chartSet_statCells]

/-- The parts of every parent lie in its cell. -/
lemma pre_sub_cell (h : GeoOK hk regs V grp Uset L lab tk) (p : FinanceProg.PId k) :
    chartSet regs ((physOf hk lab tk).pre p) ⊆ cellR regs tk.res (pOwn hk tk.res p) ∧
      chartSet regs ((physOf hk lab tk).sub p) ⊆ cellR regs tk.res (pOwn hk tk.res p) := by
  cases p with
  | pc j =>
    have hu := (h.pay j).2.2.2
    refine ⟨?_, ?_⟩
    · show chartSet regs (tk.po.rest j) ⊆ chartSet regs (payC tk.res j)
      rw [← hu]; exact Set.subset_union_right
    · show chartSet regs (tk.po.pay j) ⊆ chartSet regs (payC tk.res j)
      rw [← hu]; exact Set.subset_union_left
  | bc j =>
    have hu := h.bk_union j
    refine ⟨?_, ?_⟩
    · show chartSet regs (tk.cap.backupRest j) ⊆ chartSet regs (bkC tk.res j)
      rw [← hu]; exact Set.subset_union_right
    · show chartSet regs (tk.cap.backup j) ⊆ chartSet regs (bkC tk.res j)
      rw [← hu]; exact Set.subset_union_left
  | ct => exact ⟨by rw [cellR_eq]; rfl, by simp [physOf, subOf]⟩
  | cs => exact ⟨by rw [cellR_eq]; rfl, by simp [physOf, subOf]⟩
  | wd ℓ => exact ⟨by rw [cellR_eq]; rfl, by simp [physOf, subOf]⟩
  | fa ℓ => exact ⟨by rw [cellR_eq]; rfl, by simp [physOf, subOf]⟩
  | fb ℓ => exact ⟨by rw [cellR_eq]; rfl, by simp [physOf, subOf]⟩

lemma pre_sub_disj (h : GeoOK hk regs V grp Uset L lab tk) (p : FinanceProg.PId k) :
    Disjoint (chartSet regs ((physOf hk lab tk).pre p)) (chartSet regs ((physOf hk lab tk).sub p)) := by
  cases p with
  | pc j => exact (h.pay j).2.2.1.symm
  | bc j => exact (h.bk_disj j).symm
  | ct => simp [physOf, subOf]
  | cs => simp [physOf, subOf]
  | wd ℓ => simp [physOf, subOf]
  | fa ℓ => simp [physOf, subOf]
  | fb ℓ => simp [physOf, subOf]

lemma pre_valid (h : GeoOK hk regs V grp Uset L lab tk) (p : FinanceProg.PId k) :
    ChartValid regs V grp ((physOf hk lab tk).pre p) := by
  cases p with
  | pc j => exact (h.pay j).2.1
  | bc j => exact (h.bk_valid j).2
  | ct => exact cellChart_valid h (pOwn hk tk.res .ct)
  | cs => exact cellChart_valid h (pOwn hk tk.res .cs)
  | wd ℓ => exact cellChart_valid h (pOwn hk tk.res (.wd ℓ))
  | fa ℓ => exact cellChart_valid h (pOwn hk tk.res (.fa ℓ))
  | fb ℓ => exact cellChart_valid h (pOwn hk tk.res (.fb ℓ))

lemma sub_valid (h : GeoOK hk regs V grp Uset L lab tk) (p : FinanceProg.PId k) :
    ChartValid regs V grp ((physOf hk lab tk).sub p) := by
  cases p with
  | pc j => exact (h.pay j).1
  | bc j => exact (h.bk_valid j).1
  | ct => exact ChartValid.nil
  | cs => exact ChartValid.nil
  | wd ℓ => exact ChartValid.nil
  | fa ℓ => exact ChartValid.nil
  | fb ℓ => exact ChartValid.nil

lemma stat_valid (h : GeoOK hk regs V grp Uset L lab tk) (x : Fin k) :
    ChartValid regs V grp ((physOf hk lab tk).stat x) := by
  have hcells : ChartValid regs V grp ((statOwn tk.res tk.P x).map (cellChart tk.res)).flatten := by
    refine cv_flatten _ (fun C hC => ?_) ?_
    · obtain ⟨o, -, rfl⟩ := List.mem_map.mp hC
      exact cellChart_valid h o
    · rw [List.pairwise_map]
      refine (statOwn_nodup tk.res tk.P h.fg.1 x).imp fun {a b} hab => ?_
      rw [← cellR_eq, ← cellR_eq]
      exact cellR_disj' h hab
  refine (h.lab_valid x).append hcells ?_
  rw [chartSet_statCells]
  exact Set.disjoint_iUnion₂_right.mpr fun o _ => (h.lab_U x).mono_right (cellR_sub_U h o)

/-- Every atom of the physical state: the static part of a label, or a part of a parent. -/
lemma stat_disj_cell (h : GeoOK hk regs V grp Uset L lab tk) {x : Fin k}
    {o : Option (Fin 1000 × Fin k)} (ho : o ∉ statOwn tk.res tk.P x) :
    Disjoint (chartSet regs ((physOf hk lab tk).stat x)) (cellR regs tk.res o) := by
  rw [chartSet_stat]
  refine Disjoint.union_left ((h.lab_U x).mono_right (cellR_sub_U h o)) ?_
  refine Set.disjoint_iUnion₂_left.mpr fun o' ho' => cellR_disj' h ?_
  rintro rfl; exact ho ho'

theorem physOf_valid (h : GeoOK hk regs V grp Uset L lab tk) :
    FinanceProg.PhysValid regs V grp (physOf hk lab tk) := by
  have hP := h.fg.1
  have hpo : ∀ p, (physOf hk lab tk).atomSet regs (.po p) = ∅ := fun p => by
    rw [FinanceProg.Phys.atomSet_po]; exact chartSet_nil
  have hst : ∀ x y, x ≠ y → Disjoint (chartSet regs ((physOf hk lab tk).stat x))
      (chartSet regs ((physOf hk lab tk).stat y)) := by
    intro x y hxy
    rw [chartSet_stat (regs := regs) y]
    refine Disjoint.union_right ?_ (Set.disjoint_iUnion₂_right.mpr fun o ho =>
      stat_disj_cell h fun ho' => hxy (statOwn_label hk hP ho' ho))
    rw [chartSet_stat]
    refine Disjoint.union_left (h.lab_disj x y hxy) ?_
    exact Set.disjoint_iUnion₂_left.mpr fun o _ => ((h.lab_U y).mono_right (cellR_sub_U h o)).symm
  have hsp : ∀ x p, Disjoint (chartSet regs ((physOf hk lab tk).stat x))
      (chartSet regs ((physOf hk lab tk).pre p)) ∧ Disjoint (chartSet regs ((physOf hk lab tk).stat x))
      (chartSet regs ((physOf hk lab tk).sub p)) := fun x p =>
    ⟨(stat_disj_cell h (pOwn_not_mem_statOwn hk hP p x)).mono_right (pre_sub_cell h p).1,
      (stat_disj_cell h (pOwn_not_mem_statOwn hk hP p x)).mono_right (pre_sub_cell h p).2⟩
  have hpp : ∀ p q, p ≠ q → Disjoint (cellR regs tk.res (pOwn hk tk.res p))
      (cellR regs tk.res (pOwn hk tk.res q)) := fun p q hpq =>
    cellR_disj' h fun e => hpq (pOwn_injective hk tk.res e)
  refine ⟨h.parts.B_valid, pre_valid h, sub_valid h, fun _ => ChartValid.nil, stat_valid h, ?_, ?_⟩
  · intro a b hab
    cases a with
    | st x =>
      cases b with
      | st y => simp only [FinanceProg.Phys.atomSet_st]; exact hst x y fun e => hab (by rw [e])
      | pr q => simp only [FinanceProg.Phys.atomSet_st, FinanceProg.Phys.atomSet_pr]; exact (hsp x q).1
      | sb q => simp only [FinanceProg.Phys.atomSet_st, FinanceProg.Phys.atomSet_sb]; exact (hsp x q).2
      | po q => rw [hpo]; exact Set.disjoint_empty _
    | pr p =>
      cases b with
      | st y => simp only [FinanceProg.Phys.atomSet_st, FinanceProg.Phys.atomSet_pr]; exact (hsp y p).1.symm
      | pr q =>
        simp only [FinanceProg.Phys.atomSet_pr]
        exact (hpp p q fun e => hab (by rw [e])).mono (pre_sub_cell h p).1 (pre_sub_cell h q).1
      | sb q =>
        simp only [FinanceProg.Phys.atomSet_pr, FinanceProg.Phys.atomSet_sb]
        by_cases hpq : p = q
        · subst hpq; exact pre_sub_disj h p
        · exact (hpp p q hpq).mono (pre_sub_cell h p).1 (pre_sub_cell h q).2
      | po q => rw [hpo]; exact Set.disjoint_empty _
    | sb p =>
      cases b with
      | st y => simp only [FinanceProg.Phys.atomSet_st, FinanceProg.Phys.atomSet_sb]; exact (hsp y p).2.symm
      | pr q =>
        simp only [FinanceProg.Phys.atomSet_pr, FinanceProg.Phys.atomSet_sb]
        by_cases hpq : p = q
        · subst hpq; exact (pre_sub_disj h p).symm
        · exact (hpp p q hpq).mono (pre_sub_cell h p).2 (pre_sub_cell h q).1
      | sb q =>
        simp only [FinanceProg.Phys.atomSet_sb]
        exact (hpp p q fun e => hab (by rw [e])).mono (pre_sub_cell h p).2 (pre_sub_cell h q).2
      | po q => rw [hpo]; exact Set.disjoint_empty _
    | po p => rw [hpo]; exact Set.empty_disjoint _
  · intro a
    have hbank : ∀ o, Disjoint (chartSet regs (physOf hk lab tk).bank) (cellR regs tk.res o) :=
      bank_cellR h
    cases a with
    | st x =>
      rw [FinanceProg.Phys.atomSet_st, chartSet_stat]
      refine Disjoint.union_right ((h.lab_U x).mono_right (bank_sub_U h)).symm ?_
      exact Set.disjoint_iUnion₂_right.mpr fun o _ => hbank o
    | pr p => rw [FinanceProg.Phys.atomSet_pr]; exact (hbank _).mono_right (pre_sub_cell h p).1
    | sb p => rw [FinanceProg.Phys.atomSet_sb]; exact (hbank _).mono_right (pre_sub_cell h p).2
    | po p => rw [hpo]; exact Set.disjoint_empty _

end Phys

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section LabelSets

variable {hk : 2 ≤ k} {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ} {L : ℕ}
  {lab : Fin k → Chart n} {tk : FinTicket n k}

lemma fgList_eq (res : StockResult n k) (P : Option (Section3.Trials.Placement k)) (x : Fin k) :
    StagePre.fgList res P x = (fgOwners P x).map (cellChart res) := by
  cases P with
  | none => rfl
  | some P =>
    show [pieceOne res P x, pieceTwo res P x] = [cellChart res _, cellChart res _]
    unfold pieceOne pieceTwo fgAC fgBC
    congr 1
    · split_ifs <;> rfl
    · congr 1; split_ifs <;> rfl

lemma mem_bodyList {res : StockResult n k} {x : Fin k} {C : Chart n} :
    C ∈ bodyList res x ↔ (∃ l : Fin 1000, fgLOf res + 2 ≤ l.val ∧ C = res.layer l x) ∨
      (x.val = 0 ∧ C = res.leftover) := by
  unfold bodyList
  simp only [List.mem_append, List.mem_map, mem_bodyLayers]
  constructor
  · rintro (⟨l, hl, rfl⟩ | h)
    · exact Or.inl ⟨l, hl, rfl⟩
    · split_ifs at h with h0
      · exact Or.inr ⟨h0, List.mem_singleton.mp h⟩
      · exact absurd h List.not_mem_nil
  · rintro (⟨l, hl, rfl⟩ | ⟨h0, rfl⟩)
    · exact Or.inl ⟨l, hl, rfl⟩
    · exact Or.inr (by simp [h0])

lemma nextL_prevL' (x : Fin k) : Currency.nextL (Currency.prevL x) = x :=
  ((Currency.prevL_eq_iff (Currency.prevL x) x).mp rfl).symm

/-- The layout of the ticket: the payments realized, nothing switched. -/
abbrev tkLay (hk : 2 ≤ k) : FinanceProg.Lay k := FinanceProg.swLay (lab0 hk) (lab1 hk) none

lemma mem_bundle_iff {P : FinanceProg.Phys n k} {Lw : FinanceProg.Lay k} {x : Fin k} {y : ℝ} :
    y ∈ evalBundle regs (P.bundle Lw x) ↔ y ∈ chartSet regs (P.stat x) ∨
      (∃ p, Lw.ph p = x ∧ (y ∈ chartSet regs (P.pre p) ∨ y ∈ chartSet regs (P.post p))) ∨
      ∃ p, Lw.sh p = some x ∧ y ∈ chartSet regs (P.sub p) := by
  rw [FinanceProg.Phys.evalBundle_bundle]
  simp only [Set.mem_iUnion, exists_prop, FinanceProg.Lay.mem_atoms]
  constructor
  · rintro ⟨a, ha, hy⟩
    rcases ha with rfl | ⟨p, hp, rfl | rfl⟩ | ⟨p, hp, rfl⟩
    · rw [FinanceProg.Phys.atomSet_st] at hy; exact Or.inl hy
    · rw [FinanceProg.Phys.atomSet_pr] at hy; exact Or.inr (Or.inl ⟨p, hp, Or.inl hy⟩)
    · rw [FinanceProg.Phys.atomSet_po] at hy; exact Or.inr (Or.inl ⟨p, hp, Or.inr hy⟩)
    · rw [FinanceProg.Phys.atomSet_sb] at hy; exact Or.inr (Or.inr ⟨p, hp, hy⟩)
  · rintro (hy | ⟨p, hp, hy | hy⟩ | ⟨p, hp, hy⟩)
    · exact ⟨.st x, Or.inl rfl, by rwa [FinanceProg.Phys.atomSet_st]⟩
    · exact ⟨.pr p, Or.inr (Or.inl ⟨p, hp, Or.inl rfl⟩), by rwa [FinanceProg.Phys.atomSet_pr]⟩
    · exact ⟨.po p, Or.inr (Or.inl ⟨p, hp, Or.inr rfl⟩), by rwa [FinanceProg.Phys.atomSet_po]⟩
    · exact ⟨.sb p, Or.inr (Or.inr ⟨p, hp, rfl⟩), by rwa [FinanceProg.Phys.atomSet_sb]⟩

lemma mem_labelC_iff {res : StockResult n k} {d0 : Fin k → Chart n} {po : PaymentsOut n k}
    {P : Option (Section3.Trials.Placement k)} {x : Fin k} {y : ℝ} :
    y ∈ chartSet regs (labelC res d0 po P x) ↔
      ∃ C ∈ bodyList res x ++ [d0 x, po.rest x, po.pay (Currency.prevL x)] ++
        StagePre.fgList res P x,
        y ∈ chartSet regs C := by
  rw [labelC, chartSet_flatten]
  simp only [Set.mem_iUnion, exists_prop]

/-- **The labels of the ticket are the labels of the payment layout.** -/
theorem label_eq (h : GeoOK hk regs V grp Uset L lab tk) (x : Fin k) :
    chartSet regs (lab x ++ labelC tk.res (d0C tk.res) tk.po tk.P x) =
      evalBundle regs ((physOf hk lab tk).bundle (tkLay hk) x) := by
  have h2 := fgLOf_le tk.res
  set g := fgLOf tk.res with hg
  have e0 := layIdx_val (show g < 1000 by omega)
  have hlay : ∀ (d : ℕ) (l : Fin 1000), d < 1000 → l.val = d → l = layIdx d := fun d l hd hl =>
    Fin.ext (by rw [layIdx_val hd]; exact hl)
  have hstat : ∀ o ∈ statOwn tk.res tk.P x, ∀ y ∈ cellR regs tk.res o,
      y ∈ chartSet regs ((physOf hk lab tk).stat x) := fun o ho y hy => by
    rw [chartSet_stat]; exact Or.inr (Set.mem_iUnion₂.mpr ⟨o, ho, hy⟩)
  ext y
  rw [chartSet_append, mem_bundle_iff]
  constructor
  · rintro (hy | hy)
    · left; rw [chartSet_stat]; exact Or.inl hy
    obtain ⟨C, hC, hy⟩ := mem_labelC_iff.mp hy
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with ((hC | rfl | rfl | rfl) | hC)
    · rcases mem_bodyList.mp hC with ⟨l, hl, rfl⟩ | ⟨h0, rfl⟩
      · by_cases h6 : g + 6 ≤ l.val
        · exact Or.inl (hstat (some (l, x)) (mem_statOwn.mpr (Or.inl ⟨l, h6, rfl⟩)) y hy)
        · rcases (show l.val = g + 2 ∨ l.val = g + 3 ∨ l.val = g + 4 ∨ l.val = g + 5 by omega)
            with h' | h' | h' | h'
          · rw [hlay _ l (by omega) h'] at hy
            have hy' : y ∈ chartSet regs (bkC tk.res x) := hy
            rw [← h.bk_union x] at hy'
            rcases hy' with hy' | hy'
            · exact Or.inr (Or.inr ⟨.bc x, by simp [FinanceProg.swLay, FinanceProg.swSub], hy'⟩)
            · exact Or.inr (Or.inl ⟨.bc x, rfl, Or.inl hy'⟩)
          · rw [hlay _ l (by omega) h'] at hy
            exact Or.inr (Or.inl ⟨.wd x, rfl, Or.inl hy⟩)
          · rw [hlay _ l (by omega) h'] at hy
            exact Or.inr (Or.inl ⟨.fa x, rfl, Or.inl hy⟩)
          · rw [hlay _ l (by omega) h'] at hy
            exact Or.inr (Or.inl ⟨.fb x, rfl, Or.inl hy⟩)
      · exact Or.inl (hstat none (mem_statOwn.mpr (Or.inr (Or.inl ⟨h0, rfl⟩))) y hy)
    · rcases (show x.val = 0 ∨ x.val = 1 ∨ 2 ≤ x.val by omega) with h0 | h1 | h2'
      · have hx : x = lab0 hk := Fin.ext h0
        subst hx
        exact Or.inr (Or.inl ⟨.ct, rfl, Or.inl hy⟩)
      · have hx : x = lab1 hk := Fin.ext h1
        subst hx
        exact Or.inr (Or.inl ⟨.cs, rfl, Or.inl hy⟩)
      · exact Or.inl (hstat (some (layIdx g, x)) (mem_statOwn.mpr (Or.inr (Or.inr (Or.inl
          ⟨h2', rfl⟩)))) y hy)
    · exact Or.inr (Or.inl ⟨.pc x, rfl, Or.inl hy⟩)
    · exact Or.inr (Or.inr ⟨.pc (Currency.prevL x), by
        simp [FinanceProg.swLay, FinanceProg.swSub, nextL_prevL'], hy⟩)
    · rw [fgList_eq] at hC
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hC
      exact Or.inl (hstat o (mem_statOwn.mpr (Or.inr (Or.inr (Or.inr ho)))) y
        (by rw [cellR_eq]; exact hy))
  · have hin : ∀ C ∈ bodyList tk.res x ++ [d0C tk.res x, tk.po.rest x,
        tk.po.pay (Currency.prevL x)] ++ StagePre.fgList tk.res tk.P x, y ∈ chartSet regs C →
        y ∈ chartSet regs (lab x) ∨ y ∈ chartSet regs (labelC tk.res (d0C tk.res) tk.po tk.P x) :=
      fun C hC hy => Or.inr (mem_labelC_iff.mpr ⟨C, hC, hy⟩)
    have hbody : ∀ l : Fin 1000, g + 2 ≤ l.val → y ∈ chartSet regs (tk.res.layer l x) →
        y ∈ chartSet regs (lab x) ∨ y ∈ chartSet regs (labelC tk.res (d0C tk.res) tk.po tk.P x) :=
      fun l hl hy => hin _ (List.mem_append_left _ (List.mem_append_left _
        (mem_bodyList.mpr (Or.inl ⟨l, hl, rfl⟩)))) hy
    have hd0 : y ∈ chartSet regs (d0C tk.res x) →
        y ∈ chartSet regs (lab x) ∨ y ∈ chartSet regs (labelC tk.res (d0C tk.res) tk.po tk.P x) :=
      hin _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    rintro (hy | ⟨p, hp, hy | hy⟩ | ⟨p, hp, hy⟩)
    · rw [chartSet_stat] at hy
      rcases hy with hy | hy
      · exact Or.inl hy
      obtain ⟨o, ho, hy⟩ := Set.mem_iUnion₂.mp hy
      rcases mem_statOwn.mp ho with ⟨l, hl, rfl⟩ | ⟨h0, rfl⟩ | ⟨h2', rfl⟩ | hfg
      · exact hbody l (by omega) hy
      · exact hin _ (List.mem_append_left _ (List.mem_append_left _
          (mem_bodyList.mpr (Or.inr ⟨h0, rfl⟩)))) hy
      · exact hd0 hy
      · rw [cellR_eq] at hy
        exact hin _ (List.mem_append_right _ (by rw [fgList_eq]; exact List.mem_map_of_mem hfg)) hy
    · cases p with
      | pc j =>
        obtain rfl : j = x := hp
        exact hin (tk.po.rest j) (List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self))) hy
      | bc j =>
        obtain rfl : j = x := hp
        have hy' : y ∈ chartSet regs (bkC tk.res j) := by
          rw [← h.bk_union j]; exact Or.inr hy
        exact hbody (layIdx (g + 2)) (by rw [layIdx_val (by omega)]) hy'
      | ct => obtain rfl : lab0 hk = x := hp; exact hd0 hy
      | cs => obtain rfl : lab1 hk = x := hp; exact hd0 hy
      | wd ℓ =>
        obtain rfl : ℓ = x := hp
        exact hbody (layIdx (g + 3)) (by rw [layIdx_val (by omega)]; omega) hy
      | fa ℓ =>
        obtain rfl : ℓ = x := hp
        exact hbody (layIdx (g + 4)) (by rw [layIdx_val (by omega)]; omega) hy
      | fb ℓ =>
        obtain rfl : ℓ = x := hp
        exact hbody (layIdx (g + 5)) (by rw [layIdx_val (by omega)]; omega) hy
    · exact absurd hy (by simp [physOf])
    · cases p with
      | pc j =>
        simp only [FinanceProg.swLay, FinanceProg.swSub, Option.some.injEq] at hp
        simp only [reduceCtorEq, ite_false] at hp
        have hj : j = Currency.prevL x := by rw [← hp, Currency.prevL_nextL]
        subst hj
        exact hin (tk.po.pay (Currency.prevL x)) (List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hy
      | bc j =>
        simp only [FinanceProg.swLay, FinanceProg.swSub, Option.some.injEq] at hp
        simp only [reduceCtorEq, ite_false] at hp
        subst hp
        have hy' : y ∈ chartSet regs (bkC tk.res j) := by
          rw [← h.bk_union j]; exact Or.inl hy
        exact hbody (layIdx (g + 2)) (by rw [layIdx_val (by omega)]) hy'
      | ct => exact absurd hy (by simp [physOf, subOf])
      | cs => exact absurd hy (by simp [physOf, subOf])
      | wd ℓ => exact absurd hy (by simp [physOf, subOf])
      | fa ℓ => exact absurd hy (by simp [physOf, subOf])
      | fb ℓ => exact absurd hy (by simp [physOf, subOf])

/-- In the payment layout, no `sub` part is in the bank. -/
lemma bankChart_tkLay : (physOf hk lab tk).bankChart (tkLay hk) = tk.res.bChart := by
  have : (tkLay hk).banked = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    rw [FinanceProg.Lay.mem_banked] at hp
    cases p <;> simp [FinanceProg.swLay, FinanceProg.swSub] at hp
  simp [FinanceProg.Phys.bankChart, this, physOf]

/-- **The cake of the physical state** is the cake of the ticket's labels and its bank. -/
theorem cake_eq (h : GeoOK hk regs V grp Uset L lab tk) :
    (physOf hk lab tk).cake regs =
      (⋃ x, chartSet regs (lab x ++ labelC tk.res (d0C tk.res) tk.po tk.P x)) ∪
        chartSet regs tk.res.bChart := by
  rw [← FinanceProg.Phys.cover_layout (tkLay hk), bankChart_tkLay]
  simp only [FinanceProg.Phys.chartSet_bundleChart, label_eq h]

end LabelSets

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section Lengths

variable {hk : 2 ≤ k} {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ} {L : ℕ}
  {lab : Fin k → Chart n} {tk : FinTicket n k}

lemma sum_allP (f : FinanceProg.PId k → ℕ) : ((FinanceProg.allP k).map f).sum = ∑ p, f p := by
  rw [← List.sum_toFinset _ (FinanceProg.nodup_allP k)]
  congr 1
  ext p
  simp [FinanceProg.mem_allP]

lemma length_allP (k : ℕ) : (FinanceProg.allP k).length = 5 * k + 2 := by
  simp [FinanceProg.allP]
  ring

lemma length_stat (x : Fin k) : ((physOf hk lab tk).stat x).length =
    (lab x).length + ((statOwn tk.res tk.P x).map (cellLen tk.res)).sum := by
  show (lab x ++ _).length = _
  rw [List.length_append, List.length_flatten, List.map_map]
  congr 2
  exact List.map_congr_left fun o _ => length_cellChart tk.res o

lemma parLen_le (h : GeoOK hk regs V grp Uset L lab tk) (p : FinanceProg.PId k) :
    (physOf hk lab tk).parLen p ≤ cellLen tk.res (pOwn hk tk.res p) + 1 := by
  unfold FinanceProg.Phys.parLen
  cases p with
  | pc j =>
    have := h.pay_len j
    show (tk.po.rest j).length + (tk.po.pay j).length + ([] : Chart n).length ≤
      (payC tk.res j).length + 1
    simp only [List.length_nil]
    omega
  | bc j =>
    have := h.bk_len j
    show (tk.cap.backupRest j).length + (tk.cap.backup j).length + ([] : Chart n).length ≤
      (bkC tk.res j).length + 1
    simp only [List.length_nil]
    omega
  | ct => simp [physOf, preOf, subOf, length_cellChart]
  | cs => simp [physOf, preOf, subOf, length_cellChart]
  | wd ℓ => simp [physOf, preOf, subOf, length_cellChart]
  | fa ℓ => simp [physOf, preOf, subOf, length_cellChart]
  | fb ℓ => simp [physOf, preOf, subOf, length_cellChart]

lemma owners_nodup (h : GeoOK hk regs V grp Uset L lab tk) (x : Fin k) :
    (statOwn tk.res tk.P x ++ (FinanceProg.allP k).map (pOwn hk tk.res)).Nodup := by
  refine List.Nodup.append (statOwn_nodup tk.res tk.P h.fg.1 x)
    ((FinanceProg.nodup_allP k).map (pOwn_injective hk tk.res)) ?_
  intro a ha hb
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hb
  exact pOwn_not_mem_statOwn hk h.fg.1 p x ha

/-- **The segments of a label and of the parts.** The static part of a label and all the other
parts have at most the segments of its entry chart, of `U`, and `5 k + 4` more. -/
theorem stat_part_len (h : GeoOK hk regs V grp Uset L lab tk) (x : Fin k) :
    ((physOf hk lab tk).stat x).length + (physOf hk lab tk).partSegs ≤
      (lab x).length + L + N_slots k + 5 * k + 4 := by
  obtain ⟨D, regsL, hl⟩ := h.link
  have h1 := list_sum_le_univ (owners_nodup h x) (cellLen tk.res)
  rw [sum_cellLen hl, List.map_append, List.sum_append, List.map_map] at h1
  have h2 : ∑ p, (physOf hk lab tk).parLen p ≤ ∑ p, (cellLen tk.res (pOwn hk tk.res p) + 1) :=
    Finset.sum_le_sum fun p _ => parLen_le h p
  rw [Finset.sum_add_distrib] at h2
  have hc : ∑ p, cellLen tk.res (pOwn hk tk.res p) =
      ((FinanceProg.allP k).map fun p => cellLen tk.res (pOwn hk tk.res p)).sum :=
    (sum_allP _).symm
  have hone : ∑ _p : FinanceProg.PId k, (1 : ℕ) = 5 * k + 2 := by
    rw [← sum_allP (fun _ => 1), List.map_const', List.sum_replicate, length_allP, smul_eq_mul,
      mul_one]
  have h3 := h.parts.len_sum
  have h4 := length_stat (hk := hk) (lab := lab) (tk := tk) x
  have h5 : (physOf hk lab tk).partSegs = tk.res.bChart.length +
      ∑ p, (physOf hk lab tk).parLen p := rfl
  have h6 : ((FinanceProg.allP k).map (cellLen tk.res ∘ pOwn hk tk.res)).sum =
      ((FinanceProg.allP k).map fun p => cellLen tk.res (pOwn hk tk.res p)).sum := rfl
  rw [h6] at h1
  omega

theorem partSegs_le (h : GeoOK hk regs V grp Uset L lab tk) :
    (physOf hk lab tk).partSegs ≤ L + N_slots k + 5 * k + 4 := by
  have h1 := stat_part_len h ⟨0, by omega⟩
  have h2 := length_stat (hk := hk) (lab := lab) (tk := tk) ⟨0, by omega⟩
  omega

end Lengths

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

/-! ## The program -/

section Programs

/-- The label numbers `t_ℓ = ℓ + 1` of the original labels. -/
def tIdOf (d : Section5.GroupData n k) : Fin k → ℕ := fun b => (d.lab b : ℕ) + 1

/-- The entry state of the stage: the bank, the label charts, the open graph and the matching. -/
def entryState (d : Section5.GroupData n k) : ChartStageState n k := ⟨d.bank, d.labCh, d.G, d.M⟩

/-- The entry registers: `u_i = v_i(U)`, and the entry table in units of `U`. -/
def entryM (d : Section5.GroupData n k) : ProgM n ((Fin k → Reg) × (Fin k → Fin k → Reg)) := do
  let uR ← tabulateM k fun a => totalChartValM d.bank (d.buyer a)
  let TR ← tabulateM k fun a => tabulateM k fun b => do
    let v ← totalChartValM (d.labCh b) (d.buyer a)
    emitDiv v (uR a)
  pure (uR, TR)

/-- The outcomes of Section 4.5 that end the stage. -/
def preToStage : PreOutcome n k → Section5.StageOutcome n k
  | .terminalDone st' => .terminalDone st'.labCh
  | .retired st' => .retired st'.labCh st'.bank st'.G st'.M
  | .split1 plan st' => .split st'.labCh st'.bank 1 plan
  | .split2 plan st' => .split st'.labCh st'.bank 2 plan
  | .needsFinance _ => .terminalDone fun _ => []

/-- The outcomes of Section 4.4. -/
def finToStage : FinanceProg.FinResult n k → Section5.StageOutcome n k
  | .split2 plan st => .split st.labCh st.bank 2 plan
  | .split1 plan st => .split st.labCh st.bank 1 plan
  | .paid (.split plan) st => .split st.labCh st.bank 2 plan
  | .paid (.retired st') _ => .retired st'.labCh st'.bank st'.G st'.M
  | .fail => .terminalDone fun _ => []

/-- All recorded witnesses and all new witnesses, of every row. -/
def poolBase (tk : FinTicket n k) : List (WitRec n) :=
  (List.finRange k).flatMap fun i => tk.W i ++ [tk.cap.newWit i]

/-- A witness record read again for the buyer `b`. -/
def rereadM (CT CS : Chart n) (b : Fin n) (uR : Reg) (w : WitRec n) : ProgM n (WitRec n) := do
  let v₁ ← readPieceNormM CT CS w.p₁ b uR
  let v₂ ← readPieceNormM CT CS w.p₂ b uR
  pure ⟨w.p₁, w.p₂, w.refR, v₁, v₂⟩

/-- **The pooled witnesses**: every row reads all recorded witnesses. -/
def poolM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (uR : Fin k → Reg) (tk : FinTicket n k) :
    ProgM n (Fin k → List (WitRec n)) :=
  tabulateM k fun i =>
    (poolBase tk).mapM (rereadM (tmplC hk tk.res) (spareC hk tk.res) (buyer i) (uR i))

/-- The backup cuts of the ticket. -/
def bkPairs (tk : FinTicket n k) : Fin k → Chart n × Chart n :=
  fun j => (tk.cap.backup j, tk.cap.backupRest j)

/-- The split of `U` on an isolated piece, with the entry labels. -/
def capSplitTailM (d : Section5.GroupData n k) (TR : Fin k → Fin k → Reg) :
    Option (Chart n × Chart n) → ProgM n (Section5.StageOutcome n k)
  | some (Tc, Rc) => do
    let plan ← buildEntryMeasuredSplitOnUM d.buyer Tc Rc d.G TR
    pure (preToStage (.split2 plan (entryC d.labCh (entryState d).toStageState)))
  | none => pure (.terminalDone d.labCh)

/-- A pooled cap exceeds `F N⁻⁶⁵⁰`: split `U` on the offending piece. -/
def capSplitM (hk : 2 ≤ k) (d : Section5.GroupData n k) (TR : Fin k → Fin k → Reg)
    (tk : FinTicket n k) (capR' halfR zeroR : Reg) (ds : List (WitRec n × Reg)) :
    ProgM n (Section5.StageOutcome n k) := do
  let p ← offendingM capR' halfR zeroR ds
  let o ← isolatePieceM hk tk.res (groupOf d.buyer) tk.po (bkPairs tk) (p.getD (.chart []))
  capSplitTailM d TR o

/-- The base layout of Section 4.4 for the ticket. -/
abbrev baseLay0 (hk : 2 ≤ k) : FinanceProg.Lay k := FinanceProg.baseLay (lab0 hk) (lab1 hk)

/-- The input of Section 4.4. -/
def finInOf (hk : 2 ≤ k) (d : Section5.GroupData n k) (tk : FinTicket n k) (tR : Reg)
    (uR : Fin k → Reg) (TB paid payN : Fin k → Fin k → Reg) (W : Fin k → List (WitRec n)) :
    FinanceProg.FinIn n k :=
  ⟨physOf hk d.labCh tk, lab0 hk, lab1 hk, lab0 hk, tk.r, d.G, tk.po.M, tIdOf d, tR, uR, TB, paid,
    payN, W⟩

/-- The checked caps, with the pooled caps. -/
def capOkOf (tk : FinTicket n k) (D : Fin k → Reg) : CapOk n k := { tk.cap with D := D }

/-- **Financing**: the payment values, the base table of the physical state, the paid table, and
the call of Section 4.4. -/
def financeCallM (hk : 2 ≤ k) (d : Section5.GroupData n k) (uR : Fin k → Reg) (tk : FinTicket n k)
    (W : Fin k → List (WitRec n)) (D : Fin k → Reg) : ProgM n (Section5.StageOutcome n k) := do
  let tR ← emitConst (tQ k tk.caseTag)
  let payN ← tabulateM k fun i => tabulateM k fun j =>
    readChartNormM (tk.po.pay j) (d.buyer i) (uR i)
  let TB ← tabulateM k fun i => tabulateM k fun x =>
    readChartNormM ((physOf hk d.labCh tk).bundleChart (baseLay0 hk) x) (d.buyer i) (uR i)
  let paid ← tabulateM k fun i => tabulateM k fun x => do
    let a ← emitAdd (TB i x) (payN i (Currency.prevL x))
    emitSub a (payN i x)
  let res ← FinanceProg.financeSingleExchangeM d.buyer (finInOf hk d tk tR uR TB paid payN W)
    (capOkOf tk D)
  pure (finToStage res)

/-- After the pooled caps: the split on an offending piece, or financing. -/
def afterCapM (hk : 2 ≤ k) (d : Section5.GroupData n k) (uR : Fin k → Reg)
    (TR : Fin k → Fin k → Reg) (tk : FinTicket n k) (W : Fin k → List (WitRec n))
    (ds : Fin k → List (WitRec n × Reg)) (D : Fin k → Reg) (capR' halfR zeroR : Reg) :
    Option (Fin k) → ProgM n (Section5.StageOutcome n k)
  | some i => capSplitM hk d TR tk capR' halfR zeroR (ds i)
  | none => financeCallM hk d uR tk W D

/-- **The ticket**: pool the witnesses, compute the pooled caps, and split or finance. -/
def finStepM (hk : 2 ≤ k) (d : Section5.GroupData n k) (uR : Fin k → Reg)
    (TR : Fin k → Fin k → Reg) (tk : FinTicket n k) : ProgM n (Section5.StageOutcome n k) := do
  let W ← poolM hk d.buyer uR tk
  let zeroR ← emitConst 0
  let capR' ← emitConst (capQ k)
  let halfR ← emitConst (capQ k / 2)
  let ds ← tabulateM k fun i => discRegsM zeroR (W i ++ [tk.cap.newWit i])
  let D ← tabulateM k fun i => maxRegsM zeroR (ds i)
  let bad ← findFirstM (fun i => emitLt capR' (D i)) (List.finRange k)
  afterCapM hk d uR TR tk W ds D capR' halfR zeroR bad

/-- After Section 4.5. -/
def afterPreM (hk : 2 ≤ k) (d : Section5.GroupData n k) (uR : Fin k → Reg)
    (TR : Fin k → Fin k → Reg) : PreOutcome n k → ProgM n (Section5.StageOutcome n k)
  | .needsFinance tk => finStepM hk d uR TR tk
  | .terminalDone st' => pure (preToStage (.terminalDone st'))
  | .retired st' => pure (preToStage (.retired st'))
  | .split1 plan st' => pure (preToStage (.split1 plan st'))
  | .split2 plan st' => pure (preToStage (.split2 plan st'))

/-- **An ordinary stage** (Section 4) for a group of at least two buyers. -/
def stageM (hk : 2 ≤ k) (d : Section5.GroupData n k) : ProgM n (Section5.StageOutcome n k) := do
  let e ← entryM d
  let o ← runOrdinaryStagePreFinanceM hk d.buyer (tIdOf d) (entryState d) e.2
  afterPreM hk d e.1 e.2 o

/-- **An ordinary stage** (Section 4). -/
def ordinaryStageM (d : Section5.GroupData n k) : ProgM n (Section5.StageOutcome n k) :=
  if hk : 2 ≤ k then stageM hk d else pure (.terminalDone d.labCh)

end Programs

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

/-! ## The posts of an ordinary stage -/

section Posts

lemma tau_two_eq (k : ℕ) : Section2.tau k = Section4.tau k := rfl

lemma nInvPow_5100 (k : ℕ) : nInvPow k 5100 = ((1000 * k : ℕ) : ℝ)⁻¹ ^ 5100 := by
  rw [nInvPow_def]; rfl

lemma readers_eq (d : Section5.GroupData n k) : d.readers = groupOf d.buyer :=
  grpSet_eq_groupOf d.buyer

/-- `StagePost`, except that a finished stage may end with a new open matching `M`, in which every
buyer holds an open favorite. (`Section5.StageOutcome.terminalDone` does not carry a matching.) -/
def StagePostR (V : Fin n → CakeValuation) (regs : List ℝ) (d : Section5.GroupData n k)
    (bB lB Δ : ℕ) : Section5.StageOutcome n k → List ℝ → Prop
  | .terminalDone L, regs' => Section5.GrantFacts V regs regs' d L [] bB lB Δ ∧
      ∃ M : Equiv.Perm (Fin k), (∀ a, (a, M a) ∈ d.G) ∧
        ∀ a b, (a, b) ∈ d.G → d.vc V regs' a (L b) ≤ d.vc V regs' a (L (M a))
  | .retired L U G M, regs' => Section5.StagePost V regs d bB lB Δ (.retired L U G M) regs'
  | .split L U c plan, regs' => Section5.StagePost V regs d bB lB Δ (.split L U c plan) regs'

theorem StagePostR.toStagePost {regs : List ℝ} {d : Section5.GroupData n k} {bB lB Δ : ℕ}
    {o : Section5.StageOutcome n k} {regs' : List ℝ} (h : StagePostR V regs d bB lB Δ o regs') :
    Section5.StagePost V regs d bB lB Δ o regs' := by
  cases o <;> exact h

variable {d : Section5.GroupData n k} {regs regsE regs' : List ℝ} {bB lB Δ : ℕ}

/-- The entry state satisfies the hypotheses of Section 4.5. -/
theorem entryChartOK (hin : Section5.StageIn V regs d bB lB) (hp : regs <+: regsE)
    {TR : Fin k → Fin k → Reg}
    (hTR : ∀ a b, RegHolds regsE (TR a b) ((V (d.buyer a)).val (chartSet regs (d.labCh b)) /
      (V (d.buyer a)).val (chartSet regs d.bank))) :
    EntryChartOK regsE V d.buyer (entryState d) TR := by
  have hok := hin.ok
  have hB : ChartValid regs V (groupOf d.buyer) d.bank := readers_eq d ▸ hok.bank_valid
  have hL : ∀ b, ChartValid regs V (groupOf d.buyer) (d.labCh b) := fun b =>
    readers_eq d ▸ hok.lab_valid b
  have eB := hB.chartSet_of_isPrefix hp
  have eL := fun b => (hL b).chartSet_of_isPrefix hp
  refine ⟨⟨hB.of_isPrefix hp, fun i => ?_, fun j I hI => ?_, fun j => ?_, hok.M_open,
    fun i j => ?_, fun i j hij => ?_⟩, fun j => (hL j).of_isPrefix hp, fun j j' hjj => ?_⟩
  · show 0 < (V (d.buyer i)).val (chartSet regsE d.bank)
    rw [eB]; exact hin.pos i
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hI
    exact (((hL j).of_isPrefix hp).seg_valid s hs).valid
  · rw [ChartStageState.evalBundle_toStageState]
    show Disjoint (chartSet regsE (d.labCh j)) (chartSet regsE d.bank)
    rw [eB, eL]; exact hok.lab_bank j
  · rw [bankTable_toStageState]
    show RegHolds regsE (TR i j) (unitVal V d.buyer (chartSet regsE d.bank)
      (chartSet regsE (d.labCh j)) i)
    rw [eB, eL]; exact hTR i j
  · rw [bankTable_toStageState, bankTable_toStageState]
    show unitVal V d.buyer (chartSet regsE d.bank) (chartSet regsE (d.labCh j)) i -
      unitVal V d.buyer (chartSet regsE d.bank) (chartSet regsE (d.labCh (d.M i))) i ≤ tau k
    rw [eB, eL, eL]
    unfold unitVal
    have h1 : (V (d.buyer i)).val (chartSet regs (d.labCh j)) -
        (V (d.buyer i)).val (chartSet regs (d.labCh (d.M i))) ≤
        Section2.tau k * (V (d.buyer i)).val (chartSet regs d.bank) := hok.entry i j hij
    have hu : 0 < (V (d.buyer i)).val (chartSet regs d.bank) := hin.pos i
    rw [← tau_two_eq, ← sub_div, div_le_iff₀ hu]
    exact h1
  · show Disjoint (chartSet regsE (d.labCh j)) (chartSet regsE (d.labCh j'))
    rw [eL, eL]; exact hok.lab_disj j j' hjj

/-- **The grants of Section 4.5 are the grants of Section 5.** -/
theorem grant_of_chartOK (hin : Section5.StageIn V regs d bB lB) (hp : regs <+: regsE)
    {st' : ChartStageState n k}
    (hc : ChartOK regsE V d.buyer (entryState d).toStageState d.labCh st' regs')
    (hΔ : 3000 * k + 20 ≤ Δ) :
    Section5.GrantFacts V regs regs' d st'.labCh st'.bank bB lB Δ := by
  have hok := hin.ok
  have hB : ChartValid regs V (groupOf d.buyer) d.bank := readers_eq d ▸ hok.bank_valid
  have hL : ∀ b, ChartValid regs V (groupOf d.buyer) (d.labCh b) := fun b =>
    readers_eq d ▸ hok.lab_valid b
  have eB := hB.chartSet_of_isPrefix hp
  have eL := fun b => (hL b).chartSet_of_isPrefix hp
  have hlen := hin.len
  refine ⟨fun b => readers_eq d ▸ hc.lab_valid b, readers_eq d ▸ hc.bank_valid,
    fun b => ?_, fun b => ?_, hc.lab_disj, hc.lab_bank, ?_, ?_, ?_, fun b => ?_⟩
  · rw [← eL]; exact hc.lab_ge b
  · rw [← eL, ← eB]; exact hc.lab_le b
  · rw [← eB]; exact hc.bank_le
  · rw [← eB]; exact hc.cover
  · have := hc.bank_len
    have := hlen.1
    show st'.bank.length ≤ bB + Δ
    have : ((entryState d).toStageState.bank).length = d.bank.length := rfl
    omega
  · have := hc.lab_len b
    have := hlen.1
    have := hlen.2 b
    have : ((entryState d).toStageState.bank).length = d.bank.length := rfl
    omega

/-- The same, when the new bank is empty: the grants with the empty bank. -/
theorem grant_nil_of_chartOK (hin : Section5.StageIn V regs d bB lB) (hp : regs <+: regsE)
    {st' : ChartStageState n k}
    (hc : ChartOK regsE V d.buyer (entryState d).toStageState d.labCh st' regs')
    (hempty : chartSet regs' st'.bank = ∅) (hΔ : 3000 * k + 20 ≤ Δ) :
    Section5.GrantFacts V regs regs' d st'.labCh [] bB lB Δ := by
  have hg := grant_of_chartOK hin hp hc hΔ
  refine ⟨hg.lab_valid, ChartValid.nil, hg.lab_ge, hg.lab_le, hg.lab_disj, fun b => by simp,
    by simp, ?_, by simp, hg.lab_len⟩
  have := hg.cover
  rw [hempty, Set.union_empty] at this
  rw [chartSet_nil, Set.union_empty]
  exact this

/-- A split of Section 4.5. -/
theorem split_of_pre (hin : Section5.StageIn V regs d bB lB) (hp : regs <+: regsE) {c : ℕ}
    (hc4 : c ≤ 4) {plan : DivPlanInput n k c} {st' : ChartStageState n k}
    (hs : SplitOK regsE V d.buyer (entryState d).toStageState plan st'.toStageState regs')
    (hc : ChartOK regsE V d.buyer (entryState d).toStageState d.labCh st' regs')
    (hpl : PlanOK V d.buyer (entryState d).toStageState plan st' regs')
    (hΔ : 3000 * k + 20 ≤ Δ) :
    Section5.StagePost V regs d bB lB Δ (.split st'.labCh st'.bank c plan) regs' := by
  obtain ⟨-, S, β, hβ, hv⟩ := hs
  have hlen := hin.len
  refine ⟨grant_of_chartOK hin hp hc hΔ, hc4, hpl.M_open, hpl.pos_iff, hpl.null_fav, ?_, S, β,
    by rw [← nInvPow_5100]; exact hβ, ?_⟩
  · have := hpl.cells_len
    have := hlen.1
    have : ((entryState d).toStageState.bank).length = d.bank.length := rfl
    omega
  · have e : (fun i j => (i, j) ∈ (entryState d).toStageState.G) = fun a b => (a, b) ∈ d.G := rfl
    rw [e] at hv
    have e2 : bankTable regs' V d.buyer st'.toStageState = Section5.unitTable V regs' d st'.labCh
        st'.bank := by
      funext i j
      rw [bankTable_toStageState]
      rfl
    rw [e2] at hv
    exact hv

/-- A retirement of Section 4.5. -/
theorem retired_of_pre (hin : Section5.StageIn V regs d bB lB) (hp : regs <+: regsE)
    {st' : ChartStageState n k}
    (hr : RetiredOK regsE V d.buyer (tIdOf d) (entryState d).toStageState st'.toStageState regs')
    (hc : ChartOK regsE V d.buyer (entryState d).toStageState d.labCh st' regs')
    (hΔ : 3000 * k + 20 ≤ Δ) :
    Section5.StagePost V regs d bB lB Δ (.retired st'.labCh st'.bank st'.G st'.M) regs' := by
  obtain ⟨regsB, stB, marks, pR, -, -, hstB, hpay⟩ := hr
  obtain ⟨hM, hG, hZ, -, -, -, -, -, -, hpos, hMo, hmarks, hentry⟩ := hpay
  have hGB : stB.G = d.G := hstB.G_eq
  have hGst : st'.G = d.G \ marks := by
    rw [← hGB]; exact hG
  refine ⟨grant_of_chartOK hin hp hc hΔ, ?_, ?_, hMo, hpos, fun a b hab => ?_, fun a b hab hno => ?_⟩
  · rw [hGst]; exact Finset.sdiff_subset
  · have := hZ
    rw [hGB] at this
    exact this
  · have := hentry a b hab
    simp only [ChartStageState.evalBundle_toStageState] at this
    rw [tau_two_eq]
    exact this
  · have hm : (a, b) ∈ marks := by
      by_contra hm
      exact hno (by rw [hGst]; exact Finset.mem_sdiff.mpr ⟨hab, hm⟩)
    have := hmarks (a, b) hm
    simp only [ChartStageState.evalBundle_toStageState] at this
    exact this.le

/-- **The outcomes of Section 4.5 that end the stage.** -/
theorem preToStage_post (hk : 2 ≤ k) (hin : Section5.StageIn V regs d bB lB) (hp : regs <+: regsE)
    {o : PreOutcome n k} (hfin : ∀ tk, o ≠ .needsFinance tk)
    (hpost : PreOutcome.PostC hk regsE V d.buyer (tIdOf d) (entryState d) o regs')
    (hΔ : 3000 * k + 20 ≤ Δ) : StagePostR V regs d bB lB Δ (preToStage o) regs' := by
  cases o with
  | terminalDone st' =>
    obtain ⟨ht, hc⟩ := hpost
    refine ⟨grant_nil_of_chartOK hin hp hc ht.bank_empty hΔ, st'.M, ht.state.M_open,
      fun a b hab => ?_⟩
    have := ht.favorite a b hab
    simp only [ChartStageState.evalBundle_toStageState] at this
    exact this
  | retired st' => exact retired_of_pre hin hp hpost.1 hpost.2 hΔ
  | split1 plan st' => exact split_of_pre hin hp (by norm_num) hpost.1 hpost.2.1 hpost.2.2 hΔ
  | split2 plan st' => exact split_of_pre hin hp (by norm_num) hpost.1 hpost.2.1 hpost.2.2 hΔ
  | needsFinance tk => exact absurd rfl (hfin tk)

end Posts

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section Entry

variable {d : Section5.GroupData n k} {regs : List ℝ} {bB lB : ℕ}

/-- The operations of the entry registers. -/
def entryOps (k bB lB : ℕ) : ℕ := k * (bB + 1) + k * (k * (lB + 2))

/-- **The entry registers** hold `u_i = v_i(U)` and the entry table in units of `U`, without
queries. -/
theorem entryM_spec (hin : Section5.StageIn V regs d bB lB) :
    ProgSpec (entryM d) V regs 0 (entryOps k bB lB) fun e regs' =>
      (∀ a, RegHolds regs' (e.1 a) ((V (d.buyer a)).val (chartSet regs d.bank))) ∧
      ∀ a b, RegHolds regs' (e.2 a b) ((V (d.buyer a)).val (chartSet regs (d.labCh b)) /
        (V (d.buyer a)).val (chartSet regs d.bank)) := by
  have hok := hin.ok
  have hB : ChartValid regs V (groupOf d.buyer) d.bank := readers_eq d ▸ hok.bank_valid
  have hL : ∀ b, ChartValid regs V (groupOf d.buyer) (d.labCh b) := fun b =>
    readers_eq d ▸ hok.lab_valid b
  have hlen := hin.len
  unfold entryM
  refine ProgSpec.bind_sub (tabulateM_spec (op := bB + 1)
      (fun a r regs' => RegHolds regs' r ((V (d.buyer a)).val (chartSet regs d.bank)))
      (fun _ _ _ _ hp h => h.mono hp) fun a regsC hpC =>
        (totalChartValM_spec (hB.of_isPrefix hpC) (mem_groupOf d.buyer a)).mono le_rfl
          (by have := hlen.1; omega) fun r regs' _ h => ⟨h.1, by
            rw [h.2, hB.chartSet_of_isPrefix hpC]⟩) le_rfl (by unfold entryOps; omega)
    fun uR regs₁ hp₁ hu => ?_
  refine ProgSpec.bind_sub (tabulateM_spec (op := k * (lB + 2))
      (fun a r regs' => ∀ b, RegHolds regs' (r b) ((V (d.buyer a)).val (chartSet regs (d.labCh b)) /
        (V (d.buyer a)).val (chartSet regs d.bank)))
      (fun a r regsX regsY hp h b => RegHolds.mono (r := r b) hp (h b)) fun a regsC hpC => ?_) le_rfl
      (by unfold entryOps; omega) fun TR regs₂ hp₂ hT => ProgSpec.pure_le ⟨fun a => (hu a).mono hp₂, hT⟩
  refine tabulateM_spec (op := lB + 2)
    (fun b r regs' => RegHolds regs' r ((V (d.buyer a)).val (chartSet regs (d.labCh b)) /
      (V (d.buyer a)).val (chartSet regs d.bank))) (fun _ _ _ _ hp h => h.mono hp)
    fun b regsD hpD => ?_
  have hp1D := hp₁.trans (hpC.trans hpD)
  refine ProgSpec.bind_sub (totalChartValM_spec ((hL b).of_isPrefix hp1D) (mem_groupOf d.buyer a))
    le_rfl (by have := hlen.2 b; omega) fun v regs₃ hp₃ hv => ?_
  have hu₃ := ((hu a).mono (hpC.trans hpD)).mono hp₃
  refine (emitDiv_spec hv.1 hu₃.1 (by rw [hu₃.2]; exact (hin.pos a).ne')).mono le_rfl
    (by have := hlen.2 b; omega) fun r regs₄ _ h => ⟨h.1, ?_⟩
  rw [h.2, hv.2, hu₃.2, (hL b).chartSet_of_isPrefix hp1D]

end Entry

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

/-! ## The ticket at later register files -/

section CapMono

/-- **The checked caps at a later register file**, when the charts that they read are valid at the
start of the cap. -/
theorem capOkPost_mono {regs regs' regs'' : List ℝ} {B : Finset (Fin n)} {CT CS : Chart n}
    {bOf : Fin k → Fin n} {r : Fin k} {u : Fin k → ℝ} {W : Fin k → List (WitRec n)}
    {y : Fin k → ℝ} {pay BC : Fin k → Chart n} {res : CapOk n k}
    (hp0 : regs <+: regs') (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS)
    (hBC : ∀ j, ChartValid regs V B (BC j)) (hpay : ∀ j, ChartValid regs V B (pay j))
    (h : CapOkPost regs V B CT CS bOf r u W y pay BC res regs') (hp : regs' <+: regs'') :
    CapOkPost regs V B CT CS bOf r u W y pay BC res regs'' := by
  have hCT' := hCT.of_isPrefix hp0
  have hCS' := hCS.of_isPrefix hp0
  have hmap : ∀ i, (W i ++ [res.newWit i]).map (WitRec.toW regs'') =
      (W i ++ [res.newWit i]).map (WitRec.toW regs') := fun i =>
    List.map_congr_left fun w hw => WitOK.toW_of_isPrefix (h.wit_ok i w hw) hp
  have hbk : ∀ j, chartSet regs'' (res.backup j) = chartSet regs' (res.backup j) := fun j =>
    (h.backup_cut j).left_valid.chartSet_of_isPrefix hp
  have hpy : ∀ j, chartSet regs'' (pay j) = chartSet regs' (pay j) := fun j =>
    ((hpay j).of_isPrefix hp0).chartSet_of_isPrefix hp
  have hsp : ∀ j, prefixSet regs'' CS (res.spareMark j) = prefixSet regs' CS (res.spareMark j) :=
    fun j => hCS'.prefixSet_of_isPrefix (h.spare_valid j) hp
  have hD : ∀ i, evalReg regs'' (res.D i) = evalReg regs' (res.D i) := fun i =>
    evalReg_of_isPrefix hp (h.D_reg i).1
  have hsN : ∀ i j, evalReg regs'' (res.sN i j) = evalReg regs' (res.sN i j) := fun i j =>
    evalReg_of_isPrefix hp (h.sN_reg i j).1
  have hbN : ∀ i j, evalReg regs'' (res.bN i j) = evalReg regs' (res.bN i j) := fun i j =>
    evalReg_of_isPrefix hp (h.bN_reg i j).1
  refine ⟨fun i => ?_, fun i => by rw [hD]; exact h.D_le i,
    fun i w hw => WitOK.mono hCT' hCS' (h.wit_ok i w hw) hp,
    fun j => PrefixCut.mono (hBC j) (h.backup_cut j) hp, fun j => by rw [hbk]; exact h.backup_ref j,
    fun j => (h.spare_valid j).of_isPrefix hCS' hp, fun j => by rw [hsp]; exact h.spare_ref j,
    fun i j => by rw [hbk]; exact (h.bN_reg i j).mono hp,
    fun i j => by rw [hsp]; exact (h.sN_reg i j).mono hp,
    fun i j => by rw [hpy, hsN, hD]; exact h.pay_close i j,
    fun i j => by rw [hbN, hsN, hD]; exact h.backup_close i j⟩
  rw [hmap]; exact (h.D_reg i).mono hp

end CapMono

section Ticket

/-- **What a ticket must also carry**: the stock and the payment cuts are valid at the start of the
witness cap, so that the checked caps survive later register files. (`TicketPost.cap` hides this
register file; `capTailM_spec` has both facts in scope.) -/
def CapAt (hk : 2 ≤ k) (regsE : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (st : StageState n k) (tk : FinTicket n k) (regs' : List ℝ) : Prop :=
  ∃ regsC regsK, regsE <+: regsC ∧ regsC <+: regsK ∧ regsK <+: regs' ∧
    (∀ s, ChartValid regsC V (groupOf buyer) (tk.res.slot s)) ∧
    PayCuts regsC V (groupOf buyer) tk.res tk.po ∧
    CapOkPost regsC V (groupOf buyer) (tmplC hk tk.res) (spareC hk tk.res) buyer tk.r
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) tk.W
      (fun j => evalReg regsC (tk.po.yR j)) tk.po.pay (bkC tk.res) tk.cap regsK

/-- The posts of Section 4.5, with `CapAt` on the ticket. -/
def PostCA (hk : 2 ≤ k) (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (tId : Fin k → ℕ) (st : ChartStageState n k) (o : PreOutcome n k) (regs' : List ℝ) : Prop :=
  PreOutcome.PostC hk regs V buyer tId st o regs' ∧
    ∀ tk, o = .needsFinance tk → CapAt hk regs V buyer st.toStageState tk regs'

variable {hk : 2 ≤ k} {d : Section5.GroupData n k} {regs regsE regsT : List ℝ} {bB lB : ℕ}
  {tk : FinTicket n k}

/-- The facts of a ticket that the financing step uses, at one register file `regsX` after the
ticket. -/
structure TkOK (hk : 2 ≤ k) (regs regsE : List ℝ) (V : Fin n → CakeValuation)
    (d : Section5.GroupData n k) (tk : FinTicket n k) (regsC regsX : List ℝ) : Prop where
  pre : regs <+: regsE
  ec : regsE <+: regsC
  cx : regsC <+: regsX
  geo : GeoOK hk regsX V (groupOf d.buyer) (chartSet regs d.bank) d.bank.length d.labCh tk
  slotC : ∀ s, ChartValid regsC V (groupOf d.buyer) (tk.res.slot s)
  payC : PayCuts regsC V (groupOf d.buyer) tk.res tk.po
  cap : CapOkPost regsC V (groupOf d.buyer) (tmplC hk tk.res) (spareC hk tk.res) d.buyer tk.r
    (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) tk.W
    (fun j => evalReg regsC (tk.po.yR j)) tk.po.pay (bkC tk.res) tk.cap regsX

theorem TkOK.mono {regsC regsX regsY : List ℝ} (h : TkOK hk regs regsE V d tk regsC regsX)
    (hp : regsX <+: regsY) : TkOK hk regs regsE V d tk regsC regsY :=
  ⟨h.pre, h.ec, h.cx.trans hp, h.geo.mono hp, h.slotC, h.payC,
    capOkPost_mono h.cx (h.slotC _) (h.slotC _) (fun _ => h.slotC _) (fun j => (h.payC j).1) h.cap hp⟩

/-- **The facts of a ticket**, from `TicketPost` and `CapAt`. -/
theorem tkOK_of_ticket (hin : Section5.StageIn V regs d bB lB) (hpE : regs <+: regsE)
    (ht : TicketPost hk regsE V d.buyer (entryState d).toStageState d.labCh tk regsT)
    (hca : CapAt hk regsE V d.buyer (entryState d).toStageState tk regsT) :
    ∃ regsC, TkOK hk regs regsE V d tk regsC regsT := by
  obtain ⟨regsC, regsK, hEC, hCK, hKT, hslot, hpayC, hcap⟩ := hca
  have hok := hin.ok
  have hB : ChartValid regs V (groupOf d.buyer) d.bank := readers_eq d ▸ hok.bank_valid
  have hL : ∀ b, ChartValid regs V (groupOf d.buyer) (d.labCh b) := fun b =>
    readers_eq d ▸ hok.lab_valid b
  have eB : chartSet regsE d.bank = chartSet regs d.bank := hB.chartSet_of_isPrefix hpE
  have hRT : regs <+: regsT := hpE.trans (hEC.trans (hCK.trans hKT))
  obtain ⟨D, hl, -, hPt, -, -, -⟩ := ht.stock
  have hPt' : StockParts regsT V (groupOf d.buyer) (chartSet regs d.bank) tk.res d.bank.length := by
    have : chartSet regsE (entryState d).toStageState.bank = chartSet regs d.bank := eB
    rw [← this]; exact hPt
  have hcut := hcap.backup_cut
  have hgeo : GeoOK hk regsT V (groupOf d.buyer) (chartSet regs d.bank) d.bank.length d.labCh tk := by
    refine ⟨hPt', ⟨D, regsT, hl⟩, ht.pay_cuts.1, ht.pay_cuts.2,
      fun j => ⟨(hcut j).left_valid.of_isPrefix hKT, (hcut j).right_valid.of_isPrefix hKT⟩,
      fun j => ?_, fun j => ?_, fun j => (hcut j).length_le, fun x => (hL x).of_isPrefix hRT,
      fun x y hxy => ?_, fun x => ?_, ht.fg⟩
    · rw [(hcut j).left_valid.chartSet_of_isPrefix hKT, (hcut j).right_valid.chartSet_of_isPrefix hKT]
      exact (hcut j).disjoint
    · rw [(hcut j).left_valid.chartSet_of_isPrefix hKT, (hcut j).right_valid.chartSet_of_isPrefix hKT,
        (hcut j).union_eq]
      exact ((hslot _).chartSet_of_isPrefix (hCK.trans hKT)).symm
    · rw [(hL x).chartSet_of_isPrefix hRT, (hL y).chartSet_of_isPrefix hRT]
      exact hok.lab_disj x y hxy
    · rw [(hL x).chartSet_of_isPrefix hRT]; exact hok.lab_bank x
  have hu : (fun i => (V (d.buyer i)).val (chartSet regsE (entryState d).toStageState.bank)) =
      fun i => (V (d.buyer i)).val (chartSet regs d.bank) := by
    funext i; show (V (d.buyer i)).val (chartSet regsE d.bank) = _; rw [eB]
  rw [hu] at hcap
  exact ⟨regsC, hpE, hEC, hCK.trans hKT, hgeo, hslot, hpayC,
    capOkPost_mono hCK (hslot _) (hslot _) (fun _ => hslot _) (fun j => (hpayC j).1) hcap hKT⟩

end Ticket

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section Pool

variable {hk : 2 ≤ k} {d : Section5.GroupData n k} {regs regsE regsT regsC regsX : List ℝ}
  {tk : FinTicket n k}

/-- A copy of the pooled witness `w` for row `i`: the same pieces and reference register, and
registers holding row `i`'s values of the two pieces (read in `regs₀`). -/
def CopyOK (regs₀ regs' : List ℝ) (V : Fin n → CakeValuation) (CT CS : Chart n)
    (buyer : Fin k ↪ Fin n) (u : Fin k → ℝ) (i : Fin k) (w c : WitRec n) : Prop :=
  c.p₁ = w.p₁ ∧ c.p₂ = w.p₂ ∧ c.refR = w.refR ∧
    RegHolds regs' c.v₁R ((V (buyer i)).val (w.p₁.set regs₀ CT CS) / u i) ∧
    RegHolds regs' c.v₂R ((V (buyer i)).val (w.p₂.set regs₀ CT CS) / u i)

lemma CopyOK.mono {regs₀ regs' regs'' : List ℝ} {CT CS : Chart n} {buyer : Fin k ↪ Fin n}
    {u : Fin k → ℝ} {i : Fin k} {w c : WitRec n} (h : CopyOK regs₀ regs' V CT CS buyer u i w c)
    (hp : regs' <+: regs'') : CopyOK regs₀ regs'' V CT CS buyer u i w c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.mono hp, h.2.2.2.2.mono hp⟩

lemma mem_poolBase {w : WitRec n} :
    w ∈ poolBase tk ↔ ∃ i, w ∈ tk.W i ++ [tk.cap.newWit i] := by
  simp [poolBase]

lemma length_poolBase (hw : ∀ i, (tk.W i).length ≤ 2) : (poolBase tk).length ≤ 3 * k := by
  rw [poolBase, List.length_flatMap]
  calc ((List.finRange k).map fun i => (tk.W i ++ [tk.cap.newWit i]).length).sum
      ≤ ((List.finRange k).map fun _ => 3).sum := by
        refine List.sum_le_sum fun i _ => ?_
        simp only [List.length_append, List.length_singleton]
        have := hw i; omega
    _ = 3 * k := by simp [mul_comm]

/-- Every pooled witness is valid in its own row. -/
lemma poolBase_witOK (h : TkOK hk regs regsE V d tk regsC regsX) {w : WitRec n}
    (hw : w ∈ poolBase tk) : ∃ i', WitOK regsX V (groupOf d.buyer) (tmplC hk tk.res)
      (spareC hk tk.res) d.buyer tk.r (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i' w := by
  obtain ⟨i', hw'⟩ := mem_poolBase.mp hw
  exact ⟨i', h.cap.wit_ok i' w hw'⟩

/-- The pieces of the pooled witnesses have at most `|U| + 3` segments. -/
lemma poolBase_len (h : TkOK hk regs regsE V d tk regsC regsX)
    (hwits : ∀ i, ∀ w ∈ tk.W i, WitShape tk.po w)
    (hnw : ∀ i, ∃ j, ((tk.cap.newWit i).p₁ = .chart (tk.po.pay j) ∨
      (tk.cap.newWit i).p₁ = .chart (tk.cap.backup j)) ∧
      (tk.cap.newWit i).p₂ = .spare (startPos (spareC hk tk.res)) (tk.cap.spareMark j))
    {w : WitRec n} (hw : w ∈ poolBase tk) :
    w.p₁.len (tmplC hk tk.res) (spareC hk tk.res) ≤ d.bank.length + 3 ∧
      w.p₂.len (tmplC hk tk.res) (spareC hk tk.res) ≤ d.bank.length + 3 := by
  have hsl := h.geo.parts.slot_len
  have hpay : ∀ j, (tk.po.pay j).length ≤ d.bank.length + 3 := fun j => by
    have := h.geo.pay_len j
    have := hsl (dslot tk.res 1 j)
    have e : (payC tk.res j).length = (tk.res.slot (dslot tk.res 1 j)).length := rfl
    omega
  have hbk : ∀ j, (tk.cap.backup j).length ≤ d.bank.length + 3 := fun j => by
    have := h.geo.bk_len j
    have := hsl (dslot tk.res 2 j)
    have e : (bkC tk.res j).length = (tk.res.slot (dslot tk.res 2 j)).length := rfl
    omega
  have hT : (tmplC hk tk.res).length ≤ d.bank.length + 3 := by have := hsl (dslot tk.res 0 (lab0 hk)); exact this.trans (by omega)
  have hS : (spareC hk tk.res).length ≤ d.bank.length + 3 := by have := hsl (dslot tk.res 0 (lab1 hk)); exact this.trans (by omega)
  obtain ⟨i, hw'⟩ := mem_poolBase.mp hw
  rcases List.mem_append.mp hw' with hw' | hw'
  · obtain ⟨h1, lo, hi, h2⟩ := hwits i w hw'
    refine ⟨?_, by rw [h2]; exact hS⟩
    rcases h1 with ⟨lo', hi', e⟩ | ⟨j, e⟩
    · rw [e]; exact hT
    · rw [e]; exact hpay j
  · rw [List.mem_singleton] at hw'
    subst hw'
    obtain ⟨j, h1, h2⟩ := hnw i
    refine ⟨?_, by rw [h2]; exact hS⟩
    rcases h1 with e | e
    · rw [e]; exact hpay j
    · rw [e]; exact hbk j

lemma forall₂_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil => fun _ h => absurd h List.not_mem_nil
  | _ :: _, _ :: _, .cons hab hs => fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := forall₂_left hs a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

lemma forall₂_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil => fun _ h => absurd h List.not_mem_nil
  | _ :: _, _ :: _, .cons hab hs => fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := forall₂_right hs b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- The operations of reading one pooled witness for one row. -/
def rereadOps (L : ℕ) : ℕ := (2 * (L + 3) + 6) + (2 * (L + 3) + 6)

/-- **The pool.** Every row reads both pieces of every pooled witness. -/
theorem poolM_spec (h : TkOK hk regs regsE V d tk regsC regsX)
    (hwits : ∀ i, ∀ w ∈ tk.W i, WitShape tk.po w)
    (hnw : ∀ i, ∃ j, ((tk.cap.newWit i).p₁ = .chart (tk.po.pay j) ∨
      (tk.cap.newWit i).p₁ = .chart (tk.cap.backup j)) ∧
      (tk.cap.newWit i).p₂ = .spare (startPos (spareC hk tk.res)) (tk.cap.spareMark j))
    {uR : Fin k → Reg} (hu : ∀ a, RegHolds regsX (uR a) ((V (d.buyer a)).val (chartSet regs d.bank)))
    (hpos : ∀ a, 0 < (V (d.buyer a)).val (chartSet regs d.bank)) :
    ProgSpec (poolM hk d.buyer uR tk) V regsX (k * ((poolBase tk).length * (2 + 2)))
      (k * ((poolBase tk).length * rereadOps d.bank.length))
      fun W regs' => ∀ i, List.Forall₂ (CopyOK regsX regs' V (tmplC hk tk.res) (spareC hk tk.res)
        d.buyer (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i) (poolBase tk) (W i) := by
  have hCT : ChartValid regsX V (groupOf d.buyer) (tmplC hk tk.res) := h.geo.parts.slot_valid _
  have hCS : ChartValid regsX V (groupOf d.buyer) (spareC hk tk.res) := h.geo.parts.slot_valid _
  unfold poolM
  refine tabulateM_specQ (fun i W regs' => List.Forall₂ (CopyOK regsX regs' V (tmplC hk tk.res)
      (spareC hk tk.res) d.buyer (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i)
      (poolBase tk) W)
    (fun _ _ _ _ hp hW => hW.imp fun _ _ hc => hc.mono hp) fun i regsCur hpCur => ?_
  refine (ProgSpec.mapM_pointwise (fun j c regs' => ∀ hj : j < (poolBase tk).length,
      CopyOK regsX regs' V (tmplC hk tk.res) (spareC hk tk.res) d.buyer
        (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i ((poolBase tk)[j]) c) (2 + 2)
      (rereadOps d.bank.length) (fun _ _ _ _ hp hc hj => (hc hj).mono hp)
      fun j hj regsCur2 hp2 => ?_).weaken fun W regs' _ ⟨hlen, hpt⟩ =>
    List.forall₂_iff_get.mpr ⟨hlen.symm, fun j h1 h2 => hpt j h2 h1⟩
  obtain ⟨i', hwok⟩ := poolBase_witOK h (List.getElem_mem hj)
  have hlen := poolBase_len h hwits hnw (List.getElem_mem hj)
  have hX2 : regsX <+: regsCur2 := hpCur.trans hp2
  unfold rereadM
  refine ProgSpec.bind_sub (readPieceNormM_spec (hCT.of_isPrefix hX2) (hCS.of_isPrefix hX2)
      (PieceSrc.Valid.mono hCT hCS hwok.p₁_valid hX2) hlen.1 (mem_groupOf d.buyer i)
      ((hu i).mono hX2) (hpos i).ne') (by omega) (by unfold rereadOps; omega)
    fun v₁ regs₁ hp₁ hv₁ => ?_
  have hX1 := hX2.trans hp₁
  refine ProgSpec.bind_sub (readPieceNormM_spec (hCT.of_isPrefix hX1) (hCS.of_isPrefix hX1)
      (PieceSrc.Valid.mono hCT hCS hwok.p₂_valid hX1) hlen.2 (mem_groupOf d.buyer i)
      ((hu i).mono hX1) (hpos i).ne') (by omega) (by unfold rereadOps; omega)
    fun v₂ regs₂ hp₂ hv₂ => ProgSpec.pure_le fun _ => ⟨rfl, rfl, rfl, ?_, ?_⟩
  · rw [← PieceSrc.set_of_isPrefix hCT hCS hwok.p₁_valid hX2]; exact hv₁.mono hp₂
  · rw [← PieceSrc.set_of_isPrefix hCT hCS hwok.p₂_valid hX1]; exact hv₂

end Pool

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section PoolCaps

lemma foldr_max_le' {l : List ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ l, x ≤ c) : l.foldr max 0 ≤ c := by
  induction l with
  | nil => simpa using hc
  | cons x l ih =>
    rw [List.foldr_cons]
    exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A cap dominates another when each witness of the second is dominated. -/
lemma discCap_le_of {l₁ l₂ : List Currency.Witness}
    (h : ∀ a ∈ l₁, ∃ b ∈ l₂, a.disc ≤ b.disc) : Currency.discCap l₁ ≤ Currency.discCap l₂ := by
  refine foldr_max_le' (Currency.discCap_nonneg _) fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, hab⟩ := h a ha
  exact hab.trans (le_foldr_max (List.mem_map_of_mem hb))

lemma disc_le_discCap {l : List Currency.Witness} {a : Currency.Witness} (ha : a ∈ l) :
    a.disc ≤ Currency.discCap l :=
  le_foldr_max (List.mem_map_of_mem ha)

variable {hk : 2 ≤ k} {d : Section5.GroupData n k} {regs regsE regsC regsX regsF : List ℝ}
  {tk : FinTicket n k}

/-- The disc of a copy, in the row of the copy. -/
lemma copy_disc {CT CS : Chart n} {u : Fin k → ℝ} {i : Fin k} {w c : WitRec n}
    (hc : CopyOK regsX regsF V CT CS d.buyer u i w c) :
    (c.toW regsF).disc = |(V (d.buyer i)).val (w.p₁.set regsX CT CS) / u i -
      (V (d.buyer i)).val (w.p₂.set regsX CT CS) / u i| := by
  simp only [Currency.Witness.disc, WitRec.toW, hc.2.2.2.1.2, hc.2.2.2.2.2]

/-- **The pooled witnesses are valid** in the row of the pool. -/
lemma pool_witOK (h : TkOK hk regs regsE V d tk regsC regsX) (hpF : regsX <+: regsF) {i : Fin k}
    {W : List (WitRec n)}
    (hW : List.Forall₂ (CopyOK regsX regsF V (tmplC hk tk.res) (spareC hk tk.res) d.buyer
      (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i) (poolBase tk) W) :
    ∀ w ∈ W ++ [tk.cap.newWit i], WitOK regsF V (groupOf d.buyer) (tmplC hk tk.res)
      (spareC hk tk.res) d.buyer tk.r (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i w := by
  have hCT : ChartValid regsX V (groupOf d.buyer) (tmplC hk tk.res) := h.geo.parts.slot_valid _
  have hCS : ChartValid regsX V (groupOf d.buyer) (spareC hk tk.res) := h.geo.parts.slot_valid _
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨b, hb, hc⟩ := forall₂_right hW w hw
    obtain ⟨i', hbok⟩ := poolBase_witOK h hb
    have hbF := WitOK.mono hCT hCS hbok hpF
    obtain ⟨e1, e2, e3, h4, h5⟩ := hc
    have s1 := PieceSrc.set_of_isPrefix hCT hCS hbok.p₁_valid hpF
    have s2 := PieceSrc.set_of_isPrefix hCT hCS hbok.p₂_valid hpF
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact hbF.p₁_valid
    · rw [e2]; exact hbF.p₂_valid
    · rw [e1, e3]; exact hbF.ref_reg
    · rw [e1, e2]; exact hbF.ref_eq
    · rw [e1, s1]; exact h4
    · rw [e2, s2]; exact h5
  · rw [List.mem_singleton] at hw
    subst hw
    exact (h.mono hpF).cap.wit_ok i _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- The pooled caps dominate the caps of the ticket. -/
lemma pool_cap_ge (h : TkOK hk regs regsE V d tk regsC regsX) (hpF : regsX <+: regsF) {i : Fin k}
    {W : List (WitRec n)}
    (hW : List.Forall₂ (CopyOK regsX regsF V (tmplC hk tk.res) (spareC hk tk.res) d.buyer
      (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i) (poolBase tk) W) :
    Currency.discCap ((tk.W i ++ [tk.cap.newWit i]).map (WitRec.toW regsF)) ≤
      Currency.discCap ((W ++ [tk.cap.newWit i]).map (WitRec.toW regsF)) := by
  have hCT : ChartValid regsX V (groupOf d.buyer) (tmplC hk tk.res) := h.geo.parts.slot_valid _
  have hCS : ChartValid regsX V (groupOf d.buyer) (spareC hk tk.res) := h.geo.parts.slot_valid _
  refine discCap_le_of fun a ha => ?_
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hw with hw' | hw'
  · have hwb : w ∈ poolBase tk := mem_poolBase.mpr ⟨i, List.mem_append_left _ hw'⟩
    obtain ⟨c, hc, hcw⟩ := forall₂_left hW w hwb
    refine ⟨c.toW regsF, List.mem_map_of_mem (List.mem_append_left _ hc), le_of_eq ?_⟩
    rw [copy_disc hcw]
    have hwok := h.cap.wit_ok i w hw
    simp only [Currency.Witness.disc, WitRec.toW, evalReg_of_isPrefix hpF hwok.v₁_reg.1,
      evalReg_of_isPrefix hpF hwok.v₂_reg.1, hwok.v₁_reg.2, hwok.v₂_reg.2]
  · exact ⟨_, List.mem_map_of_mem (List.mem_append_right _ hw'), le_rfl⟩

/-- **Every pooled witness is read for everyone.** -/
lemma pool_wit_all (h : TkOK hk regs regsE V d tk regsC regsX) (hpF : regsX <+: regsF)
    {W : Fin k → List (WitRec n)}
    (hW : ∀ i, List.Forall₂ (CopyOK regsX regsF V (tmplC hk tk.res) (spareC hk tk.res) d.buyer
      (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i) (poolBase tk) (W i))
    (hpos : ∀ a, 0 < (V (d.buyer a)).val (chartSet regs d.bank)) :
    ∀ i', ∀ w ∈ W i' ++ [tk.cap.newWit i'], ∀ i,
      |(V (d.buyer i)).val (w.p₁.set regsF (tmplC hk tk.res) (spareC hk tk.res)) -
        (V (d.buyer i)).val (w.p₂.set regsF (tmplC hk tk.res) (spareC hk tk.res))| ≤
      Currency.discCap ((W i ++ [tk.cap.newWit i]).map (WitRec.toW regsF)) *
        (V (d.buyer i)).val (chartSet regs d.bank) := by
  have hCT : ChartValid regsX V (groupOf d.buyer) (tmplC hk tk.res) := h.geo.parts.slot_valid _
  have hCS : ChartValid regsX V (groupOf d.buyer) (spareC hk tk.res) := h.geo.parts.slot_valid _
  intro i' w hw i
  -- the pooled witness with the pieces of `w`
  obtain ⟨b, hb, e1, e2⟩ : ∃ b ∈ poolBase tk, w.p₁ = b.p₁ ∧ w.p₂ = b.p₂ := by
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨b, hb, hc⟩ := forall₂_right (hW i') w hw
      exact ⟨b, hb, hc.1, hc.2.1⟩
    · rw [List.mem_singleton] at hw
      subst hw
      exact ⟨_, mem_poolBase.mpr ⟨i', List.mem_append_right _ (List.mem_singleton_self _)⟩, rfl, rfl⟩
  obtain ⟨i'', hbok⟩ := poolBase_witOK h hb
  obtain ⟨c, hc, hcb⟩ := forall₂_left (hW i) b hb
  have hle := disc_le_discCap (List.mem_map_of_mem (f := WitRec.toW regsF)
    (List.mem_append_left [tk.cap.newWit i] hc))
  rw [copy_disc hcb] at hle
  have hu := hpos i
  rw [e1, e2, PieceSrc.set_of_isPrefix hCT hCS hbok.p₁_valid hpF,
    PieceSrc.set_of_isPrefix hCT hCS hbok.p₂_valid hpF]
  rw [← sub_div, abs_div, abs_of_pos hu, div_le_iff₀ hu] at hle
  exact hle

end PoolCaps

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section CapSplit

/-- `isolatePieceM_spec`, for a stock given by `StockParts` alone. -/
theorem isolatePieceM_spec' (hk : 2 ≤ k) {regsC regs : List ℝ} {buyer : Fin k ↪ Fin n}
    {res : StockResult n k} {Uset : Set ℝ} {L : ℕ}
    (hPt : StockParts regs V (groupOf buyer) Uset res L) {po : PaymentsOut n k}
    (hpc : PayCuts regs V (groupOf buyer) res po)
    (hpl : ∀ j, (po.pay j).length + (po.rest j).length ≤ (payC res j).length + 1)
    {bk : Fin k → Chart n × Chart n} (hCr : regsC <+: regs)
    (hBCv : ∀ j, ChartValid regsC V (groupOf buyer) (bkC res j)) {p : PieceSrc n}
    (hat : PieceAt hk regsC regs V (groupOf buyer) res po bk p)
    (hpos : ∃ i, 0 < (V (buyer i)).val (p.set regs (tmplC hk res) (spareC hk res))) :
    ProgSpec (isolatePieceM hk res (groupOf buyer) po bk p) V regs (2 * k) (1 + 2 * (2 * k + 10))
      fun o regs' => ∃ Tc Rc, o = some (Tc, Rc) ∧ ChartValid regs' V (groupOf buyer) Tc ∧
        ChartValid regs' V (groupOf buyer) Rc ∧ Disjoint (chartSet regs' Tc) (chartSet regs' Rc) ∧
        chartSet regs' Tc ∪ chartSet regs' Rc = Uset ∧
        chartSet regs' Tc = p.set regs (tmplC hk res) (spareC hk res) ∧
        Tc.length + Rc.length ≤ (L + 4) + (N_slots k + 2) * (L + 2) ∧
        Tc.length + Rc.length ≤ L + N_slots k + 4 := by
  have hcard : (groupOf buyer).card = k := card_groupOf buyer
  -- The interval cases.
  have hint : ∀ (s : Fin (N_slots k)) (lo hi : ChartPos),
      IntervalValid regs (res.slot s) lo hi →
      (∃ i, 0 < (V (buyer i)).val (intervalSet regs (res.slot s) lo hi)) →
      ProgSpec (do
          let o ← isolateIntervalM (res.slot s) (groupOf buyer) lo hi
          pure (o.map fun x => (x.1, restU res s x.2))) V regs (2 * k) (1 + 2 * (2 * k + 10))
        fun o regs' => ∃ Tc Rc, o = some (Tc, Rc) ∧ ChartValid regs' V (groupOf buyer) Tc ∧
          ChartValid regs' V (groupOf buyer) Rc ∧ Disjoint (chartSet regs' Tc) (chartSet regs' Rc) ∧
          chartSet regs' Tc ∪ chartSet regs' Rc = Uset ∧
          chartSet regs' Tc = intervalSet regs (res.slot s) lo hi ∧
          Tc.length + Rc.length ≤ (L + 4) + (N_slots k + 2) * (L + 2) ∧
          Tc.length + Rc.length ≤ L + N_slots k + 4 := by
    intro s lo hi hI hne
    refine ProgSpec.bind_sub (isolateIntervalM_spec (hPt.slot_valid s) hI) (by rw [hcard])
      (by rw [hcard]) fun o regs' hp' ⟨hnone, hsome⟩ => ProgSpec.pure_le ?_
    cases o with
    | none =>
      exfalso
      obtain ⟨i, hi⟩ := hne
      rw [hnone rfl, (V (buyer i)).val_empty] at hi
      exact lt_irrefl _ hi
    | some x =>
      obtain ⟨hX, hR, hd, hu, hset, hlen⟩ := hsome x.1 x.2 rfl
      have hPt' := hPt.mono hp'
      obtain ⟨hRv, hdR, huR⟩ := restU_part hPt' s hR hd
        (by rw [hu, (hPt.slot_valid s).chartSet_of_isPrefix hp'])
      refine ⟨x.1, restU res s x.2, rfl, hX, hRv, hdR, huR, hset, ?_, ?_⟩
      · have h1 := restU_len hPt' s x.2
        have h2 := hPt.slot_len s
        omega
      · have h1 := restU_len_sum hPt' s x.2
        omega
  cases p with
  | tmpl lo hi => exact hint _ lo hi hat hpos
  | spare lo hi => exact hint _ lo hi hat hpos
  | chart C =>
    unfold isolatePieceM
    dsimp only
    cases h1 : findChart po.pay C with
    | some j =>
      have hCj := findChart_some h1
      subst hCj
      obtain ⟨hpv, hrv, hd, hu⟩ := hpc j
      obtain ⟨hRv, hdR, huR⟩ := restU_part hPt (dslot res 1 j) hrv hd hu
      refine ProgSpec.pure_le ?_
      refine ⟨_, _, rfl, hpv, hRv, hdR, huR, rfl, ?_, ?_⟩
      · have h1 := restU_len hPt (dslot res 1 j) (po.rest j)
        have h2 := hpl j
        have h3 := hPt.slot_len (dslot res 1 j)
        have h4 : (payC res j).length = (res.slot (dslot res 1 j)).length := rfl
        omega
      · have h1 := restU_len_sum hPt (dslot res 1 j) (po.rest j)
        have h2 := hpl j
        have h4 : (payC res j).length = (res.slot (dslot res 1 j)).length := rfl
        omega
    | none =>
      cases h2 : findChart (fun j => (bk j).1) C with
      | some j =>
        have hCj := findChart_some h2
        subst hCj
        rcases hat with ⟨j', hj'⟩ | ⟨-, hcut⟩
        · exact absurd hj' (findChart_none h1 j')
        · obtain ⟨-, hl, hr, hd, hu, -, hlen⟩ := hcut j
          have hu' : chartSet regs (bk j).1 ∪ chartSet regs (bk j).2 =
              chartSet regs (res.slot (dslot res 2 j)) := by
            rw [hu, ← (hBCv j).chartSet_of_isPrefix hCr]; rfl
          obtain ⟨hRv, hdR, huR⟩ := restU_part hPt (dslot res 2 j) hr hd hu'
          refine ProgSpec.pure_le ?_
          refine ⟨_, _, rfl, hl, hRv, hdR, huR, rfl, ?_, ?_⟩
          · have h3 := restU_len hPt (dslot res 2 j) (bk j).2
            have h4 := hPt.slot_len (dslot res 2 j)
            have h5 : (bkC res j).length = (res.slot (dslot res 2 j)).length := rfl
            omega
          · have h3 := restU_len_sum hPt (dslot res 2 j) (bk j).2
            have h5 : (bkC res j).length = (res.slot (dslot res 2 j)).length := rfl
            omega
      | none =>
        exfalso
        rcases hat with ⟨j', hj'⟩ | ⟨⟨j', hj'⟩, _⟩
        · exact findChart_none h1 j' hj'
        · exact findChart_none h2 j' hj'

/-- `offendingM_spec`, which also records that the piece is a piece of one of the witnesses. -/
theorem offendingM_spec' {regs : List ℝ} {B : Finset (Fin n)} {CT CS : Chart n}
    (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS) {bOf : Fin k → Fin n} {r : Fin k} {u : Fin k → ℝ} {i : Fin k} {capR' halfR zeroR : Reg}
    (hcap : RegHolds regs capR' (capR k)) (hhalf : RegHolds regs halfR (capR k / 2))
    (hz : RegHolds regs zeroR 0) {ds : List (WitRec n × Reg)}
    (hok : ∀ d ∈ ds, WitOK regs V B CT CS bOf r u i d.1)
    (hds : ∀ d ∈ ds, RegHolds regs d.2 (d.1.toW regs).disc) :
    ProgSpec (offendingM capR' halfR zeroR ds) V regs 0 (ds.length + 4) fun o regs' =>
      regs <+: regs' ∧ ((∃ d ∈ ds, capR k < (d.1.toW regs).disc) → ∃ p, o = some p ∧
        WitnessSplitPost regs' V B CT CS bOf r u i p ∧ ∃ e ∈ ds, p = e.1.p₁ ∨ p = e.1.p₂) := by
  unfold offendingM
  refine ProgSpec.bind_sub (findFirstM_spec (c := 1) (P := fun d =>
      evalReg regs capR' < evalReg regs d.2) ds fun d hd =>
        (emitLt_spec hcap.1 (hds d hd).1).weaken fun _ _ _ h => ⟨h.1, h.2.1⟩) (Nat.zero_le _)
    (by omega) fun f regs₁ _ ⟨hr₁, hnone, hsome⟩ => ?_
  subst regs₁
  cases f with
  | none =>
    refine ProgSpec.pure_le ⟨List.prefix_refl _, fun ⟨d, hd, hlt⟩ => absurd ?_ (hnone rfl d hd)⟩
    show evalReg regs capR' < evalReg regs d.2
    rw [hcap.2, (hds d hd).2]; exact hlt
  | some d =>
    obtain ⟨hd, hlt⟩ := hsome d rfl
    have hlt' : capR k < (d.1.toW regs).disc := by
      have : evalReg regs capR' < evalReg regs d.2 := hlt
      rwa [hcap.2, (hds d hd).2] at this
    have hw := hok d hd
    refine ProgSpec.bind_sub (emitSub_spec hw.v₁_reg.1 hw.ref_reg.1) (Nat.zero_le _) (by omega)
      fun s regs₂ hp₂ ⟨hs, hsv⟩ => ?_
    have hz₂ := hz.mono hp₂
    refine ProgSpec.bind_sub (emitAbs_spec hs hz₂.1 hz₂.2) (Nat.zero_le _) (by omega)
      fun a regs₃ hp₃ ⟨ha, hav⟩ => ?_
    have hh₃ := (hhalf.mono hp₂).mono hp₃
    refine ProgSpec.bind_sub (emitLt_spec hh₃.1 ha) (Nat.zero_le _) (by omega)
      fun b regs₄ _ ⟨hr₄, hbt, hbf⟩ => ?_
    subst regs₄
    rw [hh₃.2, hav, hsv] at hbt hbf
    have hp03 := hp₂.trans hp₃
    have hsplit := Currency.split_of_disc (d.1.toW regs) hlt'
    have h1 := PieceSrc.set_of_isPrefix hCT hCS hw.p₁_valid hp03
    have h2 := PieceSrc.set_of_isPrefix hCT hCS hw.p₂_valid hp03
    refine ProgSpec.ite' (fun hb => ProgSpec.pure_le ⟨hp03, fun _ => ⟨d.1.p₁, rfl,
      ⟨PieceSrc.Valid.mono hCT hCS hw.p₁_valid hp03, ?_⟩, d, hd, Or.inl rfl⟩⟩)
      (fun hb => ProgSpec.pure_le ⟨hp03, fun _ => ⟨d.1.p₂, rfl,
        ⟨PieceSrc.Valid.mono hCT hCS hw.p₂_valid hp03, ?_⟩, d, hd, Or.inr rfl⟩⟩)
    · rw [h1, ← hw.v₁_reg.2, ← hw.ref_reg.2]
      exact hbt.mp hb
    · rw [h2, ← hw.v₂_reg.2, ← hw.ref₂]
      have hle := hbf.mp (by simpa using hb)
      rcases hsplit with h | h
      · exact absurd h (not_lt.mpr hle)
      · exact h

lemma exists_lt_of_lt_discCap {l : List Currency.Witness} {c : ℝ} (hc : 0 ≤ c)
    (h : c < Currency.discCap l) : ∃ a ∈ l, c < a.disc := by
  by_contra hno
  push Not at hno
  exact absurd (foldr_max_le' hc fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hno a ha) (not_le.mpr h)

variable {hk : 2 ≤ k} {d : Section5.GroupData n k} {regs regsE regsC regsX regsF : List ℝ}
  {tk : FinTicket n k} {bB lB Δ : ℕ}

/-- The pieces of the pooled witnesses: the first one is a template interval, a payment prefix or a
backup prefix, and the second one is a spare interval. -/
lemma pool_shape (hwits : ∀ i, ∀ w ∈ tk.W i, WitShape tk.po w)
    (hnw : ∀ i, ∃ j, ((tk.cap.newWit i).p₁ = .chart (tk.po.pay j) ∨
      (tk.cap.newWit i).p₁ = .chart (tk.cap.backup j)) ∧
      (tk.cap.newWit i).p₂ = .spare (startPos (spareC hk tk.res)) (tk.cap.spareMark j))
    {i : Fin k} {W : List (WitRec n)}
    (hW : List.Forall₂ (CopyOK regsX regsF V (tmplC hk tk.res) (spareC hk tk.res) d.buyer
      (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i) (poolBase tk) W)
    {w : WitRec n} (hw : w ∈ W ++ [tk.cap.newWit i]) :
    ((∃ lo hi, w.p₁ = .tmpl lo hi) ∨ (∃ j, w.p₁ = .chart (tk.po.pay j)) ∨
      ∃ j, w.p₁ = .chart (tk.cap.backup j)) ∧ ∃ lo hi, w.p₂ = .spare lo hi := by
  have hbase : ∀ b ∈ poolBase tk, ((∃ lo hi, b.p₁ = .tmpl lo hi) ∨
      (∃ j, b.p₁ = .chart (tk.po.pay j)) ∨ ∃ j, b.p₁ = .chart (tk.cap.backup j)) ∧
      ∃ lo hi, b.p₂ = .spare lo hi := by
    intro b hb
    obtain ⟨i', hb'⟩ := mem_poolBase.mp hb
    rcases List.mem_append.mp hb' with hb' | hb'
    · obtain ⟨h1, h2⟩ := hwits i' b hb'
      rcases h1 with ⟨lo, hi, e⟩ | ⟨j, e⟩
      · exact ⟨Or.inl ⟨lo, hi, e⟩, h2⟩
      · exact ⟨Or.inr (Or.inl ⟨j, e⟩), h2⟩
    · rw [List.mem_singleton] at hb'
      subst hb'
      obtain ⟨j, h1, h2⟩ := hnw i'
      rcases h1 with e | e
      · exact ⟨Or.inr (Or.inl ⟨j, e⟩), _, _, h2⟩
      · exact ⟨Or.inr (Or.inr ⟨j, e⟩), _, _, h2⟩
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨b, hb, hc⟩ := forall₂_right hW w hw
    rw [hc.1, hc.2.1]
    exact hbase b hb
  · rw [List.mem_singleton] at hw
    subst hw
    exact hbase _ (mem_poolBase.mpr ⟨i, List.mem_append_right _ (List.mem_singleton_self _)⟩)

/-- The operations of the split on an offending piece, after its witnesses. -/
def capSplitOps (k L : ℕ) : ℕ :=
  4 + (1 + 2 * (2 * k + 10)) +
    (Section1.C_match * (k + 1) ^ 4 + splitPlanOps k (L + N_slots k + 4) (L + N_slots k + 4))

/-- **The split on an offending piece.** If a pooled cap exceeds `F N⁻⁶⁵⁰`, a piece of one of its
witnesses is far from its reference value, and we split `U` on it with the entry labels. -/
theorem capSplitM_spec (hin : Section5.StageIn V regs d bB lB) (hpE : regs <+: regsE)
    {TR : Fin k → Fin k → Reg} (hEC : EntryChartOK regsE V d.buyer (entryState d) TR)
    (h : TkOK hk regs regsE V d tk regsC regsX) (hXF : regsX <+: regsF)
    (hwits : ∀ i, ∀ w ∈ tk.W i, WitShape tk.po w)
    (hnw : ∀ i, ∃ j, ((tk.cap.newWit i).p₁ = .chart (tk.po.pay j) ∨
      (tk.cap.newWit i).p₁ = .chart (tk.cap.backup j)) ∧
      (tk.cap.newWit i).p₂ = .spare (startPos (spareC hk tk.res)) (tk.cap.spareMark j))
    {i : Fin k} {W : List (WitRec n)}
    (hW : List.Forall₂ (CopyOK regsX regsF V (tmplC hk tk.res) (spareC hk tk.res) d.buyer
      (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i) (poolBase tk) W)
    {ds : List (WitRec n × Reg)} (hds1 : ds.map Prod.fst = W ++ [tk.cap.newWit i])
    (hds2 : ∀ e ∈ ds, RegHolds regsF e.2 (e.1.toW regsF).disc) {capR' halfR zeroR : Reg}
    (hcap : RegHolds regsF capR' (capR k)) (hhalf : RegHolds regsF halfR (capR k / 2))
    (hz : RegHolds regsF zeroR 0)
    (hbad : capR k < Currency.discCap ((W ++ [tk.cap.newWit i]).map (WitRec.toW regsF)))
    (hΔ : 3000 * k + 20 ≤ Δ) :
    ProgSpec (capSplitM hk d TR tk capR' halfR zeroR ds) V regsF (2 * k)
      (ds.length + capSplitOps k d.bank.length) (StagePostR V regs d bB lB Δ) := by
  have hF := h.mono hXF
  have hCT : ChartValid regsF V (groupOf d.buyer) (tmplC hk tk.res) := hF.geo.parts.slot_valid _
  have hCS : ChartValid regsF V (groupOf d.buyer) (spareC hk tk.res) := hF.geo.parts.slot_valid _
  set u : Fin k → ℝ := fun i => (V (d.buyer i)).val (chartSet regs d.bank) with hudef
  have hpos : ∀ a, 0 < u a := fun a => hin.pos a
  have hmem : ∀ e ∈ ds, e.1 ∈ W ++ [tk.cap.newWit i] := fun e he => by
    rw [← hds1]; exact List.mem_map_of_mem he
  have hok : ∀ e ∈ ds, WitOK regsF V (groupOf d.buyer) (tmplC hk tk.res) (spareC hk tk.res)
      d.buyer tk.r u i e.1 := fun e he => pool_witOK h hXF hW e.1 (hmem e he)
  have hcap0 : 0 ≤ capR k := by
    rw [capR_eq]
    have := Currency.F_cap_pos hk
    have := Currency.invN_pos (k := k) hk
    positivity
  have hex : ∃ e ∈ ds, capR k < (e.1.toW regsF).disc := by
    rw [← hds1, List.map_map] at hbad
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_discCap hcap0 hbad
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact ⟨e, he, hlt⟩
  unfold capSplitM
  refine ProgSpec.bind_sub (offendingM_spec' hCT hCS hcap hhalf hz hok hds2) (Nat.zero_le _)
    (by unfold capSplitOps; omega) fun o regs₁ hp₁ ⟨_, ho⟩ => ?_
  obtain ⟨p, rfl, hws, e, he, hpe⟩ := ho hex
  rw [Option.getD_some]
  have h₁ := hF.mono hp₁
  have hpc₁ := h₁.geo.pay
  -- where the piece lies
  have hat : PieceAt hk regsC regs₁ V (groupOf d.buyer) tk.res tk.po (bkPairs tk) p := by
    have hval := hws.valid
    obtain ⟨hs1, lo₂, hi₂, hs2⟩ := pool_shape hwits hnw hW (hmem e he)
    cases p with
    | tmpl lo hi => exact hval
    | spare lo hi => exact hval
    | chart C =>
      rcases hpe with hpe | hpe
      · rcases hs1 with ⟨lo, hi, e1⟩ | ⟨j, e1⟩ | ⟨j, e1⟩
        · rw [← hpe] at e1; cases e1
        · rw [← hpe] at e1; cases e1; exact Or.inl ⟨j, rfl⟩
        · rw [← hpe] at e1; cases e1
          exact Or.inr ⟨⟨j, rfl⟩, fun j => h₁.cap.backup_cut j⟩
      · rw [← hpe] at hs2; cases hs2
  have hp₁' : ∃ i', 0 < (V (d.buyer i')).val (p.set regs₁ (tmplC hk tk.res) (spareC hk tk.res)) := by
    rcases pos_of_far (by linarith) hws.far with h' | h' | h' | h'
    · exact ⟨i, by rw [div_pos_iff_of_pos_right (hpos i)] at h'; exact h'⟩
    · exact ⟨tk.r, by rw [div_pos_iff_of_pos_right (hpos tk.r)] at h'; exact h'⟩
    · exact absurd h' (not_lt.mpr (div_nonneg ((V _).val_nonneg _) (hpos i).le))
    · exact absurd h' (not_lt.mpr (div_nonneg ((V _).val_nonneg _) (hpos tk.r).le))
  refine ProgSpec.bind_sub (isolatePieceM_spec' hk h₁.geo.parts hpc₁ h₁.geo.pay_len
      (h₁.cx) (fun j => h.slotC _) hat hp₁') le_rfl (by unfold capSplitOps; omega)
    fun o regs₂ hp₂ ⟨Tc, Rc, ho, hT, hR, hd, hu', hset, _, hlen'⟩ => ?_
  subst ho
  have hhalfN : nInvPow k 5001 < capR k / 2 := by
    have h' := half_cap_measured hk
    rwa [currencyF_eq, currencyPow_eq, ← nInvPow_add] at h'
  have hB : ChartValid regs V (groupOf d.buyer) d.bank := readers_eq d ▸ hin.ok.bank_valid
  have eB : chartSet regsE d.bank = chartSet regs d.bank := hB.chartSet_of_isPrefix hpE
  have hab : ∃ a b, nInvPow k 5001 ≤
      (V (d.buyer b)).val (chartSet regs₂ Tc) /
        (V (d.buyer b)).val (chartSet regsE (entryState d).toStageState.bank) -
      (V (d.buyer a)).val (chartSet regs₂ Tc) /
        (V (d.buyer a)).val (chartSet regsE (entryState d).toStageState.bank) := by
    have e2 : chartSet regsE (entryState d).toStageState.bank = chartSet regs d.bank := eB
    rw [hset, e2]
    have hf := hws.far
    rcases le_or_gt 0 ((V (d.buyer i)).val (p.set regs₁ (tmplC hk tk.res) (spareC hk tk.res)) / u i -
        (V (d.buyer tk.r)).val (p.set regs₁ (tmplC hk tk.res) (spareC hk tk.res)) / u tk.r)
      with h' | h'
    · rw [abs_of_nonneg h'] at hf
      exact ⟨tk.r, i, by linarith⟩
    · rw [abs_of_neg h'] at hf
      exact ⟨i, tk.r, by linarith⟩
  have hN : N_slots k = 1000 * k := rfl
  have hsplit := splitOnU_spec hk (tIdOf d) hEC.entry hEC.lab (hEC.entry.U_valid.of_isPrefix
      (List.prefix_refl _) |> fun _ => (h.ec.trans (h.cx.trans (hXF.trans (hp₁.trans hp₂)))))
    hT hR hd (by rw [hu']; exact eB.symm) hab (by
      have : ((entryState d).toStageState.bank).length = d.bank.length := rfl
      omega)
  have h1 := StagePre.splitPlanOps_mono k (show Tc.length ≤ d.bank.length + N_slots k + 4 by omega)
    (show Rc.length ≤ d.bank.length + N_slots k + 4 by omega)
  unfold capSplitTailM
  refine ProgSpec.bind_sub hsplit (Nat.zero_le _) (by unfold capSplitOps; omega)
    fun plan regs₃ hp₃ hpost => ProgSpec.pure_le ?_
  exact preToStage_post hk hin hpE (fun tk' h' => by cases h') hpost hΔ

end CapSplit

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section FinFacts

lemma tQ_ge (hk : 2 ≤ k) (c : StockData.StockCase) :
    Finance.NinvPow k 3056 ≤ ((tQ k c : ℚ) : ℝ) := by
  rw [NinvPow_eq_nInvPow]
  cases c <;> simp only [tQ, invPowQ_cast'] <;> exact nInvPow_le_of_le (by omega) (by norm_num)

/-- A buyer who is positive in a valid plan is positive on its bank. -/
lemma pos_of_plan {c : ℕ} {regs : List ℝ} {buyer : Fin k → Fin n} {bank : Set ℝ}
    {G : Fin k → Fin k → Prop} {pre : Fin k → Fin k → ℝ} {plan : DivPlanInput n k c} {S β : ℝ}
    (hv : plan.Valid regs V buyer bank G pre S β) {i : Fin k} (hi : i ∈ plan.pos) :
    0 < (V (buyer i)).val bank := by
  have h1 := hv.split.cell_sum i hi
  rcases (V (buyer i)).val_nonneg bank |>.lt_or_eq with h | h
  · exact h
  · exfalso
    simp only [unitVal, ← h, div_zero, Finset.sum_const_zero] at h1
    exact zero_ne_one h1

/-- `N⁻⁵¹ ≤ N⁻¹ - N⁻⁵⁰⁰¹ - 2 N⁻¹⁰⁰¹`. -/
lemma slot_lo_fit (hk : 2 ≤ k) :
    nInvPow k 51 ≤ nInvPow k 1 - nInvPow k 5001 - 2 * nInvPow k 1001 := by
  have h1 : nInvPow k 2 ≤ nInvPow k 1 / 1000 := nInvPow_succ_le (by omega) 1
  have h2 : nInvPow k 51 ≤ nInvPow k 2 := nInvPow_le_of_le (by omega) (by norm_num)
  have h3 : nInvPow k 1001 ≤ nInvPow k 2 := nInvPow_le_of_le (by omega) (by norm_num)
  have h4 : nInvPow k 5001 ≤ nInvPow k 2 := nInvPow_le_of_le (by omega) (by norm_num)
  have h5 := nInvPow_pos (k := k) (by omega) 1
  linarith

variable {hk : 2 ≤ k} {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ} {L : ℕ}
  {lab : Fin k → Chart n} {tk : FinTicket n k}

/-- The value of a whole parent is the value of its cell. -/
lemma pv_eq_cell (h : GeoOK hk regs V grp Uset L lab tk) (v : CakeValuation)
    (p : FinanceProg.PId k) :
    (physOf hk lab tk).pv regs v p = v.val (cellR regs tk.res (pOwn hk tk.res p)) := by
  unfold FinanceProg.Phys.pv
  have hpost : chartSet regs ((physOf hk lab tk).post p) = ∅ := chartSet_nil
  rw [hpost, v.val_empty, add_zero]
  cases p with
  | pc j =>
    obtain ⟨hpv, hrv, hd, hu⟩ := h.pay j
    show v.val (chartSet regs (tk.po.rest j)) + v.val (chartSet regs (tk.po.pay j)) =
      v.val (chartSet regs (payC tk.res j))
    rw [← hu, Set.union_comm, v.val_union_disjoint hd.symm hpv.measurableSet]
  | bc j =>
    show v.val (chartSet regs (tk.cap.backupRest j)) + v.val (chartSet regs (tk.cap.backup j)) =
      v.val (chartSet regs (bkC tk.res j))
    rw [← h.bk_union j, Set.union_comm, v.val_union_disjoint (h.bk_disj j).symm
      (h.bk_valid j).1.measurableSet]
  | ct => simp [physOf, preOf, subOf, cellR_eq]
  | cs => simp [physOf, preOf, subOf, cellR_eq]
  | wd ℓ => simp [physOf, preOf, subOf, cellR_eq]
  | fa ℓ => simp [physOf, preOf, subOf, cellR_eq]
  | fb ℓ => simp [physOf, preOf, subOf, cellR_eq]

/-- The cell of a parent lies in the first ten layers after the foreground. -/
lemma pOwn_layer (p : FinanceProg.PId k) : ∃ (l : Fin 1000) (r : Fin k),
    pOwn hk tk.res p = some (l, r) ∧ fgLOf tk.res ≤ l.val ∧ l.val < fgLOf tk.res + 10 := by
  have h2 := fgLOf_le tk.res
  cases p <;> refine ⟨_, _, rfl, ?_, ?_⟩ <;> rw [layIdx_val (by omega)] <;> omega

end FinFacts

/-! ## From charts of Section 4.4 to grants of Section 5 -/

section FinGrants

variable {hk : 2 ≤ k} {d : Section5.GroupData n k} {regs regsE regsC regsT regsG regs' : List ℝ}
  {tk : FinTicket n k} {bB lB Δ : ℕ}

/-- The cake of the physical state is the cake of the entry labels and of `U`. -/
theorem cake_entry (hin : Section5.StageIn V regs d bB lB)
    (ht : ChartOK regsE V d.buyer (entryState d).toStageState d.labCh tk.st regsT)
    (hst : tk.st = stateOfC d.labCh (entryState d).toStageState tk.res.bChart
      (labelC tk.res (d0C tk.res) tk.po tk.P) tk.po.M)
    (hpE : regs <+: regsE) (hTG : regsT <+: regsG)
    (hg : GeoOK hk regsG V (groupOf d.buyer) (chartSet regs d.bank) d.bank.length d.labCh tk) :
    (physOf hk d.labCh tk).cake regsG = (⋃ x, chartSet regs (d.labCh x)) ∪ chartSet regs d.bank := by
  have hok := hin.ok
  have hB : ChartValid regs V (groupOf d.buyer) d.bank := readers_eq d ▸ hok.bank_valid
  have hL : ∀ b, ChartValid regs V (groupOf d.buyer) (d.labCh b) := fun b =>
    readers_eq d ▸ hok.lab_valid b
  have eB : chartSet regsE d.bank = chartSet regs d.bank := hB.chartSet_of_isPrefix hpE
  have eL : ∀ b, chartSet regsE (d.labCh b) = chartSet regs (d.labCh b) := fun b =>
    (hL b).chartSet_of_isPrefix hpE
  have hlabT : ∀ x, tk.st.labCh x = d.labCh x ++ labelC tk.res (d0C tk.res) tk.po tk.P x := by
    intro x; rw [hst]; rfl
  have hbankT : tk.st.bank = tk.res.bChart := by rw [hst]; rfl
  have eLT : ∀ x, chartSet regsG (tk.st.labCh x) = chartSet regsT (tk.st.labCh x) := fun x =>
    (ht.lab_valid x).chartSet_of_isPrefix hTG
  have eBT : chartSet regsG tk.st.bank = chartSet regsT tk.st.bank :=
    ht.bank_valid.chartSet_of_isPrefix hTG
  rw [cake_eq hg]
  simp only [← hlabT, eLT]
  rw [← hbankT, eBT]
  apply Set.Subset.antisymm
  · refine Set.union_subset (Set.iUnion_subset fun x => ?_) ?_
    · refine (ht.lab_le x).trans (Set.union_subset_union ?_ ?_)
      · rw [eL]; exact Set.subset_iUnion (fun x => chartSet regs (d.labCh x)) x
      · show chartSet regsE d.bank ⊆ _; rw [eB]
    · refine ht.bank_le.trans ?_
      show chartSet regsE d.bank ⊆ _; rw [eB]; exact Set.subset_union_right
  · refine Set.union_subset (Set.iUnion_subset fun x => ?_) ?_
    · rw [← eL]
      exact (ht.lab_ge x).trans (Set.subset_union_of_subset_left
        (Set.subset_iUnion (fun x => chartSet regsT (tk.st.labCh x)) x) _)
    · rw [← eB]; exact ht.cover

/-- **The charts of Section 4.4 are grants of Section 5.** -/
theorem grant_of_chartStOK (hin : Section5.StageIn V regs d bB lB)
    (hcake : (physOf hk d.labCh tk).cake regsG =
      (⋃ x, chartSet regs (d.labCh x)) ∪ chartSet regs d.bank)
    (hpG : regs <+: regsG)
    (hg : GeoOK hk regsG V (groupOf d.buyer) (chartSet regs d.bank) d.bank.length d.labCh tk)
    {Δ' : ℕ} {st : ChartStageState n k}
    (hc : FinanceProg.ChartStOK regsG regs' V (grpSet d.buyer) (physOf hk d.labCh tk) Δ' st)
    (hΔ : N_slots k + 5 * k + 4 + Δ' ≤ Δ) :
    Section5.GrantFacts V regs regs' d st.labCh st.bank bB lB Δ := by
  have hok := hin.ok
  have hB : ChartValid regs V (groupOf d.buyer) d.bank := readers_eq d ▸ hok.bank_valid
  have hL : ∀ b, ChartValid regs V (groupOf d.buyer) (d.labCh b) := fun b =>
    readers_eq d ▸ hok.lab_valid b
  have eL : ∀ b, chartSet regsG (d.labCh b) = chartSet regs (d.labCh b) := fun b =>
    (hL b).chartSet_of_isPrefix hpG
  have hlen := hin.len
  have hrd : (grpSet ⇑d.buyer) = d.readers := rfl
  -- the parts of `P₀` lie in `U`
  have hstat : ∀ x, chartSet regsG ((physOf hk d.labCh tk).stat x) ⊆
      chartSet regs (d.labCh x) ∪ chartSet regs d.bank := fun x => by
    rw [chartSet_stat, eL]
    exact Set.union_subset_union le_rfl (Set.iUnion₂_subset fun o _ => cellR_sub_U hg o)
  have hparts : chartSet regsG (physOf hk d.labCh tk).bank ∪
      ⋃ p, (physOf hk d.labCh tk).parSet regsG p ⊆ chartSet regs d.bank := by
    refine Set.union_subset (bank_sub_U hg) (Set.iUnion_subset fun p => ?_)
    unfold FinanceProg.Phys.parSet
    refine Set.union_subset (Set.union_subset ((pre_sub_cell hg p).1.trans (cellR_sub_U hg _))
      ((pre_sub_cell hg p).2.trans (cellR_sub_U hg _))) ?_
    show chartSet regsG [] ⊆ _
    rw [chartSet_nil]; exact Set.empty_subset _
  refine ⟨fun b => hrd ▸ hc.lab_valid b, hrd ▸ hc.bank_valid, fun b => ?_, fun b => ?_,
    hc.lab_disj, hc.lab_bank, ?_, ?_, ?_, fun b => ?_⟩
  · rw [← eL]
    show chartSet regsG (d.labCh b) ⊆ _
    exact (chartSet_mono (List.sublist_append_left _ _)).trans (hc.stat_sub b)
  · refine (hc.lab_le b).trans (Set.union_subset (hstat b) (hparts.trans Set.subset_union_right))
  · exact hc.bank_le.trans hparts
  · intro y hy
    have : y ∈ (physOf hk d.labCh tk).cake regsG := by rw [hcake]; exact Or.inr hy
    rw [← hc.cover] at this
    exact this
  · have h1 := hc.bank_len
    have h2 := partSegs_le hg
    have := hlen.1
    omega
  · have h1 := hc.lab_len b
    have h2 := stat_part_len hg b
    have := hlen.1
    have := hlen.2 b
    omega

end FinGrants

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section FinHypsMk

variable {hk : 2 ≤ k} {d : Section5.GroupData n k} {regs regsE regsT regsC regsX regsG : List ℝ}
  {tk : FinTicket n k} {bB lB : ℕ}

/-- The registers of the input of Section 4.4. -/
structure FinRegs (hk : 2 ≤ k) (regs regsX regsG : List ℝ) (V : Fin n → CakeValuation)
    (d : Section5.GroupData n k) (tk : FinTicket n k) (tR : Reg) (uR : Fin k → Reg)
    (TB paid payN : Fin k → Fin k → Reg) (W : Fin k → List (WitRec n)) (D : Fin k → Reg) :
    Prop where
  pool : ∀ i, List.Forall₂ (CopyOK regsX regsG V (tmplC hk tk.res) (spareC hk tk.res) d.buyer
    (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i) (poolBase tk) (W i)
  D_reg : ∀ i, RegHolds regsG (D i)
    (Currency.discCap ((W i ++ [tk.cap.newWit i]).map (WitRec.toW regsG)))
  D_le : ∀ i, evalReg regsG (D i) ≤ capR k
  t_reg : RegHolds regsG tR ((tQ k tk.caseTag : ℚ) : ℝ)
  u_reg : ∀ a, RegHolds regsG (uR a) ((V (d.buyer a)).val (chartSet regs d.bank))
  payN_reg : ∀ i j, RegHolds regsG (payN i j) ((V (d.buyer i)).val (chartSet regsG (tk.po.pay j)) /
    (V (d.buyer i)).val (chartSet regs d.bank))
  TB_reg : ∀ i x, RegHolds regsG (TB i x) ((V (d.buyer i)).val (chartSet regsG
    ((physOf hk d.labCh tk).bundleChart (baseLay0 hk) x)) / (V (d.buyer i)).val (chartSet regs d.bank))
  paid_reg : ∀ i x, RegHolds regsG (paid i x) (evalReg regsG (TB i x) +
    evalReg regsG (payN i (Currency.prevL x)) - evalReg regsG (payN i x))

/-- The paid table holds the values of the ticket's labels. -/
theorem paid_eq (ht : TicketPost hk regsE V d.buyer (entryState d).toStageState d.labCh tk regsT)
    (h : TkOK hk regs regsE V d tk regsC regsX) (hTG : regsT <+: regsG) (hXG : regsX <+: regsG)
    {tR : Reg} {uR : Fin k → Reg} {TB paid payN : Fin k → Fin k → Reg}
    {W : Fin k → List (WitRec n)} {D : Fin k → Reg}
    (hr : FinRegs hk regs regsX regsG V d tk tR uR TB paid payN W D) (i x : Fin k) :
    evalReg regsG (paid i x) = (V (d.buyer i)).val (chartSet regsT (tk.st.labCh x)) /
      (V (d.buyer i)).val (chartSet regs d.bank) := by
  have hg := (h.mono hXG).geo
  have hP := physOf_valid hg
  have hv := FinanceProg.val_swLay hP (V (d.buyer i)) (lab0 hk) (lab1 hk) none x
  have hpay : ∀ j, FinanceProg.payVal (physOf hk d.labCh tk) regsG (V (d.buyer i)) none j =
      (V (d.buyer i)).val (chartSet regsG (tk.po.pay j)) := fun j => by
    simp only [FinanceProg.payVal, reduceCtorEq, ite_false]; rfl
  rw [hpay, hpay] at hv
  have hlab : chartSet regsT (tk.st.labCh x) = chartSet regsG (tk.st.labCh x) :=
    ((ht.chart.lab_valid x).chartSet_of_isPrefix hTG).symm
  have hst : tk.st.labCh x = d.labCh x ++ labelC tk.res (d0C tk.res) tk.po tk.P x := by
    rw [ht.state_eq]; rfl
  rw [hlab, hst, label_eq hg, hv, (hr.paid_reg i x).2, (hr.TB_reg i x).2, (hr.payN_reg i _).2,
    (hr.payN_reg i x).2, FinanceProg.Phys.chartSet_bundleChart]
  ring

end FinHypsMk

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section FinHypsMk2

variable {hk : 2 ≤ k} {d : Section5.GroupData n k} {regs regsE regsT regsC regsG : List ℝ}
  {tk : FinTicket n k} {bB lB : ℕ}

lemma tIdOf_inj (d : Section5.GroupData n k) : Function.Injective (tIdOf d) := by
  intro a b h
  simp only [tIdOf, Nat.add_right_cancel_iff] at h
  exact d.lab.injective (Fin.ext h)

lemma tIdOf_range (d : Section5.GroupData n k) (b : Fin k) : 1 ≤ tIdOf d b ∧ tIdOf d b ≤ n := by
  have := (d.lab b).isLt
  simp only [tIdOf]; omega

lemma k_le_n (d : Section5.GroupData n k) : k ≤ n := by
  simpa using Fintype.card_le_of_injective d.buyer d.buyer.injective

/-- **The hypotheses of Section 4.4**, from the ticket, the pool and the registers. -/
theorem finHyps_mk (hin : Section5.StageIn V regs d bB lB) (hpE : regs <+: regsE)
    (ht : TicketPost hk regsE V d.buyer (entryState d).toStageState d.labCh tk regsT)
    (h : TkOK hk regs regsE V d tk regsC regsT) (hTG : regsT <+: regsG)
    {tR : Reg} {uR : Fin k → Reg} {TB paid payN : Fin k → Fin k → Reg}
    {W : Fin k → List (WitRec n)} {D : Fin k → Reg}
    (hr : FinRegs hk regs regsT regsG V d tk tR uR TB paid payN W D) :
    FinanceProg.FinHyps regsC regsG V d.buyer (finInOf hk d tk tR uR TB paid payN W) (capOkOf tk D)
      (tmplC hk tk.res) (spareC hk tk.res) (fun j => evalReg regsC (tk.po.yR j)) tk.po.pay
      (bkC tk.res) (fun i => (V (d.buyer i)).val (chartSet regs d.bank))
      ((tQ k tk.caseTag : ℚ) : ℝ) (eOfCase k tk.caseTag) (sigmaOf k tk.caseTag)
      (d.bank.length + 3 * k + 10) := by
  have hu0 : ∀ i, 0 < (V (d.buyer i)).val (chartSet regs d.bank) := fun i => hin.pos i
  have hG := h.mono hTG
  have hg := hG.geo
  have hPv := physOf_valid hg
  have hgrp : grpSet ⇑d.buyer = groupOf d.buyer := grpSet_eq_groupOf d.buyer
  have hok := hin.ok
  have hB : ChartValid regs V (groupOf d.buyer) d.bank := readers_eq d ▸ hok.bank_valid
  have eBE : chartSet regsE (entryState d).toStageState.bank = chartSet regs d.bank :=
    hB.chartSet_of_isPrefix hpE
  obtain ⟨Dk, hl, hcase, hPt, hsv, -, hdiam⟩ := ht.stock
  have hfin := ht.fin
  have hbG : chartSet regsG tk.res.bChart = chartSet regsT tk.res.bChart :=
    hPt.B_valid.chartSet_of_isPrefix hTG
  have hDold : ∀ i, evalReg regsG (tk.cap.D i) = evalReg regsT (tk.cap.D i) := fun i =>
    evalReg_of_isPrefix hTG (h.cap.D_reg i).1
  -- the pooled caps dominate the old ones
  have hDge : ∀ i, evalReg regsT (tk.cap.D i) ≤ evalReg regsG (D i) := fun i => by
    rw [← hDold, (hr.D_reg i).2, (hG.cap.D_reg i).2]
    exact pool_cap_ge h hTG (hr.pool i)
  have hsl : ∀ s, (tk.res.slot s).length ≤ d.bank.length + 2 := hg.parts.slot_len
  have hm1 : ∀ j, (tk.po.pay j).length ≤ d.bank.length + 3 * k + 10 ∧
      (tk.po.rest j).length ≤ d.bank.length + 3 * k + 10 := fun j => by
    have := hg.pay_len j; have := hsl (dslot tk.res 1 j)
    have e : (payC tk.res j).length = (tk.res.slot (dslot tk.res 1 j)).length := rfl
    omega
  have hm2 : ∀ j, (tk.cap.backup j).length ≤ d.bank.length + 3 * k + 10 ∧
      (tk.cap.backupRest j).length ≤ d.bank.length + 3 * k + 10 := fun j => by
    have := hg.bk_len j; have := hsl (dslot tk.res 2 j)
    have e : (bkC tk.res j).length = (tk.res.slot (dslot tk.res 2 j)).length := rfl
    omega
  have hcell : ∀ o, (cellChart tk.res o).length ≤ d.bank.length + 3 * k + 10 := by
    intro o; cases o with
    | none => have := hg.parts.left_len; show tk.res.leftover.length ≤ _; omega
    | some x => have := hsl (tk.res.park (x.1, x.2)); show (tk.res.slot _).length ≤ _; omega
  have hwlen : ∀ i, (W i).length ≤ 3 * k := fun i => by
    rw [← (hr.pool i).length_eq]
    exact length_poolBase fun i => (ht.wits i).1
  have hshape := fun i (w : WitRec n) (hw : w ∈ W i ++ [tk.cap.newWit i]) =>
    pool_shape (fun i w hw => (ht.wits i).2 w hw) ht.newWit_shape (hr.pool i) hw
  refine
    { two_le := hk
      kn := k_le_n d
      cap := ?_
      phys := hgrp ▸ hPv
      wd_shape := fun ℓ => ⟨rfl, rfl, ?_⟩
      ct_shape := ⟨rfl, rfl, rfl⟩
      cs_shape := ⟨rfl, rfl, rfl⟩
      pay_eq := fun j => rfl
      bk_eq := fun j => rfl
      lengths := ⟨?_, fun p => ?_⟩
      wit_len := fun i => by have := hwlen i; show (W i).length + 1 ≤ _; omega
      t_reg := hr.t_reg
      u_reg := hr.u_reg
      u_pos := hu0
      base_reg := fun i x => ?_
      paid_reg := fun i x => ?_
      payN_reg := hr.payN_reg
      t_pos := hfin.t_pos
      t_le := hfin.t_le
      t_ge := tQ_ge hk tk.caseTag
      e_nonneg := hfin.e_nonneg
      e_le := hfin.e_le
      sigma_nonneg := hfin.sigma_nonneg
      sigma_le := hfin.sigma_le
      marked := ?_
      short := ?_
      matched := ?_
      diam := ?_
      fit := ?_
      wit_shape := ?_
      wit_all := ?_
      tIds_inj := tIdOf_inj d
      tIds_range := tIdOf_range d
      elem := ht.elem }
  · -- the pooled caps
    rw [hgrp]
    have hc := hG.cap
    exact ⟨hr.D_reg, hr.D_le, fun i w hw => pool_witOK h hTG (hr.pool i) w hw, hc.backup_cut,
      hc.backup_ref, hc.spare_valid, hc.spare_ref, hc.bN_reg, hc.sN_reg,
      fun i j => (hc.pay_close i j).trans (by rw [hDold]; exact hDge i),
      fun i j => (hc.backup_close i j).trans (by rw [hDold]; exact hDge i)⟩
  · -- the withdrawal parents are not empty
    have hlo := hsv.slot_lo (tk.res.park (layIdx (fgLOf tk.res + 3), ℓ)) ⟨0, by omega⟩
    have hu := hu0 ⟨0, by omega⟩
    have hfit := slot_lo_fit hk
    have hpos5 := nInvPow_pos (k := k) (by omega) 51
    have e : (V (d.buyer ⟨0, by omega⟩)).val (chartSet regsE (entryState d).toStageState.bank) =
        (V (d.buyer ⟨0, by omega⟩)).val (chartSet regs d.bank) := by rw [eBE]
    rw [e] at hlo
    refine chart_ne_nil_of_pos (regs := regsT) (v := V (d.buyer ⟨0, by omega⟩)) ?_
    have : 0 < (V (d.buyer ⟨0, by omega⟩)).val (chartSet regsT
        (tk.res.slot (tk.res.park (layIdx (fgLOf tk.res + 3), ℓ)))) /
        (V (d.buyer ⟨0, by omega⟩)).val (chartSet regs d.bank) := by linarith
    exact (div_pos_iff_of_pos_right hu).mp this
  · have := hg.parts.B_len; show tk.res.bChart.length ≤ _; omega
  · cases p with
    | pc j => exact ⟨(hm1 j).2, (hm1 j).1, by show ([] : Chart n).length ≤ _; simp⟩
    | bc j => exact ⟨(hm2 j).2, (hm2 j).1, by show ([] : Chart n).length ≤ _; simp⟩
    | ct => exact ⟨hcell (pOwn hk tk.res .ct), by show ([] : Chart n).length ≤ _; simp,
        by show ([] : Chart n).length ≤ _; simp⟩
    | cs => exact ⟨hcell (pOwn hk tk.res .cs), by show ([] : Chart n).length ≤ _; simp,
        by show ([] : Chart n).length ≤ _; simp⟩
    | wd ℓ => exact ⟨hcell (pOwn hk tk.res (.wd ℓ)), by show ([] : Chart n).length ≤ _; simp,
        by show ([] : Chart n).length ≤ _; simp⟩
    | fa ℓ => exact ⟨hcell (pOwn hk tk.res (.fa ℓ)), by show ([] : Chart n).length ≤ _; simp,
        by show ([] : Chart n).length ≤ _; simp⟩
    | fb ℓ => exact ⟨hcell (pOwn hk tk.res (.fb ℓ)), by show ([] : Chart n).length ≤ _; simp,
        by show ([] : Chart n).length ≤ _; simp⟩
  · have := hr.TB_reg i x
    rw [FinanceProg.Phys.chartSet_bundleChart] at this
    exact this
  · show RegHolds regsG (paid i x) (Currency.payRow (fun x => evalReg regsG (TB i x)) _ x)
    refine ⟨(hr.paid_reg i x).1, ?_⟩
    rw [(hr.paid_reg i x).2, (hr.payN_reg i _).2, (hr.payN_reg i x).2]
    rfl
  · obtain ⟨i, hi⟩ := hfin.marked
    refine ⟨i, ?_⟩
    rw [eBE] at hi
    show _ * ((V (d.buyer i)).val (chartSet regsG tk.res.bChart) / _) < evalReg regsG (D i)
    rw [hbG]
    exact lt_of_lt_of_le hi (hDge i)
  · intro i j hij
    have hsf := hfin.shortfall_le i
    rw [eBE] at hsf
    have hT : ∀ x, unitTable regsT V d.buyer
        (fun i => (V (d.buyer i)).val (chartSet regs d.bank))
        tk.st.toStageState i x = evalReg regsG (paid i x) := fun x => by
      rw [paid_eq ht h hTG hTG hr, unitTable, ChartStageState.evalBundle_toStageState]
    unfold Section1.shortfall at hsf
    have hrm := Section1.le_rowMax (G := fun i j => (i, j) ∈ (entryState d).toStageState.G)
      (T := unitTable regsT V d.buyer
        (fun i => (V (d.buyer i)).val (chartSet regs d.bank))
        tk.st.toStageState) (i := i) (j := j) hij
    rw [hT j] at hrm
    rw [hT (tk.po.M i)] at hsf
    have hN : (0 : ℝ) ≤ 16 * (Finance.N_slots k : ℝ) := by positivity
    show evalReg regsG (paid i j) - evalReg regsG (paid i (tk.po.M i)) ≤
      16 * (Finance.N_slots k : ℝ) * evalReg regsG (D i) +
        sigmaOf k tk.caseTag * ((V (d.buyer i)).val (chartSet regsG tk.res.bChart) /
          (V (d.buyer i)).val (chartSet regs d.bank))
    rw [hbG]
    have := mul_le_mul_of_nonneg_left (hDge i) hN
    linarith
  · intro i
    have := ht.state.M_open i
    rw [ht.state_eq] at this
    exact this
  · intro i p q
    show |(physOf hk d.labCh tk).pv regsG (V (d.buyer i)) p -
      (physOf hk d.labCh tk).pv regsG (V (d.buyer i)) q| ≤
      eOfCase k tk.caseTag * (V (d.buyer i)).val (chartSet regsG tk.res.bChart)
    have hdp := pv_eq_cell hg (V (d.buyer i)) p
    have hdq := pv_eq_cell hg (V (d.buyer i)) q
    obtain ⟨l, r, hlr, hl1, hl2⟩ := pOwn_layer (hk := hk) (tk := tk) p
    obtain ⟨l', r', hlr', hl1', hl2'⟩ := pOwn_layer (hk := hk) (tk := tk) q
    rw [hlr, cellR_eq] at hdp
    rw [hlr', cellR_eq] at hdq
    have hfg := fgLOf_eq hl
    have hd := hdiam l l' r r' (hfg ▸ hl1) (hfg ▸ hl2) (hfg ▸ hl1') (hfg ▸ hl2') i
    have he : Dk.eFactor = eOfCase k tk.caseTag := by rw [eFactor_eq_eOfCase, hcase]
    have hb : Dk.b i = (V (d.buyer i)).val (chartSet regsT tk.res.bChart) /
        (V (d.buyer i)).val (chartSet regs d.bank) := by
      rw [hl.b_eq, (ht.b_holds i).2, eBE]
    rw [he, hb, eBE, ← sub_div, abs_div, abs_of_pos (hu0 i), div_le_iff₀ (hu0 i)] at hd
    have e1 : chartSet regsG (cellChart tk.res (some (l, r))) =
        chartSet regsT (tk.res.layer l r) := (hPt.slot_valid _).chartSet_of_isPrefix hTG
    have e2 : chartSet regsG (cellChart tk.res (some (l', r'))) =
        chartSet regsT (tk.res.layer l' r') := (hPt.slot_valid _).chartSet_of_isPrefix hTG
    rw [hdp, hdq, e1, e2, hbG]
    have := hu0 i
    calc _ ≤ eOfCase k tk.caseTag * ((V (d.buyer i)).val (chartSet regsT tk.res.bChart) /
          (V (d.buyer i)).val (chartSet regs d.bank)) * (V (d.buyer i)).val (chartSet regs d.bank) := hd
      _ = _ := by field_simp
  · intro ℓ i
    have hlo := hsv.slot_lo (tk.res.park (layIdx (fgLOf tk.res + 3), ℓ)) i
    rw [eBE, le_div_iff₀ (hu0 i)] at hlo
    have hfit := slot_lo_fit hk
    have e : chartSet regsG ((physOf hk d.labCh tk).pre (.wd ℓ)) =
        chartSet regsT (tk.res.slot (tk.res.park (layIdx (fgLOf tk.res + 3), ℓ))) :=
      (hPt.slot_valid _).chartSet_of_isPrefix hTG
    show _ ≤ (V (d.buyer i)).val (chartSet regsG ((physOf hk d.labCh tk).pre (.wd ℓ)))
    rw [e, NinvPow_eq_nInvPow]
    have := hu0 i
    nlinarith
  · intro i w hw _
    obtain ⟨h1, lo₂, hi₂, h2⟩ := hshape i w hw
    refine ⟨⟨lo₂, hi₂, h2⟩, ?_⟩
    rcases h1 with ⟨lo, hi, e⟩ | ⟨j, e⟩ | ⟨j, e⟩
    · exact Or.inl ⟨lo, hi, e⟩
    · exact Or.inr ⟨j, Or.inl e⟩
    · exact Or.inr ⟨j, Or.inr e⟩
  · intro i' w hw i
    have := pool_wit_all h hTG hr.pool hu0 i' w hw i
    show _ ≤ evalReg regsG (D i) * _
    rw [(hr.D_reg i).2]
    exact this

end FinHypsMk2

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section FinOut

/-- What `FinPost` does not record (gap 2): after the exchange, the matching of the state whose
slacks are paid is open. (`exchangeM_spec` proves it as `hsucc.isOpen` and drops it.) -/
def PaidOpen (inp : FinanceProg.FinIn n k) : FinanceProg.FinResult n k → Prop
  | .paid _ st => ∀ i, (i, st.M i) ∈ inp.G
  | _ => True

variable {hk : 2 ≤ k} {d : Section5.GroupData n k} {regs regsE regsT regsC regsG regs' : List ℝ}
  {tk : FinTicket n k} {bB lB Δ : ℕ}

lemma nInvPow_ge_of_NinvPow {β : ℝ} (h : Finance.NinvPow k 5100 ≤ β) :
    ((1000 * k : ℕ) : ℝ)⁻¹ ^ 5100 ≤ β := by
  rw [NinvPow_eq_nInvPow, nInvPow_5100] at h; exact h

lemma bankTable_eq_unitTable (st : ChartStageState n k) :
    bankTable regs' V d.buyer st.toStageState = Section5.unitTable V regs' d st.labCh st.bank := by
  funext i j
  rw [bankTable_toStageState]
  rfl

/-- **The outcomes of Section 4.4 end the stage.** -/
theorem finToStage_post (hin : Section5.StageIn V regs d bB lB)
    (ht : TicketPost hk regsE V d.buyer (entryState d).toStageState d.labCh tk regsT)
    (hpG : regs <+: regsG)
    (hg : GeoOK hk regsG V (groupOf d.buyer) (chartSet regs d.bank) d.bank.length d.labCh tk)
    (hcake : (physOf hk d.labCh tk).cake regsG =
      (⋃ x, chartSet regs (d.labCh x)) ∪ chartSet regs d.bank)
    {tR : Reg} {uR : Fin k → Reg} {TB paid payN : Fin k → Fin k → Reg}
    {W : Fin k → List (WitRec n)} {out : FinanceProg.FinResult n k}
    (hpost : FinanceProg.FinPost regsG regs' V d.buyer (finInOf hk d tk tR uR TB paid payN W) out)
    (hopen : PaidOpen (finInOf hk d tk tR uR TB paid payN W) out)
    (hΔ : N_slots k + 5 * k + 4 + (3 * k + 10) ≤ Δ) :
    StagePostR V regs d bB lB Δ (finToStage out) regs' := by
  have hlen := hin.len
  have hpart := partSegs_le hg
  have hmatched : ∀ a, (a, tk.po.M a) ∈ d.G := fun a => by
    have := ht.state.M_open a
    rw [ht.state_eq] at this
    exact this
  cases out with
  | split2 plan st =>
    obtain ⟨hc, -, -, hcells, hpM, hpos, S, β, hβ, hv⟩ := hpost
    have hmemU : ∀ a, a ∈ plan.pos := fun a => by rw [hpos]; exact Finset.mem_univ a
    have hMo : ∀ a, (a, plan.M a) ∈ d.G := fun a => by rw [hpM]; exact hmatched a
    refine ⟨grant_of_chartStOK hin hcake hpG hg hc hΔ, by norm_num, hMo,
      fun a => ⟨fun _ => pos_of_plan hv (hmemU a), fun _ => hmemU a⟩,
      fun a ha => absurd (hmemU a) ha, ?_, S, β, nInvPow_ge_of_NinvPow hβ, ?_⟩
    · have := hlen.1
      have e : (finInOf hk d tk tR uR TB paid payN W).P₀.partSegs =
        (physOf hk d.labCh tk).partSegs := rfl
      omega
    · rw [bankTable_eq_unitTable] at hv; exact hv
  | split1 plan st =>
    obtain ⟨hc, -, -, hcells, hpM, hpos, -, -, hnull, S, β, hβ, hv⟩ := hpost
    have hMo : ∀ a, (a, plan.M a) ∈ d.G := fun a => by rw [hpM]; exact hmatched a
    have hpi : ∀ a, a ∈ plan.pos ↔ 0 < (V (d.buyer a)).val (chartSet regs' st.bank) := fun a => by
      rw [hpos]; simp
    refine ⟨grant_of_chartStOK hin hcake hpG hg hc hΔ, by norm_num, hMo, hpi, hnull, ?_, S, β,
      nInvPow_ge_of_NinvPow hβ, ?_⟩
    · have := hlen.1
      have e : (finInOf hk d tk tR uR TB paid payN W).P₀.partSegs =
        (physOf hk d.labCh tk).partSegs := rfl
      omega
    · rw [bankTable_eq_unitTable] at hv; exact hv
  | paid r st =>
    cases r with
    | split plan =>
      obtain ⟨regs₁, marks, pR, hp1, hc, hG, -, -, -, ⟨hpay, -⟩, hcells⟩ := hpost
      obtain ⟨hpM, hpos, s, Dv, -, -, -, hβ, hv⟩ := hpay
      have hc' := hc.mono hp1
      have eb : chartSet regs' st.bank = chartSet regs₁ st.bank :=
        hc.bank_valid.chartSet_of_isPrefix hp1
      have eT : bankTable regs₁ V d.buyer st.toStageState =
          Section5.unitTable V regs' d st.labCh st.bank := by
        funext i j
        rw [bankTable_toStageState]
        show unitVal V d.buyer (chartSet regs₁ st.bank) (chartSet regs₁ (st.labCh j)) i =
          unitVal V d.buyer (chartSet regs' st.bank) (chartSet regs' (st.labCh j)) i
        rw [eb, (hc.lab_valid j).chartSet_of_isPrefix hp1]
      have eb' : chartSet regs₁ st.toStageState.bank = chartSet regs' st.bank := eb.symm
      rw [eT, eb'] at hv
      have hGd : (fun i j => (i, j) ∈ st.toStageState.G) = fun a b => (a, b) ∈ d.G := by
        funext i j; show ((i, j) ∈ st.G) = _; rw [hG]; rfl
      rw [hGd] at hv
      have hmemU : ∀ a, a ∈ plan.pos := fun a => by rw [hpos]; exact Finset.mem_univ a
      have hMo : ∀ a, (a, plan.M a) ∈ d.G := fun a => by rw [hpM]; exact hopen a
      have hβ' : Finance.NinvPow k 5100 ≤ s * Dv / (1000 * (k : ℝ) ^ 2) := by
        rw [NinvPow_eq_nInvPow]; exact hβ
      refine ⟨grant_of_chartStOK hin hcake hpG hg hc' hΔ, by norm_num, hMo,
        fun a => ⟨fun _ => pos_of_plan hv (hmemU a), fun _ => hmemU a⟩,
        fun a ha => absurd (hmemU a) ha, ?_, _, _, nInvPow_ge_of_NinvPow hβ', hv⟩
      have : ∑ a, (plan.cells a).length ≤ (physOf hk d.labCh tk).partSegs + 3 * k + 10 := hcells
      have := hlen.1; omega
    | retired st' =>
      obtain ⟨regs₁, marks, pR, hp1, hc, hG, -, -, -, ⟨hpay, -⟩, hst'⟩ := hpost
      obtain ⟨hM, hG', hZ, -, -, -, -, -, -, hposU, hMo, hmarks, hentry⟩ := hpay
      have hGst : st'.G = d.G \ marks := by
        show st'.toStageState.G = _
        rw [hG']; show st.G \ marks = _; rw [hG]; rfl
      refine ⟨grant_of_chartStOK hin hcake hpG hg hst' hΔ, ?_, ?_, hMo, hposU, fun a b hab => ?_,
        fun a b hab hno => ?_⟩
      · rw [hGst]; exact Finset.sdiff_subset
      · have := hZ
        have e1 : st.toStageState.G = d.G := hG
        rw [e1] at this
        exact this
      · have := hentry a b hab
        simp only [ChartStageState.evalBundle_toStageState] at this
        rw [tau_two_eq]
        exact this
      · have hm : (a, b) ∈ marks := by
          by_contra hm
          exact hno (by rw [hGst]; exact Finset.mem_sdiff.mpr ⟨hab, hm⟩)
        have := hmarks (a, b) hm
        simp only [ChartStageState.evalBundle_toStageState] at this
        exact this.le
  | fail => exact absurd hpost id

end FinOut

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

/-! ## The specifications we need from Sections 4.4 and 4.5 -/

/-- **Section 4.5, with `CapAt` on the ticket**: `runOrdinaryStagePreFinanceM_spec'` with the
stock and the payment cuts valid at the start of the witness cap (gap 3). -/
def PreCapSpec : Prop :=
  ∀ {n k : ℕ} {V : Fin n → CakeValuation} (hk : 2 ≤ k), k ≤ n → ∀ (buyer : Fin k ↪ Fin n)
    (tId : Fin k → ℕ), Function.Injective tId → (∀ ℓ, 1 ≤ tId ℓ ∧ tId ℓ ≤ n) →
    ∀ {st : ChartStageState n k} {TR : Fin k → Fin k → Reg} {regs : List ℝ},
    EntryChartOK regs V buyer st TR →
    ProgSpec (runOrdinaryStagePreFinanceM hk buyer tId st TR) V regs (C_pre_q * k ^ 2)
      (C_pre_a * (k + st.bank.length + 1) ^ d_pre) (PostCA hk regs V buyer tId st)

/-- **Section 4.4, with the open matching of a paid split**: `financeSingleExchangeM_spec` with
`PaidOpen` (gap 2). -/
def FinOpenSpec : Prop :=
  ∀ {n k : ℕ} {V : Fin n → CakeValuation} {regs₀ regs : List ℝ} {buyer : Fin k ↪ Fin n}
    {inp : FinanceProg.FinIn n k} {res : CapOk n k} {CT CS : Chart n} {y : Fin k → ℝ}
    {pay BC : Fin k → Chart n} {u : Fin k → ℝ} {t e sigma : ℝ} {m : ℕ},
    FinanceProg.FinHyps regs₀ regs V buyer inp res CT CS y pay BC u t e sigma m →
    ProgSpec (FinanceProg.financeSingleExchangeM buyer inp res) V regs
      (FinanceProg.C_fin_q * k ^ 2) (FinanceProg.C_fin_a * (k + m + 1) ^ FinanceProg.d_fin)
      fun out regs' => FinanceProg.FinPost regs regs' V buyer inp out ∧ PaidOpen inp out

section FinCall

variable {hk : 2 ≤ k} {d : Section5.GroupData n k} {regs regsE regsT regsC regsF : List ℝ}
  {tk : FinTicket n k} {bB lB Δ : ℕ}

/-- The operations of the finance call. -/
def finCallOps (k L lB : ℕ) : ℕ :=
  1 + k * (k * (L + 5)) + k * (k * (lB + L + N_slots k + 5 * k + 6)) + k * (k * 2) +
    FinanceProg.C_fin_a * (k + (L + 3 * k + 10) + 1) ^ FinanceProg.d_fin

/-- **Financing a single exchange**, and the outcome of the stage. -/
theorem financeCallM_spec (hFin : FinOpenSpec) (hin : Section5.StageIn V regs d bB lB)
    (hpE : regs <+: regsE)
    (ht : TicketPost hk regsE V d.buyer (entryState d).toStageState d.labCh tk regsT)
    (h : TkOK hk regs regsE V d tk regsC regsT) (hTF : regsT <+: regsF)
    {uR : Fin k → Reg} (hu : ∀ a, RegHolds regsF (uR a) ((V (d.buyer a)).val (chartSet regs d.bank)))
    {W : Fin k → List (WitRec n)}
    (hW : ∀ i, List.Forall₂ (CopyOK regsT regsF V (tmplC hk tk.res) (spareC hk tk.res) d.buyer
      (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i) (poolBase tk) (W i))
    {D : Fin k → Reg}
    (hD : ∀ i, RegHolds regsF (D i)
      (Currency.discCap ((W i ++ [tk.cap.newWit i]).map (WitRec.toW regsF))))
    (hDle : ∀ i, evalReg regsF (D i) ≤ capR k)
    (hΔ : N_slots k + 5 * k + 4 + (3 * k + 10) ≤ Δ) :
    ProgSpec (financeCallM hk d uR tk W D) V regsF (FinanceProg.C_fin_q * k ^ 2)
      (finCallOps k d.bank.length lB) (StagePostR V regs d bB lB Δ) := by
  have hu0 : ∀ i, 0 < (V (d.buyer i)).val (chartSet regs d.bank) := fun i => hin.pos i
  have hlen := hin.len
  have hF := h.mono hTF
  have hgF := hF.geo
  have hPvF := physOf_valid hgF
  unfold financeCallM
  refine ProgSpec.bind_sub (emitConst_spec (tQ k tk.caseTag)) (Nat.zero_le _)
    (by unfold finCallOps; omega) fun tR regs₁ hp₁ htR => ?_
  -- the payment prefixes
  refine ProgSpec.bind_sub (tabulateM_spec (op := k * (d.bank.length + 5))
      (fun i r regs' => ∀ j, RegHolds regs' (r j) ((V (d.buyer i)).val (chartSet regsF (tk.po.pay j)) /
        (V (d.buyer i)).val (chartSet regs d.bank)))
      (fun a r regsX regsY hp h' j => RegHolds.mono (r := r j) hp (h' j)) fun i regsX hpX =>
        tabulateM_spec (op := d.bank.length + 5)
          (fun j r regs' => RegHolds regs' r ((V (d.buyer i)).val (chartSet regsF (tk.po.pay j)) /
            (V (d.buyer i)).val (chartSet regs d.bank))) (fun _ _ _ _ hp h' => h'.mono hp)
          fun j regsY hpY => ?_) (Nat.zero_le _) (by unfold finCallOps; omega)
    fun payN regs₂ hp₂ hpayN => ?_
  · have hFY := hp₁.trans (hpX.trans hpY)
    have hpv := (hgF.pay j).1
    refine (readChartNormM_spec (hpv.of_isPrefix hFY) (mem_groupOf d.buyer i) ((hu i).mono hFY)
      (hu0 i).ne').mono le_rfl ?_ fun r regs' _ h' => by
        rw [hpv.chartSet_of_isPrefix hFY] at h'; exact h'
    have := hgF.pay_len j
    have := hgF.parts.slot_len (dslot tk.res 1 j)
    have e : (payC tk.res j).length = (tk.res.slot (dslot tk.res 1 j)).length := rfl
    omega
  -- the base table
  have hF2 : regsF <+: regs₂ := hp₁.trans hp₂
  refine ProgSpec.bind_sub (tabulateM_spec
      (op := k * (lB + d.bank.length + N_slots k + 5 * k + 6))
      (fun i r regs' => ∀ x, RegHolds regs' (r x) ((V (d.buyer i)).val (chartSet regsF
        ((physOf hk d.labCh tk).bundleChart (baseLay0 hk) x)) / (V (d.buyer i)).val (chartSet regs d.bank)))
      (fun a r regsX regsY hp h' x => RegHolds.mono (r := r x) hp (h' x)) fun i regsX hpX =>
        tabulateM_spec (op := lB + d.bank.length + N_slots k + 5 * k + 6)
          (fun x r regs' => RegHolds regs' r ((V (d.buyer i)).val (chartSet regsF
            ((physOf hk d.labCh tk).bundleChart (baseLay0 hk) x)) /
              (V (d.buyer i)).val (chartSet regs d.bank))) (fun _ _ _ _ hp h' => h'.mono hp)
          fun x regsY hpY => ?_) (Nat.zero_le _) (by unfold finCallOps; omega)
    fun TB regs₃ hp₃ hTB => ?_
  · have hFY := hF2.trans (hpX.trans hpY)
    have hbv := hPvF.bundleChart_valid (baseLay0 hk) x
    refine (readChartNormM_spec (hbv.of_isPrefix hFY) (mem_groupOf d.buyer i) ((hu i).mono hFY)
      (hu0 i).ne').mono le_rfl ?_ fun r regs' _ h' => by
        rw [hbv.chartSet_of_isPrefix hFY] at h'; exact h'
    have h1 := FinanceProg.Phys.length_bundleChart_add_bankChart (P := physOf hk d.labCh tk)
      (baseLay0 hk) x
    have h2 := stat_part_len hgF x
    have h3 := hlen.2 x
    have e : ((physOf hk d.labCh tk).stat x).length + (physOf hk d.labCh tk).partSegs =
      ((physOf hk d.labCh tk).stat x).length + (physOf hk d.labCh tk).partSegs := rfl
    omega
  -- the paid table
  have hF3 : regsF <+: regs₃ := hF2.trans hp₃
  refine ProgSpec.bind_sub (tabulateM_spec (op := k * 2)
      (fun i r regs' => ∀ x, RegHolds regs' (r x) (evalReg regs₃ (TB i x) +
        evalReg regs₃ (payN i (Currency.prevL x)) - evalReg regs₃ (payN i x)))
      (fun a r regsX regsY hp h' x => RegHolds.mono (r := r x) hp (h' x)) fun i regsX hpX =>
        tabulateM_spec (op := 2)
          (fun x r regs' => RegHolds regs' r (evalReg regs₃ (TB i x) +
            evalReg regs₃ (payN i (Currency.prevL x)) - evalReg regs₃ (payN i x)))
          (fun _ _ _ _ hp h' => h'.mono hp) fun x regsY hpY => ?_) (Nat.zero_le _)
      (by unfold finCallOps; omega) fun paid regs₄ hp₄ hpaid => ?_
  · have h3Y := hpX.trans hpY
    have ha := ((hTB i x).mono h3Y)
    have hb := (((hpayN i (Currency.prevL x)).mono hp₃).mono h3Y)
    have hc := (((hpayN i x).mono hp₃).mono h3Y)
    refine ProgSpec.bind_sub (emitAdd_spec ha.1 hb.1) le_rfl (by omega) fun a regs₅ hp₅ ⟨hav, hae⟩ => ?_
    refine (emitSub_spec hav (lt_length_of_isPrefix hp₅ hc.1)).mono le_rfl (by omega)
      fun r regs' _ ⟨hr, hre⟩ => ⟨hr, ?_⟩
    rw [hre, hae, evalReg_of_isPrefix hp₅ hc.1, evalReg_of_isPrefix h3Y (hTB i x).1,
      evalReg_of_isPrefix h3Y ((hpayN i _).mono hp₃).1, evalReg_of_isPrefix h3Y ((hpayN i x).mono hp₃).1]
  -- the hypotheses of Section 4.4
  have hF4 : regsF <+: regs₄ := hF3.trans hp₄
  have hT4 : regsT <+: regs₄ := hTF.trans hF4
  have hr : FinRegs hk regs regsT regs₄ V d tk tR uR TB paid payN W D := by
    refine ⟨fun i => (hW i).imp fun _ _ hc => hc.mono hF4, fun i => ?_, fun i => ?_,
      RegHolds.mono (hp₂.trans (hp₃.trans hp₄)) htR,
      fun a => (hu a).mono hF4, fun i j => ?_, fun i x => ?_, fun i x => ?_⟩
    · have hm : (W i ++ [tk.cap.newWit i]).map (WitRec.toW regs₄) =
          (W i ++ [tk.cap.newWit i]).map (WitRec.toW regsF) := List.map_congr_left fun w hw =>
        WitOK.toW_of_isPrefix (pool_witOK h hTF (hW i) w hw) hF4
      rw [hm]; exact (hD i).mono hF4
    · rw [evalReg_of_isPrefix hF4 (hD i).1]; exact hDle i
    · have := ((hpayN i j).mono (hp₃.trans hp₄))
      rw [(hgF.pay j).1.chartSet_of_isPrefix hF4]; exact this
    · have := (hTB i x).mono hp₄
      rw [(hPvF.bundleChart_valid (baseLay0 hk) x).chartSet_of_isPrefix hF4]; exact this
    · refine ⟨(hpaid i x).1, ?_⟩
      rw [(hpaid i x).2, evalReg_of_isPrefix hp₄ (hTB i x).1,
        evalReg_of_isPrefix hp₄ ((hpayN i _).mono hp₃).1, evalReg_of_isPrefix hp₄ ((hpayN i x).mono hp₃).1]
  have hfh := finHyps_mk hin hpE ht h hT4 hr
  have hg4 := (h.mono hT4).geo
  have hcake := cake_entry hin ht.chart ht.state_eq hpE hT4 hg4
  refine ProgSpec.bind_sub (hFin hfh) le_rfl (by unfold finCallOps; omega)
    fun out regs₅ hp₅ ⟨hpost, hopen⟩ => ProgSpec.pure_le ?_
  exact finToStage_post hin ht (hpE.trans (h.ec.trans (h.cx.trans hT4))) hg4 hcake hpost hopen hΔ

end FinCall

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section FinStep

variable {hk : 2 ≤ k} {d : Section5.GroupData n k} {regs regsE regsT regsC : List ℝ}
  {tk : FinTicket n k} {bB lB Δ : ℕ}

/-- The queries of the ticket step, for `len` pooled witnesses. -/
def finStepQ (k len : ℕ) : ℕ := k * (len * (2 + 2)) + (2 * k + FinanceProg.C_fin_q * k ^ 2)

/-- The operations of the ticket step. -/
def finStepOps (k L lB len : ℕ) : ℕ :=
  k * (len * rereadOps L) + (1 + 1 + 1) + k * (3 * (len + 1)) + k * (len + 1) + k * 1 +
    ((len + 1) + capSplitOps k L + finCallOps k L lB)

lemma capQ_half_cast (k : ℕ) : ((capQ k / 2 : ℚ) : ℝ) = capR k / 2 := by
  rw [Rat.cast_div, capQ_cast]; norm_num

/-- **The ticket step**: the pool, the pooled caps, and the split on an offending piece or
financing. -/
theorem finStepM_spec (hFin : FinOpenSpec) (hin : Section5.StageIn V regs d bB lB)
    (hpE : regs <+: regsE) {TR : Fin k → Fin k → Reg}
    (hEC : EntryChartOK regsE V d.buyer (entryState d) TR)
    (ht : TicketPost hk regsE V d.buyer (entryState d).toStageState d.labCh tk regsT)
    (h : TkOK hk regs regsE V d tk regsC regsT)
    {uR : Fin k → Reg} (hu : ∀ a, RegHolds regsT (uR a) ((V (d.buyer a)).val (chartSet regs d.bank)))
    (hΔ : 3000 * k + 20 ≤ Δ) :
    ProgSpec (finStepM hk d uR TR tk) V regsT (finStepQ k (poolBase tk).length)
      (finStepOps k d.bank.length lB (poolBase tk).length) (StagePostR V regs d bB lB Δ) := by
  have hu0 : ∀ i, 0 < (V (d.buyer i)).val (chartSet regs d.bank) := fun i => hin.pos i
  unfold finStepM
  refine ProgSpec.bind_sub (poolM_spec h (fun i w hw => (ht.wits i).2 w hw) ht.newWit_shape hu hu0)
    (by unfold finStepQ; omega) (by unfold finStepOps; omega) fun W regs₁ hp₁ hW => ?_
  refine ProgSpec.bind_sub (emitConst_spec 0) (Nat.zero_le _) (by unfold finStepOps; omega)
    fun zeroR regs₂ hp₂ hz => ?_
  refine ProgSpec.bind_sub (emitConst_spec (capQ k)) (Nat.zero_le _) (by unfold finStepOps; omega)
    fun capR' regs₃ hp₃ hcap => ?_
  refine ProgSpec.bind_sub (emitConst_spec (capQ k / 2)) (Nat.zero_le _)
    (by unfold finStepOps; omega) fun halfR regs₄ hp₄ hhalf => ?_
  have hz2 : RegHolds regs₂ zeroR 0 := ⟨hz.1, by rw [hz.2]; simp⟩
  have hT2 : regsT <+: regs₂ := hp₁.trans hp₂
  have h24 : regs₂ <+: regs₄ := hp₃.trans hp₄
  have hWlen : ∀ i, (W i).length = (poolBase tk).length := fun i => ((hW i).length_eq).symm
  -- every pooled witness has its registers
  have hWok : ∀ i, ∀ w ∈ W i ++ [tk.cap.newWit i], WitOK regs₁ V (groupOf d.buyer)
      (tmplC hk tk.res) (spareC hk tk.res) d.buyer tk.r
      (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i w := fun i =>
    pool_witOK h hp₁ (hW i)
  have hbd : ∀ i, ∀ w ∈ W i ++ [tk.cap.newWit i], w.v₁R < regs₂.length ∧ w.v₂R < regs₂.length :=
    fun i w hw => ⟨lt_length_of_isPrefix hp₂ (hWok i w hw).v₁_reg.1,
      lt_length_of_isPrefix hp₂ (hWok i w hw).v₂_reg.1⟩
  -- the discrepancies
  have hPmono : ∀ (a : Fin k) (r : List (WitRec n × Reg)) (regsX regsY : List ℝ),
      regsX <+: regsY → (r.map Prod.fst = W a ++ [tk.cap.newWit a] ∧
        ∀ e ∈ r, RegHolds regsX e.2 (e.1.toW regs₂).disc) →
      (r.map Prod.fst = W a ++ [tk.cap.newWit a] ∧
        ∀ e ∈ r, RegHolds regsY e.2 (e.1.toW regs₂).disc) :=
    fun a r regsX regsY hp h' => ⟨h'.1, fun e he => (h'.2 e he).mono hp⟩
  refine ProgSpec.bind_sub (tabulateM_spec (op := 3 * ((poolBase tk).length + 1))
      (fun i ds regs' => ds.map Prod.fst = W i ++ [tk.cap.newWit i] ∧
        ∀ e ∈ ds, RegHolds regs' e.2 (e.1.toW regs₂).disc) hPmono
      fun i regsX hpX =>
        (discRegsM_spec hz2 (W i ++ [tk.cap.newWit i]) regsX (h24.trans hpX) (hbd i)).mono le_rfl
          (by simp [hWlen i]) fun _ _ _ h' => h') (Nat.zero_le _) (by unfold finStepOps; omega)
    fun ds regs₅ hp₅ hds => ?_
  -- the pooled caps
  have h25 : regs₂ <+: regs₅ := h24.trans hp₅
  refine ProgSpec.bind_sub (tabulateM_spec (op := (poolBase tk).length + 1)
      (fun i r regs' => RegHolds regs' r
        (Currency.discCap ((W i ++ [tk.cap.newWit i]).map (WitRec.toW regs₂))))
      (fun _ _ _ _ hp h' => h'.mono hp) fun i regsX hpX => ?_) (Nat.zero_le _)
      (by unfold finStepOps; omega) fun D regs₆ hp₆ hD => ?_
  · have hzX := hz2.mono (h25.trans hpX)
    have hdsX : ∀ e ∈ ds i, e.2 < regsX.length := fun e he =>
      lt_length_of_isPrefix hpX ((hds i).2 e he).1
    have hlen' : (ds i).length = (poolBase tk).length + 1 := by
      rw [← List.length_map (f := Prod.fst), (hds i).1, List.length_append, hWlen i]; rfl
    refine (maxRegsM_spec hzX (ds i) hdsX).mono le_rfl (by rw [hlen']) fun r regs' _ h' => ?_
    refine ⟨h'.1, ?_⟩
    rw [h'.2, ← (hds i).1]
    rw [foldr_max_eq_discCap (regs₀ := regs₂) fun e he => by
      rw [evalReg_of_isPrefix hpX ((hds i).2 e he).1, ((hds i).2 e he).2]]
  -- the test
  have h26 : regs₂ <+: regs₆ := h25.trans hp₆
  have hcap6 : RegHolds regs₆ capR' (capR k) :=
    ⟨lt_length_of_isPrefix (hp₄.trans (hp₅.trans hp₆)) hcap.1, by
      rw [evalReg_of_isPrefix (hp₄.trans (hp₅.trans hp₆)) hcap.1, hcap.2, capQ_cast]⟩
  have hhalf6 : RegHolds regs₆ halfR (capR k / 2) :=
    ⟨lt_length_of_isPrefix (hp₅.trans hp₆) hhalf.1, by
      rw [evalReg_of_isPrefix (hp₅.trans hp₆) hhalf.1, hhalf.2, capQ_half_cast]⟩
  -- values at `regs₆`
  have hT6 : regsT <+: regs₆ := hT2.trans h26
  have htoW : ∀ i, (W i ++ [tk.cap.newWit i]).map (WitRec.toW regs₆) =
      (W i ++ [tk.cap.newWit i]).map (WitRec.toW regs₂) := fun i =>
    List.map_congr_left fun w hw => (WitOK.toW_of_isPrefix (hWok i w hw) (hp₂.trans h26)).trans
      (WitOK.toW_of_isPrefix (hWok i w hw) hp₂).symm
  have hD6 : ∀ i, RegHolds regs₆ (D i)
      (Currency.discCap ((W i ++ [tk.cap.newWit i]).map (WitRec.toW regs₆))) := fun i => by
    rw [htoW]; exact hD i
  refine ProgSpec.bind_sub (findFirstM_spec (c := 1) (P := fun i =>
      capR k < evalReg regs₆ (D i)) (List.finRange k) fun i _ =>
        (emitLt_spec hcap6.1 (hD6 i).1).weaken fun b regs' _ ⟨hr, hbt, _⟩ =>
          ⟨hr, by rw [hbt, hcap6.2]⟩) (Nat.zero_le _)
      (by rw [List.length_finRange]; unfold finStepOps; omega)
    fun bad regs₇ _ ⟨hr₇, hnone, hsome⟩ => ?_
  subst regs₇
  rw [List.length_finRange]
  have hW6 : ∀ i, List.Forall₂ (CopyOK regsT regs₆ V (tmplC hk tk.res) (spareC hk tk.res) d.buyer
      (fun i => (V (d.buyer i)).val (chartSet regs d.bank)) i) (poolBase tk) (W i) := fun i =>
    (hW i).imp fun _ _ hc => hc.mono (hp₂.trans h26)
  cases bad with
  | some i =>
    obtain ⟨-, hbad⟩ := hsome i rfl
    have hds6 : ∀ e ∈ ds i, RegHolds regs₆ e.2 (e.1.toW regs₆).disc := fun e he => by
      have hm : e.1 ∈ W i ++ [tk.cap.newWit i] := by
        rw [← (hds i).1]; exact List.mem_map_of_mem he
      rw [WitOK.toW_of_isPrefix (hWok i e.1 hm) (hp₂.trans h26),
        ← WitOK.toW_of_isPrefix (hWok i e.1 hm) hp₂]
      exact ((hds i).2 e he).mono hp₆
    have hlen' : (ds i).length = (poolBase tk).length + 1 := by
      rw [← List.length_map (f := Prod.fst), (hds i).1, List.length_append, hWlen i]; rfl
    refine (capSplitM_spec hin hpE hEC h hT6 (fun i w hw => (ht.wits i).2 w hw) ht.newWit_shape
      (hW6 i) (hds i).1 hds6 hcap6 hhalf6 (hz2.mono h26) (by rw [← (hD6 i).2]; exact hbad)
      hΔ).mono (by unfold finStepQ; omega) (by rw [hlen']; unfold finStepOps; omega)
      fun _ _ _ h' => h'
  | none =>
    have hle : ∀ i, evalReg regs₆ (D i) ≤ capR k := fun i =>
      not_lt.mp (hnone rfl i (List.mem_finRange i))
    refine (financeCallM_spec hFin hin hpE ht h hT6 (fun a => (hu a).mono hT6) hW6 hD6 hle
      (by have : N_slots k = 1000 * k := rfl; omega)).mono (by unfold finStepQ; omega)
      (by unfold finStepOps; omega) fun _ _ _ h' => h'

end FinStep

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

section Stage

/-- The queries of the stage. -/
def stageQ (k : ℕ) : ℕ := C_pre_q * k ^ 2 + finStepQ k (3 * k)

/-- The operations of the stage. -/
def stageOps (k bB lB : ℕ) : ℕ :=
  entryOps k bB lB + C_pre_a * (k + bB + 1) ^ d_pre + finStepOps k bB lB (3 * k)

lemma finStepQ_mono {len len' : ℕ} (h : len ≤ len') : finStepQ k len ≤ finStepQ k len' := by
  unfold finStepQ
  have := Nat.mul_le_mul_left k (Nat.mul_le_mul_right (2 + 2) h)
  omega

lemma finStepOps_mono {L L' lB len len' : ℕ} (hL : L ≤ L') (h : len ≤ len') :
    finStepOps k L lB len ≤ finStepOps k L' lB len' := by
  simp only [finStepOps, rereadOps, capSplitOps, finCallOps, splitPlanOps]
  gcongr

variable {d : Section5.GroupData n k} {regs : List ℝ} {bB lB Δ : ℕ}

/-- **An ordinary stage** of a group of at least two buyers, given the specifications of
Sections 4.4 and 4.5 with the facts they do not export. -/
theorem stageM_spec (hPre : PreCapSpec) (hFin : FinOpenSpec) (hk : 2 ≤ k)
    (hin : Section5.StageIn V regs d bB lB) (hΔ : 3000 * k + 20 ≤ Δ) :
    ProgSpec (stageM hk d) V regs (stageQ k) (stageOps k bB lB) (StagePostR V regs d bB lB Δ) := by
  have hlen := hin.len
  unfold stageM
  refine ProgSpec.bind_sub (entryM_spec hin) (Nat.zero_le _) (by unfold stageOps; omega)
    fun e regs₁ hp₁ ⟨hu, hTR⟩ => ?_
  have hEC := entryChartOK hin hp₁ hTR
  have hb : C_pre_a * (k + (entryState d).bank.length + 1) ^ d_pre ≤ C_pre_a * (k + bB + 1) ^ d_pre :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hlen.1; show k + d.bank.length + 1 ≤ _; omega) _)
  refine ProgSpec.bind_sub (hPre hk (k_le_n d) d.buyer (tIdOf d) (tIdOf_inj d) (tIdOf_range d) hEC)
    (by unfold stageQ; omega) (by unfold stageOps; omega) fun o regs₂ hp₂ hpost => ?_
  cases o with
  | needsFinance tk =>
    have ht : TicketPost hk regs₁ V d.buyer (entryState d).toStageState d.labCh tk regs₂ := hpost.1
    obtain ⟨regsC, h⟩ := tkOK_of_ticket hin hp₁ ht (hpost.2 tk rfl)
    have hlen3 : (poolBase tk).length ≤ 3 * k := length_poolBase fun i => (ht.wits i).1
    have hq := finStepQ_mono (k := k) hlen3
    have hop := finStepOps_mono (k := k) (lB := lB) hlen.1 hlen3
    refine (finStepM_spec hFin hin hp₁ hEC ht h (fun a => (hu a).mono hp₂) hΔ).mono
      (by unfold stageQ; omega) (by unfold stageOps; omega) fun _ _ _ h' => h'
  | terminalDone st' =>
    exact ProgSpec.pure_le (preToStage_post hk hin hp₁ (fun tk h' => by cases h') hpost.1 hΔ)
  | retired st' =>
    exact ProgSpec.pure_le (preToStage_post hk hin hp₁ (fun tk h' => by cases h') hpost.1 hΔ)
  | split1 plan st' =>
    exact ProgSpec.pure_le (preToStage_post hk hin hp₁ (fun tk h' => by cases h') hpost.1 hΔ)
  | split2 plan st' =>
    exact ProgSpec.pure_le (preToStage_post hk hin hp₁ (fun tk h' => by cases h') hpost.1 hΔ)

/-- **An ordinary stage.** -/
theorem ordinaryStageM_spec' (hPre : PreCapSpec) (hFin : FinOpenSpec)
    (hin : Section5.StageIn V regs d bB lB) (hΔ : 3000 * k + 20 ≤ Δ) :
    ProgSpec (ordinaryStageM d) V regs (stageQ k) (stageOps k bB lB)
      (StagePostR V regs d bB lB Δ) := by
  unfold ordinaryStageM
  rw [dite_eq_left hin.two_le]
  exact stageM_spec hPre hFin hin.two_le hin hΔ

end Stage

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ} {V : Fin n → CakeValuation}

/-! ## Budgets -/

section Budget

/-- The constant of the query bound `C_ord_q k²`. -/
def C_ord_q : ℕ := 3220

/-- The constant of the operation bound `C_ord_a (k + bB + lB + 1)^d_ord`. -/
def C_ord_a : ℕ := 2000000000000

/-- The degree of the operation bound. -/
def d_ord : ℕ := 7

/-- The constant of the segment bound `Δ = C_ord_seg (k + 1)⁵`. -/
def C_ord_seg : ℕ := 3020

theorem stageQ_le (hk : 2 ≤ k) : stageQ k ≤ C_ord_q * k ^ 2 := by
  unfold stageQ finStepQ C_pre_q FinanceProg.C_fin_q C_ord_q
  have h1 : k * (3 * k * (2 + 2)) = 12 * k ^ 2 := by ring
  have h2 : 2 * k ≤ k ^ 2 := by nlinarith
  omega

theorem seg_le (k : ℕ) : 3000 * k + 20 ≤ C_ord_seg * (k + 1) ^ 5 := by
  unfold C_ord_seg
  have h1 : k + 1 ≤ (k + 1) ^ 5 := by
    calc k + 1 = (k + 1) ^ 1 := (pow_one _).symm
      _ ≤ (k + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem stageOps_le (hk : 2 ≤ k) (bB lB : ℕ) :
    stageOps k bB lB ≤ C_ord_a * (k + bB + lB + 1) ^ d_ord := by
  unfold stageOps finStepOps entryOps rereadOps capSplitOps finCallOps splitPlanOps C_ord_a d_ord
    d_pre C_pre_a FinanceProg.C_fin_a FinanceProg.d_fin Section1.C_match N_slots
  set X := k + bB + lB + 1 with hXdef
  have hkX : k ≤ X := by omega
  have hbX : bB ≤ X := by omega
  have hlX : lB ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have q2 : X ≤ X ^ 2 := by nlinarith
  have q3 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have q4 : X ^ 3 ≤ X ^ 4 := by nlinarith
  have q6 : X ^ 4 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
  have q7 : X ^ 6 ≤ X ^ 7 := Nat.pow_le_pow_right hX1 (by norm_num)
  have l2 : ∀ (c b : ℕ), b ≤ c * X → k * b ≤ c * X ^ 2 := fun c b hb => by
    calc k * b ≤ X * (c * X) := Nat.mul_le_mul hkX hb
      _ = c * X ^ 2 := by ring
  have l3 : ∀ (c b : ℕ), b ≤ c * X → k * (k * b) ≤ c * X ^ 3 := fun c b hb => by
    calc k * (k * b) ≤ X * (X * (c * X)) := Nat.mul_le_mul hkX (Nat.mul_le_mul hkX hb)
      _ = c * X ^ 3 := by ring
  have e1 : k * (bB + 1) ≤ 2 * X ^ 2 := l2 2 _ (by omega)
  have e2 : k * (k * (lB + 2)) ≤ 3 * X ^ 3 := l3 3 _ (by omega)
  have e3 : 16000000 * (k + bB + 1) ^ 7 ≤ 16000000 * X ^ 7 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 7)
  have e4 : k * (3 * k * (2 * (bB + 3) + 6 + (2 * (bB + 3) + 6))) ≤ 84 * X ^ 3 := by
    have : 3 * k * (2 * (bB + 3) + 6 + (2 * (bB + 3) + 6)) ≤ 3 * X * (28 * X) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc k * (3 * k * (2 * (bB + 3) + 6 + (2 * (bB + 3) + 6))) ≤ X * (3 * X * (28 * X)) :=
          Nat.mul_le_mul hkX this
      _ = 84 * X ^ 3 := by ring
  have e5 : k * (3 * (3 * k + 1)) ≤ 12 * X ^ 2 := l2 12 _ (by omega)
  have e6 : k * (3 * k + 1) ≤ 4 * X ^ 2 := l2 4 _ (by omega)
  have e7 : 5 * (k + 1) ^ 4 ≤ 80 * X ^ 4 := by
    have : (k + 1) ^ 4 ≤ (2 * X) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have e : (2 * X) ^ 4 = 16 * X ^ 4 := by ring
    omega
  have e8 : k * (bB + 1000 * k + 4 + (bB + 1000 * k + 4) + 4) ≤ 2012 * X ^ 2 := l2 2012 _ (by omega)
  have e9 : k ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hkX 2
  have e10 : k * (k * (bB + 5)) ≤ 6 * X ^ 3 := l3 6 _ (by omega)
  have e11 : k * (k * (lB + bB + 1000 * k + 5 * k + 6)) ≤ 1013 * X ^ 3 := l3 1013 _ (by omega)
  have e12 : k * (k * 2) ≤ 2 * X ^ 3 := l3 2 _ (by omega)
  have e13 : 100000 * (k + (bB + 3 * k + 10) + 1) ^ 6 ≤ 1677721600000 * X ^ 6 := by
    have : (k + (bB + 3 * k + 10) + 1) ^ 6 ≤ (16 * X) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have e : (16 * X) ^ 6 = 16777216 * X ^ 6 := by ring
    omega
  omega

end Budget

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4.OrdStage

open Section1 Section1.ChartPos Stock CurrencyProg StagePre

variable {n k : ℕ}

/-! ## The ordinary stage -/

section Main

/-- **An ordinary stage (Section 4)**, packaged as Section 5 reads it. For a group of `2 ≤ k ≤ n`
buyers that are all positive on the bank, `ordinaryStageM` uses at most `C_ord_q k²` queries and
`C_ord_a (k + bB + lB + 1)^d_ord` operations, and its outcome satisfies `StagePost` with
`Δ = C_ord_seg (k + 1)⁵`, except that a finished stage may end with a new open matching
(`StagePostR`). We assume the specifications of Sections 4.5 and 4.4 with the two facts that they
do not export (`PreCapSpec`, `FinOpenSpec`). -/
theorem ordinaryStageM_spec (hPre : PreCapSpec) (hFin : FinOpenSpec)
    (V : Fin n → CakeValuation) (regs : List ℝ) (d : Section5.GroupData n k) (bB lB : ℕ)
    (hin : Section5.StageIn V regs d bB lB) :
    ProgSpec (ordinaryStageM d) V regs (C_ord_q * k ^ 2) (C_ord_a * (k + bB + lB + 1) ^ d_ord)
      (StagePostR V regs d bB lB (C_ord_seg * (k + 1) ^ 5)) :=
  (ordinaryStageM_spec' hPre hFin hin (seg_le k)).mono (stageQ_le hin.two_le)
    (stageOps_le hin.two_le bB lB) fun _ _ _ h => h

/-- `PreCapSpec` holds unconditionally from `runOrdinaryStagePreFinanceM_spec'`. -/
theorem preCapSpec_holds : PreCapSpec := by
  intro _ _ _ hk hkn buyer tId hinj hrange _ _ _ hin
  exact (runOrdinaryStagePreFinanceM_spec' hk hkn buyer tId hinj hrange hin).weaken
    fun o _ _ h => ⟨h, fun _ ho => by subst ho; exact h.cap⟩

/-- `FinOpenSpec` holds unconditionally from `FinanceProg.financeSingleExchangeM_spec`. -/
theorem finOpenSpec_holds : FinOpenSpec :=
  fun h => (FinanceProg.financeSingleExchangeM_spec h).weaken fun out _ _ hp =>
    ⟨hp, by
      cases out with
      | paid _ _ =>
        obtain ⟨_, _, _, _, _, _, hopen, _, _, _, _⟩ := hp
        exact hopen
      | _ => trivial⟩

/-- **An ordinary stage (Section 4)**, unconditionally establishing `Section5.StagePost`. -/
theorem ordinaryStageM_full_spec
    (V : Fin n → CakeValuation) (regs : List ℝ) (d : Section5.GroupData n k) (bB lB : ℕ)
    (hin : Section5.StageIn V regs d bB lB) :
    ProgSpec (ordinaryStageM d) V regs (C_ord_q * k ^ 2) (C_ord_a * (k + bB + lB + 1) ^ d_ord)
      (Section5.StagePost V regs d bB lB (C_ord_seg * (k + 1) ^ 5)) :=
  (ordinaryStageM_spec preCapSpec_holds finOpenSpec_holds V regs d bB lB hin).weaken
    fun _ _ _ h => h.toStagePost

/-- **The ordinary stage of Section 4 as a `Section5.OrdinaryStageRunner`.** -/
def ordinaryStageRunner : Section5.OrdinaryStageRunner where
  C_ord_q := C_ord_q
  C_ord_a := C_ord_a
  d_ord := d_ord
  C_ord_seg := C_ord_seg
  run := fun d => ordinaryStageM d
  spec := fun V regs d bB lB hin => ordinaryStageM_full_spec V regs d bB lB hin

end Main

end LeanAlmostCubic.Section4.OrdStage

namespace LeanAlmostCubic.Section4

/-- **The ordinary stage of Section 4 as a `Section5.OrdinaryStageRunner`.** -/
def ordinaryStageRunner : Section5.OrdinaryStageRunner :=
  OrdStage.ordinaryStageRunner

end LeanAlmostCubic.Section4
