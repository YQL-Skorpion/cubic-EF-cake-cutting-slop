import LeanAlmostCubic.ProgM
import LeanAlmostCubic.ProgLinearAlgebra
import LeanAlmostCubic.Section1.MatchingProg
import LeanAlmostCubic.Section1.ChartsProg
import LeanAlmostCubic.Section3.PlacementProg
import LeanAlmostCubic.Section4.PlacementCasesMath
import LeanAlmostCubic.Section4.FinanceExchangeMath
import LeanAlmostCubic.Section4.SplitsAndPayProg
import LeanAlmostCubic.Section4.CommonStockProg
import LeanAlmostCubic.Section4.CurrencyProg

/-!
# Section 4.5: choosing and testing the placement, up to financing

This file implements Section 4.5 of `near_cubic.tex` (lines 712–803) in `ProgM n`, up to the
hand-off to `financeSingleExchangeM` of Section 4.4, and verifies it.

## The program

`runOrdinaryStagePreFinanceM` takes an active group of `2 ≤ k ≤ n` buyers, an entry state
`st : ChartStageState n k` (the entry bank `U`, the label charts, the open graph and a matching)
and entry table registers `TR`, and runs `stageCoreM` on the state with its label charts reduced
to their intervals and on the label charts themselves. It
1. disposes of a non-elementary open graph by `checkAndSplitNonElementaryM` (`β = N⁻⁵`);
2. builds the common stock by `buildCommonStockM`, or splits `U` early;
3. computes the front (`frontM`): the reference row, the debits, and the template of
   `markTemplateAndDebitsM`, or splits the short prefix off `U`;
4. branches on the three stock cases (`identicalM`, `comparableM`, `fineM`).

Every case prices a placement (`priceRowsM`: the nominal table, the payments of
`realizeNominalPlacementPaymentsM`, and a row test that aligns the tested edge of every failing
row), and then either finishes, retires the marks of a trial (`payTheSlacksChartM`), divides, or
hands a ticket to Section 4.4 after the witness cap (`capTailM`). A witness-cap split isolates its
piece in `U` (`isolatePieceM`) and splits `U` by `buildEntryMeasuredSplitOnUM`. Every outcome
carries a `ChartStageState`: each label chart is the entry label chart followed by the new label
chart `labelC` (`stateOfC`), or the entry state itself (`entryC`).

## What we prove

`runOrdinaryStagePreFinanceM_spec` states, for an entry state satisfying `EntryChartOK` (`EntryOK`
for its intervals, and valid, pairwise disjoint label charts), that every outcome satisfies
`PreOutcome.PostC`, i.e., `PreOutcome.Post` for the entry state and its label charts:
* `.terminalDone st'` (`TerminalOK`): the bank is empty and every buyer holds an open favorite;
* `.retired st'` (`RetiredOK`): the slacks of a derived state were paid (`PayPost`);
* `.split1 plan st'` and `.split2 plan st'` (`SplitOK`): a valid plan of Section 2 for the bank of
  a derived state, with `β ≥ N⁻⁵¹⁰⁰`, and `PlanOK`: the cells have at most `|U| + 3000 k + 20`
  segments, the matching of the plan is open, its positive buyers are the buyers positive on the
  new bank, and every null buyer holds an actual open favorite;
* `.needsFinance tk` (`TicketPost`): the derived state, the stock with its slot, bank and leftover
  lengths (`StockParts`: at most `|U| + 2`, `|U| + 2` and `|U|` segments, and at most `|U| + N + 2`
  in total), the payment cuts, the foreground layers of the placement, the witnesses (at most two
  per row, of the shapes `WitShape` of Section 4.3), the reserved layers of eligible parents, the
  checked caps with the backups (`CapOkPost`, together with the validity of the stock slots and
  the payment cuts at the start of the cap), `Finance.FinHyp` with the `t`, `e` and `σ` of
  the case, the registers holding `b_i = v_i(B)` in units of `U`, the shapes of the new witnesses
  (a payment or backup prefix against a spare prefix), and the elementarity of the graph.

Every outcome also satisfies `ChartOK` for its state: the label charts and the bank chart are valid
charts for the group, the labels are pairwise disjoint and disjoint from the new bank, every label
keeps its entry chart and gains cake from `U` only, the labels and the new bank cover `U`, the bank
has at most `|U| + 3000 k + 20` segments, and every label at most its entry chart, `|U|` and
`3000 k + 20`. These are the `GrantFacts` of Section 5. The proofs rest on three facts about the
label charts `labelC` (`labelC_disj`, `labelC_cover`, `labelC_len`): we split every cell of the
payment layer into the payment prefix and what remains of its parent (`regR`), and then every
refined cell has one holder (`holderOf`), so different labels are disjoint; every cell of the stock
goes to some label or to the bank; and a label chart owns distinct cells (`labelOwners_nodup`), so
its segments are at most those of the whole stock, which `buildCommonStockM_spec_len_sum` bounds
by `|U| + N + 2`.

`runOrdinaryStagePreFinanceM_spec'` adds the budgets: at most `C_pre_q k² = 3200 k²` queries and
`C_pre_a (k + |U| + 1)^d_pre = 16000000 (k + |U| + 1)⁷` operations (`preQ_le`, `preOps_le`).

## Deviations and gaps in the imported files

* `buildEntryMeasuredSplitOnUM_spec` does not record that every buyer is positive in the plan, so
  `buildEntryMeasuredSplitOnUM_spec_pos` repeats its proof on top of
  `buildMeasuredSplitPlanM_cells_len`.
* `checkWitnessCapAndBackupM` drops the backup cuts in its split outcome, so we use a copy `capM`
  that returns them, to isolate a backup prefix in `U`.
* `PaymentsPost` does not identify the priced matching with `maxWeightMatching`. We transfer the
  marks of a Proposition-2 trial with `credits_unique`: the least credits, and the supported
  utilities, do not depend on the maximum-weight matching.
* In the fine case, the far-pair test uses, for each pair, the first row that witnesses a
  difference of at least `q b_i`, and the template-interval test handles the first failing pair.
* The comparable case without a failing row and with every `b_i > 0` places the foreground by
  Proposition 2 on the actual paid table in units of `B` (`rearrangeM`), and the fine case with a
  retained spare part moves the spare parent to the label of a buyer of least proportion before
  the measured split (`spareSplitM`).
-/


set_option maxRecDepth 100000

namespace LeanAlmostCubic.Section4.StagePre

variable {n : ℕ}

section StockLengthsOpen

open Set Section1 Section1.ChartPos Stock

/-! ## Segment counts of concatenations -/

section StockLengths

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma len_flatten_le {l : List (Chart n)} {m : ℕ} (h : ∀ c ∈ l, c.length ≤ m) :
    l.flatten.length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    have h1 := h c List.mem_cons_self
    have h2 := ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    nlinarith

lemma len_getD_le {l : List (Chart n)} {m : ℕ} (h : ∀ c ∈ l, c.length ≤ m) (i : ℕ) :
    (l.getD i []).length ≤ m := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; simp

/-- `BuiltPostLen` depends on the register file of the bank only through the cake of the bank. -/
lemma BuiltPostLen.rebase {buyer : Fin k ↪ Fin n} {regs regs₁ regs' : List ℝ} {U : Chart n}
    {res : StockResult n k} (h : BuiltPostLen V buyer regs₁ U res regs')
    (hU : chartSet regs₁ U = chartSet regs U) : BuiltPostLen V buyer regs U res regs' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, l1, l2, l3, l4⟩ := h
  refine ⟨⟨h1, h2, by rw [h3, hU], h4, fun i => by rw [h5, hU], h6, fun i s => ?_,
    fun i s hs => ?_, h9, fun i => ?_, h11⟩, l1, l2, l3, l4⟩
  · rw [h7]; simp only [normVal, hU]
  · rw [h8 i s hs]; simp only [normVal, hU]
  · rw [h10]; simp only [normVal, hU]

end StockLengths

end StockLengthsOpen

open Set Section1 Section1.ChartPos Stock CurrencyProg

/-! ## The programs of Section 4.5 -/

section Programs

variable {k : ℕ}

instance instDecEqRecordedSeg : DecidableEq (RecordedSeg n) := fun a b =>
  decidable_of_iff (a.seg = b.seg ∧ a.valReg = b.valReg) (by cases a; cases b; simp)

/-! ### Constants -/

/-- The threshold `t` of Section 4.4 in each case: `N⁻¹⁵⁰⁰`, `N²⁵ q = N⁻²⁹⁷⁵` and
`a / N⁶ = N⁻³⁰⁵⁶`. -/
def tQ (k : ℕ) : StockData.StockCase → ℚ
  | .identical => invPowQ k 1500
  | .comparable => invPowQ k 2975
  | .fine => invPowQ k 3056

/-- The row-test threshold in units of `b_i`: `0`, `σ = N⁻⁵²⁰` and `a / N⁴ = N⁻³⁰⁵⁴`. -/
def thQ (k : ℕ) : StockData.StockCase → ℚ
  | .identical => 0
  | .comparable => invPowQ k 520
  | .fine => invPowQ k 3054

/-! ### The layout of the stock -/

/-- Layer `d`, as an element of `Fin 1000`. -/
def layIdx (d : ℕ) : Fin 1000 := ⟨d % 1000, Nat.mod_lt _ (by norm_num)⟩

/-- The number of foreground layers: two when the foreground is present. -/
def fgLOf (res : StockResult n k) : ℕ := if res.foreground = [] then 0 else 2

/-- The labels `0` and `1`. -/
def lab0 (hk : 2 ≤ k) : Fin k := ⟨0, by omega⟩
def lab1 (hk : 2 ≤ k) : Fin k := ⟨1, by omega⟩

/-- The slot parked in dedicated layer `d` (counted after the foreground layers) for label `j`. -/
def dslot (res : StockResult n k) (d : ℕ) (j : Fin k) : Fin (N_slots k) :=
  res.park (layIdx (fgLOf res + d), j)

/-- The template parent (label `0` in the first dedicated layer). -/
def tmplC (hk : 2 ≤ k) (res : StockResult n k) : Chart n := res.slot (dslot res 0 (lab0 hk))

/-- The spare parent (label `1` in the first dedicated layer). -/
def spareC (hk : 2 ≤ k) (res : StockResult n k) : Chart n := res.slot (dslot res 0 (lab1 hk))

/-- The payment parents (second dedicated layer). -/
def payC (res : StockResult n k) (j : Fin k) : Chart n := res.slot (dslot res 1 j)

/-- The backup parents (third dedicated layer). -/
def bkC (res : StockResult n k) (j : Fin k) : Chart n := res.slot (dslot res 2 j)

/-- The withdrawal layer (fourth dedicated layer), reserved for Section 4.4. -/
def wdC (res : StockResult n k) (j : Fin k) : Chart n := res.slot (dslot res 3 j)

/-- The intact filler layers (the remaining six dedicated layers), reserved for the swaps of
Section 4.4. -/
def fillC (res : StockResult n k) (f : Fin 6) (j : Fin k) : Chart n :=
  res.slot (dslot res (4 + f.val) j)

/-- The two foreground slots of pair `s`, parked in layers `0` and `1` for label `s`. -/
def fgAC (res : StockResult n k) (s : Fin k) : Chart n := res.layer (layIdx 0) s
def fgBC (res : StockResult n k) (s : Fin k) : Chart n := res.layer (layIdx 1) s

/-- The layers of the body of a label: all layers after the foreground, the template layer and
the payment layer. -/
def bodyLayers (fgL : ℕ) : List (Fin 1000) :=
  (List.finRange 1000).filter fun l => decide (fgL + 2 ≤ l.val)

/-- The body of label `ℓ`: its parked slots in the body layers, and the leftover for label
`0`. -/
def bodyList (res : StockResult n k) (ℓ : Fin k) : List (Chart n) :=
  (bodyLayers (fgLOf res)).map (fun l => res.layer l ℓ) ++
    (if ℓ.val = 0 then [res.leftover] else [])

/-- The parent of label `ℓ` in the first dedicated layer (the template for label `0` and the
spare for label `1`). -/
def d0C (res : StockResult n k) (ℓ : Fin k) : Chart n := res.slot (dslot res 0 ℓ)

/-- The fixed part of label `ℓ` before the payments: the body, the first dedicated parent and
the payment parent, and in the comparable case also the foreground of the initial placement. -/
def fixedC (res : StockResult n k) (withFg : Bool) (ℓ : Fin k) : Chart n :=
  (bodyList res ℓ ++ [d0C res ℓ, payC res ℓ] ++
    (if withFg then [fgAC res ℓ, fgBC res ℓ] else [])).flatten

/-- All slots but `s`, in order. -/
def slotsExcept (res : StockResult n k) (s : Fin (N_slots k)) : Chart n :=
  (((List.finRange (N_slots k)).filter fun t => decide (t ≠ s)).map res.slot).flatten

/-- The rest of `U` outside slot `s`, completed by `extra` (the rest of slot `s`). -/
def restU (res : StockResult n k) (s : Fin (N_slots k)) (extra : Chart n) : Chart n :=
  extra ++ (slotsExcept res s ++ (res.bChart ++ res.leftover))

/-! ### Placements of the foreground -/

/-- The initial placement: pair `s` on label `s`, in its parking orientation. -/
def initPlacement (k : ℕ) : Section3.Trials.Placement k := ⟨Equiv.refl _, Equiv.refl _, fun _ => true⟩

/-- The first piece that a placement puts on label `ℓ`, and the second. -/
def pieceOne (res : StockResult n k) (P : Section3.Trials.Placement k) (ℓ : Fin k) : Chart n :=
  if P.orient (P.π₁.symm ℓ) then fgAC res (P.π₁.symm ℓ) else fgBC res (P.π₁.symm ℓ)
def pieceTwo (res : StockResult n k) (P : Section3.Trials.Placement k) (ℓ : Fin k) : Chart n :=
  if P.orient (P.π₂.symm ℓ) then fgBC res (P.π₂.symm ℓ) else fgAC res (P.π₂.symm ℓ)

/-- The foreground of label `ℓ` under a placement, or none in the identical case. -/
def fgList (res : StockResult n k) (P : Option (Section3.Trials.Placement k)) (ℓ : Fin k) :
    List (Chart n) :=
  match P with
  | none => []
  | some P => [pieceOne res P ℓ, pieceTwo res P ℓ]

/-- The chart of label `ℓ` after the payments: the body, the first dedicated parent, what remains
of its payment parent, the payment it receives, and its foreground. -/
def labelC (res : StockResult n k) (d0 : Fin k → Chart n) (po : PaymentsOut n k)
    (P : Option (Section3.Trials.Placement k)) (ℓ : Fin k) : Chart n :=
  (bodyList res ℓ ++ [d0 ℓ, po.rest ℓ, po.pay (Currency.prevL ℓ)] ++ fgList res P ℓ).flatten

/-- The state of the stage: the bank `B`, the entry bundles extended by the label charts, the
open graph and a matching. -/
def stateOf (st : StageState n k) (bank : Chart n) (L : Fin k → Chart n)
    (M : Equiv.Perm (Fin k)) : StageState n k :=
  ⟨bank, fun ℓ => st.bundles ℓ ++ chartSegs (L ℓ), st.G, M⟩

/-- The same state with the labels held as charts: the entry label charts `lab` extended by the
label charts `L`. -/
def stateOfC (lab : Fin k → Chart n) (st : StageState n k) (bank : Chart n)
    (L : Fin k → Chart n) (M : Equiv.Perm (Fin k)) : ChartStageState n k :=
  ⟨bank, fun ℓ => lab ℓ ++ L ℓ, st.G, M⟩

/-- The entry state with the labels held as the charts `lab`. -/
def entryC (lab : Fin k → Chart n) (st : StageState n k) : ChartStageState n k :=
  ⟨st.bank, lab, st.G, st.M⟩

/-! ### Targets and tables -/

/-- The open labels of row `i`. -/
def openList (G : Finset (Fin k × Fin k)) (i : Fin k) : List (Fin k) :=
  (List.finRange k).filter fun j => decide ((i, j) ∈ G)

/-- The value of a chart to buyer `b` in `U` units, added to `tr`. -/
def addValM (C : Chart n) (b : Fin n) (uR tr : Reg) : ProgM n Reg := do
  let raw ← totalChartValM C b
  let d ← emitDiv raw uR
  emitAdd tr d

/-- The maximum of `init` and the registers `rs`. -/
def foldMaxM (init : Reg) (rs : List Reg) : ProgM n Reg :=
  rs.foldlM (fun acc r => emitMax acc r) init

/-- The debit `max (C - x, 0)`. -/
def debitM (C x zeroR : Reg) : ProgM n Reg := do
  let d ← emitSub C x
  emitMax d zeroR

/-- The index of the background debit of label `a`, and of the costs of the two slots of
foreground pair `s`. -/
def bgIdx (a : Fin k) : Fin (3 * k) := ⟨a.val, by omega⟩
def fgIdxA (s : Fin k) : Fin (3 * k) := ⟨k + s.val, by omega⟩
def fgIdxB (s : Fin k) : Fin (3 * k) := ⟨2 * k + s.val, by omega⟩

/-- The targets of row `i`: the background debits, then the costs of the first and second
foreground slots. -/
def tgtOf (x cA cB : Fin k → Fin k → Reg) (i : Fin k) (a : Fin (3 * k)) : Reg :=
  if h : a.val < k then x i ⟨a.val, h⟩
  else if h2 : a.val < 2 * k then cA i ⟨a.val - k, by omega⟩
  else cB i ⟨a.val - 2 * k, by have := a.isLt; omega⟩

/-- The terms of label `ℓ`: its background debit alone (identical and comparable cases). -/
def terms1 (_i ℓ : Fin k) : List (Fin (3 * k)) := [bgIdx ℓ]

/-- The terms of label `ℓ` under a placement of the foreground (fine case). -/
def termsP (P : Section3.Trials.Placement k) (_i ℓ : Fin k) : List (Fin (3 * k)) :=
  [bgIdx ℓ,
    if P.orient (P.π₁.symm ℓ) then fgIdxA (P.π₁.symm ℓ) else fgIdxB (P.π₁.symm ℓ),
    if P.orient (P.π₂.symm ℓ) then fgIdxB (P.π₂.symm ℓ) else fgIdxA (P.π₂.symm ℓ)]

/-- `init - ∑ regs` over a list of indices. -/
def subSumM {α : Type} (f : α → Reg) (init : Reg) (l : List α) : ProgM n Reg :=
  l.foldlM (fun acc a => emitSub acc (f a)) init

/-! ### The row test and the alignments -/

/-- The value `a b_i 1_{ij marked} - g_{ij}` of an edge. -/
def edgeValM (marks : Finset (Fin k × Fin k)) (aR zeroR : Reg) (bR : Fin k → Reg)
    (gapR : Fin k → Fin k → Reg) (i j : Fin k) : ProgM n Reg :=
  if (i, j) ∈ marks then do
    let ab ← emitMul aR (bR i)
    emitSub ab (gapR i j)
  else emitSub zeroR (gapR i j)

/-- The largest value of a list, starting from `acc` (the first one wins ties). -/
def bestM : List (Fin k × Reg) → Fin k × Reg → ProgM n (Fin k × Reg)
  | [], acc => pure acc
  | e :: es, acc => do
    let lt ← emitLt acc.2 e.2
    bestM es (if lt then e else acc)

/-- The row test of row `i`: the edge of largest value and whether its value exceeds the
threshold in `thR`. -/
def rowTestM (G : Finset (Fin k × Fin k)) (marks : Finset (Fin k × Fin k)) (aR zeroR : Reg)
    (bR : Fin k → Reg) (gapR : Fin k → Fin k → Reg) (M : Equiv.Perm (Fin k)) (thR : Reg)
    (i : Fin k) : ProgM n (Fin k × Reg × Bool) := do
  let m ← edgeValM marks aR zeroR bR gapR i (M i)
  let vals ← (openList G i).mapM fun j => do
    let v ← edgeValM marks aR zeroR bR gapR i j
    pure (j, v)
  let best ← bestM vals (M i, m)
  let trig ← emitLt thR best.2
  pure (best.1, best.2, trig)

/-- The row test of row `i`, followed by the alignment of the tested edge if the row fails. -/
def testRowM (CT CS : Chart n) (bOf : Fin k → Fin n) (r : Fin k) (uR : Fin k → Reg)
    (tm : TemplateMarks k (3 * k)) (po : PaymentsOut n k)
    (terms : Fin k → Fin k → List (Fin (3 * k))) (G marks : Finset (Fin k × Fin k))
    (aR zeroR : Reg) (bR thR : Fin k → Reg) (i : Fin k) :
    ProgM n (Reg × Option (Fin k × AlignOut n k)) := do
  let t ← rowTestM G marks aR zeroR bR po.gapR po.M (thR i) i
  if t.2.2 then do
    let al ← alignTestedEdgeM CT CS bOf r uR tm po terms i t.1
    pure (t.2.1, some (t.1, al))
  else pure (t.2.1, none)

/-- The witness record of an alignment witness of row `i`. -/
def witOfAlign (r i : Fin k) (W : AlignWit n k) : WitRec n :=
  ⟨W.piece, W.mate, W.zR r, W.zR i, W.zpR i⟩

/-- The witness recorded in row `i` by its alignment, if any. -/
def rowWits (r i : Fin k) (a : Option (Fin k × AlignOut n k)) : List (WitRec n) :=
  match a with
  | some (_, al) => match al.wit with
    | some W => [witOfAlign r i W]
    | none => []
  | none => []

/-! ### The witness cap, with the backups of a split -/

/-- The outcome of our witness cap: a split on a piece, with the backup cuts when the backups
were cut, or the checked witnesses. -/
inductive CapRes (n k : ℕ) where
  | split (i : Fin k) (piece : PieceSrc n) (bk : Fin k → Chart n × Chart n)
  | ok (res : CapOk n k)

/-- **The witness cap and the backups** (lines 625–632). This is
`checkWitnessCapAndBackupM`, except that a split also returns the backup cuts, so that we can
split the bank on a backup prefix. -/
def capM (CS : Chart n) (B : Finset (Fin n)) (bOf : Fin k → Fin n) (r : Fin k)
    (uR : Fin k → Reg) (W : Fin k → List (WitRec n)) (yR : Fin k → Reg) (pay : Fin k → Chart n)
    (payN : Fin k → Fin k → Reg) (BC : Fin k → Chart n) : ProgM n (CapRes n k) := do
  let zeroR ← emitConst 0
  let capR' ← emitConst (capQ k)
  let halfR ← emitConst (capQ k / 2)
  let ds ← tabulateM k fun i => discRegsM zeroR (W i)
  let D ← tabulateM k fun i => maxRegsM zeroR (ds i)
  let bad ← findFirstM (fun i => emitLt capR' (D i)) (List.finRange k)
  match bad with
  | some i => do
    let p ← offendingM capR' halfR zeroR (ds i)
    pure (.split i (p.getD (.chart [])) fun _ => ([], []))
  | none => do
    let bk ← tabulateM k fun j => cutRefPrefixM (BC j) B (bOf r) (yR j) (uR r)
    let bN ← tabulateM k fun i => tabulateM k fun j => readChartNormM (bk j).1 (bOf i) (uR i)
    let sp ← tabulateM k fun j => do
      let raw ← emitMul (yR j) (uR r)
      markChartAtTargetM CS (bOf r) raw
    let sN ← tabulateM k fun i => tabulateM k fun j => readNormM CS (sp j) (bOf i) (uR i)
    let nw ← tabulateM k fun i =>
      newWitM zeroR (backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i)
    let D' ← tabulateM k fun i => emitMax (D i) (((nw i).map Prod.snd).getD zeroR)
    let bad' ← findFirstM (fun i => emitLt capR' (D' i)) (List.finRange k)
    match bad' with
    | some i => do
      let p ← offendingM capR' halfR zeroR (ds i ++ (nw i).toList)
      pure (.split i (p.getD (.chart [])) bk)
    | none => pure (.ok ⟨D', fun j => (bk j).1, fun j => (bk j).2, sp, bN, sN,
        fun i => ((nw i).map Prod.fst).getD (defaultWit zeroR)⟩)

/-! ### Isolating a piece of `U` -/

/-- Isolate the interval `[lo, hi)` of `C`: the interval and the rest of `C`, or nothing when
the interval is empty. -/
def isolateIntervalM (C : Chart n) (B : Finset (Fin n)) (lo hi : ChartPos) :
    ProgM n (Option (Chart n × Chart n)) := do
  let ge ← cmpChartPosM hi lo
  if ge then pure none
  else do
    let s₁ ← splitChartAtPosM C B hi
    let s₂ ← splitChartAtPosM s₁.1 B lo
    pure (some (s₂.2, s₂.1 ++ s₁.2))

/-- The first label `j` with `C = f j`. -/
def findChart (f : Fin k → Chart n) (C : Chart n) : Option (Fin k) :=
  (List.finRange k).find? fun j => decide (C = f j)

/-- The piece of an offending witness, with the rest of `U` around it. -/
def isolatePieceM (hk : 2 ≤ k) (res : StockResult n k) (B : Finset (Fin n))
    (po : PaymentsOut n k) (bk : Fin k → Chart n × Chart n) :
    PieceSrc n → ProgM n (Option (Chart n × Chart n))
  | .tmpl lo hi => do
    let o ← isolateIntervalM (tmplC hk res) B lo hi
    pure (o.map fun x => (x.1, restU res (dslot res 0 (lab0 hk)) x.2))
  | .spare lo hi => do
    let o ← isolateIntervalM (spareC hk res) B lo hi
    pure (o.map fun x => (x.1, restU res (dslot res 0 (lab1 hk)) x.2))
  | .chart C =>
    match findChart po.pay C with
    | some j => pure (some (C, restU res (dslot res 1 j) (po.rest j)))
    | none => match findChart (fun j => (bk j).1) C with
      | some j => pure (some (C, restU res (dslot res 2 j) (bk j).2))
      | none => pure none

end Programs

section Driver

variable {k : ℕ}

/-! ### Outcomes -/

/-- What Section 4.4 receives to finance a single exchange: the case, the stock (with its
withdrawal and filler layers), the reference row, the recorded template, the payments of the
tested matching, the priced placement of the foreground, the witnesses, the checked caps with the
backups, and the state of the stage (the bank `B`, the label bundles, the open graph and the
tested matching). -/
structure FinTicket (n k : ℕ) where
  caseTag : StockData.StockCase
  res : StockResult n k
  r : Fin k
  tm : TemplateMarks k (3 * k)
  po : PaymentsOut n k
  P : Option (Section3.Trials.Placement k)
  W : Fin k → List (WitRec n)
  cap : CapOk n k
  st : ChartStageState n k

/-- The outcomes of the stage before financing. -/
inductive PreOutcome (n k : ℕ) where
  | terminalDone (st : ChartStageState n k)
  | retired (st : ChartStageState n k)
  | split1 (plan : DivPlanInput n k 1) (st : ChartStageState n k)
  | split2 (plan : DivPlanInput n k 2) (st : ChartStageState n k)
  | needsFinance (tk : FinTicket n k)

/-! ### The front: the template and the debits -/

/-- The template, the reference row and the debits, as computed before the cases. -/
structure Front (n k : ℕ) where
  res : StockResult n k
  r : Fin k
  zeroR : Reg
  Cmax : Fin k → Reg
  x : Fin k → Fin k → Reg
  tm : TemplateMarks k (3 * k)

/-- The registers of the first foreground cost of pair `s` in row `i`, and of the second. -/
def costA (res : StockResult n k) (i s : Fin k) : Reg := res.costReg i (res.park (layIdx 0, s))
def costB (res : StockResult n k) (i s : Fin k) : Reg := res.costReg i (res.park (layIdx 1, s))

/-- The targets of the stage. -/
def tgtF (f : Front n k) : Fin k → Fin (3 * k) → Reg :=
  tgtOf f.x (costA f.res) (costB f.res)

/-- The fixed values (in `U` units) and the debits, then the marks of the template. -/
def frontM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (st : StageState n k)
    (TR : Fin k → Fin k → Reg) (res : StockResult n k) :
    ProgM n (Option (Front n k) × Chart n × Chart n) := do
  let zeroR ← emitConst 0
  let rO ← findFirstM (fun i => emitLt zeroR (res.bReg i)) (List.finRange k)
  let r := rO.getD (lab0 hk)
  let withFg := decide (res.caseTag = .comparable)
  let fixU ← tabulateM k fun i => tabulateM k fun ℓ =>
    addValM (fixedC res withFg ℓ) (buyer i) (res.uReg i) (TR i ℓ)
  let Cmax ← tabulateM k fun i => foldMaxM (fixU i (st.M i)) ((openList st.G i).map (fixU i))
  let x ← tabulateM k fun i => tabulateM k fun ℓ => debitM (Cmax i) (fixU i ℓ) zeroR
  let tmo ← markTemplateAndDebitsM (tmplC hk res) (groupOf buyer) buyer r res.uReg
    (tgtOf x (costA res) (costB res))
  match tmo with
  | .earlySplitOnShort Cl Cr => pure (none, Cl, Cr)
  | .marked tm => pure (some ⟨res, r, zeroR, Cmax, x, tm⟩, [], [])

/-! ### Pricing a placement -/

/-- The nominal table and the table before the payments of the terms `terms`, with row
constants `C`. -/
def tablesM (f : Front n k) (terms : Fin k → Fin k → List (Fin (3 * k))) (C : Fin k → Reg) :
    ProgM n ((Fin k → Fin k → Reg) × (Fin k → Fin k → Reg)) := do
  let TN ← tabulateM k fun i => tabulateM k fun ℓ => subSumM (f.tm.nom i) f.zeroR (terms i ℓ)
  let TB ← tabulateM k fun i => tabulateM k fun ℓ => subSumM (tgtF f i) (C i) (terms i ℓ)
  pure (TN, TB)

/-- Realize the nominal credits of a placement. -/
def priceM (buyer : Fin k ↪ Fin n) (st : StageState n k) (f : Front n k)
    (TN TB : Fin k → Fin k → Reg) : ProgM n (PaymentsOut n k) :=
  realizeNominalPlacementPaymentsM (groupOf buyer) buyer f.r f.res.uReg (Section3.openRel st.G)
    TN TB (payC f.res)

/-- The row tests and the alignments of all rows. -/
def testRowsM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (st : StageState n k) (f : Front n k)
    (po : PaymentsOut n k) (terms : Fin k → Fin k → List (Fin (3 * k)))
    (marks : Finset (Fin k × Fin k)) (aR : Reg) (thR : Fin k → Reg) :
    ProgM n (Fin k → Reg × Option (Fin k × AlignOut n k)) :=
  tabulateM k fun i => testRowM (tmplC hk f.res) (spareC hk f.res) buyer f.r f.res.uReg f.tm po
    terms st.G marks aR f.zeroR f.res.bReg thR i

/-- The thresholds `θ b_i` of the row test. -/
def thresholdsM (res : StockResult n k) (th : ℚ) : ProgM n (Fin k → Reg) := do
  let thR ← emitConst th
  tabulateM k fun i => emitMul thR (res.bReg i)

/-- Price a placement, then run the row tests: the tables, the payments, the thresholds, the
bonus `a` of the marked edges, and the row tests with their alignments. The nominal table is
`TNo` when given (the table of a trial of Proposition 2). -/
def priceRowsM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (st : StageState n k) (f : Front n k)
    (terms : Fin k → Fin k → List (Fin (3 * k))) (C : Fin k → Reg)
    (TNo : Option (Fin k → Fin k → Reg)) (marks : Finset (Fin k × Fin k)) (th aQ : ℚ) :
    ProgM n (PaymentsOut n k × Reg × (Fin k → Reg × Option (Fin k × AlignOut n k))) := do
  let tabs ← tablesM f terms C
  let po ← priceM buyer st f (TNo.getD tabs.1) tabs.2
  let thR ← thresholdsM f.res th
  let aR ← emitConst aQ
  let rows ← testRowsM hk buyer st f po terms marks aR thR
  pure (po, aR, rows)

/-! ### The witness cap and the ticket -/

/-- The witness cap, then a split on `U`, the ticket for Section 4.4, or the continuation. -/
def capTailM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (st : StageState n k)
    (lab : Fin k → Chart n) (TR : Fin k → Fin k → Reg) (f : Front n k) (po : PaymentsOut n k)
    (P : Option (Section3.Trials.Placement k)) (W : Fin k → List (WitRec n))
    (cont : CapOk n k → ProgM n (PreOutcome n k)) : ProgM n (PreOutcome n k) := do
  let c ← capM (spareC hk f.res) (groupOf buyer) buyer f.r f.res.uReg W po.yR po.pay po.payN
    (bkC f.res)
  match c with
  | .split _ p bk => do
    let o ← isolatePieceM hk f.res (groupOf buyer) po bk p
    match o with
    | some (Tc, Rc) => do
      let plan ← buildEntryMeasuredSplitOnUM buyer Tc Rc st.G TR
      pure (.split2 plan (entryC lab st))
    | none => pure (.terminalDone (entryC lab st))
  | .ok cap => do
    let tR ← emitConst (tQ k f.res.caseTag)
    let tb ← tabulateM k fun i => emitMul tR (f.res.bReg i)
    let fin ← findFirstM (fun i => emitLt (tb i) (cap.D i)) (List.finRange k)
    match fin with
    | some _ => pure (.needsFinance ⟨f.res.caseTag, f.res, f.r, f.tm, po, P, W, cap,
        stateOfC lab st f.res.bChart (labelC f.res (d0C f.res) po P) po.M⟩)
    | none => cont cap

/-- Whether some row failed its test. -/
def anyFailed (rows : Fin k → Reg × Option (Fin k × AlignOut n k)) : Bool :=
  (List.finRange k).any fun i => (rows i).2.isSome

/-- Separate the null buyers on `B`, with zero credits. -/
def nullSepM (st : StageState n k) (lab : Fin k → Chart n) (f : Front n k)
    (po : PaymentsOut n k) (P : Option (Section3.Trials.Placement k))
    (bPos : Fin k → Bool) : ProgM n (PreOutcome n k) := do
  let plan ← buildNullSeparationPlanM f.res.bChart (Finset.univ.filter fun i => bPos i = true)
    po.M fun _ => f.zeroR
  pure (.split1 plan (stateOfC lab st f.res.bChart (labelC f.res (d0C f.res) po P) po.M))

/-! ### Identical stock -/

/-- **Identical stock** (lines 721–726). -/
def identicalM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (st : StageState n k)
    (lab : Fin k → Chart n) (TR : Fin k → Fin k → Reg) (f : Front n k) :
    ProgM n (PreOutcome n k) := do
  let pr ← priceRowsM hk buyer st f terms1 f.Cmax none ∅ (thQ k .identical) 0
  if anyFailed pr.2.2 then
    capTailM hk buyer st lab TR f pr.1 none (fun i => rowWits f.r i (pr.2.2 i).2)
      fun _ => pure (.terminalDone (entryC lab st))
  else pure (.terminalDone
    (stateOfC lab st f.res.bChart (labelC f.res (d0C f.res) pr.1 none) pr.1.M))

/-! ### Comparable stock -/

/-- The positive rows on `B`. -/
def bPosM (f : Front n k) : ProgM n (Fin k → Bool) :=
  tabulateM k fun i => emitLt f.zeroR (f.res.bReg i)

/-- The values `F - c` of the foreground slots in `U` units. -/
def fgValsM (res : StockResult n k) :
    ProgM n ((Fin k → Fin k → Reg) × (Fin k → Fin k → Reg)) := do
  let FR ← emitConst (FQ k)
  let vA ← tabulateM k fun i => tabulateM k fun s => emitSub FR (costA res i s)
  let vB ← tabulateM k fun i => tabulateM k fun s => emitSub FR (costB res i s)
  pure (vA, vB)

/-- The comparable case with all rows positive: rearrange the foreground by Proposition 2 on the
actual paid table in `B` units, and pay the slacks. -/
def rearrangeM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ) (st : StageState n k)
    (lab : Fin k → Chart n) (f : Front n k) (po : PaymentsOut n k) :
    ProgM n (PreOutcome n k) := do
  let v ← fgValsM f.res
  let bg ← tabulateM k fun i => tabulateM k fun ℓ => do
    let a ← emitSub (po.paidR i ℓ) (v.1 i ℓ)
    let b ← emitSub a (v.2 i ℓ)
    emitDiv b (f.res.bReg i)
  let vAB ← tabulateM k fun s => tabulateM k fun i => emitDiv (v.1 i s) (f.res.bReg i)
  let vBB ← tabulateM k fun s => tabulateM k fun i => emitDiv (v.2 i s) (f.res.bReg i)
  let uR ← emitConst (invPowQ k 3160 / (128 * (k : ℚ) ^ 3))
  let sr ← Section3.findManyPairsPlacementM k hk tId st.G uR bg vAB vBB
  match sr with
  | some (P, out) => do
    let st' := stateOfC lab st f.res.bChart (labelC f.res (d0C f.res) po (some P)) out.M
    let pr ← payTheSlacksChartM buyer f.r st' out.marks out.pReg uR
    match pr with
    | .split plan => pure (.split2 plan st')
    | .retired st'' => pure (.retired st'')
  | none => pure (.terminalDone (entryC lab st))

/-- **Comparable stock** (lines 727–738). -/
def comparableM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ) (st : StageState n k)
    (lab : Fin k → Chart n) (TR : Fin k → Fin k → Reg) (f : Front n k) :
    ProgM n (PreOutcome n k) := do
  let pr ← priceRowsM hk buyer st f terms1 f.Cmax none ∅ (thQ k .comparable) 0
  if anyFailed pr.2.2 then
    capTailM hk buyer st lab TR f pr.1 (some (initPlacement k))
      (fun i => rowWits f.r i (pr.2.2 i).2) fun _ => pure (.terminalDone (entryC lab st))
  else do
    let bPos ← bPosM f
    if (List.finRange k).all bPos then rearrangeM hk buyer tId st lab f pr.1
    else nullSepM st lab f pr.1 (some (initPlacement k)) bPos

/-! ### Fine stock -/

/-- The row constants `C_i + 2F` of the fine case. -/
def fineConstM (f : Front n k) : ProgM n (Fin k → Reg) := do
  let twoF ← emitConst (2 * FQ k)
  tabulateM k fun i => emitAdd (f.Cmax i) twoF

/-- A retained spare part: the interval of the spare, and its values for all rows. -/
abbrev SparePart (k : ℕ) := (ChartPos × ChartPos) × (Fin k → Reg)

/-- The spare part of a row test: the first failing row whose tested edge is marked and whose
interval `E_{ij}` is worth less than `a b_i`, read for all rows. -/
def rowSpareM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (f : Front n k)
    (rows : Fin k → Reg × Option (Fin k × AlignOut n k)) (marks : Finset (Fin k × Fin k))
    (abR : Fin k → Reg) : ProgM n (Option (SparePart k)) := do
  let o ← findFirstM (fun i => match (rows i).2 with
    | some (j, al) => if (i, j) ∈ marks then emitLt al.vER (abR i) else pure false
    | none => pure false) (List.finRange k)
  match o with
  | some i => match (rows i).2 with
    | some (_, al) => do
      let z ← readPieceAllM (tmplC hk f.res) (spareC hk f.res) buyer f.res.uReg
        (.spare al.end2.1 al.end1.1)
      pure (some ((al.end2.1, al.end1.1), z))
    | none => pure none
  | none => pure none

/-- The first row of least proportion `x_m`. -/
def argminM : List (Fin k × Reg) → Fin k × Reg → ProgM n (Fin k × Reg)
  | [], acc => pure acc
  | e :: es, acc => do
    let lt ← emitLt e.2 acc.2
    argminM es (if lt then e else acc)

/-- **The split on a retained spare part** (lines 773–780): move the spare parent to the label
`M(i_min)` of a buyer of least proportion, withdraw the part into the bank, give that label the
one-crop credit `min x`, and split the enlarged bank `P ∪ B` at a largest gap. -/
def spareSplitM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (st : StageState n k)
    (lab : Fin k → Chart n) (f : Front n k) (po : PaymentsOut n k)
    (P : Option (Section3.Trials.Placement k)) (sp : SparePart k) : ProgM n (PreOutcome n k) := do
  let xR ← tabulateM k fun m => do
    let s ← emitAdd (f.res.bReg m) (sp.2 m)
    emitDiv (sp.2 m) s
  let im ← argminM ((List.finRange k).map fun m => (m, xR m)) (lab0 hk, xR (lab0 hk))
  let o ← isolateIntervalM (spareC hk f.res) (groupOf buyer) sp.1.1 sp.1.2
  match o with
  | some (Pc, CSrest) => do
    let mI := po.M im.1
    let d0' : Fin k → Chart n := fun ℓ =>
      if ℓ = mI then CSrest else if ℓ = lab1 hk then d0C f.res mI else d0C f.res ℓ
    let pR : Fin k → Reg := fun ℓ => if ℓ = mI then xR im.1 else f.zeroR
    let plan ← buildMeasuredSplitPlanM buyer Pc f.res.bChart po.M pR
    pure (.split2 plan (stateOfC lab st (Pc ++ f.res.bChart) (labelC f.res d0' po P) po.M))
  | none => pure (.terminalDone (entryC lab st))

/-- The nominal placement succeeded: solve the actual matching in `B` units and pay the
slacks of the nominal marks with `h = a / 2`. -/
def retireM (buyer : Fin k ↪ Fin n) (st : StageState n k) (lab : Fin k → Chart n)
    (f : Front n k) (po : PaymentsOut n k) (P : Section3.Trials.Placement k)
    (marks : Finset (Fin k × Fin k)) : ProgM n (PreOutcome n k) := do
  let TBk ← tabulateM k fun i => tabulateM k fun j => emitDiv (po.paidR i j) (f.res.bReg i)
  let sol ← solveMaxMatchingCreditsM k (Section3.openRel st.G) TBk
  let hR ← emitConst (invPowQ k 3050 / 2)
  let st' := stateOfC lab st f.res.bChart (labelC f.res (d0C f.res) po (some P)) sol.1
  let pr ← payTheSlacksChartM buyer f.r st' marks sol.2.1 hR
  match pr with
  | .split plan => pure (.split2 plan st')
  | .retired st'' => pure (.retired st'')

/-- The tail of the fine case with all rows positive: the witnesses, the cap, then the ticket,
the split on a retained spare part, or the retirement. -/
def fineTailM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (st : StageState n k)
    (lab : Fin k → Chart n) (TR : Fin k → Fin k → Reg) (f : Front n k) (po : PaymentsOut n k)
    (P : Section3.Trials.Placement k) (marks : Finset (Fin k × Fin k)) (aR : Reg)
    (extra : Fin k → List (WitRec n)) (sp0 : Option (SparePart k))
    (rows : Fin k → Reg × Option (Fin k × AlignOut n k)) : ProgM n (PreOutcome n k) := do
  let abR ← tabulateM k fun i => emitMul aR (f.res.bReg i)
  let sp1 ← rowSpareM hk buyer f rows marks abR
  capTailM hk buyer st lab TR f po (some P) (fun i => extra i ++ rowWits f.r i (rows i).2)
    fun _ => match sp0 with
      | some sp => spareSplitM hk buyer st lab f po (some P) sp
      | none => match sp1 with
        | some sp => spareSplitM hk buyer st lab f po (some P) sp
        | none => retireM buyer st lab f po P marks

/-- The fine case with a failing far pair: align the template interval of its witnessing row
with a spare prefix, and price the initial placement. -/
def fineIntervalM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (st : StageState n k)
    (lab : Fin k → Chart n) (TR : Fin k → Fin k → Reg) (f : Front n k) (C2 : Fin k → Reg)
    (i s : Fin k) :
    ProgM n (PreOutcome n k) := do
  let pA := f.tm.pos i (fgIdxA s)
  let pB := f.tm.pos i (fgIdxB s)
  let ab ← cmpChartPosM pA pB
  let lo := if ab then pA else pB
  let hi := if ab then pB else pA
  let iLo := if ab then fgIdxA s else fgIdxB s
  let iHi := if ab then fgIdxB s else fgIdxA s
  let refR ← emitSub (f.tm.nom i iHi) (f.tm.nom i iLo)
  let valR ← emitSub (f.tm.clip i iHi) (f.tm.clip i iLo)
  let ia ← alignTemplateIntervalOnSpareM (tmplC hk f.res) (spareC hk f.res) buyer f.r i
    f.res.uReg lo hi refR valR true
  let d ← emitSub valR ia.spare.2
  let dA ← emitAbs d f.zeroR
  let halfQ ← emitConst (invPowQ k 3000 / 2)
  let hb ← emitMul halfQ (f.res.bReg i)
  let isWit ← emitLe hb dA
  let extra : Fin k → List (WitRec n) := fun j => if isWit ∧ j = i then [ia.wit] else []
  let sp0 : Option (SparePart k) :=
    if isWit then none else ia.reads.map fun z => ((startPos (spareC hk f.res), ia.spare.1), z.2)
  let pr ← priceRowsM hk buyer st f (termsP (initPlacement k)) C2 none ∅ (thQ k .fine)
    (invPowQ k 3050)
  fineTailM hk buyer st lab TR f pr.1 (initPlacement k) ∅ pr.2.1 extra sp0 pr.2.2

/-- The fine case when every far pair passes the nominal test: Proposition 2 on the nominal
table, with `g = q b_r / N⁶` and marks at `H = q b_r / N²⁰`. -/
def fineNominalM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ) (st : StageState n k)
    (lab : Fin k → Chart n) (TR : Fin k → Fin k → Reg) (f : Front n k) (C2 : Fin k → Reg) :
    ProgM n (PreOutcome n k) := do
  let bgN ← tabulateM k fun i => tabulateM k fun ℓ => emitSub f.zeroR (f.tm.nom i (bgIdx ℓ))
  let AN ← tabulateM k fun s => tabulateM k fun i => emitSub f.zeroR (f.tm.nom i (fgIdxA s))
  let BN ← tabulateM k fun s => tabulateM k fun i => emitSub f.zeroR (f.tm.nom i (fgIdxB s))
  let HQ ← emitConst (invPowQ k 3020)
  let HR ← emitMul HQ (f.res.bReg f.r)
  let sr ← Section3.findManyPairsPlacementM k hk tId st.G HR bgN AN BN
  match sr with
  | some (P, out) => do
    let pr ← priceRowsM hk buyer st f (termsP P) C2 (some out.table) out.marks (thQ k .fine)
      (invPowQ k 3050)
    fineTailM hk buyer st lab TR f pr.1 P out.marks pr.2.1 (fun _ => []) none pr.2.2
  | none => pure (.terminalDone (entryC lab st))

/-- **Fine stock** (lines 739–788). -/
def fineM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ) (st : StageState n k)
    (lab : Fin k → Chart n) (TR : Fin k → Fin k → Reg) (f : Front n k) :
    ProgM n (PreOutcome n k) := do
  let C2 ← fineConstM f
  let bPos ← bPosM f
  if (List.finRange k).all bPos then do
    -- The far pairs: a witnessing row and the nominal separation of its two marks.
    let qR ← emitConst (invPowQ k 3000)
    let qb ← tabulateM k fun i => emitMul qR (f.res.bReg i)
    let dab ← tabulateM k fun i => tabulateM k fun s => do
      let d ← emitSub (costA f.res i s) (costB f.res i s)
      emitAbs d f.zeroR
    let wr ← tabulateM k fun s => findFirstM (fun i => emitLe (qb i) (dab i s)) (List.finRange k)
    let nd ← tabulateM k fun s => do
      let d ← emitSub (f.tm.nom ((wr s).getD (lab0 hk)) (fgIdxA s))
        (f.tm.nom ((wr s).getD (lab0 hk)) (fgIdxB s))
      emitAbs d f.zeroR
    let gQ ← emitConst (invPowQ k 3006)
    let gR ← emitMul gQ (f.res.bReg f.r)
    let fail ← findFirstM (fun s => emitLt (nd s) gR) (List.finRange k)
    match fail with
    | some s => fineIntervalM hk buyer st lab TR f C2 ((wr s).getD (lab0 hk)) s
    | none => fineNominalM hk buyer tId st lab TR f C2
  else do
    let pr ← priceRowsM hk buyer st f (termsP (initPlacement k)) C2 none ∅ (thQ k .fine)
      (invPowQ k 3050)
    if anyFailed pr.2.2 then
      capTailM hk buyer st lab TR f pr.1 (some (initPlacement k))
        (fun i => rowWits f.r i (pr.2.2 i).2) fun _ => pure (.terminalDone (entryC lab st))
    else nullSepM st lab f pr.1 (some (initPlacement k)) bPos

/-! ### The stage before financing -/

/-- The ordinary stage up to financing, on the entry state `st` with the entry label charts
`lab`. -/
def stageCoreM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ) (st : StageState n k)
    (lab : Fin k → Chart n) (TR : Fin k → Fin k → Reg) : ProgM n (PreOutcome n k) := do
  let ec ← checkAndSplitNonElementaryM st.bank st.G st.M TR
  match ec with
  | .split plan _ => pure (.split1 plan (entryC lab st))
  | .isElementary => do
    let so ← buildCommonStockM hk buyer st.bank
    match so with
    | .earlySplit piece rest => do
      let plan ← buildEntryMeasuredSplitOnUM buyer piece rest st.G TR
      pure (.split2 plan (entryC lab st))
    | .stockBuilt res => do
      let fr ← frontM hk buyer st TR res
      match fr.1 with
      | none => do
        let plan ← buildEntryMeasuredSplitOnUM buyer fr.2.1
          (restU res (dslot res 0 (lab0 hk)) fr.2.2) st.G TR
        pure (.split2 plan (entryC lab st))
      | some f => match res.caseTag with
        | .identical => identicalM hk buyer st lab TR f
        | .comparable => comparableM hk buyer tId st lab TR f
        | .fine => fineM hk buyer tId st lab TR f

/-- **The ordinary stage up to financing** (Section 4.5), on a state whose labels are charts. -/
def runOrdinaryStagePreFinanceM (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ)
    (st : ChartStageState n k) (TR : Fin k → Fin k → Reg) : ProgM n (PreOutcome n k) :=
  stageCoreM hk buyer tId st.toStageState st.labCh TR

end Driver

/-! ## Infrastructure -/

section Infra

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma grpSet_eq_groupOf (buyer : Fin k ↪ Fin n) : grpSet (⇑buyer) = groupOf buyer := by
  ext x; simp [grpSet, groupOf]

/-! ### Powers of `N⁻¹` in the conventions of the imported files -/

lemma invPow_eq_nInvPow (k a : ℕ) : Stock.invPow k a = nInvPow k a := by
  rw [Stock.invPow_def, nInvPow_def]; rfl

lemma xp_eq_nInvPow (k a : ℕ) : Cases.xp k a = nInvPow k a := by
  rw [Cases.xp_def, nInvPow_def]; rfl

lemma NinvPow_eq_nInvPow (k a : ℕ) : Finance.NinvPow k a = nInvPow k a := by
  rw [Finance.NinvPow_def, nInvPow_def]; rfl

lemma currencyPow_eq (k a : ℕ) : ((Currency.N_slots k : ℝ))⁻¹ ^ a = nInvPow k a := by
  rw [nInvPow_def]; rfl

lemma casesPow_eq (k a : ℕ) : ((Cases.N_slots k : ℝ))⁻¹ ^ a = nInvPow k a := by
  rw [nInvPow_def]; rfl

lemma stockF_eq (k : ℕ) : Stock.F_cap k = nInvPow k 1 := by
  rw [Stock.F_cap_eq, nInvPow_def, pow_one]; rfl

lemma currencyF_eq (k : ℕ) : Currency.F_cap k = nInvPow k 1 := by
  rw [nInvPow_def, pow_one]; unfold Currency.F_cap; rw [one_div]; rfl

lemma invPowQ_cast' (k a : ℕ) : ((invPowQ k a : ℚ) : ℝ) = nInvPow k a := by
  rw [invPowQ_cast, invPow_eq_nInvPow]

lemma FQ_cast' (k : ℕ) : ((FQ k : ℚ) : ℝ) = nInvPow k 1 := by
  rw [FQ_cast, stockF_eq]

/-! ### Concatenations of charts -/

lemma subset_biUnion_list {α : Type*} {f : α → Set ℝ} {L : List α} {a : α} (h : a ∈ L) :
    f a ⊆ ⋃ x ∈ L, f x :=
  Set.subset_iUnion₂ (s := fun x (_ : x ∈ L) => f x) a h

lemma cv_flatten {regs : List ℝ} {B : Finset (Fin n)} :
    ∀ (Cs : List (Chart n)), (∀ C ∈ Cs, ChartValid regs V B C) →
      Cs.Pairwise (fun C D => Disjoint (chartSet regs C) (chartSet regs D)) →
      ChartValid regs V B Cs.flatten
  | [], _, _ => ChartValid.nil
  | C :: Cs, hv, hd => by
    rw [List.flatten_cons]
    rw [List.pairwise_cons] at hd
    refine (hv C List.mem_cons_self).append (cv_flatten Cs (fun D hD => hv D
      (List.mem_cons_of_mem _ hD)) hd.2) ?_
    rw [show chartSet regs Cs.flatten = ⋃ D ∈ Cs, chartSet regs D from ?_]
    · exact Set.disjoint_iUnion₂_right.mpr fun D hD => hd.1 D hD
    · clear hv hd
      induction Cs with
      | nil => simp
      | cons D Ds ih => rw [List.flatten_cons, chartSet_append, ih, biUnion_list_cons]

lemma chartSet_flatten {regs : List ℝ} (Cs : List (Chart n)) :
    chartSet regs Cs.flatten = ⋃ C ∈ Cs, chartSet regs C := by
  induction Cs with
  | nil => simp
  | cons D Ds ih => rw [List.flatten_cons, chartSet_append, ih, biUnion_list_cons]

lemma cv_flatten_parts {regs : List ℝ} {B : Finset (Fin n)} :
    ∀ {Cs : List (Chart n)}, ChartValid regs V B Cs.flatten →
      (∀ C ∈ Cs, ChartValid regs V B C) ∧
        Cs.Pairwise (fun C D => Disjoint (chartSet regs C) (chartSet regs D))
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | C :: Cs, h => by
    rw [List.flatten_cons] at h
    obtain ⟨h₁, h₂, hd, -⟩ := cv_append_parts h
    obtain ⟨ih₁, ih₂⟩ := cv_flatten_parts h₂
    refine ⟨fun D hD => ?_, List.pairwise_cons.mpr ⟨fun D hD => ?_, ih₂⟩⟩
    · rcases List.mem_cons.mp hD with rfl | hD
      · exact h₁
      · exact ih₁ D hD
    · rw [chartSet_flatten] at hd
      exact hd.mono_right (subset_biUnion_list (f := fun D => chartSet regs D) hD)

lemma len_flatten_map_le {α : Type*} (f : α → Chart n) (l : List α) {m : ℕ}
    (h : ∀ a ∈ l, (f a).length ≤ m) : (l.map f).flatten.length ≤ l.length * m := by
  refine (len_flatten_le fun c hc => ?_).trans (by rw [List.length_map])
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  exact h a ha

/-! ### The partition of `U` after the common stock -/

/-- The common stock partitions `U` into `B`, the `N` slots and the leftover, all valid charts
of bounded length, with at most `N + 2` more segments in total than `U` (when `L = |U|`). -/
structure StockParts (regs : List ℝ) (V : Fin n → CakeValuation) (grp : Finset (Fin n))
    (Uset : Set ℝ) (res : StockResult n k) (L : ℕ) : Prop where
  B_valid : ChartValid regs V grp res.bChart
  left_valid : ChartValid regs V grp res.leftover
  slot_valid : ∀ s, ChartValid regs V grp (res.slot s)
  slot_disj : ∀ s t, s ≠ t → Disjoint (chartSet regs (res.slot s)) (chartSet regs (res.slot t))
  B_slot : ∀ s, Disjoint (chartSet regs res.bChart) (chartSet regs (res.slot s))
  left_slot : ∀ s, Disjoint (chartSet regs res.leftover) (chartSet regs (res.slot s))
  B_left : Disjoint (chartSet regs res.bChart) (chartSet regs res.leftover)
  cover : chartSet regs res.bChart ∪ (⋃ s, chartSet regs (res.slot s)) ∪
    chartSet regs res.leftover = Uset
  B_len : res.bChart.length ≤ L + 2
  left_len : res.leftover.length ≤ L
  slot_len : ∀ s, (res.slot s).length ≤ L + 2
  len_sum : res.bChart.length + res.leftover.length + ∑ s, (res.slot s).length ≤
    L + N_slots k + 2

lemma StockParts.mono {regs regs' : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (h : StockParts regs V grp Uset res L) (hp : regs <+: regs') :
    StockParts regs' V grp Uset res L := by
  have hB := h.B_valid.chartSet_of_isPrefix hp
  have hl := h.left_valid.chartSet_of_isPrefix hp
  have hs : ∀ s, chartSet regs' (res.slot s) = chartSet regs (res.slot s) :=
    fun s => (h.slot_valid s).chartSet_of_isPrefix hp
  refine ⟨h.B_valid.of_isPrefix hp, h.left_valid.of_isPrefix hp,
    fun s => (h.slot_valid s).of_isPrefix hp, fun s t hst => ?_, fun s => ?_, fun s => ?_, ?_, ?_,
    h.B_len, h.left_len, h.slot_len, h.len_sum⟩
  · rw [hs, hs]; exact h.slot_disj s t hst
  · rw [hB, hs]; exact h.B_slot s
  · rw [hl, hs]; exact h.left_slot s
  · rw [hB, hl]; exact h.B_left
  · rw [hB, hl]; simp only [hs]; exact h.cover

lemma slot_eq_getElem (res : StockResult n k) (hlen : res.slots.length = N_slots k)
    (s : Fin (N_slots k)) : res.slot s = res.slots[s.val]'(by rw [hlen]; exact s.isLt) := by
  rw [StockResult.slot, List.getD_eq_getElem]

lemma BuiltPost.parts {buyer : Fin k ↪ Fin n} {regs regs' : List ℝ} {U : Chart n}
    {res : StockResult n k} (hbl : BuiltPostLen V buyer regs U res regs') :
    StockParts regs' V (groupOf buyer) (chartSet regs U) res U.length := by
  have hb := hbl.toBuiltPost
  have hv := hb.valid
  have hu := hb.union_eq
  obtain ⟨hv₁, hvL, hd₁, hu₁⟩ := cv_append_parts hv
  obtain ⟨hvB, hvS, hd₂, hu₂⟩ := cv_append_parts hv₁
  obtain ⟨hsv, hspw⟩ := cv_flatten_parts hvS
  have hlen := hb.slots_length
  have hslot : ∀ s : Fin (N_slots k), res.slot s ∈ res.slots := fun s => by
    rw [slot_eq_getElem res hlen]; exact List.getElem_mem _
  have hsub : ∀ s : Fin (N_slots k), chartSet regs' (res.slot s) ⊆ chartSet regs' res.slots.flatten :=
    fun s => by
      rw [chartSet_flatten]
      exact subset_biUnion_list (f := fun D => chartSet regs' D) (hslot s)
  refine ⟨hvB, hvL, fun s => hsv _ (hslot s), fun s t hst => ?_, fun s => hd₂.mono_right (hsub s),
    fun s => (hd₁.symm.mono_right (Set.subset_union_right.trans hu₂.le)).mono_right (hsub s),
    hd₁.symm.mono_right (Set.subset_union_left.trans hu₂.le) |>.symm, ?_, hbl.bChart_len,
    hbl.leftover_len, hbl.slot_len, hbl.len_sum⟩
  · rw [slot_eq_getElem res hlen, slot_eq_getElem res hlen]
    have hne : s.val ≠ t.val := fun h => hst (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact List.pairwise_iff_getElem.mp hspw _ _ _ _ h
    · exact (List.pairwise_iff_getElem.mp hspw _ _ _ _ h).symm
  · rw [← hu, ← hu₁, ← hu₂, chartSet_flatten]
    congr 2
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, hs⟩; exact ⟨_, hslot s, hs⟩
    · rintro ⟨C, hC, hx⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
      refine ⟨⟨i, by rw [← hlen]; exact hi⟩, ?_⟩
      rw [slot_eq_getElem res hlen]; exact hx

/-! ### Concatenations of slots -/

/-- The concatenation of the slots of a list of indices. -/
def slotsOf (res : StockResult n k) (l : List (Fin (N_slots k))) : Chart n :=
  (l.map res.slot).flatten

lemma chartSet_slotsOf {regs : List ℝ} (res : StockResult n k) (l : List (Fin (N_slots k))) :
    chartSet regs (slotsOf res l) = ⋃ s ∈ l, chartSet regs (res.slot s) := by
  rw [slotsOf, chartSet_flatten]
  ext x; simp

lemma slotsOf_valid {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (h : StockParts regs V grp Uset res L)
    {l : List (Fin (N_slots k))} (hl : l.Nodup) : ChartValid regs V grp (slotsOf res l) := by
  refine cv_flatten _ (fun C hC => ?_) ?_
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hC; exact h.slot_valid s
  · rw [List.pairwise_map]
    exact hl.imp fun hst => h.slot_disj _ _ hst

lemma slotsOf_disj {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (h : StockParts regs V grp Uset res L)
    {l l' : List (Fin (N_slots k))} (hll : ∀ s ∈ l, s ∉ l') :
    Disjoint (chartSet regs (slotsOf res l)) (chartSet regs (slotsOf res l')) := by
  rw [chartSet_slotsOf, chartSet_slotsOf]
  exact disjoint_biUnion_list fun s hs t ht => h.slot_disj s t fun e => hll s hs (e ▸ ht)

lemma slotsOf_len {grp : Finset (Fin n)} {regs : List ℝ} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (h : StockParts regs V grp Uset res L)
    (l : List (Fin (N_slots k))) : (slotsOf res l).length ≤ l.length * (L + 2) :=
  len_flatten_map_le _ _ fun s _ => h.slot_len s

lemma B_slotsOf {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (h : StockParts regs V grp Uset res L)
    (l : List (Fin (N_slots k))) :
    Disjoint (chartSet regs res.bChart) (chartSet regs (slotsOf res l)) := by
  rw [chartSet_slotsOf]
  exact Set.disjoint_iUnion₂_right.mpr fun s _ => h.B_slot s

lemma left_slotsOf {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (h : StockParts regs V grp Uset res L)
    (l : List (Fin (N_slots k))) :
    Disjoint (chartSet regs res.leftover) (chartSet regs (slotsOf res l)) := by
  rw [chartSet_slotsOf]
  exact Set.disjoint_iUnion₂_right.mpr fun s _ => h.left_slot s

lemma slotsExcept_eq (res : StockResult n k) (s : Fin (N_slots k)) :
    slotsExcept res s = slotsOf res ((List.finRange (N_slots k)).filter fun t => decide (t ≠ s)) :=
  rfl

/-- **Splitting `U` on a piece of a slot.** If `Tc` and `extra` partition slot `s`, then `Tc` and
`restU res s extra` partition `U`. -/
lemma restU_part {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (h : StockParts regs V grp Uset res L)
    (s : Fin (N_slots k)) {Tc extra : Chart n}
    (hE : ChartValid regs V grp extra) (hd : Disjoint (chartSet regs Tc) (chartSet regs extra))
    (hu : chartSet regs Tc ∪ chartSet regs extra = chartSet regs (res.slot s)) :
    ChartValid regs V grp (restU res s extra) ∧
      Disjoint (chartSet regs Tc) (chartSet regs (restU res s extra)) ∧
      chartSet regs Tc ∪ chartSet regs (restU res s extra) = Uset := by
  set l := (List.finRange (N_slots k)).filter fun t => decide (t ≠ s) with hl
  have hlnd : l.Nodup := (List.nodup_finRange _).filter _
  have hsl : s ∉ l := by simp [hl]
  have hTs : chartSet regs Tc ⊆ chartSet regs (res.slot s) := hu ▸ Set.subset_union_left
  have hEs : chartSet regs extra ⊆ chartSet regs (res.slot s) := hu ▸ Set.subset_union_right
  have hSl : Disjoint (chartSet regs (res.slot s)) (chartSet regs (slotsOf res l)) := by
    rw [chartSet_slotsOf]
    exact Set.disjoint_iUnion₂_right.mpr fun t ht => h.slot_disj s t fun e => hsl (e ▸ ht)
  have hBL := h.B_valid.append h.left_valid h.B_left
  have hSBL : Disjoint (chartSet regs (slotsOf res l)) (chartSet regs (res.bChart ++ res.leftover)) := by
    rw [chartSet_append]
    exact Disjoint.union_right (B_slotsOf h l).symm (left_slotsOf h l).symm
  have hsBL : Disjoint (chartSet regs (res.slot s)) (chartSet regs (res.bChart ++ res.leftover)) := by
    rw [chartSet_append]
    exact Disjoint.union_right (h.B_slot s).symm (h.left_slot s).symm
  have hR := (slotsOf_valid h hlnd).append hBL hSBL
  have hdR : Disjoint (chartSet regs (res.slot s))
      (chartSet regs (slotsOf res l ++ (res.bChart ++ res.leftover))) := by
    rw [chartSet_append]; exact Disjoint.union_right hSl hsBL
  refine ⟨hE.append hR (hdR.mono_left hEs), ?_, ?_⟩
  · rw [restU, slotsExcept_eq, ← hl, chartSet_append]
    exact Disjoint.union_right hd (hdR.mono_left hTs)
  · rw [restU, slotsExcept_eq, ← hl, chartSet_append, chartSet_append, chartSet_append,
      chartSet_slotsOf, ← h.cover]
    ext x
    constructor
    · intro hx
      simp only [Set.mem_union] at hx
      rcases hx with hx | hx | hx | hx | hx
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨s, hTs hx⟩))
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨s, hEs hx⟩))
      · obtain ⟨t, -, hxt⟩ := Set.mem_iUnion₂.mp hx
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, hxt⟩))
      · exact Or.inl (Or.inl hx)
      · exact Or.inr hx
    · intro hx
      simp only [Set.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
      · obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
        by_cases hts : t = s
        · subst hts
          have hx' : x ∈ chartSet regs Tc ∪ chartSet regs extra := hu ▸ hxt
          rcases hx' with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨t, by simp [hl, hts], hxt⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))

lemma restU_len {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (h : StockParts regs V grp Uset res L)
    (s : Fin (N_slots k)) (extra : Chart n) :
    (restU res s extra).length ≤ extra.length + (N_slots k + 2) * (L + 2) := by
  have h1 := slotsOf_len h ((List.finRange (N_slots k)).filter fun t => decide (t ≠ s))
  have h2 : ((List.finRange (N_slots k)).filter fun t => decide (t ≠ s)).length ≤ N_slots k :=
    (List.length_filter_le _ _).trans (by rw [List.length_finRange])
  have h3 := Nat.mul_le_mul_right (L + 2) h2
  have := h.B_len
  have := h.left_len
  rw [restU, slotsExcept_eq, List.length_append, List.length_append, List.length_append]
  nlinarith

/-- The rest of `U` outside slot `s` has as many segments as `extra`, `B`, the leftover and the
other slots together. -/
lemma slotsExcept_len (res : StockResult n k) (s : Fin (N_slots k)) :
    (slotsExcept res s).length + (res.slot s).length = ∑ t, (res.slot t).length := by
  rw [slotsExcept, List.length_flatten, List.map_map, ← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
  congr 1
  rw [← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
  congr 1
  ext t
  simp

/-- **The rest of `U` outside a slot, additively.** Together with slot `s`, the rest of `U` outside
slot `s` has at most `|extra| + L + N + 2` segments. -/
lemma restU_len_sum {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (h : StockParts regs V grp Uset res L)
    (s : Fin (N_slots k)) (extra : Chart n) :
    (restU res s extra).length + (res.slot s).length ≤ extra.length + L + N_slots k + 2 := by
  have h1 := slotsExcept_len res s
  have h2 := h.len_sum
  rw [restU, List.length_append, List.length_append, List.length_append]
  omega

end Infra

/-! ## The layout of the stage -/

section Layout

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- Charts owned by pairwise disjoint regions concatenate to a valid chart. -/
lemma cv_owned {ι : Type*} {regs : List ℝ} {grp : Finset (Fin n)} (region : ι → Set ℝ)
    (hreg : ∀ a b, a ≠ b → Disjoint (region a) (region b)) :
    ∀ {Cs : List (Chart n)} {os : List ι},
      List.Forall₂ (fun C o => ChartValid regs V grp C ∧ chartSet regs C ⊆ region o) Cs os →
      os.Nodup →
      ChartValid regs V grp Cs.flatten ∧
        Cs.Pairwise (fun C D => Disjoint (chartSet regs C) (chartSet regs D)) ∧
        chartSet regs Cs.flatten ⊆ ⋃ o ∈ os, region o
  | _, _, .nil, _ => ⟨ChartValid.nil, .nil, by simp⟩
  | C :: Cs, o :: os, .cons h hs, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ih₁, ih₂, ih₃⟩ := cv_owned region hreg hs hnd.2
    have hro : Disjoint (region o) (⋃ o' ∈ os, region o') :=
      Set.disjoint_iUnion₂_right.mpr fun o' ho' => hreg o o' fun e => hnd.1 (e ▸ ho')
    have hCrest : Disjoint (chartSet regs C) (chartSet regs Cs.flatten) :=
      (hro.mono_left h.2).mono_right ih₃
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun D hD => hCrest.mono_right ?_, ih₂⟩, ?_⟩
    · rw [List.flatten_cons]; exact h.1.append ih₁ hCrest
    · rw [chartSet_flatten]; exact subset_biUnion_list (f := fun D => chartSet regs D) hD
    · rw [List.flatten_cons, chartSet_append, biUnion_list_cons]
      exact Set.union_subset_union h.2 ih₃

/-- The value of a concatenation of pairwise disjoint valid charts. -/
lemma val_flatten {regs : List ℝ} {grp : Finset (Fin n)} {Cs : List (Chart n)}
    (hv : ∀ C ∈ Cs, ChartValid regs V grp C)
    (hd : Cs.Pairwise (fun C D => Disjoint (chartSet regs C) (chartSet regs D)))
    (v : CakeValuation) :
    v.val (chartSet regs Cs.flatten) = (Cs.map fun C => v.val (chartSet regs C)).sum := by
  rw [chartSet_flatten]
  exact val_biUnion_list v (fun C hC => (hv C hC).measurableSet) hd

lemma StockLink.mono {D : StockData k} {res : StockResult n k} {regs regs' : List ℝ}
    (h : StockLink D res regs) (hp : regs <+: regs')
    (hc : ∀ i s, res.costReg i s < regs.length) (hb : ∀ i, res.bReg i < regs.length)
    {grp : Finset (Fin n)} (hB : ChartValid regs V grp res.bChart) :
    StockLink D res regs' := by
  refine ⟨fun i s => ?_, fun i => ?_, h.costs_small, fun i s hs => ?_, fun s => ?_, h.b_small,
    h.case_eq, h.fg_eq, h.park_eq, fun hc => by rw [hB.chartSet_of_isPrefix hp]; exact h.empty_B hc⟩
  · rw [evalReg_of_isPrefix hp (hc i _)]; exact h.c_eq i s
  · rw [evalReg_of_isPrefix hp (hb i)]; exact h.b_eq i
  · rw [evalReg_of_isPrefix hp (hc i s)]; exact h.cost0_small i s hs
  · obtain ⟨j, hj⟩ := h.col_zero s
    exact ⟨j, by rw [evalReg_of_isPrefix hp (hc j s)]; exact hj⟩

lemma park_injective {D : StockData k} {res : StockResult n k} {regs : List ℝ}
    (h : StockLink D res regs) : Function.Injective res.park := by
  intro x y hxy
  rw [h.park_eq, h.park_eq] at hxy
  exact D.layerParking.injective hxy

lemma park_surjective {D : StockData k} {res : StockResult n k} {regs : List ℝ}
    (h : StockLink D res regs) : Function.Surjective res.park := by
  intro s
  obtain ⟨x, hx⟩ := D.layerParking.surjective s
  exact ⟨x, by rw [h.park_eq]; exact hx⟩

lemma fgLOf_eq {D : StockData k} {res : StockResult n k} {regs : List ℝ}
    (h : StockLink D res regs) : fgLOf res = D.fgLayers := by
  unfold fgLOf StockData.fgLayers; rw [h.fg_eq]

lemma fgLOf_le (res : StockResult n k) : fgLOf res ≤ 2 := by
  unfold fgLOf; split_ifs <;> omega

lemma layIdx_val {d : ℕ} (hd : d < 1000) : (layIdx d).val = d := Nat.mod_eq_of_lt hd

/-- The cells of the layout: the leftover, and the slot of each layer and label. -/
def cellR (regs : List ℝ) (res : StockResult n k) : Option (Fin 1000 × Fin k) → Set ℝ
  | none => chartSet regs res.leftover
  | some x => chartSet regs (res.layer x.1 x.2)

lemma cellR_disj {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ} {res : StockResult n k}
    {L : ℕ} (hP : StockParts regs V grp Uset res L) {D : StockData k} {regsL : List ℝ}
    (hl : StockLink D res regsL) :
    ∀ a b, a ≠ b → Disjoint (cellR regs res a) (cellR regs res b)
  | none, none, h => absurd rfl h
  | none, some y, _ => hP.left_slot _
  | some x, none, _ => (hP.left_slot _).symm
  | some x, some y, h => hP.slot_disj _ _ fun e =>
      h (congrArg some (park_injective hl (by simpa [StockResult.layer] using e)))

/-- The owners of the body of label `ℓ`. -/
def bodyOwners (res : StockResult n k) (ℓ : Fin k) : List (Option (Fin 1000 × Fin k)) :=
  (bodyLayers (fgLOf res)).map (fun l => some (l, ℓ)) ++ (if ℓ.val = 0 then [none] else [])

lemma bodyOwners_forall₂ {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (hP : StockParts regs V grp Uset res L) (ℓ : Fin k) :
    List.Forall₂ (fun C o => ChartValid regs V grp C ∧ chartSet regs C ⊆ cellR regs res o)
      (bodyList res ℓ) (bodyOwners res ℓ) := by
  unfold bodyList bodyOwners
  refine List.rel_append ?_ ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun l _ => ⟨hP.slot_valid _, le_rfl⟩
  · split_ifs
    · exact List.Forall₂.cons ⟨hP.left_valid, le_rfl⟩ List.Forall₂.nil
    · exact List.Forall₂.nil

lemma mem_bodyOwners {res : StockResult n k} {ℓ : Fin k} {o : Option (Fin 1000 × Fin k)}
    (h : o ∈ bodyOwners res ℓ) : o = none ∨ ∃ l : Fin 1000, fgLOf res + 2 ≤ l.val ∧ o = some (l, ℓ) := by
  unfold bodyOwners bodyLayers at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨l, by simpa using hl, rfl⟩
  · split_ifs at h
    · exact Or.inl (List.mem_singleton.mp h)
    · exact absurd h List.not_mem_nil

lemma bodyOwners_nodup (res : StockResult n k) (ℓ : Fin k) : (bodyOwners res ℓ).Nodup := by
  unfold bodyOwners
  refine List.Nodup.append ?_ ?_ ?_
  · refine ((List.nodup_finRange _).filter _).map fun a b h => ?_
    simpa using h
  · split_ifs <;> simp
  · intro a ha hb
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp ha
    split_ifs at hb <;> simp at hb

/-- The layer of an owner (the leftover counts as layer `1000`). -/
def ownerLayer : Option (Fin 1000 × Fin k) → ℕ
  | none => 1000
  | some x => x.1.val

lemma ownerLayer_body {res : StockResult n k} {ℓ : Fin k} {o : Option (Fin 1000 × Fin k)}
    (h : o ∈ bodyOwners res ℓ) : fgLOf res + 2 ≤ ownerLayer o := by
  rcases mem_bodyOwners h with rfl | ⟨l, hl, rfl⟩
  · have := fgLOf_le res; simp only [ownerLayer]; omega
  · exact hl

end Layout

/-! ## The label charts -/

section Labels

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The owners of the foreground of label `ℓ` under a placement. -/
def fgOwners (P : Option (Section3.Trials.Placement k)) (ℓ : Fin k) :
    List (Option (Fin 1000 × Fin k)) :=
  match P with
  | none => []
  | some P => [some (layIdx (if P.orient (P.π₁.symm ℓ) then 0 else 1), P.π₁.symm ℓ),
      some (layIdx (if P.orient (P.π₂.symm ℓ) then 1 else 0), P.π₂.symm ℓ)]

/-- The owners of the label chart `labelC res d0 po P ℓ`, where `d0 ℓ` lies in the cell of label
`σ ℓ` of the first dedicated layer. -/
def labelOwners (res : StockResult n k) (σ : Fin k → Fin k)
    (P : Option (Section3.Trials.Placement k)) (ℓ : Fin k) : List (Option (Fin 1000 × Fin k)) :=
  bodyOwners res ℓ ++ [some (layIdx (fgLOf res), σ ℓ), some (layIdx (fgLOf res + 1), ℓ),
    some (layIdx (fgLOf res + 1), Currency.prevL ℓ)] ++ fgOwners P ℓ

/-- The owners of the fixed chart `fixedC res withFg ℓ`. -/
def fixedOwners (res : StockResult n k) (withFg : Bool) (ℓ : Fin k) :
    List (Option (Fin 1000 × Fin k)) :=
  bodyOwners res ℓ ++ [some (layIdx (fgLOf res), ℓ), some (layIdx (fgLOf res + 1), ℓ)] ++
    (if withFg then [some (layIdx 0, ℓ), some (layIdx 1, ℓ)] else [])

lemma ownerLayer_layIdx {d : ℕ} (hd : d < 1000) (j : Fin k) :
    ownerLayer (some (layIdx d, j)) = d := by
  simp only [ownerLayer]; exact layIdx_val hd

lemma fgOwners_layer {P : Option (Section3.Trials.Placement k)} {ℓ : Fin k}
    {o : Option (Fin 1000 × Fin k)} (h : o ∈ fgOwners P ℓ) : ownerLayer o < 2 := by
  cases P with
  | none => exact absurd h List.not_mem_nil
  | some P =>
    simp only [fgOwners, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rw [ownerLayer_layIdx (by split_ifs <;> norm_num)]; split_ifs <;> norm_num
    · rw [ownerLayer_layIdx (by split_ifs <;> norm_num)]; split_ifs <;> norm_num

lemma fgOwners_nodup (P : Option (Section3.Trials.Placement k)) (ℓ : Fin k) :
    (fgOwners P ℓ).Nodup := by
  cases P with
  | none => exact List.nodup_nil
  | some P =>
    simp only [fgOwners, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_false_eq_true]
    intro h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← h2] at h1
    have h1' := congrArg Fin.val h1
    split_ifs at h1' <;> simp [layIdx] at h1'

lemma labelOwners_nodup (hk : 2 ≤ k) (res : StockResult n k) (σ : Fin k → Fin k)
    (P : Option (Section3.Trials.Placement k)) (hP : P.isSome → fgLOf res = 2) (ℓ : Fin k) :
    (labelOwners res σ P ℓ).Nodup := by
  have hfg := fgLOf_le res
  have hprev := Currency.prevL_ne hk ℓ
  unfold labelOwners
  refine List.Nodup.append (List.Nodup.append (bodyOwners_nodup res ℓ) ?_ ?_) (fgOwners_nodup P ℓ) ?_
  · have hne1 : (layIdx (fgLOf res) : Fin 1000) ≠ layIdx (fgLOf res + 1) := fun h => by
      have := congrArg Fin.val h; rw [layIdx_val (by omega), layIdx_val (by omega)] at this; omega
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
        Prod.mk.injEq] at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hne1 h
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
        Prod.mk.injEq] at h
      exact hprev h.2.symm
  · intro a ha hb
    have h1 := ownerLayer_body ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rw [ownerLayer_layIdx (by omega)] at h1 <;> omega
  · intro a ha hb
    have h2 := fgOwners_layer hb
    have hPs : P.isSome := by cases P with
      | none => exact absurd hb List.not_mem_nil
      | some _ => rfl
    have hfg2 := hP hPs
    rcases List.mem_append.mp ha with ha | ha
    · have := ownerLayer_body ha; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> rw [ownerLayer_layIdx (by omega)] at h2 <;> omega

lemma fixedOwners_nodup (res : StockResult n k) (withFg : Bool)
    (hw : withFg = true → fgLOf res = 2) (ℓ : Fin k) : (fixedOwners res withFg ℓ).Nodup := by
  have hfg := fgLOf_le res
  unfold fixedOwners
  refine List.Nodup.append (List.Nodup.append (bodyOwners_nodup res ℓ) ?_ ?_) ?_ ?_
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
      Prod.mk.injEq] at h
    have := congrArg Fin.val h.1; rw [layIdx_val (by omega), layIdx_val (by omega)] at this; omega
  · intro a ha hb
    have h1 := ownerLayer_body ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rw [ownerLayer_layIdx (by omega)] at h1 <;> omega
  · split_ifs
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
        Prod.mk.injEq] at h
      have := congrArg Fin.val h.1; simp [layIdx] at this
    · exact List.nodup_nil
  · intro a ha hb
    split_ifs at hb with hwf
    · have hfg2 := hw hwf
      have h2 : ownerLayer a < 2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> rw [ownerLayer_layIdx (by norm_num)] <;> norm_num
      rcases List.mem_append.mp ha with ha | ha
      · have := ownerLayer_body ha; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rw [ownerLayer_layIdx (by omega)] at h2 <;> omega
    · exact absurd hb List.not_mem_nil

/-- The payment cuts of a placement: what remains of each payment parent and the payment prefix
partition its cell. -/
def PayCuts (regs : List ℝ) (V : Fin n → CakeValuation) (grp : Finset (Fin n))
    (res : StockResult n k) (po : PaymentsOut n k) : Prop :=
  ∀ j, ChartValid regs V grp (po.pay j) ∧ ChartValid regs V grp (po.rest j) ∧
    Disjoint (chartSet regs (po.pay j)) (chartSet regs (po.rest j)) ∧
    chartSet regs (po.pay j) ∪ chartSet regs (po.rest j) = chartSet regs (payC res j)

lemma PayCuts.mono {regs regs' : List ℝ} {grp : Finset (Fin n)} {res : StockResult n k}
    {po : PaymentsOut n k} (h : PayCuts regs V grp res po) (hp : regs <+: regs')
    (hPC : ∀ j, ChartValid regs V grp (payC res j)) : PayCuts regs' V grp res po := by
  intro j
  obtain ⟨h1, h2, h3, h4⟩ := h j
  refine ⟨h1.of_isPrefix hp, h2.of_isPrefix hp, ?_, ?_⟩
  · rw [h1.chartSet_of_isPrefix hp, h2.chartSet_of_isPrefix hp]; exact h3
  · rw [h1.chartSet_of_isPrefix hp, h2.chartSet_of_isPrefix hp, (hPC j).chartSet_of_isPrefix hp]
    exact h4

lemma payC_eq_layer (res : StockResult n k) (j : Fin k) :
    payC res j = res.layer (layIdx (fgLOf res + 1)) j := rfl

lemma labelC_forall₂ {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (hPt : StockParts regs V grp Uset res L)
    {d0 : Fin k → Chart n} {σ : Fin k → Fin k}
    (hd0 : ∀ ℓ, ChartValid regs V grp (d0 ℓ) ∧
      chartSet regs (d0 ℓ) ⊆ chartSet regs (res.layer (layIdx (fgLOf res)) (σ ℓ)))
    {po : PaymentsOut n k} (hpc : PayCuts regs V grp res po)
    (P : Option (Section3.Trials.Placement k)) (ℓ : Fin k) :
    List.Forall₂ (fun C o => ChartValid regs V grp C ∧ chartSet regs C ⊆ cellR regs res o)
      (bodyList res ℓ ++ [d0 ℓ, po.rest ℓ, po.pay (Currency.prevL ℓ)] ++ fgList res P ℓ)
      (labelOwners res σ P ℓ) := by
  unfold labelOwners
  refine List.rel_append (List.rel_append (bodyOwners_forall₂ hPt ℓ) ?_) ?_
  · refine List.Forall₂.cons (hd0 ℓ) (List.Forall₂.cons ⟨(hpc ℓ).2.1, ?_⟩
      (List.Forall₂.cons ⟨(hpc _).1, ?_⟩ List.Forall₂.nil))
    · show chartSet regs (po.rest ℓ) ⊆ chartSet regs (res.layer (layIdx (fgLOf res + 1)) ℓ)
      rw [← payC_eq_layer, ← (hpc ℓ).2.2.2]; exact Set.subset_union_right
    · show chartSet regs (po.pay (Currency.prevL ℓ)) ⊆
        chartSet regs (res.layer (layIdx (fgLOf res + 1)) (Currency.prevL ℓ))
      rw [← payC_eq_layer, ← (hpc _).2.2.2]; exact Set.subset_union_left
  · cases P with
    | none => exact List.Forall₂.nil
    | some P =>
      refine List.Forall₂.cons ⟨?_, ?_⟩ (List.Forall₂.cons ⟨?_, ?_⟩ List.Forall₂.nil)
      · unfold pieceOne fgAC fgBC; split_ifs <;> exact hPt.slot_valid _
      · show chartSet regs (pieceOne res P ℓ) ⊆ chartSet regs (res.layer _ _)
        unfold pieceOne fgAC fgBC; split_ifs <;> exact le_rfl
      · unfold pieceTwo fgAC fgBC; split_ifs <;> exact hPt.slot_valid _
      · show chartSet regs (pieceTwo res P ℓ) ⊆ chartSet regs (res.layer _ _)
        unfold pieceTwo fgAC fgBC; split_ifs <;> exact le_rfl

lemma fixedC_forall₂ {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (hPt : StockParts regs V grp Uset res L) (withFg : Bool)
    (ℓ : Fin k) :
    List.Forall₂ (fun C o => ChartValid regs V grp C ∧ chartSet regs C ⊆ cellR regs res o)
      (bodyList res ℓ ++ [d0C res ℓ, payC res ℓ] ++
        (if withFg then [fgAC res ℓ, fgBC res ℓ] else []))
      (fixedOwners res withFg ℓ) := by
  unfold fixedOwners
  refine List.rel_append (List.rel_append (bodyOwners_forall₂ hPt ℓ) ?_) ?_
  · exact List.Forall₂.cons ⟨hPt.slot_valid _, le_rfl⟩
      (List.Forall₂.cons ⟨hPt.slot_valid _, le_rfl⟩ List.Forall₂.nil)
  · split_ifs
    · exact List.Forall₂.cons ⟨hPt.slot_valid _, le_rfl⟩
        (List.Forall₂.cons ⟨hPt.slot_valid _, le_rfl⟩ List.Forall₂.nil)
    · exact List.Forall₂.nil

/-- Every cell is inside `U` and disjoint from `B`. -/
lemma cellR_sub {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ} {res : StockResult n k}
    {L : ℕ} (hPt : StockParts regs V grp Uset res L) :
    ∀ o, cellR regs res o ⊆ Uset ∧ Disjoint (chartSet regs res.bChart) (cellR regs res o)
  | none => ⟨by rw [← hPt.cover]; exact Set.subset_union_right, hPt.B_left⟩
  | some x => ⟨by
      rw [← hPt.cover]
      exact Set.subset_union_left.trans' (Set.subset_union_right.trans'
        (Set.subset_iUnion (fun s => chartSet regs (res.slot s)) _)), hPt.B_slot _⟩

lemma owned_sub {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ} {res : StockResult n k}
    {L : ℕ} (hPt : StockParts regs V grp Uset res L) {X : Set ℝ} {os : List (Option (Fin 1000 × Fin k))}
    (hX : X ⊆ ⋃ o ∈ os, cellR regs res o) :
    X ⊆ Uset ∧ Disjoint (chartSet regs res.bChart) X := by
  refine ⟨hX.trans (Set.iUnion₂_subset fun o _ => (cellR_sub hPt o).1), ?_⟩
  exact (Set.disjoint_iUnion₂_right.mpr fun o _ => (cellR_sub hPt o).2).mono_right hX

/-- **The label charts.** Each label chart is valid, its pieces are pairwise disjoint, and it
lies in `U` outside `B`. -/
theorem labelC_facts (hk : 2 ≤ k) {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (hPt : StockParts regs V grp Uset res L) {D : StockData k}
    {regsL : List ℝ} (hl : StockLink D res regsL) {d0 : Fin k → Chart n} {σ : Fin k → Fin k}
    (hd0 : ∀ ℓ, ChartValid regs V grp (d0 ℓ) ∧
      chartSet regs (d0 ℓ) ⊆ chartSet regs (res.layer (layIdx (fgLOf res)) (σ ℓ)))
    {po : PaymentsOut n k} (hpc : PayCuts regs V grp res po)
    (P : Option (Section3.Trials.Placement k)) (hP : P.isSome → fgLOf res = 2) (ℓ : Fin k) :
    ChartValid regs V grp (labelC res d0 po P ℓ) ∧
      (bodyList res ℓ ++ [d0 ℓ, po.rest ℓ, po.pay (Currency.prevL ℓ)] ++ fgList res P ℓ).Pairwise
        (fun C D => Disjoint (chartSet regs C) (chartSet regs D)) ∧
      chartSet regs (labelC res d0 po P ℓ) ⊆ Uset ∧
      Disjoint (chartSet regs res.bChart) (chartSet regs (labelC res d0 po P ℓ)) := by
  obtain ⟨h1, h2, h3⟩ := cv_owned (cellR regs res) (cellR_disj hPt hl)
    (labelC_forall₂ hPt hd0 hpc P ℓ) (labelOwners_nodup hk res σ P hP ℓ)
  exact ⟨h1, h2, owned_sub hPt h3⟩

theorem fixedC_facts {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (hPt : StockParts regs V grp Uset res L) {D : StockData k}
    {regsL : List ℝ} (hl : StockLink D res regsL) (withFg : Bool)
    (hw : withFg = true → fgLOf res = 2) (ℓ : Fin k) :
    ChartValid regs V grp (fixedC res withFg ℓ) ∧
      (bodyList res ℓ ++ [d0C res ℓ, payC res ℓ] ++
        (if withFg then [fgAC res ℓ, fgBC res ℓ] else [])).Pairwise
        (fun C D => Disjoint (chartSet regs C) (chartSet regs D)) ∧
      chartSet regs (fixedC res withFg ℓ) ⊆ Uset := by
  obtain ⟨h1, h2, h3⟩ := cv_owned (cellR regs res) (cellR_disj hPt hl)
    (fixedC_forall₂ hPt withFg ℓ) (fixedOwners_nodup res withFg hw ℓ)
  exact ⟨h1, h2, (owned_sub hPt h3).1⟩

/-! ### Values of the label charts -/

/-- The value of the body of a label. -/
noncomputable def bodyVal (regs : List ℝ) (v : CakeValuation) (res : StockResult n k)
    (ℓ : Fin k) : ℝ :=
  ((bodyList res ℓ).map fun C => v.val (chartSet regs C)).sum

lemma val_labelC {regs : List ℝ} {grp : Finset (Fin n)} {res : StockResult n k}
    {d0 : Fin k → Chart n} {po : PaymentsOut n k} {P : Option (Section3.Trials.Placement k)}
    {ℓ : Fin k}
    (hv : ∀ C ∈ bodyList res ℓ ++ [d0 ℓ, po.rest ℓ, po.pay (Currency.prevL ℓ)] ++ fgList res P ℓ,
      ChartValid regs V grp C)
    (hd : (bodyList res ℓ ++ [d0 ℓ, po.rest ℓ, po.pay (Currency.prevL ℓ)] ++ fgList res P ℓ).Pairwise
      (fun C D => Disjoint (chartSet regs C) (chartSet regs D))) (v : CakeValuation) :
    v.val (chartSet regs (labelC res d0 po P ℓ)) = bodyVal regs v res ℓ + v.val (chartSet regs (d0 ℓ)) +
      v.val (chartSet regs (po.rest ℓ)) + v.val (chartSet regs (po.pay (Currency.prevL ℓ))) +
      ((fgList res P ℓ).map fun C => v.val (chartSet regs C)).sum := by
  rw [labelC, val_flatten hv hd v, List.map_append, List.map_append, List.sum_append,
    List.sum_append, bodyVal]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

lemma val_fixedC {regs : List ℝ} {grp : Finset (Fin n)} {res : StockResult n k} {withFg : Bool}
    {ℓ : Fin k}
    (hv : ∀ C ∈ bodyList res ℓ ++ [d0C res ℓ, payC res ℓ] ++
      (if withFg then [fgAC res ℓ, fgBC res ℓ] else []), ChartValid regs V grp C)
    (hd : (bodyList res ℓ ++ [d0C res ℓ, payC res ℓ] ++
      (if withFg then [fgAC res ℓ, fgBC res ℓ] else [])).Pairwise
        (fun C D => Disjoint (chartSet regs C) (chartSet regs D))) (v : CakeValuation) :
    v.val (chartSet regs (fixedC res withFg ℓ)) = bodyVal regs v res ℓ +
      v.val (chartSet regs (d0C res ℓ)) + v.val (chartSet regs (payC res ℓ)) +
      (if withFg then v.val (chartSet regs (fgAC res ℓ)) + v.val (chartSet regs (fgBC res ℓ))
        else 0) := by
  rw [fixedC, val_flatten hv hd v, List.map_append, List.map_append, List.sum_append,
    List.sum_append, bodyVal]
  split_ifs <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> ring

/-- The value of the bundle of a label of a stage state, as the entry value plus the label chart. -/
lemma val_stateOf_bundle {regs : List ℝ} {grp : Finset (Fin n)} {st : StageState n k}
    {bank : Chart n} {Lc : Fin k → Chart n} {M : Equiv.Perm (Fin k)} {j : Fin k}
    (hLc : ChartValid regs V grp (Lc j))
    (hdisj : Disjoint (evalBundle regs (st.bundles j)) (chartSet regs (Lc j))) (v : CakeValuation) :
    v.val (evalBundle regs ((stateOf st bank Lc M).bundles j)) =
      v.val (evalBundle regs (st.bundles j)) + v.val (chartSet regs (Lc j)) := by
  show v.val (evalBundle regs (st.bundles j ++ chartSegs (Lc j))) = _
  rw [evalBundle_append, evalBundle_chartSegs, v.val_union_disjoint hdisj hLc.measurableSet]

end Labels

/-! ## Specifications of the small programs -/

section Small

variable {k : ℕ} {V : Fin n → CakeValuation}

theorem addValM_spec {regs : List ℝ} {grp : Finset (Fin n)} {C : Chart n}
    (hC : ChartValid regs V grp C) {b : Fin n} (hb : b ∈ grp) {uR tr : Reg} {u t : ℝ}
    (hu : RegHolds regs uR u) (hu0 : u ≠ 0) (ht : RegHolds regs tr t) :
    ProgSpec (addValM C b uR tr) V regs 0 (C.length + 3) fun out regs' =>
      RegHolds regs' out (t + (V b).val (chartSet regs C) / u) := by
  unfold addValM
  refine ProgSpec.bind_sub (totalChartValM_spec hC hb) le_rfl (by omega)
    fun raw regs₁ hp₁ ⟨hr, hrv⟩ => ?_
  have hu₁ := hu.mono hp₁
  refine ProgSpec.bind_sub (emitDiv_spec hr hu₁.1 (by rw [hu₁.2]; exact hu0)) le_rfl (by omega)
    fun d regs₂ hp₂ ⟨hd, hdv⟩ => ?_
  have ht₂ := (ht.mono hp₁).mono hp₂
  refine (emitAdd_spec ht₂.1 hd).mono le_rfl (by omega) fun out regs₃ _ ⟨ho, hov⟩ => ⟨ho, ?_⟩
  rw [hov, ht₂.2, hdv, hrv, hu₁.2]

theorem foldMaxM_spec {regs : List ℝ} (init : Reg) (hinit : init < regs.length) :
    ∀ (rs : List Reg), (∀ r ∈ rs, r < regs.length) →
      ProgSpec (foldMaxM init rs) V regs 0 rs.length fun out regs' =>
        RegHolds regs' out ((rs.map (evalReg regs)).foldl max (evalReg regs init))
  | [], _ => ProgSpec.pure_le ⟨hinit, rfl⟩
  | r :: rs, hrs => by
    unfold foldMaxM
    rw [List.foldlM_cons]
    refine ProgSpec.bind_sub (emitMax_spec hinit (hrs r List.mem_cons_self)) le_rfl
      (by simp) fun m regs₁ hp₁ ⟨hm, hmv⟩ => ?_
    have hrs₁ : ∀ r' ∈ rs, r' < regs₁.length :=
      fun r' hr' => lt_length_of_isPrefix hp₁ (hrs r' (List.mem_cons_of_mem _ hr'))
    have h := foldMaxM_spec (regs := regs₁) m hm rs hrs₁
    unfold foldMaxM at h
    refine h.mono le_rfl (by simp) fun out regs' _ hout => ⟨hout.1, ?_⟩
    rw [hout.2, hmv, List.map_cons, List.foldl_cons]
    congr 1
    exact List.map_congr_left fun r' hr' =>
      evalReg_of_isPrefix hp₁ (hrs r' (List.mem_cons_of_mem _ hr'))

lemma foldl_max_ge_init (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

lemma le_foldl_max {l : List ℝ} {x : ℝ} (hx : x ∈ l) (a : ℝ) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact absurd hx List.not_mem_nil
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right a x).trans (foldl_max_ge_init _ _)
    · exact ih hx _

lemma foldl_max_mem (l : List ℝ) (a : ℝ) : l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    rcases ih (max a y) with h | h
    · rw [List.foldl_cons, h]
      rcases max_choice a y with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by rw [h']; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem debitM_spec {regs : List ℝ} {C x zeroR : Reg} (hC : C < regs.length)
    (hx : x < regs.length) (hz : RegHolds regs zeroR 0) :
    ProgSpec (debitM C x zeroR) V regs 0 2 fun out regs' =>
      RegHolds regs' out (max (evalReg regs C - evalReg regs x) 0) := by
  unfold debitM
  refine ProgSpec.bind_sub (emitSub_spec hC hx) le_rfl (by omega)
    fun d regs₁ hp₁ ⟨hd, hdv⟩ => ?_
  have hz₁ := hz.mono hp₁
  refine (emitMax_spec hd hz₁.1).mono le_rfl (by omega) fun out regs₂ hp₂ ⟨ho, hov⟩ =>
    ⟨ho, by rw [hov, hdv, hz₁.2]⟩

theorem subSumM_spec {α : Type} {regs : List ℝ} (f : α → Reg) :
    ∀ (l : List α) (init : Reg), init < regs.length → (∀ a ∈ l, f a < regs.length) →
      ProgSpec (subSumM f init l) V regs 0 l.length fun out regs' =>
        RegHolds regs' out (evalReg regs init - (l.map fun a => evalReg regs (f a)).sum)
  | [], init, hi, _ => ProgSpec.pure_le ⟨hi, by simp⟩
  | a :: l, init, hi, hl => by
    unfold subSumM
    rw [List.foldlM_cons]
    refine ProgSpec.bind_sub (emitSub_spec hi (hl a List.mem_cons_self)) le_rfl (by simp)
      fun m regs₁ hp₁ ⟨hm, hmv⟩ => ?_
    have hl₁ : ∀ b ∈ l, f b < regs₁.length :=
      fun b hb => lt_length_of_isPrefix hp₁ (hl b (List.mem_cons_of_mem _ hb))
    have h := subSumM_spec (regs := regs₁) f l m hm hl₁
    unfold subSumM at h
    refine h.mono le_rfl (by simp) fun out regs' _ hout => ⟨hout.1, ?_⟩
    rw [hout.2, hmv, List.map_cons, List.sum_cons]
    have : (l.map fun b => evalReg regs₁ (f b)) = l.map fun b => evalReg regs (f b) :=
      List.map_congr_left fun b hb => evalReg_of_isPrefix hp₁ (hl b (List.mem_cons_of_mem _ hb))
    rw [this]; ring

/-- The value of an edge in the row test. -/
noncomputable def edgeVal (regs : List ℝ) (marks : Finset (Fin k × Fin k)) (aR : Reg)
    (bR : Fin k → Reg) (gapR : Fin k → Fin k → Reg) (i j : Fin k) : ℝ :=
  (if (i, j) ∈ marks then evalReg regs aR * evalReg regs (bR i) else 0) - evalReg regs (gapR i j)

theorem edgeValM_spec {regs : List ℝ} (marks : Finset (Fin k × Fin k)) {aR zeroR : Reg}
    {bR : Fin k → Reg} {gapR : Fin k → Fin k → Reg} (ha : aR < regs.length)
    (hz : RegHolds regs zeroR 0) (hb : ∀ i, bR i < regs.length)
    (hg : ∀ i j, gapR i j < regs.length) (i j : Fin k) :
    ProgSpec (edgeValM marks aR zeroR bR gapR i j) V regs 0 2 fun out regs' =>
      RegHolds regs' out (edgeVal regs marks aR bR gapR i j) := by
  unfold edgeValM edgeVal
  by_cases hm : (i, j) ∈ marks
  · rw [ite_eq_left hm]
    simp only [hm, ite_true]
    refine ProgSpec.bind_sub (emitMul_spec ha (hb i)) le_rfl (by omega)
      fun ab regs₁ hp₁ ⟨hab, habv⟩ => ?_
    refine (emitSub_spec hab (lt_length_of_isPrefix hp₁ (hg i j))).mono le_rfl (by omega)
      fun out regs₂ _ ⟨ho, hov⟩ => ⟨ho, by rw [hov, habv, evalReg_of_isPrefix hp₁ (hg i j)]⟩
  · rw [ite_eq_right hm]
    simp only [hm, ite_false]
    refine (emitSub_spec hz.1 (hg i j)).mono le_rfl (by omega)
      fun out regs₂ _ ⟨ho, hov⟩ => ⟨ho, by rw [hov, hz.2]⟩

theorem bestM_spec {regs : List ℝ} :
    ∀ (l : List (Fin k × Reg)) (acc : Fin k × Reg), acc.2 < regs.length →
      (∀ e ∈ l, e.2 < regs.length) →
      ProgSpec (bestM l acc) V regs 0 l.length fun out regs' => regs' = regs ∧
        (out = acc ∨ out ∈ l) ∧ evalReg regs acc.2 ≤ evalReg regs out.2 ∧
        ∀ e ∈ l, evalReg regs e.2 ≤ evalReg regs out.2
  | [], acc, ha, _ => ProgSpec.pure_le ⟨rfl, Or.inl rfl, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | e :: l, acc, ha, hl => by
    unfold bestM
    refine ProgSpec.bind_sub (emitLt_spec ha (hl e List.mem_cons_self)) le_rfl (by simp)
      fun lt regs₁ _ ⟨hr₁, hlt, hge⟩ => ?_
    subst regs₁
    have hacc' : (if lt = true then e else acc).2 < regs.length := by
      split_ifs; exacts [hl e List.mem_cons_self, ha]
    refine (bestM_spec l _ hacc' fun e' he' => hl e' (List.mem_cons_of_mem _ he')).mono le_rfl
      (by simp) fun out regs' _ ⟨hr', hmem, hge', hall⟩ => ⟨hr', ?_, ?_, ?_⟩
    · rcases hmem with h | h
      · split_ifs at h
        · exact Or.inr (h ▸ List.mem_cons_self)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · split_ifs at hge' with hc
      · exact (le_of_lt (hlt.mp hc)).trans hge'
      · exact hge'
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · split_ifs at hge' with hc
        · exact hge'
        · exact (hge.mp (by simpa using hc)).trans hge'
      · exact hall e' he'

lemma mem_openList {G : Finset (Fin k × Fin k)} {i j : Fin k} :
    j ∈ openList G i ↔ (i, j) ∈ G := by
  simp [openList]

theorem rowTestM_spec {regs : List ℝ} (G : Finset (Fin k × Fin k)) (marks : Finset (Fin k × Fin k))
    {aR zeroR : Reg} {bR : Fin k → Reg} {gapR : Fin k → Fin k → Reg} (M : Equiv.Perm (Fin k))
    {thR : Reg} (i : Fin k) (ha : aR < regs.length) (hz : RegHolds regs zeroR 0)
    (hb : ∀ i, bR i < regs.length) (hg : ∀ i j, gapR i j < regs.length)
    (hth : thR < regs.length) :
    ProgSpec (rowTestM G marks aR zeroR bR gapR M thR i) V regs 0 (2 * k + 3 + k) fun out regs' =>
      (out.1 = M i ∨ (i, out.1) ∈ G) ∧
      RegHolds regs' out.2.1 (edgeVal regs marks aR bR gapR i out.1) ∧
      edgeVal regs marks aR bR gapR i (M i) ≤ edgeVal regs marks aR bR gapR i out.1 ∧
      (∀ j, (i, j) ∈ G → edgeVal regs marks aR bR gapR i j ≤
        edgeVal regs marks aR bR gapR i out.1) ∧
      (out.2.2 = true ↔ evalReg regs thR < edgeVal regs marks aR bR gapR i out.1) := by
  have hlenO : (openList G i).length ≤ k :=
    (List.length_filter_le _ _).trans (by rw [List.length_finRange])
  unfold rowTestM
  refine ProgSpec.bind_sub (edgeValM_spec marks ha hz hb hg i (M i)) le_rfl (by omega)
    fun m regs₁ hp₁ hm => ?_
  refine ProgSpec.bind_sub (ProgSpec.mapM_pointwise (l := openList G i)
      (fun idx (b : Fin k × Reg) regs' => ∀ h : idx < (openList G i).length,
        b.1 = (openList G i)[idx] ∧ RegHolds regs' b.2 (edgeVal regs marks aR bR gapR i b.1)) 0 2
      (fun _ _ _ _ hp hb' h => ⟨(hb' h).1, (hb' h).2.mono hp⟩) fun idx hidx regsCur hp => ?_)
    (Nat.zero_le _) (by omega) fun vals regs₂ hp₂ ⟨hvlen, hvals⟩ => ?_
  · have hpc := hp₁.trans hp
    refine ProgSpec.bind_sub (edgeValM_spec marks (lt_length_of_isPrefix hpc ha) (hz.mono hpc)
      (fun i => lt_length_of_isPrefix hpc (hb i)) (fun i j => lt_length_of_isPrefix hpc (hg i j))
      i (openList G i)[idx]) le_rfl le_rfl fun v regs' _ hv => ProgSpec.pure_le fun _ => ⟨rfl, ?_⟩
    have heq : edgeVal regsCur marks aR bR gapR i (openList G i)[idx] =
        edgeVal regs marks aR bR gapR i (openList G i)[idx] := by
      unfold edgeVal
      rw [evalReg_of_isPrefix hpc ha, evalReg_of_isPrefix hpc (hb i),
        evalReg_of_isPrefix hpc (hg i _)]
    rw [← heq]; exact hv
  have hm₂ := hm.mono hp₂
  have hvals' : ∀ e ∈ vals, (i, e.1) ∈ G ∧
      RegHolds regs₂ e.2 (edgeVal regs marks aR bR gapR i e.1) := by
    intro e he
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
    obtain ⟨h1, h2⟩ := hvals idx hidx (hvlen ▸ hidx)
    refine ⟨?_, h2⟩
    rw [h1]
    exact mem_openList.mp (List.getElem_mem _)
  have hcover : ∀ j, (i, j) ∈ G → ∃ e ∈ vals, e.1 = j := by
    intro j hj
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (mem_openList.mpr hj)
    exact ⟨vals[idx]'(hvlen ▸ hidx), List.getElem_mem _, by rw [(hvals idx _ hidx).1, hget]⟩
  refine ProgSpec.bind_sub (bestM_spec vals (M i, m) hm₂.1 fun e he => (hvals' e he).2.1)
    (Nat.zero_le _) (by rw [hvlen]; omega) fun best regs₃ _ ⟨hr₃, hmem, hge, hall⟩ => ?_
  subst regs₃
  have hbest : RegHolds regs₂ best.2 (edgeVal regs marks aR bR gapR i best.1) := by
    rcases hmem with h | h
    · rw [h]; exact hm₂
    · exact (hvals' best h).2
  refine ProgSpec.bind_sub (emitLt_spec (lt_length_of_isPrefix (hp₁.trans hp₂) hth) hbest.1)
    (Nat.zero_le _) (by omega) fun trig regs₄ _ ⟨hr₄, ht, _⟩ => ProgSpec.pure_le ?_
  subst regs₄
  refine ⟨?_, hbest, ?_, fun j hj => ?_, ?_⟩
  · rcases hmem with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (hvals' best h).1
  · rw [← hm₂.2, ← hbest.2]; exact hge
  · obtain ⟨e, he, rfl⟩ := hcover j hj
    rw [← (hvals' e he).2.2, ← hbest.2]; exact hall e he
  · show trig = true ↔ _
    rw [ht, evalReg_of_isPrefix (hp₁.trans hp₂) hth, hbest.2]

theorem argminM_spec {regs : List ℝ} :
    ∀ (l : List (Fin k × Reg)) (acc : Fin k × Reg), acc.2 < regs.length →
      (∀ e ∈ l, e.2 < regs.length) →
      ProgSpec (argminM l acc) V regs 0 l.length fun out regs' => regs' = regs ∧
        (out = acc ∨ out ∈ l) ∧ evalReg regs out.2 ≤ evalReg regs acc.2 ∧
        ∀ e ∈ l, evalReg regs out.2 ≤ evalReg regs e.2
  | [], acc, ha, _ => ProgSpec.pure_le ⟨rfl, Or.inl rfl, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | e :: l, acc, ha, hl => by
    unfold argminM
    refine ProgSpec.bind_sub (emitLt_spec (hl e List.mem_cons_self) ha) le_rfl (by simp)
      fun lt regs₁ _ ⟨hr₁, hlt, hge⟩ => ?_
    subst regs₁
    have hacc' : (if lt = true then e else acc).2 < regs.length := by
      split_ifs; exacts [hl e List.mem_cons_self, ha]
    refine (argminM_spec l _ hacc' fun e' he' => hl e' (List.mem_cons_of_mem _ he')).mono le_rfl
      (by simp) fun out regs' _ ⟨hr', hmem, hge', hall⟩ => ⟨hr', ?_, ?_, ?_⟩
    · rcases hmem with h | h
      · split_ifs at h
        · exact Or.inr (h ▸ List.mem_cons_self)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · split_ifs at hge' with hc
      · exact hge'.trans (le_of_lt (hlt.mp hc))
      · exact hge'
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · split_ifs at hge' with hc
        · exact hge'
        · exact hge'.trans (hge.mp (by simpa using hc))
      · exact hall e' he'

end Small

section Isolate

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- **Isolating an interval of a chart.** With two splits that read at most `2 |B|` new values,
the interval `[lo, hi)` becomes a chart `X`, and the rest of `C` a chart `R`. If the interval is
empty, the program says so. -/
theorem isolateIntervalM_spec {regs : List ℝ} {grp : Finset (Fin n)} {C : Chart n}
    (hC : ChartValid regs V grp C) {lo hi : ChartPos} (hI : IntervalValid regs C lo hi) :
    ProgSpec (isolateIntervalM C grp lo hi) V regs (2 * grp.card) (1 + 2 * (2 * grp.card + 10))
      fun o regs' => (o = none → intervalSet regs C lo hi = ∅) ∧
        ∀ X R, o = some (X, R) → ChartValid regs' V grp X ∧ ChartValid regs' V grp R ∧
          Disjoint (chartSet regs' X) (chartSet regs' R) ∧
          chartSet regs' X ∪ chartSet regs' R = chartSet regs C ∧
          chartSet regs' X = intervalSet regs C lo hi ∧ X.length + R.length ≤ C.length + 2 := by
  obtain ⟨hlo, hhi, hord⟩ := hI
  unfold isolateIntervalM
  refine ProgSpec.bind_sub (cmpChartPosM_spec hhi.2.1 hlo.2.1) (Nat.zero_le _) (by omega)
    fun ge regs₀ _ ⟨hr₀, ht, hf⟩ => ?_
  subst regs₀
  refine ProgSpec.ite' (fun hge => ProgSpec.pure_le ⟨fun _ => ?_, (fun X R h => by cases h)⟩)
    (fun hge => ?_)
  · rw [intervalSet, Set.sdiff_eq_empty]
    exact hC.prefixSet_mono hhi (ht.mp hge)
  have hst : StrictBefore regs lo hi := hf.mp (by simpa using hge)
  refine ProgSpec.bind_sub (splitChartAtPosM_spec hC hhi) (by omega) (by omega)
    fun s₁ regs₁ hp₁ hs₁ => ?_
  obtain ⟨hlo₁, hpre₁⟩ := hs₁.agree lo hlo hst
  refine ProgSpec.bind_sub (splitChartAtPosM_spec hs₁.left_valid hlo₁) (by omega) (by omega)
    fun s₂ regs₂ hp₂ hs₂ => ProgSpec.pure_le ⟨(fun h => by cases h), fun X R h => ?_⟩
  cases h
  have hR₁ := hs₁.right_valid.of_isPrefix hp₂
  have h21 : chartSet regs₂ s₂.1 ⊆ chartSet regs₁ s₁.1 := hs₂.union_eq ▸ Set.subset_union_left
  have h22 : chartSet regs₂ s₂.2 ⊆ chartSet regs₁ s₁.1 := hs₂.union_eq ▸ Set.subset_union_right
  have hs12 : chartSet regs₂ s₁.2 = chartSet regs₁ s₁.2 := hs₁.right_valid.chartSet_of_isPrefix hp₂
  refine ⟨hs₂.right_valid, hs₂.left_valid.append hR₁ ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs12]; exact hs₁.disjoint.mono_left h21
  · rw [chartSet_append, hs12]
    exact Disjoint.union_right hs₂.disjoint.symm (hs₁.disjoint.mono_left h22)
  · rw [chartSet_append, hs12, ← Set.union_assoc, Set.union_comm (chartSet regs₂ s₂.2),
      hs₂.union_eq, hs₁.union_eq]
  · rw [intervalSet, ← hs₁.left_eq, ← hpre₁, ← hs₂.left_eq, ← hs₂.union_eq,
      Set.union_sdiff_left, sdiff_eq_left.mpr hs₂.disjoint.symm]
  · have := hs₁.length_le; have := hs₂.length_le
    show s₂.2.length + (s₂.1 ++ s₁.2).length ≤ C.length + 2
    rw [List.length_append]; omega

lemma findChart_some {f : Fin k → Chart n} {C : Chart n} {j : Fin k} (h : findChart f C = some j) :
    C = f j := by
  have := List.find?_some h
  simpa using this

lemma findChart_none {f : Fin k → Chart n} {C : Chart n} (h : findChart f C = none) (j : Fin k) :
    C ≠ f j := by
  rw [findChart, List.find?_eq_none] at h
  simpa using h j (List.mem_finRange j)

end Isolate

/-! ## The witness cap, with the provenance of a split -/

section Cap

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- What `capM` establishes. A split is on a far piece that comes from a recorded witness of its
row, or, after the backups were cut, from a payment prefix, a backup prefix or a spare prefix,
and then every backup cut is recorded. Otherwise the caps pass (`CapOkPost`), and the new
witness of every row pairs a payment or backup prefix with the spare prefix of the same reference
length. -/
def CapRes.Post (regs : List ℝ) (V : Fin n → CakeValuation) (B : Finset (Fin n))
    (CT CS : Chart n) (bOf : Fin k → Fin n) (r : Fin k) (u : Fin k → ℝ)
    (W : Fin k → List (WitRec n)) (y : Fin k → ℝ) (pay BC : Fin k → Chart n) :
    CapRes n k → List ℝ → Prop
  | .split i p bk, regs' => WitnessSplitPost regs' V B CT CS bOf r u i p ∧
      ((∃ w ∈ W i, p = w.p₁ ∨ p = w.p₂) ∨
        ((∀ j, PrefixCut regs V B (BC j) (bk j).1 (bk j).2 regs') ∧
          ∃ j, p = .chart (pay j) ∨ p = .chart (bk j).1 ∨ ∃ pos, p = .spare (startPos CS) pos))
  | .ok res, regs' => CapOkPost regs V B CT CS bOf r u W y pay BC res regs' ∧
      ∀ i, ∃ j, ((res.newWit i).p₁ = .chart (pay j) ∨
        (res.newWit i).p₁ = .chart (res.backup j)) ∧
        (res.newWit i).p₂ = .spare (startPos CS) (res.spareMark j)

theorem offendingM_spec' {regs : List ℝ} {B : Finset (Fin n)} {CT CS : Chart n}
    (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS) {bOf : Fin k → Fin n} {r : Fin k} {u : Fin k → ℝ} {i : Fin k} {capR' halfR zeroR : Reg}
    (hcap : RegHolds regs capR' (capR k)) (hhalf : RegHolds regs halfR (capR k / 2))
    (hz : RegHolds regs zeroR 0) {ds : List (WitRec n × Reg)}
    (hok : ∀ d ∈ ds, WitOK regs V B CT CS bOf r u i d.1)
    (hds : ∀ d ∈ ds, RegHolds regs d.2 (d.1.toW regs).disc) :
    ProgSpec (offendingM capR' halfR zeroR ds) V regs 0 (ds.length + 4) fun o regs' =>
      regs <+: regs' ∧ ((∃ d ∈ ds, capR k < (d.1.toW regs).disc) → ∃ p, o = some p ∧
        WitnessSplitPost regs' V B CT CS bOf r u i p ∧ ∃ d ∈ ds, p = d.1.p₁ ∨ p = d.1.p₂) := by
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


theorem capM_spec (hk : 2 ≤ k) {regs : List ℝ} {B : Finset (Fin n)}
    {CT CS : Chart n} (hCT : ChartValid regs V B CT) (hCS : ChartValid regs V B CS)
    (hneS : CS ≠ []) {bOf : Fin k → Fin n} (hB : ∀ j, bOf j ∈ B) (hBk : B.card ≤ k) {r : Fin k}
    {uR : Fin k → Reg} {u : Fin k → ℝ} (hu : ∀ j, RegHolds regs (uR j) (u j))
    (hu0 : ∀ j, 0 < u j) {W : Fin k → List (WitRec n)}
    (hW : ∀ i, ∀ w ∈ W i, WitOK regs V B CT CS bOf r u i w) {nW : ℕ}
    (hnW : ∀ i, (W i).length ≤ nW) {yR : Fin k → Reg} {y : Fin k → ℝ}
    (hy : ∀ j, RegHolds regs (yR j) (y j)) (hy0 : ∀ j, 0 ≤ y j) {pay : Fin k → Chart n}
    (hpay : ∀ j, ChartValid regs V B (pay j))
    (hpayref : ∀ j, (V (bOf r)).val (chartSet regs (pay j)) = y j * u r)
    {payN : Fin k → Fin k → Reg}
    (hpayN : ∀ i j, RegHolds regs (payN i j) ((V (bOf i)).val (chartSet regs (pay j)) / u i))
    {BC : Fin k → Chart n} (hBC : ∀ j, ChartValid regs V B (BC j)) (hBCne : ∀ j, BC j ≠ [])
    (hBCfit : ∀ j, y j * u r ≤ (V (bOf r)).val (chartSet regs (BC j)))
    (hSfit : ∀ j, y j * u r ≤ (V (bOf r)).val (chartSet regs CS)) {mB mS : ℕ}
    (hmB : ∀ j, (BC j).length ≤ mB) (hmS : CS.length ≤ mS) :
    ProgSpec (capM CS B bOf r uR W yR pay payN BC) V regs (capCheckQ k)
      (capCheckOps k nW mB mS) (CapRes.Post regs V B CT CS bOf r u W y pay BC) := by
  have hk0 : 0 < k := by omega
  unfold capM capCheckQ capCheckOps
  refine ProgSpec.bind_sub (emitConst_spec 0) (Nat.zero_le _) (by omega)
    fun zeroR regs₁ hp₁ hz => ?_
  replace hz : RegHolds regs₁ zeroR 0 := RegHolds.of_const hz (by simp)
  refine ProgSpec.bind_sub (emitConst_spec (capQ k)) (Nat.zero_le _) (by omega)
    fun capR' regs₂ hp₂ hcap => ?_
  replace hcap : RegHolds regs₂ capR' (capR k) := RegHolds.of_const hcap (capQ_cast k)
  refine ProgSpec.bind_sub (emitConst_spec (capQ k / 2)) (Nat.zero_le _) (by omega)
    fun halfR regs₃ hp₃ hhalf => ?_
  replace hhalf : RegHolds regs₃ halfR (capR k / 2) :=
    RegHolds.of_const hhalf (by rw [Rat.cast_div, capQ_cast, Rat.cast_ofNat])
  have hp03 : regs <+: regs₃ := hp₁.trans (hp₂.trans hp₃)
  have hz₃ := (hz.mono hp₂).mono hp₃
  -- The discrepancies of the recorded witnesses.
  refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := 3 * nW)
      (fun i (dsi : List (WitRec n × Reg)) regsX => regs₃ <+: regsX ∧ dsi.map Prod.fst = W i ∧
        ∀ d ∈ dsi, RegHolds regsX d.2 (d.1.toW regs).disc)
      (fun _ _ _ _ hp h => ⟨h.1.trans hp, h.2.1, fun d hd => (h.2.2 d hd).mono hp⟩)
      fun i regsX hpX => ?_) (Nat.zero_le _) (by omega) fun ds regs₄ hp₄ hds => ?_
  · have hp0X := hp03.trans hpX
    refine (discRegsM_spec (regs₀ := regsX) (hz₃.mono hpX) (W i) regsX (List.prefix_refl _)
      fun w hw => ⟨lt_length_of_isPrefix hp0X (hW i w hw).v₁_reg.1,
        lt_length_of_isPrefix hp0X (hW i w hw).v₂_reg.1⟩).mono le_rfl
      (by have := hnW i; omega) fun dsi regs' hp' ⟨h1, h2⟩ => ⟨hpX.trans hp', h1, fun d hd => ?_⟩
    have hdW : d.1 ∈ W i := by rw [← h1]; exact List.mem_map_of_mem hd
    rw [← (hW i d.1 hdW).toW_of_isPrefix hp0X]
    exact h2 d hd
  have hp04 := hp03.trans hp₄
  have hz₄ := hz₃.mono hp₄
  -- The caps `D_i`.
  refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := nW)
      (fun i rr regsX => RegHolds regsX rr (Currency.discCap ((W i).map (WitRec.toW regs))))
      (fun _ _ _ _ hp h => h.mono hp) fun i regsX hpX => ?_) (Nat.zero_le _) (by omega)
    fun D regs₅ hp₅ hD => ?_
  · obtain ⟨_, hds1, hds2⟩ := hds i
    have hlen : (ds i).length ≤ nW := by
      rw [← List.length_map (f := Prod.fst), hds1]; exact hnW i
    have hmx := maxRegsM_spec (V := V) (hz₄.mono hpX) (ds i)
      fun d hd => lt_length_of_isPrefix hpX (hds2 d hd).1
    refine hmx.mono le_rfl hlen fun out regs' _ ho => ⟨ho.1, ?_⟩
    rw [ho.2, ← hds1, ← foldr_max_eq_discCap (regs := regsX)]
    · exact fun d hd => by rw [evalReg_of_isPrefix hpX (hds2 d hd).1, (hds2 d hd).2]
  have hp05 := hp04.trans hp₅
  have hcap₅ := (hcap.mono hp₃).mono (hp₄.trans hp₅)
  refine ProgSpec.bind_sub (findFirstM_spec (c := 1) (P := fun i =>
      evalReg regs₅ capR' < evalReg regs₅ (D i)) (List.finRange k) fun i _ =>
        (emitLt_spec hcap₅.1 (hD i).1).weaken fun _ _ _ h => ⟨h.1, h.2.1⟩) (Nat.zero_le _)
    (by rw [List.length_finRange]; omega) fun bad regs₆ _ ⟨hr₆, hnone, hsome⟩ => ?_
  subst regs₆
  rw [List.length_finRange]
  have hCT₅ := hCT.of_isPrefix hp05
  have hCS₅ := hCS.of_isPrefix hp05
  have hdsW : ∀ i, ∀ d ∈ ds i, WitOK regs₅ V B CT CS bOf r u i d.1 := fun i d hd => by
    have hdW : d.1 ∈ W i := by rw [← (hds i).2.1]; exact List.mem_map_of_mem hd
    exact (hW i d.1 hdW).mono hCT hCS hp05
  have hdsv : ∀ i, ∀ d ∈ ds i, RegHolds regs₅ d.2 (d.1.toW regs₅).disc := fun i d hd => by
    rw [(hdsW i d hd).toW_of_isPrefix (List.prefix_refl _)]
    have hdW : d.1 ∈ W i := by rw [← (hds i).2.1]; exact List.mem_map_of_mem hd
    rw [(hW i d.1 hdW).toW_of_isPrefix hp05]
    exact ((hds i).2.2 d hd).mono hp₅
  have hdslen : ∀ i, (ds i).length ≤ nW := fun i => by
    rw [← List.length_map (f := Prod.fst), (hds i).2.1]; exact hnW i
  cases bad with
  | some i =>
    -- A recorded witness is too large: split on one of its pieces.
    obtain ⟨-, hlt⟩ := hsome i rfl
    rw [hcap₅.2, (hD i).2] at hlt
    obtain ⟨Z, hZ, hZd⟩ := Currency.exists_of_lt_discCap (by rw [capR_eq]; exact
      (mul_pos (Currency.F_cap_pos hk) (pow_pos (Currency.invN_pos hk) _)).le) hlt
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hZ
    rw [← (hds i).2.1] at hw
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hw
    have hoff := offendingM_spec' (V := V) hCT₅ hCS₅ (i := i) hcap₅ ((hhalf.mono hp₄).mono hp₅)
      (hz₄.mono hp₅) (hdsW i) (hdsv i)
    refine ProgSpec.bind_sub hoff (Nat.zero_le _) (by have := hdslen i; omega)
      fun o regs₇ hp₇ ⟨_, ho⟩ => ?_
    have hdW : d.1 ∈ W i := by rw [← (hds i).2.1]; exact List.mem_map_of_mem hd
    obtain ⟨p, rfl, hpost, d', hd', hprov⟩ :=
      ho ⟨d, hd, by rw [(hW i d.1 hdW).toW_of_isPrefix hp05]; exact hZd⟩
    have hdW' : d'.1 ∈ W i := by rw [← (hds i).2.1]; exact List.mem_map_of_mem hd'
    exact ProgSpec.pure_le ⟨hpost, Or.inl ⟨d'.1, hdW', hprov⟩⟩
  | none =>
    have hDle : ∀ i, Currency.discCap ((W i).map (WitRec.toW regs)) ≤ capR k := fun i => by
      have := hnone rfl i (List.mem_finRange i)
      rw [hcap₅.2, (hD i).2] at this
      exact not_lt.mp this
    -- The backup prefixes.
    refine ProgSpec.bind_sub (tabulateM_specQ (q := 1 + k) (op := 6 * mB + 2 * k + 21)
        (fun j (out : Chart n × Chart n) regsX => regs₅ <+: regsX ∧
          PrefixCut regs V B (BC j) out.1 out.2 regsX ∧
          (V (bOf r)).val (chartSet regsX out.1) = y j * u r)
        (fun j out regsA regsB hp h => ⟨h.1.trans hp, PrefixCut.mono (hBC j) h.2.1 hp, by
          rw [h.2.1.left_valid.chartSet_of_isPrefix hp]; exact h.2.2⟩) fun j regsX hpX => ?_)
      (by omega) (by omega) fun bk regs₇ hp₇ hbk => ?_
    · have hp0X := hp05.trans hpX
      have hCX := (hBC j).of_isPrefix hp0X
      refine (cutRefPrefixM_spec hCX (hBCne j) (hB r) ((hy j).mono hp0X) ((hu r).mono hp0X)
        (hy0 j) (hu0 r) (by rw [(hBC j).chartSet_of_isPrefix hp0X]; exact hBCfit j) (by omega)
        (by have := hmB j; omega)).weaken fun out regs' hp' ⟨hc, hv⟩ => ⟨hpX.trans hp', ?_, hv⟩
      obtain ⟨hb, hl, hr', hd, hun, hpre, hlen⟩ := hc
      exact ⟨hp0X.trans hb, hl, hr', hd, hun.trans ((hBC j).chartSet_of_isPrefix hp0X), hpre, hlen⟩
    have hp07 := hp05.trans hp₇
    have hlenB : ∀ j, (bk j).1.length + 2 ≤ mB + 3 := fun j => by
      have := (hbk j).2.1.length_le; have := hmB j; omega
    -- The values of the backup prefixes.
    refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := k * (mB + 3))
        (fun i (f : Fin k → Reg) regsX => ∀ j, RegHolds regsX (f j)
          ((V (bOf i)).val (chartSet regs₇ (bk j).1) / u i))
        (fun _ _ _ _ hp h j => (h j).mono hp) fun i regsX hpX => ?_)
      (by omega) (by omega) fun bN regs₈ hp₈ hbN => ?_
    · refine tabulateM_specQ (q := 0) (op := mB + 3) (fun j rr regsY => RegHolds regsY rr
        ((V (bOf i)).val (chartSet regs₇ (bk j).1) / u i)) (fun _ _ _ _ hp h => h.mono hp)
        fun j regsY hpY => ?_
      have hCl := (hbk j).2.1.left_valid.of_isPrefix (hpX.trans hpY)
      refine (readChartNormM_spec hCl (hB i) ((hu i).mono (hp07.trans (hpX.trans hpY)))
        (hu0 i).ne').mono le_rfl (hlenB j) fun out regs' _ ho => ?_
      rw [(hbk j).2.1.left_valid.chartSet_of_isPrefix (hpX.trans hpY)] at ho
      exact ho
    have hp08 := hp07.trans hp₈
    -- The spare prefixes of reference lengths `y_j`.
    refine ProgSpec.bind_sub (tabulateM_specQ (q := 1) (op := 6 * mS + 11)
        (fun j (pos : ChartPos) regsX => regs₈ <+: regsX ∧ pos.Valid regsX CS ∧
          (V (bOf r)).val (prefixSet regsX CS pos) = y j * u r)
        (fun j pos regsA regsB hp h => ⟨h.1.trans hp,
          h.2.1.of_isPrefix (hCS.of_isPrefix (hp08.trans h.1)) hp, by
            rw [(hCS.of_isPrefix (hp08.trans h.1)).prefixSet_of_isPrefix h.2.1 hp]; exact h.2.2⟩)
        fun j regsX hpX => ?_)
      (by omega) (by omega) fun sp regs₉ hp₉ hsp => ?_
    · have hp0X := hp08.trans hpX
      have hCSX := hCS.of_isPrefix hp0X
      have hyX := (hy j).mono hp0X
      have huX := (hu r).mono hp0X
      refine ProgSpec.bind_sub (emitMul_spec hyX.1 huX.1) (Nat.zero_le _) (by omega)
        fun raw regsY hpY ⟨hraw, hrawv⟩ => ?_
      rw [hyX.2, huX.2] at hrawv
      refine (markChartAtTargetM_spec (hCSX.of_isPrefix hpY) hneS (hB r) hraw
        (by rw [hrawv]; exact mul_nonneg (hy0 j) (hu0 r).le)
        (by rw [hrawv, hCS.chartSet_of_isPrefix (hp0X.trans hpY)]; exact hSfit j)).mono le_rfl
        (by omega) fun pos regs' hp' hm => ⟨hpX.trans (hpY.trans hp'), hm.valid, by
          rw [hm.val_eq, hrawv]⟩
    have hp09 := hp08.trans hp₉
    have hCS₉ := hCS.of_isPrefix hp09
    -- The values of the spare prefixes.
    refine ProgSpec.bind_sub (tabulateM_specQ (q := k * 1) (op := k * (mS + 3))
        (fun i (f : Fin k → Reg) regsX => ∀ j, RegHolds regsX (f j)
          ((V (bOf i)).val (prefixSet regs₉ CS (sp j)) / u i))
        (fun _ _ _ _ hp h j => (h j).mono hp) fun i regsX hpX => ?_)
      (by omega) (by omega) fun sN regs₁₀ hp₁₀ hsN => ?_
    · refine tabulateM_specQ (q := 1) (op := mS + 3) (fun j rr regsY => RegHolds regsY rr
        ((V (bOf i)).val (prefixSet regs₉ CS (sp j)) / u i)) (fun _ _ _ _ hp h => h.mono hp)
        fun j regsY hpY => ?_
      have hpXY := hpX.trans hpY
      refine (readNormM_spec (hCS₉.of_isPrefix hpXY) ((hsp j).2.1.of_isPrefix hCS₉ hpXY) (hB i)
        ((hu i).mono (hp09.trans hpXY)) (hu0 i).ne').mono le_rfl (by omega)
        fun out regs' _ ho => ?_
      rw [hCS₉.prefixSet_of_isPrefix (hsp j).2.1 hpXY] at ho
      exact ho
    have hp010 := hp09.trans hp₁₀
    have hCS₁₀ := hCS.of_isPrefix hp010
    have hspv : ∀ j, (sp j).Valid regs₁₀ CS := fun j => (hsp j).2.1.of_isPrefix hCS₉ hp₁₀
    have hspset : ∀ j, prefixSet regs₁₀ CS (sp j) = prefixSet regs₉ CS (sp j) := fun j =>
      hCS₉.prefixSet_of_isPrefix (hsp j).2.1 hp₁₀
    have hbkset : ∀ j, chartSet regs₁₀ (bk j).1 = chartSet regs₇ (bk j).1 := fun j =>
      (hbk j).2.1.left_valid.chartSet_of_isPrefix (hp₈.trans (hp₉.trans hp₁₀))
    have hpayset : ∀ j, chartSet regs₁₀ (pay j) = chartSet regs (pay j) := fun j =>
      (hpay j).chartSet_of_isPrefix hp010
    -- The candidates are valid witnesses.
    have hcandOK : ∀ i, ∀ w ∈ backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i,
        WitOK regs₁₀ V B CT CS bOf r u i w := by
      intro i w hw
      obtain ⟨j, rfl | rfl⟩ := mem_backupCands hw
      · refine ⟨(hpay j).of_isPrefix hp010, startPos_atOrBefore hCS₁₀ hneS (hspv j), ?_, ?_, ?_, ?_⟩
        · show RegHolds regs₁₀ (yR j) ((V (bOf r)).val (chartSet regs₁₀ (pay j)) / u r)
          rw [hpayset, hpayref j, mul_div_cancel_right₀ _ (hu0 r).ne']
          exact (hy j).mono hp010
        · show (V (bOf r)).val (intervalSet regs₁₀ CS (startPos CS) (sp j)) =
            (V (bOf r)).val (chartSet regs₁₀ (pay j))
          rw [intervalSet_startPos, hspset, (hsp j).2.2, hpayset, hpayref j]
        · show RegHolds regs₁₀ (payN i j) ((V (bOf i)).val (chartSet regs₁₀ (pay j)) / u i)
          rw [hpayset]; exact (hpayN i j).mono hp010
        · show RegHolds regs₁₀ (sN i j)
            ((V (bOf i)).val (intervalSet regs₁₀ CS (startPos CS) (sp j)) / u i)
          rw [intervalSet_startPos, hspset]; exact hsN i j
      · refine ⟨(hbk j).2.1.left_valid.of_isPrefix (hp₈.trans (hp₉.trans hp₁₀)),
          startPos_atOrBefore hCS₁₀ hneS (hspv j), ?_, ?_, ?_, ?_⟩
        · show RegHolds regs₁₀ (yR j) ((V (bOf r)).val (chartSet regs₁₀ (bk j).1) / u r)
          rw [hbkset, (hbk j).2.2, mul_div_cancel_right₀ _ (hu0 r).ne']
          exact (hy j).mono hp010
        · show (V (bOf r)).val (intervalSet regs₁₀ CS (startPos CS) (sp j)) =
            (V (bOf r)).val (chartSet regs₁₀ (bk j).1)
          rw [intervalSet_startPos, hspset, (hsp j).2.2, hbkset, (hbk j).2.2]
        · show RegHolds regs₁₀ (bN i j) ((V (bOf i)).val (chartSet regs₁₀ (bk j).1) / u i)
          rw [hbkset]; exact (hbN i j).mono (hp₉.trans hp₁₀)
        · show RegHolds regs₁₀ (sN i j)
            ((V (bOf i)).val (intervalSet regs₁₀ CS (startPos CS) (sp j)) / u i)
          rw [intervalSet_startPos, hspset]; exact hsN i j
    have hcne : ∀ i, backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i ≠ [] := fun i h => by
      have := length_backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i
      rw [h, List.length_nil] at this
      omega
    have hz₁₀ := hz₄.mono (hp₅.trans (hp₇.trans (hp₈.trans (hp₉.trans hp₁₀))))
    -- The new witnesses.
    refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := 3 * (2 * k) + 2 * k + 2 * k * 1)
        (fun i (o : Option (WitRec n × Reg)) regsX => regs₁₀ <+: regsX ∧ ∃ w a, o = some (w, a) ∧
          w ∈ backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i ∧
          RegHolds regsX a (w.toW regs₁₀).disc ∧
          ∀ w' ∈ backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i,
            (w'.toW regs₁₀).disc ≤ (w.toW regs₁₀).disc)
        (fun _ _ _ _ hp h => ⟨h.1.trans hp, by
          obtain ⟨w, a, h1, h2, h3, h4⟩ := h.2; exact ⟨w, a, h1, h2, h3.mono hp, h4⟩⟩)
        fun i regsX hpX => ?_) (by omega) (by omega) fun nw regs₁₁ hp₁₁ hnw => ?_
    · have hspec := newWitM_spec (V := V) (hz₁₀.mono hpX)
        (backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i)
        (fun w hw => ⟨lt_length_of_isPrefix hpX (hcandOK i w hw).v₁_reg.1,
          lt_length_of_isPrefix hpX (hcandOK i w hw).v₂_reg.1⟩) (hcne i)
      rw [length_backupCands] at hspec
      refine hspec.weaken fun o regs' _ ⟨hp'', w, a, h1, h2, h3, h4⟩ => ⟨hpX.trans hp'', w, a, h1,
        h2, ?_, fun w' hw' => ?_⟩
      · rw [← (hcandOK i w h2).toW_of_isPrefix hpX]; exact h3
      · rw [← (hcandOK i w h2).toW_of_isPrefix hpX, ← (hcandOK i w' hw').toW_of_isPrefix hpX]
        exact h4 w' hw'
    choose wN aN hnwE hwmem haN hmax using fun i => (hnw i).2
    have hp011 := hp010.trans hp₁₁
    -- The updated caps.
    refine ProgSpec.bind_sub (tabulateM_specQ (q := 0) (op := 1)
        (fun i rr regsX => RegHolds regsX rr (max (Currency.discCap ((W i).map (WitRec.toW regs)))
          ((wN i).toW regs₁₀).disc))
        (fun _ _ _ _ hp h => h.mono hp) fun i regsX hpX => ?_) (by omega) (by omega)
      fun D' regs₁₂ hp₁₂ hD' => ?_
    · rw [hnwE i]
      simp only [Option.map_some, Option.getD_some]
      have h1 := (hD i).mono (hp₇.trans (hp₈.trans (hp₉.trans (hp₁₀.trans (hp₁₁.trans hpX)))))
      have h2 := (haN i).mono hpX
      exact (emitMax_spec h1.1 h2.1).weaken fun out regs' _ ⟨ho, hov⟩ => ⟨ho, by
        rw [hov, h1.2, h2.2]⟩
    have hp012 := hp011.trans hp₁₂
    have hcap₁₂ := hcap₅.mono (hp₇.trans (hp₈.trans (hp₉.trans (hp₁₀.trans (hp₁₁.trans hp₁₂)))))
    refine ProgSpec.bind_sub (findFirstM_spec (c := 1) (P := fun i =>
        evalReg regs₁₂ capR' < evalReg regs₁₂ (D' i)) (List.finRange k) fun i _ =>
          (emitLt_spec hcap₁₂.1 (hD' i).1).weaken fun _ _ _ h => ⟨h.1, h.2.1⟩) (Nat.zero_le _)
      (by rw [List.length_finRange]; omega) fun bad' regs₁₃ _ ⟨hr₁₃, hnone', hsome'⟩ => ?_
    subst regs₁₃
    rw [List.length_finRange]
    have hp₁₀₁₂ := hp₁₁.trans hp₁₂
    have hnewOK : ∀ i, WitOK regs₁₂ V B CT CS bOf r u i (wN i) := fun i =>
      (hcandOK i (wN i) (hwmem i)).mono (hCT.of_isPrefix hp010) hCS₁₀ hp₁₀₁₂
    have hWOK : ∀ i, ∀ w ∈ W i, WitOK regs₁₂ V B CT CS bOf r u i w := fun i w hw =>
      (hW i w hw).mono hCT hCS hp012
    have hWtoW : ∀ i, (W i).map (WitRec.toW regs₁₂) = (W i).map (WitRec.toW regs) := fun i =>
      List.map_congr_left fun w hw => (hW i w hw).toW_of_isPrefix hp012
    have hnewtoW : ∀ i, (wN i).toW regs₁₂ = (wN i).toW regs₁₀ := fun i =>
      (hcandOK i (wN i) (hwmem i)).toW_of_isPrefix hp₁₀₁₂
    cases bad' with
    | some i =>
      -- The new witness of row `i` is too large: split on one of its pieces.
      obtain ⟨-, hlt⟩ := hsome' i rfl
      rw [hcap₁₂.2, (hD' i).2] at hlt
      have hlt' : capR k < ((wN i).toW regs₁₂).disc := by
        rw [hnewtoW]
        rcases lt_max_iff.mp hlt with h | h
        · exact absurd h (not_lt.mpr (hDle i))
        · exact h
      dsimp only
      rw [hnwE i]
      simp only [Option.toList_some]
      have hok : ∀ d ∈ ds i ++ [(wN i, aN i)], WitOK regs₁₂ V B CT CS bOf r u i d.1 := by
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact (hdsW i d hd).mono hCT₅ hCS₅ (hp₇.trans (hp₈.trans (hp₉.trans
            (hp₁₀.trans hp₁₀₁₂))))
        · rw [List.mem_singleton] at hd; subst hd; exact hnewOK i
      have hdsv' : ∀ d ∈ ds i ++ [(wN i, aN i)], RegHolds regs₁₂ d.2 (d.1.toW regs₁₂).disc := by
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · have hp5₁₂ : regs₅ <+: regs₁₂ := hp₇.trans (hp₈.trans (hp₉.trans (hp₁₀.trans hp₁₀₁₂)))
          rw [(hdsW i d hd).toW_of_isPrefix hp5₁₂]
          exact (hdsv i d hd).mono hp5₁₂
        · rw [List.mem_singleton] at hd; subst hd
          rw [hnewtoW]; exact (haN i).mono hp₁₂
      have hoff := offendingM_spec' (V := V) (hCT.of_isPrefix hp012) (hCS.of_isPrefix hp012)
        (i := i) hcap₁₂ (((hhalf.mono hp₄).mono hp₅).mono (hp₇.trans (hp₈.trans (hp₉.trans
          (hp₁₀.trans hp₁₀₁₂))))) (hz₁₀.mono hp₁₀₁₂) hok hdsv'
      refine ProgSpec.bind_sub hoff (Nat.zero_le _) (by
        have := hdslen i; simp only [List.length_append, List.length_singleton]; omega)
        fun o regs₁₄ hp₁₄ ⟨_, ho⟩ => ?_
      obtain ⟨p, rfl, hpost, d', hd', hprov⟩ :=
        ho ⟨(wN i, aN i), List.mem_append_right _ List.mem_cons_self, hlt'⟩
      refine ProgSpec.pure_le ⟨hpost, ?_⟩
      rcases List.mem_append.mp hd' with hd' | hd'
      · have hdW' : d'.1 ∈ W i := by rw [← (hds i).2.1]; exact List.mem_map_of_mem hd'
        exact Or.inl ⟨d'.1, hdW', hprov⟩
      · rw [List.mem_singleton] at hd'
        subst hd'
        refine Or.inr ⟨fun j => (hbk j).2.1.mono (hBC j) (hp₈.trans (hp₉.trans (hp₁₀.trans
          (hp₁₀₁₂.trans hp₁₄)))), ?_⟩
        obtain ⟨j, hj | hj⟩ := mem_backupCands (hwmem i)
        · rw [hj] at hprov
          rcases hprov with h | h
          · exact ⟨j, Or.inl h⟩
          · exact ⟨j, Or.inr (Or.inr ⟨sp j, h⟩)⟩
        · rw [hj] at hprov
          rcases hprov with h | h
          · exact ⟨j, Or.inr (Or.inl h)⟩
          · exact ⟨j, Or.inr (Or.inr ⟨sp j, h⟩)⟩
    | none =>
      have hD'le : ∀ i, evalReg regs₁₂ (D' i) ≤ capR k := fun i => by
        have := hnone' rfl i (List.mem_finRange i)
        rw [hcap₁₂.2] at this
        exact not_lt.mp this
      have hnewW : ∀ i, ((nw i).map Prod.fst).getD (defaultWit zeroR) = wN i := fun i => by
        rw [hnwE i]; rfl
      -- The new witness of each row is one of its candidates.
      have hshape : ∀ i, ∃ j,
          ((((nw i).map Prod.fst).getD (defaultWit zeroR)).p₁ = .chart (pay j) ∨
            (((nw i).map Prod.fst).getD (defaultWit zeroR)).p₁ = .chart (bk j).1) ∧
          (((nw i).map Prod.fst).getD (defaultWit zeroR)).p₂ = .spare (startPos CS) (sp j) := by
        intro i
        rw [hnewW i]
        obtain ⟨j, hj | hj⟩ := mem_backupCands (hwmem i)
        · exact ⟨j, Or.inl (congrArg WitRec.p₁ hj), congrArg WitRec.p₂ hj⟩
        · exact ⟨j, Or.inr (congrArg WitRec.p₁ hj), congrArg WitRec.p₂ hj⟩
      refine ProgSpec.pure_le ⟨?_, hshape⟩
      show CapOkPost regs V B CT CS bOf r u W y pay BC ⟨D', fun j => (bk j).1, fun j => (bk j).2, sp,
        bN, sN, fun i => ((nw i).map Prod.fst).getD (defaultWit zeroR)⟩ regs₁₂
      have hp7₁₂ : regs₇ <+: regs₁₂ := hp₈.trans (hp₉.trans (hp₁₀.trans hp₁₀₁₂))
      have hp9₁₂ : regs₉ <+: regs₁₂ := hp₁₀.trans hp₁₀₁₂
      have hDv : ∀ i, evalReg regs₁₂ (D' i) = max (Currency.discCap ((W i).map (WitRec.toW regs)))
          ((wN i).toW regs₁₀).disc := fun i => (hD' i).2
      have hclose : ∀ i, ∀ w ∈ backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i,
          (w.toW regs₁₀).disc ≤ evalReg regs₁₂ (D' i) := fun i w hw => by
        rw [hDv]; exact (hmax i w hw).trans (le_max_right _ _)
      refine
        { D_reg := fun i => ⟨(hD' i).1, ?_⟩
          D_le := hD'le
          wit_ok := fun i w hw => ?_
          backup_cut := fun j => (hbk j).2.1.mono (hBC j) hp7₁₂
          backup_ref := fun j => by
            show (V (bOf r)).val (chartSet regs₁₂ (bk j).1) = y j * u r
            rw [(hbk j).2.1.left_valid.chartSet_of_isPrefix hp7₁₂]; exact (hbk j).2.2
          spare_valid := fun j => (hsp j).2.1.of_isPrefix hCS₉ hp9₁₂
          spare_ref := fun j => by
            show (V (bOf r)).val (prefixSet regs₁₂ CS (sp j)) = y j * u r
            rw [hCS₉.prefixSet_of_isPrefix (hsp j).2.1 hp9₁₂]; exact (hsp j).2.2
          bN_reg := fun i j => by
            show RegHolds regs₁₂ (bN i j) ((V (bOf i)).val (chartSet regs₁₂ (bk j).1) / u i)
            rw [(hbk j).2.1.left_valid.chartSet_of_isPrefix hp7₁₂]
            exact (hbN i j).mono (hp₉.trans hp9₁₂)
          sN_reg := fun i j => by
            show RegHolds regs₁₂ (sN i j) ((V (bOf i)).val (prefixSet regs₁₂ CS (sp j)) / u i)
            rw [hCS₉.prefixSet_of_isPrefix (hsp j).2.1 hp9₁₂]
            exact (hsN i j).mono hp₁₀₁₂
          pay_close := fun i j => ?_
          backup_close := fun i j => ?_ }
      · show evalReg regs₁₂ (D' i) = Currency.discCap
          ((W i ++ [((nw i).map Prod.fst).getD (defaultWit zeroR)]).map (WitRec.toW regs₁₂))
        rw [hnewW, List.map_append, List.map_singleton, discCap_append_singleton, hWtoW, hnewtoW,
          hDv]
      · change w ∈ W i ++ [((nw i).map Prod.fst).getD (defaultWit zeroR)] at hw
        rw [hnewW] at hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hWOK i w hw
        · rw [List.mem_singleton] at hw; subst hw; exact hnewOK i
      · have h := hclose i _ (pay_mem_backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i j)
        simp only [WitRec.toW, Currency.Witness.disc] at h
        rw [((hpayN i j).mono hp010).2, ← hpayset] at h
        show |(V (bOf i)).val (chartSet regs₁₂ (pay j)) / u i - evalReg regs₁₂ (sN i j)| ≤
          evalReg regs₁₂ (D' i)
        rw [(hpay j).chartSet_of_isPrefix hp012, ← hpayset,
          evalReg_of_isPrefix hp₁₀₁₂ (hsN i j).1]
        exact h
      · have h := hclose i _ (bk_mem_backupCands CS pay (fun j => (bk j).1) sp yR payN bN sN i j)
        simp only [WitRec.toW, Currency.Witness.disc] at h
        show |evalReg regs₁₂ (bN i j) - evalReg regs₁₂ (sN i j)| ≤ evalReg regs₁₂ (D' i)
        rw [evalReg_of_isPrefix hp₁₀₁₂ ((hbN i j).mono (hp₉.trans hp₁₀)).1,
          evalReg_of_isPrefix hp₁₀₁₂ (hsN i j).1]
        exact h



end Cap

/-! ## How the labels share the stock -/

section LabelGeometry

variable {k : ℕ} {V : Fin n → CakeValuation}

/-! ### Charts owned by regions -/

/-- A concatenation of charts, each inside the region of its owner, lies in the union of the
regions of the owners. -/
lemma flatten_sub_owned {ι : Type*} {regs : List ℝ} (region : ι → Set ℝ) :
    ∀ {Cs : List (Chart n)} {os : List ι},
      List.Forall₂ (fun C o => chartSet regs C ⊆ region o) Cs os →
      chartSet regs Cs.flatten ⊆ ⋃ o ∈ os, region o
  | _, _, .nil => by simp
  | _ :: _, _ :: _, .cons h hs => by
    rw [List.flatten_cons, chartSet_append, biUnion_list_cons]
    exact Set.union_subset_union h (flatten_sub_owned region hs)

/-- A concatenation of charts, each with at most `f o` segments for its owner `o`, has at most
`∑ f o` segments. -/
lemma flatten_len_owned {ι : Type*} (f : ι → ℕ) :
    ∀ {Cs : List (Chart n)} {os : List ι},
      List.Forall₂ (fun C o => C.length ≤ f o) Cs os → Cs.flatten.length ≤ (os.map f).sum
  | _, _, .nil => by simp
  | _ :: _, _ :: _, .cons h hs => by
    rw [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]
    have := flatten_len_owned f hs
    omega

lemma list_sum_le_univ {α : Type*} [Fintype α] [DecidableEq α] {l : List α} (hl : l.Nodup)
    (f : α → ℕ) : (l.map f).sum ≤ ∑ a, f a := by
  rw [← List.sum_toFinset _ hl]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-! ### Refined cells

Every cell of the payment layer is shared by two labels: label `j` holds what remains of payment
parent `j`, and label `nextL j` holds the payment prefix `P_j`. We split these cells in two. -/

/-- The refined cells: the cells of `cellR`, except that a cell of the payment layer is split into
its payment prefix (`inr j`) and what remains of its parent (`inl`). -/
def regR (regs : List ℝ) (res : StockResult n k) (po : PaymentsOut n k) :
    Option (Fin 1000 × Fin k) ⊕ Fin k → Set ℝ
  | .inl (some x) => if x.1 = layIdx (fgLOf res + 1) then chartSet regs (po.rest x.2)
      else cellR regs res (some x)
  | .inl none => cellR regs res none
  | .inr j => chartSet regs (po.pay j)

/-- The cell that contains a refined cell. -/
def regCell (res : StockResult n k) :
    Option (Fin 1000 × Fin k) ⊕ Fin k → Option (Fin 1000 × Fin k)
  | .inl o => o
  | .inr j => some (layIdx (fgLOf res + 1), j)

lemma regR_inl_of_ne {regs : List ℝ} {res : StockResult n k} {po : PaymentsOut n k}
    {x : Fin 1000 × Fin k} (h : x.1 ≠ layIdx (fgLOf res + 1)) :
    regR regs res po (.inl (some x)) = cellR regs res (some x) := by
  simp only [regR]
  exact ite_eq_right h

lemma regR_inl_pay {regs : List ℝ} {res : StockResult n k} {po : PaymentsOut n k} (j : Fin k) :
    regR regs res po (.inl (some (layIdx (fgLOf res + 1), j))) = chartSet regs (po.rest j) := by
  simp [regR]

lemma regR_sub {regs : List ℝ} {grp : Finset (Fin n)} {res : StockResult n k}
    {po : PaymentsOut n k} (hpc : PayCuts regs V grp res po) :
    ∀ a, regR regs res po a ⊆ cellR regs res (regCell res a)
  | .inl none => le_rfl
  | .inl (some x) => by
    by_cases h : x.1 = layIdx (fgLOf res + 1)
    · obtain ⟨l, j⟩ := x
      simp only at h
      subst h
      rw [regR_inl_pay]
      show chartSet regs (po.rest j) ⊆ chartSet regs (res.layer (layIdx (fgLOf res + 1)) j)
      rw [← payC_eq_layer, ← (hpc j).2.2.2]
      exact Set.subset_union_right
    · rw [regR_inl_of_ne h]
      exact le_rfl
  | .inr j => by
    show chartSet regs (po.pay j) ⊆ chartSet regs (res.layer (layIdx (fgLOf res + 1)) j)
    rw [← payC_eq_layer, ← (hpc j).2.2.2]
    exact Set.subset_union_left

/-- The refined cells are pairwise disjoint. -/
lemma regR_disj {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ} {res : StockResult n k}
    {L : ℕ} (hPt : StockParts regs V grp Uset res L) {D : StockData k} {regsL : List ℝ}
    (hl : StockLink D res regsL) {po : PaymentsOut n k} (hpc : PayCuts regs V grp res po) :
    ∀ a b, a ≠ b → Disjoint (regR regs res po a) (regR regs res po b) := by
  have hpr : ∀ (o : Option (Fin 1000 × Fin k)) (j : Fin k),
      regCell res (.inl o) = regCell res (.inr j) →
      Disjoint (regR regs res po (.inl o)) (regR regs res po (.inr j)) := by
    intro o j h
    simp only [regCell] at h
    subst h
    rw [regR_inl_pay]
    exact (hpc j).2.2.1.symm
  intro a b hab
  by_cases h : regCell res a = regCell res b
  · rcases a with o | j <;> rcases b with o' | j'
    · simp only [regCell] at h
      subst h
      exact absurd rfl hab
    · exact hpr o j' h
    · exact (hpr o' j h.symm).symm
    · simp only [regCell, Option.some.injEq, Prod.mk.injEq, true_and] at h
      subst h
      exact absurd rfl hab
  · exact (cellR_disj hPt hl _ _ h).mono (regR_sub hpc a) (regR_sub hpc b)

/-! ### The holders of the refined cells -/

/-- The owners of the label chart `labelC res d0 po P ℓ` among the refined cells, when `d0 ℓ` lies
in the cell of label `σ ℓ` of the first dedicated layer. -/
def labelOwnersR (res : StockResult n k) (σ : Equiv.Perm (Fin k))
    (P : Option (Section3.Trials.Placement k)) (ℓ : Fin k) :
    List (Option (Fin 1000 × Fin k) ⊕ Fin k) :=
  (bodyOwners res ℓ).map Sum.inl ++ [Sum.inl (some (layIdx (fgLOf res), σ ℓ)),
    Sum.inl (some (layIdx (fgLOf res + 1), ℓ)), Sum.inr (Currency.prevL ℓ)] ++
    (fgOwners P ℓ).map Sum.inl

/-- The label that holds a refined cell. -/
def holderOf (hk : 2 ≤ k) (res : StockResult n k) (σ : Equiv.Perm (Fin k))
    (P : Option (Section3.Trials.Placement k)) : Option (Fin 1000 × Fin k) ⊕ Fin k → Fin k
  | .inr j => Currency.nextL j
  | .inl none => lab0 hk
  | .inl (some (l, j)) =>
    if fgLOf res + 2 ≤ l.val then j
    else if l.val = fgLOf res then σ.symm j
    else if l.val = fgLOf res + 1 then j
    else match P with
      | none => j
      | some P => if l.val = 0 then (if P.orient j then P.π₁ j else P.π₂ j)
          else (if P.orient j then P.π₂ j else P.π₁ j)

/-- Every refined cell of a label is held by that label. -/
lemma holderOf_mem (hk : 2 ≤ k) (res : StockResult n k) (σ : Equiv.Perm (Fin k))
    (P : Option (Section3.Trials.Placement k)) (hP : P.isSome → fgLOf res = 2) (ℓ : Fin k) :
    ∀ a ∈ labelOwnersR res σ P ℓ, holderOf hk res σ P a = ℓ := by
  intro a ha
  have hfg := fgLOf_le res
  simp only [labelOwnersR, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with (⟨o, ho, rfl⟩ | rfl | rfl | rfl) | ⟨o, ho, rfl⟩
  · unfold bodyOwners at ho
    rcases List.mem_append.mp ho with h | h
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      have hl' : fgLOf res + 2 ≤ l.val := by simpa [bodyLayers] using hl
      simp [holderOf, hl']
    · split_ifs at h with h0
      · rw [List.mem_singleton] at h
        subst h
        exact Fin.ext (by simp [holderOf, lab0, h0])
      · simp at h
  · simp [holderOf, layIdx_val (show fgLOf res < 1000 by omega)]
  · simp [holderOf, layIdx_val (show fgLOf res + 1 < 1000 by omega)]
  · exact ((Currency.prevL_eq_iff _ ℓ).mp rfl).symm
  · cases P with
    | none => simp [fgOwners] at ho
    | some P =>
      have h2 := hP rfl
      simp only [fgOwners, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · by_cases hor : P.orient (P.π₁.symm ℓ) <;> simp [holderOf, hor, h2, layIdx]
      · by_cases hor : P.orient (P.π₂.symm ℓ) <;> simp [holderOf, hor, h2, layIdx]

/-- The pieces of a label chart lie in their refined cells. -/
lemma labelC_forall₂R {regs : List ℝ} {res : StockResult n k} {d0 : Fin k → Chart n}
    {σ : Equiv.Perm (Fin k)}
    (hd0 : ∀ ℓ, chartSet regs (d0 ℓ) ⊆ chartSet regs (res.layer (layIdx (fgLOf res)) (σ ℓ)))
    {po : PaymentsOut n k} (P : Option (Section3.Trials.Placement k))
    (hP : P.isSome → fgLOf res = 2) (ℓ : Fin k) :
    List.Forall₂ (fun C o => chartSet regs C ⊆ regR regs res po o)
      (bodyList res ℓ ++ [d0 ℓ, po.rest ℓ, po.pay (Currency.prevL ℓ)] ++ fgList res P ℓ)
      (labelOwnersR res σ P ℓ) := by
  have hfg := fgLOf_le res
  have hne : ∀ l : Fin 1000, l.val ≠ fgLOf res + 1 → l ≠ layIdx (fgLOf res + 1) :=
    fun l h e => h (by rw [e, layIdx_val (by omega)])
  unfold labelOwnersR
  refine List.rel_append (List.rel_append ?_ ?_) ?_
  · rw [List.forall₂_map_right_iff]
    unfold bodyList bodyOwners
    refine List.rel_append ?_ ?_
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun l hl => ?_
      have hl' : fgLOf res + 2 ≤ l.val := by simpa [bodyLayers] using hl
      rw [regR_inl_of_ne (hne l (by omega))]
      exact le_rfl
    · split_ifs
      · exact List.Forall₂.cons le_rfl List.Forall₂.nil
      · exact List.Forall₂.nil
  · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons le_rfl List.Forall₂.nil))
    · rw [regR_inl_of_ne (hne _ (by rw [layIdx_val (by omega)]; omega))]
      exact hd0 ℓ
    · rw [regR_inl_pay]
  · rw [List.forall₂_map_right_iff]
    cases P with
    | none => exact List.Forall₂.nil
    | some P =>
      have h2 := hP rfl
      have hne01 : ∀ b : Bool, (layIdx (if b then 0 else 1) : Fin 1000) ≠ layIdx (fgLOf res + 1) ∧
          (layIdx (if b then 1 else 0) : Fin 1000) ≠ layIdx (fgLOf res + 1) := fun b => by
        constructor <;> refine hne _ ?_ <;> cases b <;> simp [layIdx, h2]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · rw [regR_inl_of_ne (hne01 _).1]
        show chartSet regs (pieceOne res P ℓ) ⊆ chartSet regs (res.layer _ _)
        unfold pieceOne fgAC fgBC; split_ifs <;> exact le_rfl
      · rw [regR_inl_of_ne (hne01 _).2]
        show chartSet regs (pieceTwo res P ℓ) ⊆ chartSet regs (res.layer _ _)
        unfold pieceTwo fgAC fgBC; split_ifs <;> exact le_rfl

/-- **Different labels hold disjoint cake.** If every `d0 ℓ` lies in the cell of label `σ ℓ` of the
first dedicated layer, for a permutation `σ`, then the label charts of two different labels are
disjoint. -/
theorem labelC_disj (hk : 2 ≤ k) {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (hPt : StockParts regs V grp Uset res L) {D : StockData k}
    {regsL : List ℝ} (hl : StockLink D res regsL) {d0 : Fin k → Chart n} {σ : Equiv.Perm (Fin k)}
    (hd0 : ∀ ℓ, chartSet regs (d0 ℓ) ⊆ chartSet regs (res.layer (layIdx (fgLOf res)) (σ ℓ)))
    {po : PaymentsOut n k} (hpc : PayCuts regs V grp res po)
    (P : Option (Section3.Trials.Placement k)) (hP : P.isSome → fgLOf res = 2) {ℓ ℓ' : Fin k}
    (hne : ℓ ≠ ℓ') :
    Disjoint (chartSet regs (labelC res d0 po P ℓ)) (chartSet regs (labelC res d0 po P ℓ')) := by
  refine Disjoint.mono (flatten_sub_owned (regR regs res po) (labelC_forall₂R hd0 P hP ℓ))
    (flatten_sub_owned (regR regs res po) (labelC_forall₂R hd0 P hP ℓ')) ?_
  refine Set.disjoint_iUnion₂_left.mpr fun a ha => Set.disjoint_iUnion₂_right.mpr fun b hb => ?_
  refine regR_disj hPt hl hpc a b fun hab => hne ?_
  rw [← holderOf_mem hk res σ P hP ℓ a ha, hab, holderOf_mem hk res σ P hP ℓ' b hb]

/-! ### The labels and the bank cover `U` -/

lemma mem_labelC {regs : List ℝ} {res : StockResult n k} {d0 : Fin k → Chart n}
    {po : PaymentsOut n k} {P : Option (Section3.Trials.Placement k)} {ℓ : Fin k} {C : Chart n}
    (hC : C ∈ bodyList res ℓ ++ [d0 ℓ, po.rest ℓ, po.pay (Currency.prevL ℓ)] ++ fgList res P ℓ) :
    chartSet regs C ⊆ chartSet regs (labelC res d0 po P ℓ) := by
  rw [labelC, chartSet_flatten]
  exact subset_biUnion_list (f := fun D => chartSet regs D) hC

/-- **The labels and the bank cover `U`.** Let the parents `d0 ℓ` cover the first dedicated layer
up to a set `X`. Then the label charts, `X` and `B` cover `U`. -/
theorem labelC_cover (hk : 2 ≤ k) {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (hPt : StockParts regs V grp Uset res L) {D : StockData k}
    {regsL : List ℝ} (hl : StockLink D res regsL) {d0 : Fin k → Chart n} {X : Set ℝ}
    (hd0cov : ∀ j, chartSet regs (res.layer (layIdx (fgLOf res)) j) ⊆
      (⋃ ℓ, chartSet regs (d0 ℓ)) ∪ X)
    {po : PaymentsOut n k} (hpc : PayCuts regs V grp res po)
    (P : Option (Section3.Trials.Placement k)) (hP : P.isSome → fgLOf res = 2)
    (hP0 : P = none → fgLOf res = 0) :
    Uset ⊆ (⋃ ℓ, chartSet regs (labelC res d0 po P ℓ)) ∪ X ∪ chartSet regs res.bChart := by
  have hfg := fgLOf_le res
  -- A piece of a label chart.
  have hin : ∀ ℓ C, C ∈ bodyList res ℓ ++ [d0 ℓ, po.rest ℓ, po.pay (Currency.prevL ℓ)] ++
      fgList res P ℓ → chartSet regs C ⊆
        (⋃ ℓ, chartSet regs (labelC res d0 po P ℓ)) ∪ X ∪ chartSet regs res.bChart :=
    fun ℓ C hC => (mem_labelC hC).trans (Set.subset_union_left.trans' (Set.subset_union_left.trans'
      (Set.subset_iUnion (fun ℓ => chartSet regs (labelC res d0 po P ℓ)) ℓ)))
  intro x hx
  rw [← hPt.cover] at hx
  rcases hx with (hx | hx) | hx
  · exact Or.inr hx
  · obtain ⟨s, hxs⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨l, j⟩, hlj⟩ := park_surjective hl s
    have hxl : x ∈ chartSet regs (res.layer l j) := by
      show x ∈ chartSet regs (res.slot (res.park (l, j)))
      rw [hlj]; exact hxs
    rcases lt_trichotomy l.val (fgLOf res) with hlt | heq | hgt
    · -- A foreground layer.
      cases P with
      | none => have := hP0 rfl; omega
      | some P =>
        have h2 := hP rfl
        have hl01 : l = layIdx 0 ∨ l = layIdx 1 := by
          rcases (show l.val = 0 ∨ l.val = 1 by omega) with h | h
          · exact Or.inl (Fin.ext (by simp [layIdx, h]))
          · exact Or.inr (Fin.ext (by simp [layIdx, h]))
        rcases hl01 with rfl | rfl
        · by_cases hor : P.orient j
          · refine hin (P.π₁ j) (fgAC res j) ?_ hxl
            refine List.mem_append_right _ ?_
            simp [fgList, pieceOne, hor]
          · refine hin (P.π₂ j) (fgAC res j) ?_ hxl
            refine List.mem_append_right _ ?_
            simp [fgList, pieceTwo, hor]
        · by_cases hor : P.orient j
          · refine hin (P.π₂ j) (fgBC res j) ?_ hxl
            refine List.mem_append_right _ ?_
            simp [fgList, pieceTwo, hor]
          · refine hin (P.π₁ j) (fgBC res j) ?_ hxl
            refine List.mem_append_right _ ?_
            simp [fgList, pieceOne, hor]
    · -- The first dedicated layer.
      have hl : l = layIdx (fgLOf res) := Fin.ext (by rw [layIdx_val (by omega)]; exact heq)
      subst hl
      rcases hd0cov j hxl with hx' | hx'
      · obtain ⟨ℓ, hxℓ⟩ := Set.mem_iUnion.mp hx'
        exact hin ℓ (d0 ℓ) (List.mem_append_left _ (List.mem_append_right _ (by simp))) hxℓ
      · exact Or.inl (Or.inr hx')
    · rcases Nat.lt_or_ge (fgLOf res + 1) l.val with hgt' | hle
      · -- A body layer.
        refine hin j (res.layer l j) (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map.mpr ⟨l, ?_, rfl⟩)))) hxl
        simp only [bodyLayers, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
        omega
      · -- The payment layer.
        have hl : l = layIdx (fgLOf res + 1) := Fin.ext (by rw [layIdx_val (by omega)]; omega)
        subst hl
        have hxp : x ∈ chartSet regs (po.pay j) ∪ chartSet regs (po.rest j) := by
          rw [(hpc j).2.2.2]; exact hxl
        rcases hxp with hxp | hxp
        · refine hin (Currency.nextL j) (po.pay j) ?_ hxp
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          simp [Currency.prevL_nextL]
        · exact hin j (po.rest j) (List.mem_append_left _ (List.mem_append_right _ (by simp))) hxp
  · refine hin (lab0 hk) res.leftover (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_))) hx
    simp [lab0]

/-! ### The segments of a label chart -/

/-- The segments of a cell of the stock. -/
def cellLen (res : StockResult n k) : Option (Fin 1000 × Fin k) → ℕ
  | none => res.leftover.length
  | some x => (res.layer x.1 x.2).length

lemma sum_cellLen {D : StockData k} {res : StockResult n k} {regs : List ℝ}
    (hl : StockLink D res regs) :
    ∑ o, cellLen res o = res.leftover.length + ∑ s, (res.slot s).length := by
  rw [Fintype.sum_option]
  congr 1
  have : ∀ x : Fin 1000 × Fin k, cellLen res (some x) = (res.slot (D.layerParking x)).length :=
    fun x => by simp only [cellLen, StockResult.layer, hl.park_eq]
  simp only [this]
  exact Equiv.sum_comp D.layerParking (fun s => (res.slot s).length)

lemma labelOwners_length (res : StockResult n k) (σ : Fin k → Fin k)
    (P : Option (Section3.Trials.Placement k)) (ℓ : Fin k) :
    (labelOwners res σ P ℓ).length ≤ 1006 := by
  have h1 : (bodyLayers (fgLOf res)).length ≤ 1000 :=
    (List.length_filter_le _ _).trans (by rw [List.length_finRange])
  have h2 : (fgOwners P ℓ).length ≤ 2 := by cases P <;> simp [fgOwners]
  simp only [labelOwners, bodyOwners, List.length_append, List.length_map, List.length_cons,
    List.length_nil]
  split_ifs <;> simp <;> omega

/-- **A label chart is short, additively.** If every `d0 ℓ` has at most two more segments than
the cell of label `σ ℓ` of the first dedicated layer, and every payment cut at most one more than
its parent, then a label chart and `B` together have at most `L + N + 2014` segments. -/
theorem labelC_len (hk : 2 ≤ k) {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (hPt : StockParts regs V grp Uset res L) {D : StockData k}
    {regsL : List ℝ} (hl : StockLink D res regsL) {d0 : Fin k → Chart n} {σ : Equiv.Perm (Fin k)}
    (hd0 : ∀ ℓ, (d0 ℓ).length ≤ (res.layer (layIdx (fgLOf res)) (σ ℓ)).length + 2)
    {po : PaymentsOut n k}
    (hpl : ∀ j, (po.pay j).length + (po.rest j).length ≤ (payC res j).length + 1)
    (P : Option (Section3.Trials.Placement k)) (hP : P.isSome → fgLOf res = 2) (ℓ : Fin k) :
    (labelC res d0 po P ℓ).length + res.bChart.length ≤ L + N_slots k + 2014 := by
  have hF : List.Forall₂ (fun C o => C.length ≤ cellLen res o + 2)
      (bodyList res ℓ ++ [d0 ℓ, po.rest ℓ, po.pay (Currency.prevL ℓ)] ++ fgList res P ℓ)
      (labelOwners res σ P ℓ) := by
    unfold labelOwners
    refine List.rel_append (List.rel_append ?_ ?_) ?_
    · unfold bodyList bodyOwners
      refine List.rel_append ?_ ?_
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr fun l _ => by simp [cellLen]
      · split_ifs
        · exact List.Forall₂.cons (by simp [cellLen]) List.Forall₂.nil
        · exact List.Forall₂.nil
    · refine List.Forall₂.cons (hd0 ℓ) (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
        List.Forall₂.nil))
      · have := hpl ℓ
        show (po.rest ℓ).length ≤ (payC res ℓ).length + 2
        omega
      · have := hpl (Currency.prevL ℓ)
        show (po.pay (Currency.prevL ℓ)).length ≤ (payC res (Currency.prevL ℓ)).length + 2
        omega
    · cases P with
      | none => exact List.Forall₂.nil
      | some P =>
        refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
        · show (pieceOne res P ℓ).length ≤ (res.layer _ _).length + 2
          unfold pieceOne fgAC fgBC; split_ifs <;> simp
        · show (pieceTwo res P ℓ).length ≤ (res.layer _ _).length + 2
          unfold pieceTwo fgAC fgBC; split_ifs <;> simp
  have h1 := flatten_len_owned _ hF
  have h2 := list_sum_le_univ (labelOwners_nodup hk res σ P hP ℓ) (cellLen res)
  rw [sum_cellLen hl] at h2
  have h3 : ((labelOwners res σ P ℓ).map fun o => cellLen res o + 2).sum =
      ((labelOwners res σ P ℓ).map (cellLen res)).sum + 2 * (labelOwners res σ P ℓ).length := by
    rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  have h4 := labelOwners_length res σ P ℓ
  have h5 := hPt.len_sum
  rw [labelC]
  omega

end LabelGeometry

/-! ## The front: the reference row, the debits and the template -/

section Front

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma bodyLayers_length (fgL : ℕ) : (bodyLayers fgL).length ≤ 1000 :=
  (List.length_filter_le _ _).trans (by rw [List.length_finRange])

lemma bodyList_length (res : StockResult n k) (ℓ : Fin k) : (bodyList res ℓ).length ≤ 1001 := by
  unfold bodyList
  rw [List.length_append, List.length_map]
  have := bodyLayers_length (fgLOf res)
  split_ifs <;> simp <;> omega

lemma fixedC_length {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (hPt : StockParts regs V grp Uset res L) (wF : Bool)
    (ℓ : Fin k) : (fixedC res wF ℓ).length ≤ 1005 * (L + 2) := by
  have hall : ∀ C ∈ bodyList res ℓ ++ [d0C res ℓ, payC res ℓ] ++
      (if wF then [fgAC res ℓ, fgBC res ℓ] else []), C.length ≤ L + 2 := by
    intro C hC
    rcases List.mem_append.mp hC with hC | hC
    · rcases List.mem_append.mp hC with hC | hC
      · unfold bodyList at hC
        rcases List.mem_append.mp hC with hC | hC
        · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hC; exact hPt.slot_len _
        · split_ifs at hC
          · rw [List.mem_singleton.mp hC]; have := hPt.left_len; omega
          · exact absurd hC List.not_mem_nil
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl <;> exact hPt.slot_len _
    · split_ifs at hC
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl <;> exact hPt.slot_len _
      · exact absurd hC List.not_mem_nil
  refine (len_flatten_le hall).trans (Nat.mul_le_mul_right _ ?_)
  have := bodyList_length res ℓ
  simp only [List.length_append, List.length_cons, List.length_nil]
  split_ifs <;> simp <;> omega

/-- The fixed value of label `ℓ` in row `i`, in `U` units. -/
noncomputable def fixVal (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (u : Fin k → ℝ) (TRv : Fin k → Fin k → ℝ) (res : StockResult n k) (wF : Bool)
    (i ℓ : Fin k) : ℝ :=
  TRv i ℓ + (V (buyer i)).val (chartSet regs (fixedC res wF ℓ)) / u i

/-- The largest fixed value of an open label of row `i`. -/
noncomputable def cmaxVal (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (u : Fin k → ℝ) (TRv : Fin k → Fin k → ℝ) (res : StockResult n k) (wF : Bool)
    (G : Finset (Fin k × Fin k)) (M : Equiv.Perm (Fin k)) (i : Fin k) : ℝ :=
  ((openList G i).map (fixVal regs V buyer u TRv res wF i)).foldl max
    (fixVal regs V buyer u TRv res wF i (M i))

/-- What the front establishes when the template is marked. -/
structure FrontOK (hk : 2 ≤ k) (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (st : StageState n k) (TRv : Fin k → Fin k → ℝ) (u : Fin k → ℝ) (res : StockResult n k)
    (f : Front n k) (regs' : List ℝ) : Prop where
  res_eq : f.res = res
  zero : RegHolds regs' f.zeroR 0
  r_pos : (∃ i, 0 < evalReg regs (res.bReg i)) → 0 < evalReg regs (res.bReg f.r)
  Cmax : ∀ i, RegHolds regs' (f.Cmax i)
    (cmaxVal regs V buyer u TRv res (decide (res.caseTag = .comparable)) st.G st.M i)
  x : ∀ i ℓ, RegHolds regs' (f.x i ℓ)
    (max (cmaxVal regs V buyer u TRv res (decide (res.caseTag = .comparable)) st.G st.M i -
      fixVal regs V buyer u TRv res (decide (res.caseTag = .comparable)) i ℓ) 0)
  tmpl : ∃ regsT, regs <+: regsT ∧ regsT <+: regs' ∧
    (∀ i a, tgtF f i a < regsT.length) ∧
    TemplatePost regsT V (tmplC hk res) buyer f.r u (fun i a => evalReg regsT (tgtF f i a))
      f.tm regs'

/-- The operations of the front. -/
def frontOps (k L : ℕ) : ℕ :=
  1 + k + k * (k * (1005 * (L + 2) + 3)) + k * k + k * (k * 2) + templateOps k (3 * k) (L + 2)

lemma templateOps_mono {k T m m' : ℕ} (h : m ≤ m') : templateOps k T m ≤ templateOps k T m' := by
  unfold templateOps markStepOps
  have h1 : k * (m + 3) ≤ k * (m' + 3) := Nat.mul_le_mul_left _ (by omega)
  have h2 : T * (2 * (T + 1) + 7 * m + 20) ≤ T * (2 * (T + 1) + 7 * m' + 20) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : k * (T + T * (2 * (T + 1) + 7 * m + 20)) ≤ k * (T + T * (2 * (T + 1) + 7 * m' + 20)) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

lemma tgtOf_lt {regs : List ℝ} {x cA cB : Fin k → Fin k → Reg} (hx : ∀ i ℓ, x i ℓ < regs.length)
    (hA : ∀ i s, cA i s < regs.length) (hB : ∀ i s, cB i s < regs.length) (i : Fin k)
    (a : Fin (3 * k)) : tgtOf x cA cB i a < regs.length := by
  unfold tgtOf; split_ifs; exacts [hx _ _, hA _ _, hB _ _]

lemma tgtOf_nonneg {regs : List ℝ} {x cA cB : Fin k → Fin k → Reg}
    (hx : ∀ i ℓ, 0 ≤ evalReg regs (x i ℓ)) (hA : ∀ i s, 0 ≤ evalReg regs (cA i s))
    (hB : ∀ i s, 0 ≤ evalReg regs (cB i s)) (i : Fin k) (a : Fin (3 * k)) :
    0 ≤ evalReg regs (tgtOf x cA cB i a) := by
  unfold tgtOf; split_ifs; exacts [hx _ _, hA _ _, hB _ _]

lemma fgLOf_of_ne_identical {D : StockData k} {res : StockResult n k} {regs : List ℝ}
    (hl : StockLink D res regs) (h : res.caseTag ≠ .identical) : fgLOf res = 2 := by
  rw [hl.case_eq] at h
  have hlen : D.foreground.length = k := by
    rcases D.foreground_length with h0 | h0
    · exfalso
      rcases D.stockCase_cases with ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · exact h h1
      · have h2 := (D.comparable_spec h1).2.1; rw [h0] at h2; have h3 := D.two_le
        simp at h2; omega
      · have h2 := (D.fine_spec h1).2.1; rw [h0] at h2; have h3 := D.two_le
        simp at h2; omega
    · exact h0
  have hne : D.foreground ≠ [] := fun h0 => by rw [h0] at hlen; have := D.two_le; simp at hlen; omega
  unfold fgLOf; rw [hl.fg_eq, ite_eq_right hne]

lemma fgLOf_of_identical {D : StockData k} {res : StockResult n k} {regs : List ℝ}
    (hl : StockLink D res regs) (h : res.caseTag = .identical) : fgLOf res = 0 := by
  rw [hl.case_eq] at h
  unfold fgLOf; rw [hl.fg_eq, (D.identical_spec h).1]; rfl

lemma ShortSplitPost.rebase {regs regs₀ regs' : List ℝ} {B : Finset (Fin n)} {CT : Chart n}
    {bOf : Fin k → Fin n} {r : Fin k} {u : Fin k → ℝ} {Cl Cr : Chart n}
    (h : ShortSplitPost regs₀ V B CT bOf r u Cl Cr regs')
    (hCT : chartSet regs₀ CT = chartSet regs CT) :
    ShortSplitPost regs V B CT bOf r u Cl Cr regs' :=
  ⟨h.left_valid, h.right_valid, h.disjoint, h.union_eq.trans hCT, h.ref_eq, h.split, h.len_sum⟩

/-- `markTemplateAndDebitsM_spec`, with the segment count of an early split on the short prefix
(`ShortSplitPost.len_sum`) restated next to the post. -/
theorem markTemplateAndDebitsM_spec_len {T : ℕ} (hk : 2 ≤ k) {regs : List ℝ} {B : Finset (Fin n)}
    {CT : Chart n} (hC : ChartValid regs V B CT) {bOf : Fin k → Fin n} (hB : ∀ i, bOf i ∈ B)
    (hBk : B.card ≤ k) {r : Fin k} {uR : Fin k → Reg} {u : Fin k → ℝ}
    (hu : ∀ i, RegHolds regs (uR i) (u i)) (hu0 : ∀ i, 0 < u i)
    (hfit : Currency.L_long k * u r ≤ (V (bOf r)).val (chartSet regs CT))
    {tgt : Fin k → Fin T → Reg}
    (htgt : ∀ i a, tgt i a < regs.length ∧ 0 ≤ evalReg regs (tgt i a)) :
    ProgSpec (markTemplateAndDebitsM CT B bOf r uR tgt) V regs (templateQ k T)
      (templateOps k T CT.length) (fun o regs' =>
        TemplateOutcome.Post regs V B CT bOf r u (fun i a => evalReg regs (tgt i a)) o regs' ∧
        ∀ Cl Cr, o = .earlySplitOnShort Cl Cr → Cl.length + Cr.length ≤ CT.length + 1) :=
  (markTemplateAndDebitsM_spec hk hC hB hBk hu hu0 hfit htgt).weaken fun o _ _ h =>
    ⟨h, fun Cl Cr ho => by subst ho; exact h.len_sum⟩

/-- **The front.** -/
theorem frontM_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (st : StageState n k)
    (TR : Fin k → Fin k → Reg) {regs : List ℝ} {Uset : Set ℝ} {res : StockResult n k} {L : ℕ}
    (hPt : StockParts regs V (groupOf buyer) Uset res L) {D : StockData k} {regsL : List ℝ}
    (hl : StockLink D res regsL) {u : Fin k → ℝ} (hu : ∀ i, RegHolds regs (res.uReg i) (u i))
    (hu0 : ∀ i, 0 < u i) (hbR : ∀ i, res.bReg i < regs.length)
    (hcost : ∀ i s, res.costReg i s < regs.length)
    (hcost0 : ∀ i s, 0 ≤ evalReg regs (res.costReg i s)) {TRv : Fin k → Fin k → ℝ}
    (hTR : ∀ i j, RegHolds regs (TR i j) (TRv i j))
    (hfit : ∀ r, Currency.L_long k * u r ≤ (V (buyer r)).val (chartSet regs (tmplC hk res))) :
    ProgSpec (frontM hk buyer st TR res) V regs (templateQ k (3 * k)) (frontOps k L)
      fun fr regs' =>
        (fr.1 = none →
          (∃ r, ShortSplitPost regs V (groupOf buyer) (tmplC hk res) buyer r u fr.2.1 fr.2.2 regs') ∧
          fr.2.1.length + fr.2.2.length ≤ (tmplC hk res).length + 1) ∧
        ∀ f, fr.1 = some f → FrontOK hk regs V buyer st TRv u res f regs' := by
  set wF := decide (res.caseTag = .comparable) with hwF
  have hw : wF = true → fgLOf res = 2 := fun h => by
    refine fgLOf_of_ne_identical hl fun h' => ?_
    rw [hwF, h'] at h; exact absurd h (by decide)
  have hlenO : ∀ i, (openList st.G i).length ≤ k := fun i =>
    (List.length_filter_le _ _).trans (by rw [List.length_finRange])
  have hCTlen : (tmplC hk res).length ≤ L + 2 := hPt.slot_len _
  have htop : templateOps k (3 * k) (res.slot (dslot res 0 (lab0 hk))).length ≤
      templateOps k (3 * k) (L + 2) := templateOps_mono hCTlen
  unfold frontM
  refine ProgSpec.bind_sub (emitConst_spec 0) (Nat.zero_le _) (by unfold frontOps; omega)
    fun zeroR regs₁ hp₁ hz => ?_
  replace hz : RegHolds regs₁ zeroR 0 := RegHolds.of_const hz (by simp)
  refine ProgSpec.bind_sub (findFirstM_spec (c := 1) (P := fun i => 0 < evalReg regs (res.bReg i))
      (List.finRange k) fun i _ => (emitLt_spec hz.1 (lt_length_of_isPrefix hp₁ (hbR i))).weaken
        fun b regs' _ ⟨hr, ht, _⟩ => ⟨hr, by rw [ht, hz.2, evalReg_of_isPrefix hp₁ (hbR i)]⟩)
    (Nat.zero_le _) (by rw [List.length_finRange]; unfold frontOps; omega)
    fun rO regs₂ _ ⟨hr₂, hnone, hsome⟩ => ?_
  subst regs₂
  rw [List.length_finRange]
  -- The fixed values.
  refine ProgSpec.bind_sub (tabulateM_spec (op := k * (1005 * (L + 2) + 3))
      (fun i (f : Fin k → Reg) regs' => ∀ ℓ, RegHolds regs' (f ℓ) (fixVal regs V buyer u TRv res wF i ℓ))
      (fun _ _ _ _ hp h ℓ => (h ℓ).mono hp) fun i regsX hpX => ?_) (Nat.zero_le _)
    (by unfold frontOps; omega) fun fixU regs₃ hp₃ hfix => ?_
  · refine tabulateM_spec (op := 1005 * (L + 2) + 3)
      (fun ℓ r regs' => RegHolds regs' r (fixVal regs V buyer u TRv res wF i ℓ))
      (fun _ _ _ _ hp h => h.mono hp) fun ℓ regsY hpY => ?_
    have hpc := hp₁.trans (hpX.trans hpY)
    obtain ⟨hFv, -, -⟩ := fixedC_facts hPt hl wF hw ℓ
    refine (addValM_spec (hFv.of_isPrefix hpc) (mem_groupOf buyer i) ((hu i).mono hpc)
      (hu0 i).ne' ((hTR i ℓ).mono hpc)).mono le_rfl
      (by have := fixedC_length hPt wF ℓ; omega) fun out regs' _ ho => ?_
    rw [hFv.chartSet_of_isPrefix hpc] at ho; exact ho
  have hp₁₃ := hp₁.trans hp₃
  -- The largest fixed values.
  refine ProgSpec.bind_sub (tabulateM_spec (op := k)
      (fun i r regs' => RegHolds regs' r
        (cmaxVal regs V buyer u TRv res wF st.G st.M i))
      (fun _ _ _ _ hp h => h.mono hp) fun i regsX hpX => ?_) (Nat.zero_le _)
    (by unfold frontOps; omega) fun Cmax regs₄ hp₄ hCm => ?_
  · have hfX := fun ℓ => (hfix i ℓ).mono hpX
    refine (foldMaxM_spec (fixU i (st.M i)) (hfX _).1 ((openList st.G i).map (fixU i))
      fun r hr => by obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hr; exact (hfX ℓ).1).mono le_rfl
      (by rw [List.length_map]; exact hlenO i) fun out regs' _ ho => ⟨ho.1, ?_⟩
    rw [ho.2, cmaxVal, (hfX _).2, List.map_map]
    congr 1
    exact List.map_congr_left fun ℓ _ => (hfX ℓ).2
  -- The debits.
  refine ProgSpec.bind_sub (tabulateM_spec (op := k * 2)
      (fun i (f : Fin k → Reg) regs' => ∀ ℓ, RegHolds regs' (f ℓ)
        (max (cmaxVal regs V buyer u TRv res wF st.G st.M i -
          fixVal regs V buyer u TRv res wF i ℓ) 0))
      (fun _ _ _ _ hp h ℓ => (h ℓ).mono hp) fun i regsX hpX => ?_) (Nat.zero_le _)
    (by unfold frontOps; omega) fun x regs₅ hp₅ hx => ?_
  · refine tabulateM_spec (op := 2) (fun ℓ r regs' => RegHolds regs' r
        (max (cmaxVal regs V buyer u TRv res wF st.G st.M i -
          fixVal regs V buyer u TRv res wF i ℓ) 0))
      (fun _ _ _ _ hp h => h.mono hp) fun ℓ regsY hpY => ?_
    have hc := ((hCm i).mono hpX).mono hpY
    have hf := ((hfix i ℓ).mono (hp₄.trans hpX)).mono hpY
    refine (debitM_spec hc.1 hf.1 (((hz.mono hp₃).mono (hp₄.trans hpX)).mono hpY)).weaken
      fun out regs' _ ho => ⟨ho.1, by rw [ho.2, hc.2, hf.2]⟩
  have hp₁₅ := hp₃.trans (hp₄.trans hp₅)
  have hp₀₅ := hp₁.trans hp₁₅
  -- The template.
  have hCT₅ := (hPt.slot_valid (dslot res 0 (lab0 hk))).of_isPrefix hp₀₅
  have htgt : ∀ i a, tgtOf x (costA res) (costB res) i a < regs₅.length ∧
      0 ≤ evalReg regs₅ (tgtOf x (costA res) (costB res) i a) := fun i a =>
    ⟨tgtOf_lt (fun i ℓ => (hx i ℓ).1) (fun i s => lt_length_of_isPrefix hp₀₅ (hcost _ _))
        (fun i s => lt_length_of_isPrefix hp₀₅ (hcost _ _)) i a,
      tgtOf_nonneg (fun i ℓ => by rw [(hx i ℓ).2]; exact le_max_right _ _)
        (fun i s => by rw [costA, evalReg_of_isPrefix hp₀₅ (hcost _ _)]; exact hcost0 _ _)
        (fun i s => by rw [costB, evalReg_of_isPrefix hp₀₅ (hcost _ _)]; exact hcost0 _ _) i a⟩
  have hspec := markTemplateAndDebitsM_spec_len (T := 3 * k) hk hCT₅ (mem_groupOf buyer)
    (by rw [card_groupOf]) (r := rO.getD (lab0 hk)) (fun i => (hu i).mono hp₀₅) hu0
    (by rw [(hPt.slot_valid _).chartSet_of_isPrefix hp₀₅]; exact hfit _) htgt
  refine ProgSpec.bind_sub hspec le_rfl (by unfold frontOps; omega)
    fun tmo regs₆ hp₆ ⟨hpost, hlenT⟩ => ?_
  cases tmo with
  | earlySplitOnShort Cl Cr =>
    refine ProgSpec.pure_le ⟨fun _ => ⟨⟨_, ShortSplitPost.rebase hpost
      ((hPt.slot_valid _).chartSet_of_isPrefix hp₀₅)⟩, hlenT Cl Cr rfl⟩, fun f h => by cases h⟩
  | marked tm =>
    refine ProgSpec.pure_le ⟨(fun h => by cases h), fun f hf => ?_⟩
    cases hf
    refine ⟨rfl, (hz.mono hp₃).mono (hp₄.trans (hp₅.trans hp₆)), fun ⟨i, hi⟩ => ?_,
      fun i => ((hCm i).mono hp₅).mono hp₆, fun i ℓ => (hx i ℓ).mono hp₆,
      ⟨regs₅, hp₀₅, hp₆, fun i a => (htgt i a).1, hpost⟩⟩
    cases hrO : rO with
    | none => exact absurd hi (hnone hrO i (List.mem_finRange i))
    | some j => exact (hsome j hrO).2

end Front

/-! ## The values of the stock -/

section SlotValues

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma nInvPow_succ_le (hk : 1 ≤ k) (a : ℕ) : nInvPow k (a + 1) ≤ nInvPow k a / 1000 := by
  rw [nInvPow_add, nInvPow_def k 1, pow_one]
  have h1 := N_scale_inv_le hk
  have h2 := nInvPow_pos hk a
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

lemma nInvPow_le_of_le (hk : 1 ≤ k) {a b : ℕ} (h : a ≤ b) : nInvPow k b ≤ nInvPow k a :=
  nInvPow_anti hk h

lemma N_mul_nInvPow (hk : 1 ≤ k) (a : ℕ) : (N_slots k : ℝ) * nInvPow k (a + 1) = nInvPow k a := by
  rw [nInvPow_add, nInvPow_def k 1, pow_one, ← mul_assoc]
  have : (N_slots k : ℝ) * ((N_scale k : ℝ))⁻¹ = 1 := by
    rw [show (N_slots k : ℝ) = (N_scale k : ℝ) from rfl]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact mul_inv_cancel₀ (by rw [N_scale_cast]; positivity)
  rw [mul_comm _ (nInvPow k a), mul_assoc, this, mul_one]

/-- The values of the slots, `B` and the leftover, in units of `U`. -/
structure SlotVals (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n) (u : Fin k → ℝ)
    (regs : List ℝ) (res : StockResult n k) : Prop where
  slot_lo : ∀ s i, nInvPow k 1 - nInvPow k 5001 - 2 * nInvPow k 1001 ≤
    (V (buyer i)).val (chartSet regs (res.slot s)) / u i
  slot_hi : ∀ s i, (V (buyer i)).val (chartSet regs (res.slot s)) / u i ≤ nInvPow k 1
  left_hi : ∀ i, (V (buyer i)).val (chartSet regs res.leftover) / u i ≤ nInvPow k 5000
  b_lo : ∀ i, 0 ≤ (V (buyer i)).val (chartSet regs res.bChart) / u i
  b_hi : ∀ i, (V (buyer i)).val (chartSet regs res.bChart) / u i ≤ 2 * nInvPow k 1001
  cost_other : ∀ i (s : OtherSlot k), evalReg regs (res.costReg i (otherToSlot s)) =
    nInvPow k 1 - (V (buyer i)).val (chartSet regs (res.slot (otherToSlot s))) / u i
  cost_other_le : ∀ i (s : OtherSlot k), 0 ≤ evalReg regs (res.costReg i (otherToSlot s)) ∧
    evalReg regs (res.costReg i (otherToSlot s)) ≤ nInvPow k 5001

lemma SlotVals.mono {buyer : Fin k ↪ Fin n} {u : Fin k → ℝ} {regs regs' : List ℝ}
    {res : StockResult n k} {grp : Finset (Fin n)} {Uset : Set ℝ} {L : ℕ}
    (h : SlotVals V buyer u regs res) (hPt : StockParts regs V grp Uset res L)
    (hc : ∀ i s, res.costReg i s < regs.length) (hp : regs <+: regs') :
    SlotVals V buyer u regs' res := by
  have hs : ∀ s, chartSet regs' (res.slot s) = chartSet regs (res.slot s) :=
    fun s => (hPt.slot_valid s).chartSet_of_isPrefix hp
  have hL := hPt.left_valid.chartSet_of_isPrefix hp
  have hB := hPt.B_valid.chartSet_of_isPrefix hp
  refine ⟨fun s i => by rw [hs]; exact h.slot_lo s i, fun s i => by rw [hs]; exact h.slot_hi s i,
    fun i => by rw [hL]; exact h.left_hi i, fun i => by rw [hB]; exact h.b_lo i,
    fun i => by rw [hB]; exact h.b_hi i, fun i s => ?_, fun i s => ?_⟩
  · rw [hs, evalReg_of_isPrefix hp (hc _ _)]; exact h.cost_other i s
  · rw [evalReg_of_isPrefix hp (hc _ _)]; exact h.cost_other_le i s

lemma slot_cases {k : ℕ} (s : Fin (N_slots k)) : s.val = 0 ∨ ∃ t : OtherSlot k, s = otherToSlot t := by
  rcases Nat.eq_zero_or_pos s.val with h | h
  · exact Or.inl h
  · refine Or.inr ⟨⟨s.val - 1, by have := s.isLt; omega⟩, Fin.ext ?_⟩
    simp only [otherToSlot]; omega

/-- **The values of the stock.** -/
theorem BuiltPost.slotVals (hk : 2 ≤ k) {buyer : Fin k ↪ Fin n} {regs regs' : List ℝ}
    {U : Chart n} {res : StockResult n k} (hb : BuiltPost V buyer regs U res regs')
    (hPt : StockParts regs' V (groupOf buyer) (chartSet regs U) res U.length)
    {D : StockData k} (hl : StockLink D res regs')
    (hu : ∀ i, 0 < (V (buyer i)).val (chartSet regs U)) :
    SlotVals V buyer (fun i => (V (buyer i)).val (chartSet regs U)) regs' res := by
  have hk1 : 1 ≤ k := by omega
  set u : Fin k → ℝ := fun i => (V (buyer i)).val (chartSet regs U) with hudef
  have hF : F_cap k = nInvPow k 1 := stockF_eq k
  have h5001 : F_cap k * invPow k 5000 = nInvPow k 5001 := by
    rw [hF, invPow_eq_nInvPow, ← nInvPow_add]
  have h1001 : F_cap k * invPow k 1000 = nInvPow k 1001 := by
    rw [hF, invPow_eq_nInvPow, ← nInvPow_add]
  have hbv : ∀ i, (V (buyer i)).val (chartSet regs' res.bChart) / u i = D.b i := fun i => by
    rw [hl.b_eq, hb.b_eq]; rfl
  have hbhi : ∀ i, D.b i ≤ 2 * nInvPow k 1001 := fun i => by rw [← h1001]; exact hl.b_small i
  have hother : ∀ i (s : OtherSlot k), evalReg regs' (res.costReg i (otherToSlot s)) =
      nInvPow k 1 - (V (buyer i)).val (chartSet regs' (res.slot (otherToSlot s))) / u i :=
    fun i s => by rw [hb.cost_eq i s, normVal, hF]
  have hotherle : ∀ i (s : OtherSlot k), 0 ≤ evalReg regs' (res.costReg i (otherToSlot s)) ∧
      evalReg regs' (res.costReg i (otherToSlot s)) ≤ nInvPow k 5001 := fun i s => by
    rw [← hl.c_eq, ← h5001]; exact hl.costs_small i s
  -- The slot of `W_0` holds `B` apart.
  have hslot0 : ∀ (s : Fin (N_slots k)), s.val = 0 → ∀ i,
      (V (buyer i)).val (chartSet regs' (res.slot s)) / u i =
        nInvPow k 1 - evalReg regs' (res.costReg i s) - D.b i := by
    intro s hs i
    have h := hb.cost0_eq i s hs
    rw [normVal, chartSet_append, (V (buyer i)).val_union_disjoint (hPt.B_slot s)
      (hPt.slot_valid s).measurableSet, add_div, hbv, hF] at h
    linarith
  have hlo : ∀ s i, nInvPow k 1 - nInvPow k 5001 - (if s.val = 0 then D.b i else 0) ≤
      (V (buyer i)).val (chartSet regs' (res.slot s)) / u i := by
    intro s i
    rcases slot_cases s with hs | ⟨t, rfl⟩
    · rw [hslot0 s hs i, ite_eq_left hs]
      have := (hl.cost0_small i s hs).2; rw [h5001] at this; linarith
    · have := (hotherle i t).2
      rw [hother i t] at this
      rw [ite_eq_right (otherToSlot_val_ne_zero t)]
      linarith
  refine ⟨fun s i => ?_, fun s i => ?_, fun i => ?_, fun i => by rw [hbv]; exact D.b_nonneg i,
    fun i => by rw [hbv]; exact hbhi i, hother, hotherle⟩
  · have := hlo s i
    split_ifs at this
    · linarith [hbhi i]
    · linarith [nInvPow_pos hk1 1001]
  · rcases slot_cases s with hs | ⟨t, rfl⟩
    · rw [hslot0 s hs i]
      have := (hl.cost0_small i s hs).1
      linarith [D.b_nonneg i]
    · have := (hotherle i t).1
      rw [hother i t] at this; linarith
  · -- The leftover: `U` is `B`, the slots and the leftover.
    have hui := hu i
    have hcov := hPt.cover
    have hmeasS : ∀ s, MeasurableSet (chartSet regs' (res.slot s)) :=
      fun s => (hPt.slot_valid s).measurableSet
    have hdisjS : Pairwise (Function.onFun Disjoint fun s => chartSet regs' (res.slot s)) :=
      fun s t hst => hPt.slot_disj s t hst
    have hsum : (V (buyer i)).val (⋃ s, chartSet regs' (res.slot s)) =
        ∑ s, (V (buyer i)).val (chartSet regs' (res.slot s)) :=
      MeasureTheory.measureReal_iUnion_fintype hdisjS hmeasS
    have hBU : Disjoint (chartSet regs' res.bChart) (⋃ s, chartSet regs' (res.slot s)) :=
      Set.disjoint_iUnion_right.mpr fun s => hPt.B_slot s
    have hLU : Disjoint (chartSet regs' res.bChart ∪ ⋃ s, chartSet regs' (res.slot s))
        (chartSet regs' res.leftover) :=
      Disjoint.union_left hPt.B_left (Set.disjoint_iUnion_left.mpr fun s => (hPt.left_slot s).symm)
    have hUval : u i = (V (buyer i)).val (chartSet regs' res.bChart) +
        ∑ s, (V (buyer i)).val (chartSet regs' (res.slot s)) +
        (V (buyer i)).val (chartSet regs' res.leftover) := by
      show (V (buyer i)).val (chartSet regs U) = _
      rw [← hcov, (V (buyer i)).val_union_disjoint hLU hPt.left_valid.measurableSet,
        (V (buyer i)).val_union_disjoint hBU (MeasurableSet.iUnion hmeasS), hsum]
    have hsumlo : (N_slots k : ℝ) * (nInvPow k 1 - nInvPow k 5001) - D.b i ≤
        ∑ s, (V (buyer i)).val (chartSet regs' (res.slot s)) / u i := by
      have h1 : ∑ s : Fin (N_slots k), (nInvPow k 1 - nInvPow k 5001 -
          (if s.val = 0 then D.b i else 0)) ≤
          ∑ s, (V (buyer i)).val (chartSet regs' (res.slot s)) / u i :=
        Finset.sum_le_sum fun s _ => hlo s i
      have h2 : ∑ s : Fin (N_slots k), (if s.val = 0 then D.b i else 0) = D.b i := by
        have hN : 0 < N_slots k := by unfold N_slots; omega
        rw [Finset.sum_eq_single ⟨0, hN⟩ (fun s _ hs => by
          rw [ite_eq_right]; exact fun h => hs (Fin.ext h)) (by simp)]
        simp
      rw [Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      exact h1
    have hNF : (N_slots k : ℝ) * nInvPow k 1 = 1 := by
      have := N_mul_nInvPow hk1 0; rw [show 0 + 1 = 1 from rfl] at this
      rw [this, nInvPow_def, pow_zero]
    have hN5 : (N_slots k : ℝ) * nInvPow k 5001 = nInvPow k 5000 := N_mul_nInvPow hk1 5000
    have hdiv : 1 = (V (buyer i)).val (chartSet regs' res.bChart) / u i +
        ∑ s, (V (buyer i)).val (chartSet regs' (res.slot s)) / u i +
        (V (buyer i)).val (chartSet regs' res.leftover) / u i := by
      rw [← Finset.sum_div, ← add_div, ← add_div, ← hUval, div_self hui.ne']
    rw [hbv] at hdiv
    nlinarith

end SlotValues

/-! ## The debits at the entry matching -/

section EntryDebit

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The variation `δ = F N⁻⁵⁰⁰⁰ + 2 F N⁻¹⁰⁰⁰` of a slot value, and the bound
`Δ = 1004 δ + N⁻⁵⁰⁰⁰` on the variation of a fixed value. -/
noncomputable def slotVar (k : ℕ) : ℝ := nInvPow k 5001 + 2 * nInvPow k 1001
noncomputable def fixVar (k : ℕ) : ℝ := 1004 * slotVar k + nInvPow k 5000

lemma nInvPow_nonneg (k e : ℕ) : 0 ≤ nInvPow k e := by
  rw [nInvPow_def]; positivity

lemma sum_diff_le {α : Type*} (f g : α → ℝ) {δ : ℝ} (h : ∀ a, f a - g a ≤ δ) :
    ∀ l : List α, (l.map f).sum - (l.map g).sum ≤ l.length * δ
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := sum_diff_le f g h l
    have := h a
    push_cast; linarith

lemma list_sum_map_div {α : Type*} (f : α → ℝ) (c : ℝ) :
    ∀ l : List α, (l.map fun x => f x / c).sum = (l.map f).sum / c
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, list_sum_map_div f c l, add_div]

lemma bodyVal_eq (regs : List ℝ) (v : CakeValuation) (res : StockResult n k) (ℓ : Fin k) :
    bodyVal regs v res ℓ = ((bodyLayers (fgLOf res)).map fun l => v.val (chartSet regs (res.layer l ℓ))).sum +
      (if ℓ.val = 0 then v.val (chartSet regs res.leftover) else 0) := by
  unfold bodyVal bodyList
  rw [List.map_append, List.sum_append, List.map_map]
  congr 1
  split_ifs <;> simp

/-- **Fixed values vary little.** -/
theorem fixedC_diff_le {buyer : Fin k ↪ Fin n} {u : Fin k → ℝ} (hu0 : ∀ i, 0 < u i)
    {regs : List ℝ} {Uset : Set ℝ} {res : StockResult n k} {L : ℕ}
    (hPt : StockParts regs V (groupOf buyer) Uset res L) {D : StockData k} {regsL : List ℝ}
    (hl : StockLink D res regsL) (hsv : SlotVals V buyer u regs res) (wF : Bool)
    (hw : wF = true → fgLOf res = 2) (i ℓ ℓ' : Fin k) :
    (V (buyer i)).val (chartSet regs (fixedC res wF ℓ)) / u i -
      (V (buyer i)).val (chartSet regs (fixedC res wF ℓ')) / u i ≤ fixVar k := by
  set v := V (buyer i)
  obtain ⟨hF₁, hd₁, -⟩ := fixedC_facts hPt hl wF hw ℓ
  obtain ⟨hF₂, hd₂, -⟩ := fixedC_facts hPt hl wF hw ℓ'
  have hv₁ := cv_flatten_parts hF₁
  have hv₂ := cv_flatten_parts hF₂
  rw [val_fixedC hv₁.1 hd₁ v, val_fixedC hv₂.1 hd₂ v, bodyVal_eq, bodyVal_eq]
  have hslot : ∀ s s', v.val (chartSet regs (res.slot s)) / u i -
      v.val (chartSet regs (res.slot s')) / u i ≤ slotVar k := fun s s' => by
    have := hsv.slot_hi s i; have := hsv.slot_lo s' i; unfold slotVar; linarith
  have hbody := sum_diff_le (fun l => v.val (chartSet regs (res.layer l ℓ)) / u i)
    (fun l => v.val (chartSet regs (res.layer l ℓ')) / u i) (fun l => hslot _ _)
    (bodyLayers (fgLOf res))
  rw [list_sum_map_div, list_sum_map_div] at hbody
  have hlen : ((bodyLayers (fgLOf res)).length : ℝ) ≤ 1000 := by
    exact_mod_cast bodyLayers_length _
  have hsv0 : 0 ≤ slotVar k := by
    unfold slotVar; have := nInvPow_nonneg k 5001; have := nInvPow_nonneg k 1001; positivity
  have hleft : (if ℓ.val = 0 then v.val (chartSet regs res.leftover) else 0) / u i -
      (if ℓ'.val = 0 then v.val (chartSet regs res.leftover) else 0) / u i ≤ nInvPow k 5000 := by
    have h1 := hsv.left_hi i
    have h2 : 0 ≤ v.val (chartSet regs res.leftover) / u i := div_nonneg (v.val_nonneg _) (hu0 i).le
    split_ifs <;> simp only [zero_div, sub_zero, zero_sub, sub_self] <;> linarith [nInvPow_nonneg k 5000]
  have hd0 := hslot (dslot res 0 ℓ) (dslot res 0 ℓ')
  have hpay := hslot (dslot res 1 ℓ) (dslot res 1 ℓ')
  have hfg : (if wF then v.val (chartSet regs (fgAC res ℓ)) + v.val (chartSet regs (fgBC res ℓ)) else 0) / u i -
      (if wF then v.val (chartSet regs (fgAC res ℓ')) + v.val (chartSet regs (fgBC res ℓ')) else 0) / u i ≤
        2 * slotVar k := by
    split_ifs
    · have h1 := hslot (res.park (layIdx 0, ℓ)) (res.park (layIdx 0, ℓ'))
      have h2 := hslot (res.park (layIdx 1, ℓ)) (res.park (layIdx 1, ℓ'))
      simp only [fgAC, fgBC, StockResult.layer] at h1 h2 ⊢
      rw [add_div, add_div]; linarith
    · simp only [zero_div, sub_self]; linarith
  unfold fixVar
  simp only [d0C, payC] at hd0 hpay ⊢
  rw [add_div, add_div, add_div, add_div, add_div, add_div, add_div, add_div]
  have hbody' : ((bodyLayers (fgLOf res)).map fun l => v.val (chartSet regs (res.layer l ℓ))).sum / u i -
      ((bodyLayers (fgLOf res)).map fun l => v.val (chartSet regs (res.layer l ℓ'))).sum / u i ≤
      1000 * slotVar k := hbody.trans (mul_le_mul_of_nonneg_right hlen hsv0)
  linarith

lemma foldl_max_le {l : List ℝ} {a c : ℝ} (ha : a ≤ c) (hl : ∀ x ∈ l, x ≤ c) : l.foldl max a ≤ c := by
  induction l generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    exact ih (max_le ha (hl y List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem _ hx)

lemma cmaxVal_ge {regs : List ℝ} {buyer : Fin k ↪ Fin n} {u : Fin k → ℝ}
    {TRv : Fin k → Fin k → ℝ} {res : StockResult n k} {wF : Bool} {G : Finset (Fin k × Fin k)}
    {M : Equiv.Perm (Fin k)} {i ℓ : Fin k} (hℓ : (i, ℓ) ∈ G) :
    fixVal regs V buyer u TRv res wF i ℓ ≤ cmaxVal regs V buyer u TRv res wF G M i :=
  le_foldl_max (List.mem_map.mpr ⟨ℓ, mem_openList.mpr hℓ, rfl⟩) _

/-- **The debits at the entry matching** are at most `τ_k + Δ`. -/
theorem entry_debit_le {buyer : Fin k ↪ Fin n} {u : Fin k → ℝ} (hu0 : ∀ i, 0 < u i)
    {regs : List ℝ} {Uset : Set ℝ} {res : StockResult n k} {L : ℕ}
    (hPt : StockParts regs V (groupOf buyer) Uset res L) {D : StockData k} {regsL : List ℝ}
    (hl : StockLink D res regsL) (hsv : SlotVals V buyer u regs res) (wF : Bool)
    (hw : wF = true → fgLOf res = 2) {TRv : Fin k → Fin k → ℝ} {G : Finset (Fin k × Fin k)}
    {M : Equiv.Perm (Fin k)}
    (hentry : ∀ i j, (i, j) ∈ G → TRv i j - TRv i (M i) ≤ Section4.tau k) (i : Fin k) :
    cmaxVal regs V buyer u TRv res wF G M i - fixVal regs V buyer u TRv res wF i (M i) ≤
      Section4.tau k + fixVar k := by
  have hτ := tau_nonneg k
  have hΔ : 0 ≤ fixVar k := by
    unfold fixVar slotVar
    have h1 := nInvPow_nonneg k 5001
    have h2 := nInvPow_nonneg k 1001
    have h3 := nInvPow_nonneg k 5000
    positivity
  suffices h : cmaxVal regs V buyer u TRv res wF G M i ≤
      fixVal regs V buyer u TRv res wF i (M i) + (Section4.tau k + fixVar k) by linarith
  refine foldl_max_le (by linarith) fun x hx => ?_
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hx
  have h1 := hentry i ℓ (mem_openList.mp hℓ)
  have h2 := fixedC_diff_le hu0 hPt hl hsv wF hw i ℓ (M i)
  unfold fixVal
  linarith

/-- `τ_k + Δ < L_s / 2`. -/
theorem tau_fixVar_lt (hk : 2 ≤ k) : Section4.tau k + fixVar k < Currency.L_short k / 2 := by
  have hk1 : 1 ≤ k := by omega
  have hLs : Currency.L_short k = 20 * nInvPow k 9 := by
    rw [Currency.L_short_eq, currencyPow_eq]
  have htau : Section4.tau k = nInvPow k 12 := by rw [nInvPow_def, tau_eq]
  have h10 := nInvPow_succ_le hk1 9
  have h11 := nInvPow_succ_le hk1 10
  have h12 := nInvPow_succ_le hk1 11
  have h9 := nInvPow_pos hk1 9
  have a1 : nInvPow k 5001 ≤ nInvPow k 11 := nInvPow_anti hk1 (by norm_num)
  have a2 : nInvPow k 1001 ≤ nInvPow k 11 := nInvPow_anti hk1 (by norm_num)
  have a3 : nInvPow k 5000 ≤ nInvPow k 11 := nInvPow_anti hk1 (by norm_num)
  rw [hLs, htau]
  unfold fixVar slotVar
  have h10' : nInvPow k (9 + 1) = nInvPow k 10 := rfl
  have h11' : nInvPow k (10 + 1) = nInvPow k 11 := rfl
  have h12' : nInvPow k (11 + 1) = nInvPow k 12 := rfl
  rw [h10'] at h10; rw [h11'] at h11; rw [h12'] at h12
  nlinarith

end EntryDebit

/-! ## Tables, payments and the row tests -/

section Rows

variable {k : ℕ} {V : Fin n → CakeValuation}

theorem tablesM_spec (f : Front n k) (terms : Fin k → Fin k → List (Fin (3 * k)))
    (C : Fin k → Reg) {regs : List ℝ} (hnom : ∀ i a, f.tm.nom i a < regs.length)
    (hz : f.zeroR < regs.length) (htgt : ∀ i a, tgtF f i a < regs.length)
    (hC : ∀ i, C i < regs.length) (hterms : ∀ i ℓ, (terms i ℓ).length ≤ 3) :
    ProgSpec (tablesM f terms C) V regs 0 (k * (k * 3) + k * (k * 3)) fun tabs regs' =>
      (∀ i ℓ, RegHolds regs' (tabs.1 i ℓ)
        (evalReg regs f.zeroR - ((terms i ℓ).map fun a => evalReg regs (f.tm.nom i a)).sum)) ∧
      (∀ i ℓ, RegHolds regs' (tabs.2 i ℓ)
        (evalReg regs (C i) - ((terms i ℓ).map fun a => evalReg regs (tgtF f i a)).sum)) := by
  unfold tablesM
  refine ProgSpec.bind_sub (tabulateM_spec (op := k * 3)
      (fun i (g : Fin k → Reg) regs' => ∀ ℓ, RegHolds regs' (g ℓ)
        (evalReg regs f.zeroR - ((terms i ℓ).map fun a => evalReg regs (f.tm.nom i a)).sum))
      (fun _ _ _ _ hp h ℓ => (h ℓ).mono hp) fun i regsX hpX => ?_) (Nat.zero_le _) (by omega)
    fun TN regs₁ hp₁ hTN => ?_
  · refine tabulateM_spec (op := 3) (fun ℓ r regs' => RegHolds regs' r
        (evalReg regs f.zeroR - ((terms i ℓ).map fun a => evalReg regs (f.tm.nom i a)).sum))
      (fun _ _ _ _ hp h => h.mono hp) fun ℓ regsY hpY => ?_
    have hpc := hpX.trans hpY
    refine (subSumM_spec (f.tm.nom i) (terms i ℓ) f.zeroR (lt_length_of_isPrefix hpc hz)
      fun a _ => lt_length_of_isPrefix hpc (hnom i a)).mono le_rfl (hterms i ℓ)
      fun out regs' _ ho => ⟨ho.1, ?_⟩
    rw [ho.2, evalReg_of_isPrefix hpc hz]
    congr 2
    exact List.map_congr_left fun a _ => evalReg_of_isPrefix hpc (hnom i a)
  refine ProgSpec.bind_sub (tabulateM_spec (op := k * 3)
      (fun i (g : Fin k → Reg) regs' => ∀ ℓ, RegHolds regs' (g ℓ)
        (evalReg regs (C i) - ((terms i ℓ).map fun a => evalReg regs (tgtF f i a)).sum))
      (fun _ _ _ _ hp h ℓ => (h ℓ).mono hp) fun i regsX hpX => ?_) (Nat.zero_le _) (by omega)
    fun TB regs₂ hp₂ hTB => ProgSpec.pure_le ⟨fun i ℓ => (hTN i ℓ).mono hp₂, hTB⟩
  · refine tabulateM_spec (op := 3) (fun ℓ r regs' => RegHolds regs' r
        (evalReg regs (C i) - ((terms i ℓ).map fun a => evalReg regs (tgtF f i a)).sum))
      (fun _ _ _ _ hp h => h.mono hp) fun ℓ regsY hpY => ?_
    have hpc := hp₁.trans (hpX.trans hpY)
    refine (subSumM_spec (tgtF f i) (terms i ℓ) (C i) (lt_length_of_isPrefix hpc (hC i))
      fun a _ => lt_length_of_isPrefix hpc (htgt i a)).mono le_rfl (hterms i ℓ)
      fun out regs' _ ho => ⟨ho.1, ?_⟩
    rw [ho.2, evalReg_of_isPrefix hpc (hC i)]
    congr 2
    exact List.map_congr_left fun a _ => evalReg_of_isPrefix hpc (htgt i a)

/-- Where a witness piece of an alignment lies: in the template, in the spare, or a payment
prefix. -/
def PieceLoc (po : PaymentsOut n k) : PieceSrc n → Prop
  | .tmpl _ _ => True
  | .spare _ _ => True
  | .chart C => ∃ j, C = po.pay j

/-- The first piece of an alignment witness: a template interval or a payment prefix. -/
def PieceShape (po : PaymentsOut n k) (p : PieceSrc n) : Prop :=
  (∃ lo hi, p = .tmpl lo hi) ∨ ∃ j, p = .chart (po.pay j)

lemma PieceShape.loc {po : PaymentsOut n k} {p : PieceSrc n} (h : PieceShape po p) :
    PieceLoc po p := by
  rcases h with ⟨lo, hi, rfl⟩ | ⟨j, rfl⟩
  · trivial
  · exact ⟨j, rfl⟩

/-- The shapes of a witness of the row tests: the first piece is a template interval or a payment
prefix, and the second piece is a spare interval. -/
def WitShape (po : PaymentsOut n k) (w : WitRec n) : Prop :=
  PieceShape po w.p₁ ∧ ∃ lo hi, w.p₂ = .spare lo hi

/-- What an alignment of a tested edge gives, at one register file: the interval `E_{ij}` on the
spare, its value to the row and to the reference row, the excess `v_i(E_{ij}) - g_{ij}`, and the
witness when the excess is positive. -/
structure AlignFacts (regs : List ℝ) (V : Fin n → CakeValuation) (grp : Finset (Fin n))
    (CT CS : Chart n) (buyer : Fin k ↪ Fin n) (r i : Fin k) (u : Fin k → ℝ) (g sl : ℝ)
    (po : PaymentsOut n k) (al : AlignOut n k) : Prop where
  interval : IntervalValid regs CS al.end2.1 al.end1.1
  vE : RegHolds regs al.vER ((V (buyer i)).val (intervalSet regs CS al.end2.1 al.end1.1) / u i)
  ref : (V (buyer r)).val (intervalSet regs CS al.end2.1 al.end1.1) / u r = sl
  excess : RegHolds regs al.excessR (evalReg regs al.vER - g)
  wit_none : evalReg regs al.excessR ≤ 0 → al.wit = none
  wit : ∀ W, al.wit = some W → WitOK regs V grp CT CS buyer r u i (witOfAlign r i W) ∧
    evalReg regs al.excessR / (8 * (Currency.N_slots k : ℝ)) ≤
      ((witOfAlign r i W).toW regs).disc ∧ PieceShape po W.piece ∧ ∃ lo hi, W.mate = .spare lo hi
  wit_some : 0 < evalReg regs al.excessR → al.wit.isSome

lemma pieceShape_of_mem {CT : Chart n} {T : ℕ} {tm : TemplateMarks k T} {po : PaymentsOut n k}
    {terms : Fin k → Fin k → List (Fin T)} {i j : Fin k} {z : AlignPiece n}
    (hz : z ∈ edgeList1 CT tm po terms i j ++ edgeList2 CT tm po terms i j) :
    PieceShape po z.src := by
  simp only [edgeList1, edgeList2, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with ((⟨t, _, rfl⟩ | rfl | rfl) | (⟨t, _, rfl⟩ | rfl | rfl)) <;>
    first | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩

/-- **The row test of a row, and the alignment of its tested edge.** -/
theorem testRowM_spec (hk : 2 ≤ k) {regs₀ regsA regs₁ regsB regs : List ℝ}
    {grp : Finset (Fin n)} {CT CS : Chart n} (hCT : ChartValid regs₀ V grp CT)
    (hCS : ChartValid regs V grp CS) (hneS : CS ≠ []) {buyer : Fin k ↪ Fin n}
    (hB : ∀ j, buyer j ∈ grp) {r : Fin k} {uR : Fin k → Reg} {u : Fin k → ℝ}
    (hu : ∀ j, RegHolds regs (uR j) (u j)) (hu0 : ∀ j, 0 < u j)
    {x : Fin k → Fin (3 * k) → ℝ} {tm : TemplateMarks k (3 * k)}
    (hTP : TemplatePost regs₀ V CT buyer r u x tm regsA) (hAz : regsA <+: regs)
    {G : Finset (Fin k × Fin k)} {TN c base : Fin k → Fin k → ℝ} {PC : Fin k → Chart n}
    {po : PaymentsOut n k}
    (hPP : PaymentsPost regs₁ V grp buyer r u (Section3.openRel G) TN c base PC po regsB)
    (hBz : regsB <+: regs) {terms : Fin k → Fin k → List (Fin (3 * k))}
    (hterms : ∀ i ℓ, (terms i ℓ).length ≤ 3) (hTN : ∀ i ℓ, TN i ℓ = -c i ℓ)
    (hcost : ∀ i ℓ, c i ℓ = ((terms i ℓ).map fun t => evalReg regsA (tm.nom i t)).sum)
    {C : Fin k → ℝ} (hbase : ∀ i ℓ, base i ℓ = C i - ((terms i ℓ).map (x i)).sum) {m : ℕ}
    (hmT : CT.length ≤ m) (hmS : CS.length ≤ m) (hmP : ∀ ℓ, (po.pay ℓ).length ≤ m)
    (hSfit : 5 * Currency.L_long k * u r ≤ (V (buyer r)).val (chartSet regs CS))
    (marks : Finset (Fin k × Fin k)) {aR zeroR : Reg} {bR thR : Fin k → Reg}
    (ha : aR < regs.length) (hz : RegHolds regs zeroR 0) (hb : ∀ i, bR i < regs.length)
    (hth : ∀ i, thR i < regs.length) (i : Fin k) :
    ProgSpec (testRowM CT CS buyer r uR tm po terms G marks aR zeroR bR thR i) V regs (alignQ k)
      (2 * k + 3 + k + alignOps k m) fun out regs' =>
      ∃ jm : Fin k, (i, jm) ∈ G ∧
        RegHolds regs' out.1 (edgeVal regs marks aR bR po.gapR i jm) ∧
        edgeVal regs marks aR bR po.gapR i (po.M i) ≤ edgeVal regs marks aR bR po.gapR i jm ∧
        (∀ j, (i, j) ∈ G → edgeVal regs marks aR bR po.gapR i j ≤
          edgeVal regs marks aR bR po.gapR i jm) ∧
        (out.2 = none → edgeVal regs marks aR bR po.gapR i jm ≤ evalReg regs (thR i)) ∧
        ∀ j al, out.2 = some (j, al) → j = jm ∧
          evalReg regs (thR i) < edgeVal regs marks aR bR po.gapR i jm ∧
          ∃ regsC, regs <+: regsC ∧ regsC <+: regs' ∧
            AlignFacts regsC V grp CT CS buyer r i u (evalReg regs (po.gapR i j))
              (TN i (po.M i) + evalReg regs (po.pR (po.M i)) - evalReg regs (po.pR j) - TN i j)
              po al := by
  have hgap : ∀ i j, po.gapR i j < regs.length := fun i j =>
    lt_length_of_isPrefix hBz (hPP.gap_reg i j).1
  have hMopen : ∀ i, (i, po.M i) ∈ G := fun i =>
    Section3.openRel_eq_true.mp (hPP.facts.isOpen i)
  unfold testRowM
  refine ProgSpec.bind_sub (rowTestM_spec G marks po.M i ha hz hb hgap (hth i)) (Nat.zero_le _)
    (by omega) fun t regs₂ hp₂ ⟨hjm, hrv, hge, hall, htrig⟩ => ?_
  have hjmG : (i, t.1) ∈ G := by
    rcases hjm with h | h
    · rw [h]; exact hMopen i
    · exact h
  refine ProgSpec.ite' (fun htt => ?_) (fun htt => ProgSpec.pure_le ⟨t.1, hjmG, hrv, hge, hall,
    fun _ => not_lt.mp fun h => htt (htrig.mpr h), fun j al h => by cases h⟩)
  have hp₂' := hBz.trans hp₂
  refine ProgSpec.bind_sub (alignTestedEdgeM_spec hk hCT (hCS.of_isPrefix hp₂) hneS hB
    (fun j => (hu j).mono hp₂) hu0 hTP (hAz.trans hp₂) hPP hp₂' hterms hTN hcost hbase hmT hmS hmP
    (by rw [hCS.chartSet_of_isPrefix hp₂]; exact hSfit) i t.1) le_rfl (by omega)
    fun al regs₃ hp₃ ⟨hal, hopen, hsome⟩ => ProgSpec.pure_le ⟨t.1, hjmG, hrv.mono hp₃, hge, hall,
      (fun h => by cases h), fun j al' h => ?_⟩
  cases h
  refine ⟨rfl, htrig.mp htt, regs₃, hp₂.trans hp₃, List.prefix_refl _, ?_⟩
  obtain ⟨hIV, hrefE⟩ := hopen (Section3.openRel_eq_true.mpr hjmG)
  have hpv : ∀ ℓ, evalReg regs₂ (po.pR ℓ) = evalReg regs (po.pR ℓ) := fun ℓ =>
    evalReg_of_isPrefix hp₂ (lt_length_of_isPrefix hBz (hPP.p_lt ℓ))
  have hgv : evalReg regs₂ (po.gapR i t.1) = evalReg regs (po.gapR i t.1) :=
    evalReg_of_isPrefix hp₂ (hgap i t.1)
  have hCS₃ := hCS.of_isPrefix (hp₂.trans hp₃)
  have hvE : RegHolds regs₃ al.vER
      ((V (buyer i)).val (intervalSet regs₃ CS al.end2.1 al.end1.1) / u i) := by
    refine ⟨hal.vE_reg.1, ?_⟩
    rw [hal.vE_reg.2, hal.end1_val.2, hal.end2_val.2, val_intervalSet hCS₃ hIV, sub_div]
  refine ⟨hIV, hvE, ?_, ?_, hal.none_of_le, fun W hW => ?_, hsome⟩
  · rw [hrefE, hpv, hpv]
  · rw [← hgv]; exact hal.excess_reg
  · obtain ⟨⟨z, hz, hzsrc⟩, hpiece, hmate, hmatev, hrefeq, hzr, hzpr, hdisc⟩ := hal.wit W hW
    refine ⟨⟨hpiece, hmatev, hzr r, hrefeq, hzr i, hzpr i⟩, ?_, ?_, hmate⟩
    · show _ ≤ |evalReg regs₃ (W.zR i) - evalReg regs₃ (W.zpR i)|
      rw [(hzr i).2, (hzpr i).2]; exact hdisc
    · rw [← hzsrc]; exact pieceShape_of_mem hz

end Rows

/-! ## Pricing a placement -/

section Pricing

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma tgtF_bg (f : Front n k) (i ℓ : Fin k) : tgtF f i (bgIdx ℓ) = f.x i ℓ := by
  unfold tgtF tgtOf bgIdx
  rw [dite_eq_left ℓ.isLt]

lemma tgtF_fgA (f : Front n k) (i s : Fin k) : tgtF f i (fgIdxA s) = costA f.res i s := by
  unfold tgtF tgtOf fgIdxA
  split_ifs with h1 h2
  · exact absurd h1 (by simp)
  · congr 1; ext; simp
  · exact absurd h2 (by have := s.isLt; simp; omega)

lemma tgtF_fgB (f : Front n k) (i s : Fin k) : tgtF f i (fgIdxB s) = costB f.res i s := by
  unfold tgtF tgtOf fgIdxB
  split_ifs with h1 h2
  · exact absurd h1 (by simp; omega)
  · exact absurd h2 (by simp)
  · congr 1; ext; simp

/-- **Realizing the credits of a placement.** -/
theorem priceM_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (st : StageState n k) (f : Front n k)
    {regs : List ℝ} {u : Fin k → ℝ} (hu : ∀ i, RegHolds regs (f.res.uReg i) (u i))
    (hu0 : ∀ i, 0 < u i) {TN TB : Fin k → Fin k → Reg} {TNv : Fin k → Fin k → ℝ}
    (hTN : ∀ i j, RegHolds regs (TN i j) (TNv i j)) {c : Fin k → Fin k → ℝ}
    (hNom : NominalTableOK (Section3.openRel st.G) TNv c st.M)
    (hTB : ∀ i j, TB i j < regs.length)
    (hPC : ∀ j, ChartValid regs V (groupOf buyer) (payC f.res j))
    (hPfit : ∀ j, 3 * (k : ℝ) ^ 2 * Currency.L_short k * u f.r ≤
      (V (buyer f.r)).val (chartSet regs (payC f.res j)))
    {L : ℕ} (hmP : ∀ j, (payC f.res j).length ≤ L + 2) :
    ProgSpec (priceM buyer st f TN TB) V regs (paymentsQ k) (paymentsOps k (L + 2))
      fun po regs' => PaymentsPost regs V (groupOf buyer) buyer f.r u
        (Section3.openRel st.G) TNv c (fun i j => evalReg regs (TB i j)) (payC f.res) po regs' := by
  have hTNv : (fun i j => evalReg regs (TN i j)) = TNv := funext fun i => funext fun j => (hTN i j).2
  have h := realizeNominalPlacementPaymentsM_spec hk (mem_groupOf buyer) (by rw [card_groupOf]) hu
    hu0 (fun i j => (hTN i j).1) (hTNv ▸ hNom) hTB hPC hPfit hmP
  rw [hTNv] at h
  exact h

/-- The payment cuts of a placement. -/
lemma PaymentsPost.payCuts {regs regs' : List ℝ} {grp : Finset (Fin n)} {buyer : Fin k ↪ Fin n}
    {r : Fin k} {u : Fin k → ℝ} {G : Fin k → Fin k → Bool} {TN c base : Fin k → Fin k → ℝ}
    {res : StockResult n k} {po : PaymentsOut n k}
    (h : PaymentsPost regs V grp buyer r u G TN c base (payC res) po regs')
    (hPC : ∀ j, ChartValid regs V grp (payC res j)) : PayCuts regs' V grp res po := by
  intro j
  obtain ⟨hb, hl, hr, hd, hun, -, -⟩ := h.pay_cut j
  exact ⟨hl, hr, hd, by rw [hun, (hPC j).chartSet_of_isPrefix hb]⟩

/-- The values of the foreground of a label under a placement. -/
noncomputable def fgListVal (regs : List ℝ) (v : CakeValuation) (res : StockResult n k)
    (P : Option (Section3.Trials.Placement k)) (ℓ : Fin k) : ℝ :=
  ((fgList res P ℓ).map fun C => v.val (chartSet regs C)).sum

/-- **The paid table is the actual table.** If the table before the payments holds, on an open
edge, the entry value plus the body, the first dedicated parent, the payment parent and the
foreground of a label, then the paid table holds the entry value plus the label chart. -/
theorem paid_eq_actual (hk : 2 ≤ k) {regsF regs₀ regs : List ℝ} {grp : Finset (Fin n)}
    {Uset : Set ℝ} {res : StockResult n k} {L : ℕ} (hPtF : StockParts regsF V grp Uset res L)
    (hF0 : regsF <+: regs₀) {D : StockData k}
    {regsL : List ℝ} (hl : StockLink D res regsL) {buyer : Fin k ↪ Fin n} {r : Fin k}
    {u : Fin k → ℝ} {G : Fin k → Fin k → Bool}
    {TN c base : Fin k → Fin k → ℝ} {po : PaymentsOut n k}
    (hPP : PaymentsPost regs₀ V grp buyer r u G TN c base (payC res) po regs)
    (P : Option (Section3.Trials.Placement k)) (hP : P.isSome → fgLOf res = 2)
    {TRv : Fin k → Fin k → ℝ} {i ℓ : Fin k}
    (hbase : base i ℓ = TRv i ℓ + (bodyVal regsF (V (buyer i)) res ℓ +
      (V (buyer i)).val (chartSet regsF (d0C res ℓ)) +
      (V (buyer i)).val (chartSet regsF (payC res ℓ)) + fgListVal regsF (V (buyer i)) res P ℓ) / u i) :
    evalReg regs (po.paidR i ℓ) =
      TRv i ℓ + (V (buyer i)).val (chartSet regs (labelC res (d0C res) po P ℓ)) / u i := by
  have hp00 : regs₀ <+: regs := (hPP.pay_cut ℓ).base
  have hp0 : regsF <+: regs := hF0.trans hp00
  have hPt₀ := hPtF
  have hPt := hPtF.mono hp0
  have hPC0 : ∀ j, ChartValid regs₀ V grp (payC res j) := fun j => (hPtF.slot_valid _).of_isPrefix hF0
  have hpc := PaymentsPost.payCuts hPP hPC0
  have hd0 : ∀ ℓ', ChartValid regs V grp (d0C res ℓ') ∧
      chartSet regs (d0C res ℓ') ⊆ chartSet regs (res.layer (layIdx (fgLOf res)) (id ℓ')) :=
    fun ℓ' => ⟨hPt.slot_valid _, le_rfl⟩
  obtain ⟨hLv, hLd, -, -⟩ := labelC_facts hk hPt hl hd0 hpc P hP ℓ
  have hs : ∀ s, chartSet regs (res.slot s) = chartSet regsF (res.slot s) := fun s =>
    (hPt₀.slot_valid s).chartSet_of_isPrefix hp0
  have hL : chartSet regs res.leftover = chartSet regsF res.leftover :=
    hPt₀.left_valid.chartSet_of_isPrefix hp0
  have hbody : bodyVal regs (V (buyer i)) res ℓ = bodyVal regsF (V (buyer i)) res ℓ := by
    unfold bodyVal
    congr 1
    refine List.map_congr_left fun C hC => ?_
    unfold bodyList at hC
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hC
      show (V (buyer i)).val (chartSet regs (res.slot _)) = (V (buyer i)).val (chartSet regsF (res.slot _))
      rw [hs]
    · split_ifs at hC
      · rw [List.mem_singleton.mp hC, hL]
      · exact absurd hC List.not_mem_nil
  have hfg : fgListVal regs (V (buyer i)) res P ℓ = fgListVal regsF (V (buyer i)) res P ℓ := by
    unfold fgListVal
    congr 1
    refine List.map_congr_left fun C hC => ?_
    cases P with
    | none => exact absurd hC List.not_mem_nil
    | some P =>
      simp only [fgList, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · unfold pieceOne fgAC fgBC; split_ifs <;> exact congrArg _ (hs _)
      · unfold pieceTwo fgAC fgBC; split_ifs <;> exact congrArg _ (hs _)
  have hPCv : (V (buyer i)).val (chartSet regsF (payC res ℓ)) =
      (V (buyer i)).val (chartSet regs (po.pay ℓ)) + (V (buyer i)).val (chartSet regs (po.rest ℓ)) := by
    obtain ⟨_, hr, hd, hun⟩ := hpc ℓ
    have hPCs : chartSet regs (payC res ℓ) = chartSet regsF (payC res ℓ) :=
      (hPtF.slot_valid _).chartSet_of_isPrefix hp0
    rw [← hPCs, ← hun, (V (buyer i)).val_union_disjoint hd hr.measurableSet]
  have hd0v : (V (buyer i)).val (chartSet regsF (d0C res ℓ)) =
      (V (buyer i)).val (chartSet regs (d0C res ℓ)) := by
    rw [d0C, hs]
  rw [val_labelC (cv_flatten_parts hLv).1 hLd, (hPP.paid_reg i ℓ).2, Currency.payRow, hbase,
    hPCv, hd0v, ← hbody, ← hfg]
  unfold fgListVal
  field_simp
  ring

end Pricing

/-! ## The tables of the placements -/

section Configs

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma park_ne_zero {D : StockData k} {res : StockResult n k} {regs : List ℝ}
    (hl : StockLink D res regs) {l : Fin 1000} (hlt : l.val < 10) (s : Fin k) :
    (res.park (l, s)).val ≠ 0 := by
  rw [hl.park_eq]
  exact D.layerParking_spec.2.2 l s (by omega)

/-- The cost of a foreground slot is its shortfall from `F`. -/
lemma cost_fg {buyer : Fin k ↪ Fin n} {u : Fin k → ℝ} {regs : List ℝ} {res : StockResult n k}
    (hsv : SlotVals V buyer u regs res) {D : StockData k} {regsL : List ℝ}
    (hl : StockLink D res regsL) {d : ℕ} (hd : d < 10) (i s : Fin k) :
    evalReg regs (res.costReg i (res.park (layIdx d, s))) =
      nInvPow k 1 - (V (buyer i)).val (chartSet regs (res.layer (layIdx d) s)) / u i ∧
    0 ≤ evalReg regs (res.costReg i (res.park (layIdx d, s))) ∧
    evalReg regs (res.costReg i (res.park (layIdx d, s))) ≤ nInvPow k 5001 := by
  have hne := park_ne_zero hl (l := layIdx d) (by rw [layIdx_val (by omega)]; exact hd) s
  rcases slot_cases (res.park (layIdx d, s)) with h | ⟨t, ht⟩
  · exact absurd h hne
  · rw [ht]
    refine ⟨?_, hsv.cost_other_le i t⟩
    rw [hsv.cost_other i t, StockResult.layer, ht]

/-- **A nominal table of terms.** If every term at the entry matching has a target below
`L_s / 2`, the nominal table is a `NominalTableOK` with the costs of its terms. -/
theorem nominalOK_terms (hk : 2 ≤ k) {regsT regsA : List ℝ} {CT : Chart n}
    {buyer : Fin k ↪ Fin n} {r : Fin k} {u : Fin k → ℝ} {x : Fin k → Fin (3 * k) → ℝ}
    {tm : TemplateMarks k (3 * k)} (hTP : TemplatePost regsT V CT buyer r u x tm regsA)
    (G : Finset (Fin k × Fin k)) (M : Equiv.Perm (Fin k)) (hMopen : ∀ i, (i, M i) ∈ G)
    (terms : Fin k → Fin k → List (Fin (3 * k))) (hterms : ∀ i ℓ, (terms i ℓ).length ≤ 3)
    {TNv : Fin k → Fin k → ℝ}
    (hTNv : ∀ i ℓ, TNv i ℓ = -((terms i ℓ).map fun a => evalReg regsA (tm.nom i a)).sum)
    (hsmall : ∀ i, ∀ a ∈ terms i (M i), x i a < Currency.L_short k / 2) :
    NominalTableOK (Section3.openRel G) TNv
      (fun i ℓ => ((terms i ℓ).map fun a => evalReg regsA (tm.nom i a)).sum) M := by
  refine ⟨hTNv, fun i ℓ _ => List.sum_nonneg fun y hy => ?_,
    fun i => Section3.openRel_eq_true.mpr (hMopen i), ?_⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy; exact hTP.nom_nonneg i a
  · have hrow : ∀ i, ((terms i (M i)).map fun a => evalReg regsA (tm.nom i a)).sum ≤
        3 * Currency.L_short k := by
      intro i
      have h1 : ((terms i (M i)).map fun a => evalReg regsA (tm.nom i a)).sum ≤
          (terms i (M i)).length * Currency.L_short k := by
        refine (List.sum_le_length_nsmul _ _ fun y hy => ?_).trans_eq (by rw [List.length_map, nsmul_eq_mul])
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        exact hTP.nom_small i a ((hsmall i a ha).trans_le (hTP.short_ok i))
      have h2 : ((terms i (M i)).length : ℝ) ≤ 3 := by exact_mod_cast hterms i (M i)
      have := Currency.L_short_pos hk
      nlinarith
    calc ∑ i, ((terms i (M i)).map fun a => evalReg regsA (tm.nom i a)).sum
        ≤ ∑ _i : Fin k, 3 * Currency.L_short k := Finset.sum_le_sum fun i _ => hrow i
      _ = 3 * (k : ℝ) * Currency.L_short k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Configs

section Configs2

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma fixVal_expand {regs : List ℝ} {buyer : Fin k ↪ Fin n} {u : Fin k → ℝ}
    {TRv : Fin k → Fin k → ℝ} {Uset : Set ℝ} {res : StockResult n k} {L : ℕ}
    (hPt : StockParts regs V (groupOf buyer) Uset res L) {D : StockData k} {regsL : List ℝ}
    (hl : StockLink D res regsL) (wF : Bool) (hw : wF = true → fgLOf res = 2) (i ℓ : Fin k) :
    fixVal regs V buyer u TRv res wF i ℓ = TRv i ℓ + (bodyVal regs (V (buyer i)) res ℓ +
      (V (buyer i)).val (chartSet regs (d0C res ℓ)) +
      (V (buyer i)).val (chartSet regs (payC res ℓ)) +
      (if wF then (V (buyer i)).val (chartSet regs (fgAC res ℓ)) +
        (V (buyer i)).val (chartSet regs (fgBC res ℓ)) else 0)) / u i := by
  obtain ⟨hF, hd, -⟩ := fixedC_facts hPt hl wF hw ℓ
  rw [fixVal, val_fixedC (cv_flatten_parts hF).1 hd]

lemma fgListVal_none (regs : List ℝ) (v : CakeValuation) (res : StockResult n k) (ℓ : Fin k) :
    fgListVal regs v res none ℓ = 0 := rfl

lemma fgListVal_some (regs : List ℝ) (v : CakeValuation) (res : StockResult n k)
    (P : Section3.Trials.Placement k) (ℓ : Fin k) :
    fgListVal regs v res (some P) ℓ =
      v.val (chartSet regs (pieceOne res P ℓ)) + v.val (chartSet regs (pieceTwo res P ℓ)) := by
  simp [fgListVal, fgList]

lemma pieceOne_init (res : StockResult n k) (ℓ : Fin k) :
    pieceOne res (initPlacement k) ℓ = fgAC res ℓ := by
  simp [pieceOne, initPlacement]

lemma pieceTwo_init (res : StockResult n k) (ℓ : Fin k) :
    pieceTwo res (initPlacement k) ℓ = fgBC res ℓ := by
  simp [pieceTwo, initPlacement]

/-- **The table before the payments, with background debits only.** On an open edge it is the
fixed value. -/
theorem base_terms1 (hk : 2 ≤ k) {regsF regsX regsY : List ℝ} {buyer : Fin k ↪ Fin n}
    {st : StageState n k} {TRv : Fin k → Fin k → ℝ} {u : Fin k → ℝ} {res : StockResult n k}
    {f : Front n k} (hF : FrontOK hk regsF V buyer st TRv u res f regsX) (hXY : regsX <+: regsY)
    {i ℓ : Fin k} (hℓ : (i, ℓ) ∈ st.G) :
    evalReg regsY (f.Cmax i) - ((terms1 i ℓ).map fun a => evalReg regsY (tgtF f i a)).sum =
      fixVal regsF V buyer u TRv res (decide (res.caseTag = .comparable)) i ℓ := by
  have hC := (hF.Cmax i).mono hXY
  have hx := (hF.x i ℓ).mono hXY
  simp only [terms1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    tgtF_bg, hC.2, hx.2]
  rw [max_eq_left (sub_nonneg.mpr (cmaxVal_ge hℓ))]
  ring

/-- **The table before the payments of a placement of the foreground** (fine case). On an open
edge it is the fixed value plus the two foreground pieces of the label. -/
theorem base_termsP (hk : 2 ≤ k) {regsF regsX regsY : List ℝ} {buyer : Fin k ↪ Fin n}
    {st : StageState n k} {TRv : Fin k → Fin k → ℝ} {u : Fin k → ℝ} {res : StockResult n k}
    {f : Front n k} (hF : FrontOK hk regsF V buyer st TRv u res f regsX) (hXY : regsX <+: regsY)
    (hsv : SlotVals V buyer u regsF res) {D : StockData k} {regsL : List ℝ}
    (hl : StockLink D res regsL) (hcost : ∀ i s, res.costReg i s < regsF.length)
    (hFX : regsF <+: regsX) (P : Section3.Trials.Placement k) {C2 : Fin k → Reg}
    (hC2 : ∀ i, RegHolds regsY (C2 i)
      (cmaxVal regsF V buyer u TRv res (decide (res.caseTag = .comparable)) st.G st.M i +
        2 * nInvPow k 1)) {i ℓ : Fin k} (hℓ : (i, ℓ) ∈ st.G) :
    evalReg regsY (C2 i) - ((termsP P i ℓ).map fun a => evalReg regsY (tgtF f i a)).sum =
      fixVal regsF V buyer u TRv res (decide (res.caseTag = .comparable)) i ℓ +
        ((V (buyer i)).val (chartSet regsF (pieceOne res P ℓ)) +
          (V (buyer i)).val (chartSet regsF (pieceTwo res P ℓ))) / u i := by
  have hx := (hF.x i ℓ).mono hXY
  have hres := hF.res_eq
  have hFY := hFX.trans hXY
  have hc : ∀ d, d < 10 → ∀ s, evalReg regsY (res.costReg i (res.park (layIdx d, s))) =
      nInvPow k 1 - (V (buyer i)).val (chartSet regsF (res.layer (layIdx d) s)) / u i :=
    fun d hd s => by rw [evalReg_of_isPrefix hFY (hcost _ _)]; exact (cost_fg hsv hl hd i s).1
  have h1 : evalReg regsY (tgtF f i (if P.orient (P.π₁.symm ℓ) then fgIdxA (P.π₁.symm ℓ)
      else fgIdxB (P.π₁.symm ℓ))) =
      nInvPow k 1 - (V (buyer i)).val (chartSet regsF (pieceOne res P ℓ)) / u i := by
    unfold pieceOne fgAC fgBC
    split_ifs
    · rw [tgtF_fgA, costA, hres]; exact hc 0 (by norm_num) _
    · rw [tgtF_fgB, costB, hres]; exact hc 1 (by norm_num) _
  have h2 : evalReg regsY (tgtF f i (if P.orient (P.π₂.symm ℓ) then fgIdxB (P.π₂.symm ℓ)
      else fgIdxA (P.π₂.symm ℓ))) =
      nInvPow k 1 - (V (buyer i)).val (chartSet regsF (pieceTwo res P ℓ)) / u i := by
    unfold pieceTwo fgAC fgBC
    split_ifs
    · rw [tgtF_fgB, costB, hres]; exact hc 1 (by norm_num) _
    · rw [tgtF_fgA, costA, hres]; exact hc 0 (by norm_num) _
  simp only [termsP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [tgtF_bg, hx.2, h1, h2, (hC2 i).2, max_eq_left (sub_nonneg.mpr (cmaxVal_ge hℓ))]
  ring

end Configs2

/-! ## What the stage establishes -/

section Posts

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The state at entry: the bank `U` is a valid chart on which every buyer of the group is
positive, the bundles are valid and disjoint from `U`, the entry matching is open, the registers
`TR` hold the entry table in units of `U`, and the entry shortfall is at most `τ_k`. -/
structure EntryOK (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (st : StageState n k) (TR : Fin k → Fin k → Reg) : Prop where
  U_valid : ChartValid regs V (groupOf buyer) st.bank
  U_pos : ∀ i, 0 < (V (buyer i)).val (chartSet regs st.bank)
  bundles_valid : ∀ j, ∀ I ∈ st.bundles j, ValidRegInterval regs I
  bundles_disj : ∀ j, Disjoint (evalBundle regs (st.bundles j)) (chartSet regs st.bank)
  M_open : ∀ i, (i, st.M i) ∈ st.G
  TR_holds : ∀ i j, RegHolds regs (TR i j) (bankTable regs V buyer st i j)
  entry : ∀ i j, (i, j) ∈ st.G →
    bankTable regs V buyer st i j - bankTable regs V buyer st i (st.M i) ≤ Section4.tau k

/-- The entry label charts `lab`: the bundles of the entry state are their intervals, and they are
valid charts for the group, pairwise disjoint. -/
structure EntryLab (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (st : StageState n k) (lab : Fin k → Chart n) : Prop where
  bundles_eq : ∀ j, st.bundles j = chartSegs (lab j)
  lab_valid : ∀ j, ChartValid regs V (groupOf buyer) (lab j)
  lab_disj : ∀ j j', j ≠ j' → Disjoint (chartSet regs (lab j)) (chartSet regs (lab j'))

/-- The entry state of a stage whose labels are charts: `EntryOK` for the state with the label
charts reduced to their intervals, and the label charts are valid charts for the group, pairwise
disjoint. -/
structure EntryChartOK (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (st : ChartStageState n k) (TR : Fin k → Fin k → Reg) : Prop where
  entry : EntryOK regs V buyer st.toStageState TR
  lab_valid : ∀ j, ChartValid regs V (groupOf buyer) (st.labCh j)
  lab_disj : ∀ j j', j ≠ j' → Disjoint (chartSet regs (st.labCh j)) (chartSet regs (st.labCh j'))

lemma EntryChartOK.lab {regs : List ℝ} {buyer : Fin k ↪ Fin n} {st : ChartStageState n k}
    {TR : Fin k → Fin k → Reg} (h : EntryChartOK regs V buyer st TR) :
    EntryLab regs V buyer st.toStageState st.labCh :=
  ⟨fun _ => rfl, h.lab_valid, h.lab_disj⟩

/-- A state of the stage, derived from the entry state: the same open graph, an open matching, a
valid bank inside `U`, valid bundles that extend the entry bundles inside the entry bundles and
`U`, and disjoint from the bank. -/
structure StateOK (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (st st' : StageState n k) (regs' : List ℝ) : Prop where
  G_eq : st'.G = st.G
  M_open : ∀ i, (i, st'.M i) ∈ st.G
  bank_valid : ChartValid regs' V (groupOf buyer) st'.bank
  bank_sub : chartSet regs' st'.bank ⊆ chartSet regs st.bank
  bundles_valid : ∀ j, ∀ I ∈ st'.bundles j, ValidRegInterval regs' I
  bundles_ext : ∀ j, evalBundle regs (st.bundles j) ⊆ evalBundle regs' (st'.bundles j)
  bundles_sub : ∀ j, evalBundle regs' (st'.bundles j) ⊆
    evalBundle regs (st.bundles j) ∪ chartSet regs st.bank
  bundles_disj : ∀ j, Disjoint (evalBundle regs' (st'.bundles j)) (chartSet regs' st'.bank)

/-- A division of the stage: a valid plan of Section 2 for the bank of a derived state, with
`β ≥ N⁻⁵¹⁰⁰`, the values before the division being the values of the state's bundles in units of
its bank. -/
def SplitOK {c : ℕ} (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (st : StageState n k) (plan : DivPlanInput n k c) (st' : StageState n k)
    (regs' : List ℝ) : Prop :=
  StateOK regs V buyer st st' regs' ∧ ∃ S β : ℝ, nInvPow k 5100 ≤ β ∧
    plan.Valid regs' V buyer (chartSet regs' st'.bank) (fun i j => (i, j) ∈ st.G)
      (bankTable regs' V buyer st') S β

/-- A retirement: the slacks of a derived state were paid (`PayPost`). -/
def RetiredOK (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (tId : Fin k → ℕ) (st st' : StageState n k) (regs' : List ℝ) : Prop :=
  ∃ (regsB : List ℝ) (stB : StageState n k) (marks : Finset (Fin k × Fin k)) (pR : Fin k → Reg),
    regs <+: regsB ∧ regsB <+: regs' ∧ StateOK regs V buyer st stB regsB ∧
    PayPost regsB regs' V buyer stB marks pR n tId (.retired st')

/-- The stage is done: the bank is empty and every buyer holds an open favorite. -/
structure TerminalOK (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (st st' : StageState n k) (regs' : List ℝ) : Prop where
  state : StateOK regs V buyer st st' regs'
  bank_empty : chartSet regs' st'.bank = ∅
  favorite : ∀ i j, (i, j) ∈ st.G → (V (buyer i)).val (evalBundle regs' (st'.bundles j)) ≤
    (V (buyer i)).val (evalBundle regs' (st'.bundles (st'.M i)))

/-- **The charts of a derived state**, with the labels held as charts, relative to the entry state
`st` with label charts `lab`. The new label charts and the new bank are valid charts for the
group. Every label keeps its old cake and gains cake from the old bank only. The labels are
pairwise disjoint and disjoint from the new bank, which lies in the old bank, and together they
cover the old bank. The bank grows by at most `3000 k + 20` segments, and every label by at most
the old bank and `3000 k + 20`. -/
structure ChartOK (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (st : StageState n k) (lab : Fin k → Chart n) (st' : ChartStageState n k)
    (regs' : List ℝ) : Prop where
  lab_valid : ∀ j, ChartValid regs' V (groupOf buyer) (st'.labCh j)
  bank_valid : ChartValid regs' V (groupOf buyer) st'.bank
  lab_ge : ∀ j, chartSet regs (lab j) ⊆ chartSet regs' (st'.labCh j)
  lab_le : ∀ j, chartSet regs' (st'.labCh j) ⊆ chartSet regs (lab j) ∪ chartSet regs st.bank
  lab_disj : ∀ j j', j ≠ j' →
    Disjoint (chartSet regs' (st'.labCh j)) (chartSet regs' (st'.labCh j'))
  lab_bank : ∀ j, Disjoint (chartSet regs' (st'.labCh j)) (chartSet regs' st'.bank)
  bank_le : chartSet regs' st'.bank ⊆ chartSet regs st.bank
  cover : chartSet regs st.bank ⊆ (⋃ j, chartSet regs' (st'.labCh j)) ∪ chartSet regs' st'.bank
  bank_len : st'.bank.length ≤ st.bank.length + 3000 * k + 20
  lab_len : ∀ j, (st'.labCh j).length ≤ (lab j).length + st.bank.length + 3000 * k + 20

/-- What a division of the stage gives beyond `SplitOK`: the cells have at most `3000 k + 20`
more segments than the entry bank, the matching of the plan is open, the positive buyers of the
plan are the buyers positive on the new bank, and every null buyer holds an actual open
favorite. -/
structure PlanOK {c : ℕ} (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (st : StageState n k) (plan : DivPlanInput n k c) (st' : ChartStageState n k)
    (regs' : List ℝ) : Prop where
  cells_len : ∑ x, (plan.cells x).length ≤ st.bank.length + 3000 * k + 20
  M_open : ∀ a, (a, plan.M a) ∈ st.G
  pos_iff : ∀ a, a ∈ plan.pos ↔ 0 < (V (buyer a)).val (chartSet regs' st'.bank)
  null_fav : ∀ a ∉ plan.pos, ∀ b, (a, b) ∈ st.G →
    (V (buyer a)).val (chartSet regs' (st'.labCh b)) ≤
      (V (buyer a)).val (chartSet regs' (st'.labCh (plan.M a)))

/-- The shortfall allowance `σ` of each case: `0`, `N⁻⁵²⁰` and `2a = 2 N⁻³⁰⁵⁰`. -/
noncomputable def sigmaOf (k : ℕ) : StockData.StockCase → ℝ
  | .identical => 0
  | .comparable => nInvPow k 520
  | .fine => 2 * nInvPow k 3050

/-- The values of the bundles of a state in units of `U`. -/
noncomputable def unitTable (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (u : Fin k → ℝ) (st' : StageState n k) (i j : Fin k) : ℝ :=
  (V (buyer i)).val (evalBundle regs (st'.bundles j)) / u i

/-- What Section 4.4 receives: the state of the ticket (with its label charts) and its stock, whose
charts have at most `N + 2` more segments in total than `U`, the payment cuts and the foreground
layers of the placement, the witnesses (at most two per row, of the shapes of Section 4.3), the
checked caps with the backups (`CapOkPost`, with the stock slots and the payment cuts valid at the
start of the cap), the hypotheses `FinHyp` of Section 4.4 with `t`, `e` and `σ` of the case (in
units of `U`, with `b_i = v_i(B)`, the caps `D_i`, and the shortfalls of
the tested matching in the actual table), the paid table as the actual table, the reserved
layers of eligible parents, the values `b_i = v_i(B)` held by the stock, the shapes of the new
witnesses (a payment or backup prefix against a spare prefix), and the elementarity of the graph. -/
structure TicketPost (hk : 2 ≤ k) (regs : List ℝ) (V : Fin n → CakeValuation)
    (buyer : Fin k ↪ Fin n) (st : StageState n k) (lab : Fin k → Chart n) (tk : FinTicket n k)
    (regs' : List ℝ) : Prop where
  state_eq : tk.st =
    stateOfC lab st tk.res.bChart (labelC tk.res (d0C tk.res) tk.po tk.P) tk.po.M
  state : StateOK regs V buyer st tk.st.toStageState regs'
  chart : ChartOK regs V buyer st lab tk.st regs'
  pay_cuts : PayCuts regs' V (groupOf buyer) tk.res tk.po ∧
    ∀ j, (tk.po.pay j).length + (tk.po.rest j).length ≤ (payC tk.res j).length + 1
  fg : (tk.P.isSome → fgLOf tk.res = 2) ∧ (tk.P = none → fgLOf tk.res = 0)
  wits : ∀ i, (tk.W i).length ≤ 2 ∧ ∀ w ∈ tk.W i, WitShape tk.po w
  stock : ∃ D : StockData k, StockLink D tk.res regs' ∧ D.stockCase = tk.caseTag ∧
    StockParts regs' V (groupOf buyer) (chartSet regs st.bank) tk.res st.bank.length ∧
    SlotVals V buyer (fun i => (V (buyer i)).val (chartSet regs st.bank)) regs' tk.res ∧
    (∀ (l : Fin 1000) (r : Fin k), D.fgLayers ≤ l.val → l.val < D.fgLayers + 10 →
      ∃ s ∈ D.parents, tk.res.park (l, r) = otherToSlot s) ∧
    (∀ (l l' : Fin 1000) (r r' : Fin k), D.fgLayers ≤ l.val → l.val < D.fgLayers + 10 →
      D.fgLayers ≤ l'.val → l'.val < D.fgLayers + 10 → ∀ i,
        |(V (buyer i)).val (chartSet regs' (tk.res.layer l r)) /
            (V (buyer i)).val (chartSet regs st.bank) -
          (V (buyer i)).val (chartSet regs' (tk.res.layer l' r')) /
            (V (buyer i)).val (chartSet regs st.bank)| ≤ D.eFactor * D.b i)
  cap : ∃ regsC regsK, regs <+: regsC ∧ regsC <+: regsK ∧ regsK <+: regs' ∧
    (∀ s, ChartValid regsC V (groupOf buyer) (tk.res.slot s)) ∧
    PayCuts regsC V (groupOf buyer) tk.res tk.po ∧
    CapOkPost regsC V (groupOf buyer) (tmplC hk tk.res) (spareC hk tk.res) buyer tk.r
      (fun i => (V (buyer i)).val (chartSet regs st.bank)) tk.W
      (fun j => evalReg regsC (tk.po.yR j)) tk.po.pay (bkC tk.res) tk.cap regsK
  fin : Finance.FinHyp k ((tQ k tk.caseTag : ℚ) : ℝ) (eOfCase k tk.caseTag) (sigmaOf k tk.caseTag)
    (fun i => (V (buyer i)).val (chartSet regs' tk.res.bChart) /
      (V (buyer i)).val (chartSet regs st.bank))
    (fun i => evalReg regs' (tk.cap.D i))
    (fun i => Section1.shortfall (fun i j => (i, j) ∈ st.G)
      (unitTable regs' V buyer (fun i => (V (buyer i)).val (chartSet regs st.bank))
        tk.st.toStageState) tk.po.M i)
  paid : ∀ i j, (i, j) ∈ st.G → RegHolds regs' (tk.po.paidR i j)
    (unitTable regs' V buyer (fun i => (V (buyer i)).val (chartSet regs st.bank))
      tk.st.toStageState i j)
  b_holds : ∀ i, RegHolds regs' (tk.res.bReg i)
    ((V (buyer i)).val (chartSet regs' tk.res.bChart) / (V (buyer i)).val (chartSet regs st.bank))
  newWit_shape : ∀ i, ∃ j, ((tk.cap.newWit i).p₁ = .chart (tk.po.pay j) ∨
      (tk.cap.newWit i).p₁ = .chart (tk.cap.backup j)) ∧
    (tk.cap.newWit i).p₂ = .spare (startPos (spareC hk tk.res)) (tk.cap.spareMark j)
  elem : Section3.IsElementary k st.G

/-- The charts of the stock of a ticket have at most `N + 2` more segments in total than `U`. -/
lemma TicketPost.len_sum {hk : 2 ≤ k} {regs : List ℝ} {buyer : Fin k ↪ Fin n}
    {st : StageState n k} {lab : Fin k → Chart n} {tk : FinTicket n k} {regs' : List ℝ}
    (h : TicketPost hk regs V buyer st lab tk regs') :
    tk.res.bChart.length + tk.res.leftover.length + ∑ s, (tk.res.slot s).length ≤
      st.bank.length + N_slots k + 2 := by
  obtain ⟨D, -, -, hPt, -⟩ := h.stock
  exact hPt.len_sum

/-- **What the stage before financing establishes**, for the entry state `st` with label charts
`lab`. Every outcome that ends the stage carries the charts of its state (`ChartOK`), and every
division also `PlanOK`. -/
def PreOutcome.Post (hk : 2 ≤ k) (regs : List ℝ) (V : Fin n → CakeValuation)
    (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ) (st : StageState n k) (lab : Fin k → Chart n) :
    PreOutcome n k → List ℝ → Prop
  | .terminalDone st', regs' => TerminalOK regs V buyer st st'.toStageState regs' ∧
      ChartOK regs V buyer st lab st' regs'
  | .retired st', regs' => RetiredOK regs V buyer tId st st'.toStageState regs' ∧
      ChartOK regs V buyer st lab st' regs'
  | .split1 plan st', regs' => SplitOK regs V buyer st plan st'.toStageState regs' ∧
      ChartOK regs V buyer st lab st' regs' ∧ PlanOK V buyer st plan st' regs'
  | .split2 plan st', regs' => SplitOK regs V buyer st plan st'.toStageState regs' ∧
      ChartOK regs V buyer st lab st' regs' ∧ PlanOK V buyer st plan st' regs'
  | .needsFinance tk, regs' => TicketPost hk regs V buyer st lab tk regs'

/-- What the stage establishes for an entry state whose labels are charts. -/
def PreOutcome.PostC (hk : 2 ≤ k) (regs : List ℝ) (V : Fin n → CakeValuation)
    (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ) (st : ChartStageState n k) :
    PreOutcome n k → List ℝ → Prop :=
  PreOutcome.Post hk regs V buyer tId st.toStageState st.labCh

/-! ### The entry state itself -/

lemma bankTable_of_isPrefix {regs regs' : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    (hp : regs <+: regs') (hB : ChartValid regs V (groupOf buyer) st.bank)
    (hbv : ∀ j, ∀ I ∈ st.bundles j, ValidRegInterval regs I) (i j : Fin k) :
    bankTable regs' V buyer st i j = bankTable regs V buyer st i j := by
  unfold bankTable unitVal
  rw [hB.chartSet_of_isPrefix hp, evalBundle_of_isPrefix (hbv j) hp]

lemma EntryOK.self {regs regs' : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {TR : Fin k → Fin k → Reg} (h : EntryOK regs V buyer st TR) (hp : regs <+: regs') :
    StateOK regs V buyer st st regs' := by
  refine ⟨rfl, h.M_open, h.U_valid.of_isPrefix hp, by rw [h.U_valid.chartSet_of_isPrefix hp],
    fun j I hI => (h.bundles_valid j I hI).of_isPrefix hp, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [evalBundle_of_isPrefix (h.bundles_valid j) hp]
  · rw [evalBundle_of_isPrefix (h.bundles_valid j) hp]; exact Set.subset_union_left
  · rw [evalBundle_of_isPrefix (h.bundles_valid j) hp, h.U_valid.chartSet_of_isPrefix hp]
    exact h.bundles_disj j

/-! ### States with label charts -/

lemma entryC_toStageState {regs : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {lab : Fin k → Chart n} (hlab : EntryLab regs V buyer st lab) :
    (entryC lab st).toStageState = st := by
  obtain ⟨bank, bundles, G, M⟩ := st
  simp only [entryC, ChartStageState.toStageState, StageState.mk.injEq, true_and, and_true]
  funext j
  exact (hlab.bundles_eq j).symm

lemma stateOfC_toStageState {regs : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {lab : Fin k → Chart n} (hlab : EntryLab regs V buyer st lab) (bank : Chart n)
    (L : Fin k → Chart n) (M : Equiv.Perm (Fin k)) :
    (stateOfC lab st bank L M).toStageState = stateOf st bank L M := by
  simp only [stateOfC, stateOf, ChartStageState.toStageState, hlab.bundles_eq, chartSegs,
    List.map_append]

lemma EntryOK.lab_bank {regs : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {TR : Fin k → Fin k → Reg} {lab : Fin k → Chart n} (hin : EntryOK regs V buyer st TR)
    (hlab : EntryLab regs V buyer st lab) (j : Fin k) :
    Disjoint (chartSet regs (lab j)) (chartSet regs st.bank) := by
  have := hin.bundles_disj j
  rwa [hlab.bundles_eq j, evalBundle_chartSegs] at this

/-- The charts of the entry state itself. -/
lemma chartOK_entry {regs regs' : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} (hin : EntryOK regs V buyer st TR)
    (hlab : EntryLab regs V buyer st lab) (hp : regs <+: regs') :
    ChartOK regs V buyer st lab (entryC lab st) regs' := by
  have hL : ∀ j, chartSet regs' (lab j) = chartSet regs (lab j) := fun j =>
    (hlab.lab_valid j).chartSet_of_isPrefix hp
  have hU : chartSet regs' st.bank = chartSet regs st.bank := hin.U_valid.chartSet_of_isPrefix hp
  refine ⟨fun j => (hlab.lab_valid j).of_isPrefix hp, hin.U_valid.of_isPrefix hp,
    fun j => ?_, fun j => ?_, fun j j' hjj => ?_, fun j => ?_, ?_, ?_, ?_, fun j => ?_⟩
  · show chartSet regs (lab j) ⊆ chartSet regs' (lab j)
    rw [hL]
  · show chartSet regs' (lab j) ⊆ _
    rw [hL]; exact Set.subset_union_left
  · show Disjoint (chartSet regs' (lab j)) (chartSet regs' (lab j'))
    rw [hL, hL]; exact hlab.lab_disj j j' hjj
  · show Disjoint (chartSet regs' (lab j)) (chartSet regs' st.bank)
    rw [hL, hU]; exact hin.lab_bank hlab j
  · show chartSet regs' st.bank ⊆ _
    rw [hU]
  · show _ ⊆ _ ∪ chartSet regs' st.bank
    rw [hU]; exact Set.subset_union_right
  · show st.bank.length ≤ _
    omega
  · show (lab j).length ≤ _
    omega

/-- **The charts of a state built from label charts.** Let the new label charts `L` and the new
bank be valid charts inside `U`, pairwise disjoint, and let them cover `U`. Then the state with
the label charts `lab j ++ L j` satisfies `ChartOK`, if the new charts are short. -/
theorem chartOK_stateOf {regsE regs : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} (hin : EntryOK regsE V buyer st TR)
    (hlab : EntryLab regsE V buyer st lab) (hp : regsE <+: regs) {bank : Chart n}
    {L : Fin k → Chart n} (M : Equiv.Perm (Fin k))
    (hbv : ChartValid regs V (groupOf buyer) bank)
    (hbsub : chartSet regs bank ⊆ chartSet regsE st.bank)
    (hLv : ∀ j, ChartValid regs V (groupOf buyer) (L j))
    (hLsub : ∀ j, chartSet regs (L j) ⊆ chartSet regsE st.bank)
    (hLb : ∀ j, Disjoint (chartSet regs (L j)) (chartSet regs bank))
    (hLL : ∀ j j', j ≠ j' → Disjoint (chartSet regs (L j)) (chartSet regs (L j')))
    (hcov : chartSet regsE st.bank ⊆ (⋃ j, chartSet regs (L j)) ∪ chartSet regs bank)
    (hblen : bank.length ≤ st.bank.length + 3000 * k + 20)
    (hLlen : ∀ j, (L j).length ≤ st.bank.length + 3000 * k + 20) :
    ChartOK regsE V buyer st lab (stateOfC lab st bank L M) regs := by
  have hL : ∀ j, chartSet regs (lab j) = chartSet regsE (lab j) := fun j =>
    (hlab.lab_valid j).chartSet_of_isPrefix hp
  have hLU : ∀ j, Disjoint (chartSet regsE (lab j)) (chartSet regsE st.bank) := hin.lab_bank hlab
  have hset : ∀ j, chartSet regs ((stateOfC lab st bank L M).labCh j) =
      chartSet regsE (lab j) ∪ chartSet regs (L j) := fun j => by
    show chartSet regs (lab j ++ L j) = _
    rw [chartSet_append, hL]
  refine ⟨fun j => ?_, hbv, fun j => ?_, fun j => ?_, fun j j' hjj => ?_, fun j => ?_, hbsub, ?_,
    hblen, fun j => ?_⟩
  · exact ((hlab.lab_valid j).of_isPrefix hp).append (hLv j)
      (by rw [hL]; exact (hLU j).mono_right (hLsub j))
  · rw [hset]; exact Set.subset_union_left
  · rw [hset]; exact Set.union_subset_union_right _ (hLsub j)
  · rw [hset, hset]
    exact Disjoint.union_left
      (Disjoint.union_right (hlab.lab_disj j j' hjj) ((hLU j).mono_right (hLsub j')))
      (Disjoint.union_right ((hLU j').mono_right (hLsub j)).symm (hLL j j' hjj))
  · rw [hset]
    exact Disjoint.union_left ((hLU j).mono_right hbsub) (hLb j)
  · refine hcov.trans (Set.union_subset_union_left _ (Set.iUnion_mono fun j => ?_))
    rw [hset]; exact Set.subset_union_right
  · show (lab j ++ L j).length ≤ _
    rw [List.length_append]
    have := hLlen j
    omega

/-- **The charts after a retirement.** A retirement (`ChartRetired`) of a state with `ChartOK`
keeps `ChartOK`, if the state left enough room for the `2k` segments of the grants. -/
theorem chartOK_retire {regsE regsB regs' : List ℝ} {buyer : Fin k ↪ Fin n}
    {st : StageState n k} {lab : Fin k → Chart n} {stB st' : ChartStageState n k}
    (h : ChartOK regsE V buyer st lab stB regsB) (hr : ChartRetired regsB regs' V buyer stB st')
    (hbv : ChartValid regs' V (groupOf buyer) st'.bank)
    (hbsub : chartSet regs' st'.bank ⊆ chartSet regsB stB.bank)
    (hlen : ∀ j, (stB.labCh j).length + stB.bank.length + 2 * k ≤
      (lab j).length + st.bank.length + 3000 * k + 20)
    (hblen : stB.bank.length + 2 * k ≤ st.bank.length + 3000 * k + 20) :
    ChartOK regsE V buyer st lab st' regs' := by
  have hgrp := grpSet_eq_groupOf buyer
  refine ⟨fun j => hgrp ▸ hr.lab_valid j, hbv, fun j => (h.lab_ge j).trans (hr.lab_ge j),
    fun j => ?_, hr.lab_disj, hr.lab_bank, hbsub.trans h.bank_le, ?_, ?_, fun j => ?_⟩
  · refine (hr.lab_le j).trans (Set.union_subset (h.lab_le j) ?_)
    exact h.bank_le.trans Set.subset_union_right
  · refine h.cover.trans (Set.union_subset (Set.iUnion_subset fun j => ?_) hr.cover)
    exact (hr.lab_ge j).trans (Set.subset_union_left.trans' (Set.subset_iUnion
      (fun j => chartSet regs' (st'.labCh j)) j))
  · have := hr.bank_len
    omega
  · have := hr.lab_len j
    have := hlen j
    omega

/-- The open matching of a maximum-weight matching of the entry table. -/
lemma maxWeightMatching_open {G : Finset (Fin k × Fin k)} {M₀ : Equiv.Perm (Fin k)}
    (h : ∀ i, (i, M₀ i) ∈ G) (T : Fin k → Fin k → ℝ) (i : Fin k) :
    (i, Section1.maxWeightMatching (fun i j => openB G i j = true) T i) ∈ G :=
  openB_eq_true.mp ((Section1.maxWeightMatching_spec (G := fun i j => openB G i j = true) (T := T)
    ⟨M₀, fun i => openB_eq_true.mpr (h i)⟩).1 i)

/-- `buildEntryMeasuredSplitOnUM_cells_len`, with the positive buyers of the plan (all of them)
and its open matching. -/
theorem buildEntryMeasuredSplitOnUM_spec_pos (hk : 2 ≤ k) (buyer : Fin k → Fin n)
    {regs : List ℝ} {Tc Rc : Chart n} {U : Set ℝ} (hT : ChartValid regs V (grpSet buyer) Tc)
    (hR : ChartValid regs V (grpSet buyer) Rc)
    (hdisj : Disjoint (chartSet regs Tc) (chartSet regs Rc))
    (hunion : chartSet regs Tc ∪ chartSet regs Rc = U)
    (hpos : ∀ i, 0 < (V (buyer i)).val U) (G : Finset (Fin k × Fin k))
    {TR : Fin k → Fin k → Reg} (hTR : ∀ i j, TR i j < regs.length)
    (Mentry : Equiv.Perm (Fin k)) (hMentry : ∀ i, (i, Mentry i) ∈ G)
    (hentry : ∀ i j, (i, j) ∈ G →
      evalReg regs (TR i j) - evalReg regs (TR i (Mentry i)) ≤ tau k)
    (hab : ∃ a b, nInvPow k 5001 ≤ unitVal V buyer U (chartSet regs Tc) b -
      unitVal V buyer U (chartSet regs Tc) a) :
    ProgSpec (buildEntryMeasuredSplitOnUM buyer Tc Rc G TR) V regs 0
      (Section1.C_match * (k + 1) ^ 4 + splitPlanOps k Tc.length Rc.length) fun plan regs' =>
      ∑ x : Fin 2, (plan.cells x).length = Tc.length + Rc.length ∧
      plan.pos = Finset.univ ∧ (∀ i, (i, plan.M i) ∈ G) ∧
      ∃ s D : ℝ, 3 / 4 ≤ s ∧ nInvPow k 5001 ≤ D ∧
        nInvPow k 5100 ≤ s * D / (1000 * (k : ℝ) ^ 2) ∧
        plan.Valid regs' V buyer U (fun i j => (i, j) ∈ G) (fun i j => evalReg regs (TR i j))
          (3 * s / 4) (s * D / (1000 * (k : ℝ) ^ 2)) := by
  unfold buildEntryMeasuredSplitOnUM
  refine progSpec_bind0 (Section1.solveMaxMatchingCreditsM_spec' (V := V) (openB G) TR hTR
    ⟨Mentry, fun i => openB_eq_true.mpr (hMentry i)⟩) (by omega)
    fun sol r₁ hp₁ ⟨hpR, _, _, hfacts⟩ => ?_
  obtain ⟨hp0, -, hsupp, hs34⟩ := entry_credit_facts (by omega) hfacts hMentry hentry
  have hMopen : ∀ i, (i, sol.1 i) ∈ G := fun i => openB_eq_true.mp (hfacts.isOpen i)
  have hT₁ := hT.of_isPrefix hp₁
  have hR₁ := hR.of_isPrefix hp₁
  rw [← hT.chartSet_of_isPrefix hp₁, ← hR.chartSet_of_isPrefix hp₁] at hdisj hunion
  rw [← hT.chartSet_of_isPrefix hp₁] at hab
  have hd₀ : 0 < nInvPow k 5001 := nInvPow_pos (by omega) _
  refine (buildMeasuredSplitPlanM_cells_len hk buyer hT₁ hR₁ hdisj hunion hpos sol.1 hpR hp0
    (by linarith) (fun i j => (i, j) ∈ G) (fun i j => evalReg regs (TR i j)) (E := 0)
    (fun i j hij => by linarith [hsupp i j hij]) hd₀ hab ?_).mono le_rfl (by omega) ?_
  · have := tau_nonneg k
    have : 0 ≤ (1 - ∑ j, evalReg r₁ (sol.2.1 j)) * nInvPow k 5001 :=
      mul_nonneg (by linarith) hd₀.le
    positivity
  · rintro plan regs' - ⟨hlen, -, hMeq, hpos', D, hdD, -, hvalid⟩
    exact ⟨hlen, hpos', fun i => by rw [hMeq]; exact hMopen i, _, D, hs34, hdD,
      beta_ge (by omega) 5001 (by norm_num) hs34 hdD, hvalid⟩

/-- **A split on a part of `U`.** The entry state is kept, with its label charts. -/
theorem splitOnU_spec (hk : 2 ≤ k) (tId : Fin k → ℕ) {regs regs₀ : List ℝ}
    {buyer : Fin k ↪ Fin n} {st : StageState n k} {lab : Fin k → Chart n}
    {TR : Fin k → Fin k → Reg} (hin : EntryOK regs V buyer st TR)
    (hlab : EntryLab regs V buyer st lab)
    (hp : regs <+: regs₀) {Tc Rc : Chart n} (hT : ChartValid regs₀ V (groupOf buyer) Tc)
    (hR : ChartValid regs₀ V (groupOf buyer) Rc)
    (hdisj : Disjoint (chartSet regs₀ Tc) (chartSet regs₀ Rc))
    (hunion : chartSet regs₀ Tc ∪ chartSet regs₀ Rc = chartSet regs st.bank)
    (hab : ∃ a b, nInvPow k 5001 ≤
      (V (buyer b)).val (chartSet regs₀ Tc) / (V (buyer b)).val (chartSet regs st.bank) -
      (V (buyer a)).val (chartSet regs₀ Tc) / (V (buyer a)).val (chartSet regs st.bank))
    (hlen : Tc.length + Rc.length ≤ st.bank.length + 3000 * k + 20) :
    ProgSpec (buildEntryMeasuredSplitOnUM buyer Tc Rc st.G TR) V regs₀ 0
      (Section1.C_match * (k + 1) ^ 4 + splitPlanOps k Tc.length Rc.length) fun plan regs' =>
      PreOutcome.Post hk regs V buyer tId st lab (.split2 plan (entryC lab st)) regs' := by
  have hgrp := grpSet_eq_groupOf buyer
  refine (buildEntryMeasuredSplitOnUM_spec_pos hk buyer (hgrp ▸ hT) (hgrp ▸ hR) hdisj hunion
    hin.U_pos st.G (fun i j => lt_length_of_isPrefix hp (hin.TR_holds i j).1) st.M hin.M_open
    (fun i j hij => by
      rw [evalReg_of_isPrefix hp (hin.TR_holds i j).1, (hin.TR_holds i j).2,
        evalReg_of_isPrefix hp (hin.TR_holds i _).1, (hin.TR_holds i _).2]
      exact hin.entry i j hij) hab).weaken
    fun plan regs' hp' ⟨hsum, hposu, hMo, s, D, _, _, hβ, hv⟩ => ?_
  have hp₀' := hp.trans hp'
  have hU' : chartSet regs' st.bank = chartSet regs st.bank := hin.U_valid.chartSet_of_isPrefix hp₀'
  refine ⟨⟨?_, 3 * s / 4, _, hβ, ?_⟩, chartOK_entry hin hlab hp₀', ⟨by rw [hsum]; exact hlen, hMo,
    fun a => ?_, fun a ha => absurd (hposu ▸ Finset.mem_univ a) ha⟩⟩
  · rw [entryC_toStageState hlab]; exact hin.self hp₀'
  · have hTRv : (fun i j => evalReg regs₀ (TR i j)) = bankTable regs' V buyer st := by
      funext i j
      rw [evalReg_of_isPrefix hp (hin.TR_holds i j).1, (hin.TR_holds i j).2,
        bankTable_of_isPrefix hp₀' hin.U_valid hin.bundles_valid]
    rw [entryC_toStageState hlab, hin.U_valid.chartSet_of_isPrefix hp₀', ← hTRv]
    exact hv
  · show a ∈ plan.pos ↔ 0 < (V (buyer a)).val (chartSet regs' st.bank)
    rw [hposu, hU']
    exact ⟨fun _ => hin.U_pos a, fun _ => Finset.mem_univ a⟩

end Posts

/-! ## Everything we use about the stock -/

section StockFacts

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The facts about the common stock at a register file. -/
structure StockOK (regsE : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (st : StageState n k) (res : StockResult n k) (D : StockData k) (regs : List ℝ) : Prop where
  link : StockLink D res regs
  parts : StockParts regs V (groupOf buyer) (chartSet regsE st.bank) res st.bank.length
  vals : SlotVals V buyer (fun i => (V (buyer i)).val (chartSet regsE st.bank)) regs res
  u_holds : ∀ i, RegHolds regs (res.uReg i) ((V (buyer i)).val (chartSet regsE st.bank))
  b_holds : ∀ i, RegHolds regs (res.bReg i)
    ((V (buyer i)).val (chartSet regs res.bChart) / (V (buyer i)).val (chartSet regsE st.bank))
  cost_lt : ∀ i s, res.costReg i s < regs.length
  cost_nonneg : ∀ i s, 0 ≤ evalReg regs (res.costReg i s)
  parents : ∀ (l : Fin 1000) (r : Fin k), D.fgLayers ≤ l.val → l.val < D.fgLayers + 10 →
    ∃ s ∈ D.parents, res.park (l, r) = otherToSlot s
  diam : ∀ (l l' : Fin 1000) (r r' : Fin k), D.fgLayers ≤ l.val → l.val < D.fgLayers + 10 →
    D.fgLayers ≤ l'.val → l'.val < D.fgLayers + 10 → ∀ i,
      |(V (buyer i)).val (chartSet regs (res.layer l r)) / (V (buyer i)).val (chartSet regsE st.bank) -
        (V (buyer i)).val (chartSet regs (res.layer l' r')) /
          (V (buyer i)).val (chartSet regsE st.bank)| ≤ D.eFactor * D.b i
  eFactor : D.eFactor = eOfCase k res.caseTag

lemma StockOK.mono {regsE : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {res : StockResult n k} {D : StockData k} {regs regs' : List ℝ}
    (h : StockOK regsE V buyer st res D regs) (hp : regs <+: regs') :
    StockOK regsE V buyer st res D regs' := by
  have hs : ∀ s, chartSet regs' (res.slot s) = chartSet regs (res.slot s) :=
    fun s => (h.parts.slot_valid s).chartSet_of_isPrefix hp
  refine ⟨StockLink.mono h.link hp h.cost_lt (fun i => (h.b_holds i).1) h.parts.B_valid,
    StockParts.mono h.parts hp, SlotVals.mono h.vals h.parts h.cost_lt hp, fun i => (h.u_holds i).mono hp, fun i => ?_,
    fun i s => lt_length_of_isPrefix hp (h.cost_lt i s),
    fun i s => by rw [evalReg_of_isPrefix hp (h.cost_lt i s)]; exact h.cost_nonneg i s,
    h.parents, fun l l' r r' h1 h2 h3 h4 i => ?_, h.eFactor⟩
  · rw [h.parts.B_valid.chartSet_of_isPrefix hp]; exact (h.b_holds i).mono hp
  · simp only [StockResult.layer, hs]; exact h.diam l l' r r' h1 h2 h3 h4 i

/-- The facts about the stock, from `BuiltPostLen`. -/
theorem stockOK_of_built (hk : 2 ≤ k) {regsE regs : List ℝ} {buyer : Fin k ↪ Fin n}
    {st : StageState n k} {res : StockResult n k}
    (hbl : BuiltPostLen V buyer regsE st.bank res regs)
    (hu : ∀ i, 0 < (V (buyer i)).val (chartSet regsE st.bank)) :
    ∃ D, StockOK regsE V buyer st res D regs := by
  have hb := hbl.toBuiltPost
  obtain ⟨D, hl, heF, -, hded, hdiam, -, -⟩ := hb.stock_facts
  have hPt := BuiltPost.parts hbl
  have hsv := BuiltPost.slotVals hk hb hPt hl hu
  refine ⟨D, hl, hPt, hsv, fun i => ⟨hb.u_lt i, hb.u_eq i⟩, fun i => ⟨hb.b_lt i, ?_⟩,
    hb.cost_lt, fun i s => ?_, fun l r h1 h2 => (hded l r h1 h2).1,
    fun l l' r r' h1 h2 h3 h4 i => hdiam l l' r r' h1 h2 h3 h4 i, heF⟩
  · rw [hb.b_eq i]; rfl
  · rcases slot_cases s with hs | ⟨t, rfl⟩
    · exact (hl.cost0_small i s hs).1
    · exact (hsv.cost_other_le i t).1

end StockFacts

/-! ## Isolating an offending piece in `U` -/

section IsolatePiece

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- Where an offending piece lies: in the template, in the spare, or it is a payment prefix or a
cut backup prefix. -/
def PieceAt (hk : 2 ≤ k) (regsC regs : List ℝ) (V : Fin n → CakeValuation) (grp : Finset (Fin n))
    (res : StockResult n k) (po : PaymentsOut n k) (bk : Fin k → Chart n × Chart n) :
    PieceSrc n → Prop
  | .tmpl lo hi => IntervalValid regs (tmplC hk res) lo hi
  | .spare lo hi => IntervalValid regs (spareC hk res) lo hi
  | .chart C => (∃ j, C = po.pay j) ∨
      ((∃ j, C = (bk j).1) ∧ ∀ j, PrefixCut regsC V grp (bkC res j) (bk j).1 (bk j).2 regs)

theorem isolatePieceM_spec (hk : 2 ≤ k) {regsE regsC regs : List ℝ} {buyer : Fin k ↪ Fin n}
    {st : StageState n k} {res : StockResult n k} {D : StockData k}
    (hS : StockOK regsE V buyer st res D regs) {po : PaymentsOut n k}
    (hpc : PayCuts regs V (groupOf buyer) res po)
    (hpl : ∀ j, (po.pay j).length + (po.rest j).length ≤ (payC res j).length + 1)
    {bk : Fin k → Chart n × Chart n} (hCr : regsC <+: regs)
    (hBCv : ∀ j, ChartValid regsC V (groupOf buyer) (bkC res j)) {p : PieceSrc n}
    (hat : PieceAt hk regsC regs V (groupOf buyer) res po bk p)
    (hpos : ∃ i, 0 < (V (buyer i)).val (p.set regs (tmplC hk res) (spareC hk res))) :
    ProgSpec (isolatePieceM hk res (groupOf buyer) po bk p) V regs (2 * k) (1 + 2 * (2 * k + 10))
      fun o regs' => ∃ Tc Rc, o = some (Tc, Rc) ∧ ChartValid regs' V (groupOf buyer) Tc ∧
        ChartValid regs' V (groupOf buyer) Rc ∧ Disjoint (chartSet regs' Tc) (chartSet regs' Rc) ∧
        chartSet regs' Tc ∪ chartSet regs' Rc = chartSet regsE st.bank ∧
        chartSet regs' Tc = p.set regs (tmplC hk res) (spareC hk res) ∧
        Tc.length + Rc.length ≤ (st.bank.length + 4) + (N_slots k + 2) * (st.bank.length + 2) ∧
        Tc.length + Rc.length ≤ st.bank.length + N_slots k + 4 := by
  have hPt := hS.parts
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
          chartSet regs' Tc ∪ chartSet regs' Rc = chartSet regsE st.bank ∧
          chartSet regs' Tc = intervalSet regs (res.slot s) lo hi ∧
          Tc.length + Rc.length ≤ (st.bank.length + 4) + (N_slots k + 2) * (st.bank.length + 2) ∧
          Tc.length + Rc.length ≤ st.bank.length + N_slots k + 4 := by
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

end IsolatePiece

/-! ## The states of the stage -/

section States

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma evalBundle_chartSegs_valid {regs : List ℝ} {grp : Finset (Fin n)} {C : Chart n}
    (hC : ChartValid regs V grp C) : ∀ I ∈ chartSegs C, ValidRegInterval regs I := by
  intro I hI
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hI
  exact (hC.seg_valid s hs).valid

lemma stateOf_bundle_eq (regs : List ℝ) (st : StageState n k) (bank : Chart n)
    (Lc : Fin k → Chart n) (M : Equiv.Perm (Fin k)) (j : Fin k) :
    evalBundle regs ((stateOf st bank Lc M).bundles j) =
      evalBundle regs (st.bundles j) ∪ chartSet regs (Lc j) := by
  show evalBundle regs (st.bundles j ++ chartSegs (Lc j)) = _
  rw [evalBundle_append, evalBundle_chartSegs]

/-- A state built from label charts inside `U`, disjoint from a bank inside `U`. -/
theorem stateOK_stateOf {regsE regs : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {TR : Fin k → Fin k → Reg} (hin : EntryOK regsE V buyer st TR) (hp : regsE <+: regs)
    {bank : Chart n} (hbv : ChartValid regs V (groupOf buyer) bank)
    (hbsub : chartSet regs bank ⊆ chartSet regsE st.bank) {Lc : Fin k → Chart n}
    (hLv : ∀ j, ChartValid regs V (groupOf buyer) (Lc j))
    (hLsub : ∀ j, chartSet regs (Lc j) ⊆ chartSet regsE st.bank)
    (hLd : ∀ j, Disjoint (chartSet regs bank) (chartSet regs (Lc j))) {M : Equiv.Perm (Fin k)}
    (hM : ∀ i, (i, M i) ∈ st.G) : StateOK regsE V buyer st (stateOf st bank Lc M) regs := by
  have hev : ∀ j, evalBundle regs (st.bundles j) = evalBundle regsE (st.bundles j) :=
    fun j => evalBundle_of_isPrefix (hin.bundles_valid j) hp
  refine ⟨rfl, hM, hbv, hbsub, fun j I hI => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rcases List.mem_append.mp hI with hI | hI
    · exact (hin.bundles_valid j I hI).of_isPrefix hp
    · exact evalBundle_chartSegs_valid (hLv j) I hI
  · rw [stateOf_bundle_eq, hev]; exact Set.subset_union_left
  · rw [stateOf_bundle_eq, hev]; exact Set.union_subset_union le_rfl (hLsub j)
  · rw [stateOf_bundle_eq, hev]
    refine Disjoint.union_left ((hin.bundles_disj j).mono_right hbsub) (hLd j).symm

/-- The values of the bundles of a state built from label charts. -/
lemma val_stateOf {regsE regs : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {TR : Fin k → Fin k → Reg} (hin : EntryOK regsE V buyer st TR) (hp : regsE <+: regs)
    {bank : Chart n} {Lc : Fin k → Chart n} {M : Equiv.Perm (Fin k)} {j : Fin k}
    (hLv : ChartValid regs V (groupOf buyer) (Lc j))
    (hLsub : chartSet regs (Lc j) ⊆ chartSet regsE st.bank) (i : Fin k) :
    (V (buyer i)).val (evalBundle regs ((stateOf st bank Lc M).bundles j)) /
        (V (buyer i)).val (chartSet regsE st.bank) =
      bankTable regsE V buyer st i j +
        (V (buyer i)).val (chartSet regs (Lc j)) / (V (buyer i)).val (chartSet regsE st.bank) := by
  have hd : Disjoint (evalBundle regs (st.bundles j)) (chartSet regs (Lc j)) := by
    rw [evalBundle_of_isPrefix (hin.bundles_valid j) hp]
    exact (hin.bundles_disj j).mono_right hLsub
  rw [val_stateOf_bundle hLv hd, add_div, bankTable, unitVal,
    evalBundle_of_isPrefix (hin.bundles_valid j) hp]

/-- The shortfall of a matching depends only on the open entries. -/
lemma shortfall_congr {G : Fin k → Fin k → Prop} [DecidableRel G] {T T' : Fin k → Fin k → ℝ}
    {M : Equiv.Perm (Fin k)} (hM : ∀ i, G i (M i)) (h : ∀ i j, G i j → T i j = T' i j)
    (i : Fin k) : Section1.shortfall G T M i = Section1.shortfall G T' M i := by
  unfold Section1.shortfall Section1.rowMax
  have hne : (Finset.univ.filter (G i)).Nonempty := ⟨M i, by simp [hM i]⟩
  rw [dite_eq_left hne, dite_eq_left hne, h i (M i) (hM i)]
  congr 1
  exact Finset.sup'_congr hne rfl fun j hj => h i j (by simpa using hj)

lemma discCap_le_append (l l' : List Currency.Witness) :
    Currency.discCap l ≤ Currency.discCap (l ++ l') := by
  induction l with
  | nil => exact Currency.discCap_nonneg _
  | cons Z l ih =>
    simp only [Currency.discCap, List.cons_append, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le_max le_rfl ih

/-- `ChartOK` at a later register file. -/
lemma ChartOK.mono {regs regs₁ regs₂ : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {lab : Fin k → Chart n} {st' : ChartStageState n k}
    (h : ChartOK regs V buyer st lab st' regs₁) (hp : regs₁ <+: regs₂) :
    ChartOK regs V buyer st lab st' regs₂ := by
  have hL : ∀ j, chartSet regs₂ (st'.labCh j) = chartSet regs₁ (st'.labCh j) := fun j =>
    (h.lab_valid j).chartSet_of_isPrefix hp
  have hB : chartSet regs₂ st'.bank = chartSet regs₁ st'.bank :=
    h.bank_valid.chartSet_of_isPrefix hp
  refine ⟨fun j => (h.lab_valid j).of_isPrefix hp, h.bank_valid.of_isPrefix hp, fun j => ?_,
    fun j => ?_, fun j j' hjj => ?_, fun j => ?_, ?_, ?_, h.bank_len, h.lab_len⟩
  · rw [hL]; exact h.lab_ge j
  · rw [hL]; exact h.lab_le j
  · rw [hL, hL]; exact h.lab_disj j j' hjj
  · rw [hL, hB]; exact h.lab_bank j
  · rw [hB]; exact h.bank_le
  · simp only [hL, hB]; exact h.cover

/-- **The charts of a state built from the label charts.** With the parents of the first
dedicated layer on their own labels, the state with the label charts `lab j ++ labelC … j` and the
bank `B` satisfies `ChartOK`, and every label chart has at most `|U| + N + 2014` segments together
with `B`. -/
theorem chartOK_labelC (hk : 2 ≤ k) {regsE regs : List ℝ} {buyer : Fin k ↪ Fin n}
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg}
    (hin : EntryOK regsE V buyer st TR) (hlab : EntryLab regsE V buyer st lab)
    (hp : regsE <+: regs) {res : StockResult n k} {D : StockData k}
    (hS : StockOK regsE V buyer st res D regs) {po : PaymentsOut n k}
    (hpc : PayCuts regs V (groupOf buyer) res po)
    (hpl : ∀ j, (po.pay j).length + (po.rest j).length ≤ (payC res j).length + 1)
    (P : Option (Section3.Trials.Placement k)) (hP : P.isSome → fgLOf res = 2)
    (hP0 : P = none → fgLOf res = 0) (M : Equiv.Perm (Fin k)) :
    ChartOK regsE V buyer st lab
        (stateOfC lab st res.bChart (labelC res (d0C res) po P) M) regs ∧
      ∀ j, (labelC res (d0C res) po P j).length + res.bChart.length ≤
        st.bank.length + N_slots k + 2014 := by
  have hPt := hS.parts
  have hd0 : ∀ ℓ, ChartValid regs V (groupOf buyer) (d0C res ℓ) ∧
      chartSet regs (d0C res ℓ) ⊆ chartSet regs (res.layer (layIdx (fgLOf res)) (id ℓ)) :=
    fun ℓ => ⟨hPt.slot_valid _, le_rfl⟩
  have hfacts := fun j => labelC_facts hk hPt hS.link hd0 hpc P hP j
  have hlen : ∀ j, (labelC res (d0C res) po P j).length + res.bChart.length ≤
      st.bank.length + N_slots k + 2014 := fun j =>
    labelC_len hk hPt hS.link (σ := Equiv.refl _) (fun ℓ => by
      show (d0C res ℓ).length ≤ (d0C res ℓ).length + 2
      omega) hpl P hP j
  have hcov := labelC_cover hk hPt hS.link (d0 := d0C res) (X := ∅)
    (fun j => Set.subset_union_of_subset_left
      (Set.subset_iUnion (fun ℓ => chartSet regs (d0C res ℓ)) j) _) hpc P hP hP0
  have hN : N_slots k = 1000 * k := rfl
  refine ⟨chartOK_stateOf hin hlab hp M hPt.B_valid ?_ (fun j => (hfacts j).1)
    (fun j => (hfacts j).2.2.1) (fun j => (hfacts j).2.2.2.symm)
    (fun j j' hjj => labelC_disj hk hPt hS.link (σ := Equiv.refl _) (fun ℓ => le_rfl) hpc P hP
      hjj) ?_ ?_ fun j => ?_, hlen⟩
  · rw [← hPt.cover]
    exact Set.subset_union_left.trans Set.subset_union_left
  · intro x hx
    rcases hcov hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact absurd hx (Set.notMem_empty x)
    · exact Or.inr hx
  · have := hPt.B_len
    omega
  · have := hlen j
    omega

end States

/-! ## Numerical fits -/

section Fits

variable {k : ℕ}

lemma k_mul_nInvPow (hk : 1 ≤ k) (a : ℕ) : (k : ℝ) * nInvPow k (a + 1) = nInvPow k a / 1000 := by
  have h := N_mul_nInvPow hk a
  have hN : (N_slots k : ℝ) = 1000 * k := by unfold N_slots; push_cast; ring
  rw [hN] at h
  linarith

/-- The value `F - F N⁻⁵⁰⁰⁰ - 2 F N⁻¹⁰⁰⁰` of a slot fits everything the stage cuts from it or marks
on it: the payments of reference length at most `3 k² L_s`, five long prefixes, and a long
prefix. -/
lemma slot_fits (hk : 2 ≤ k) :
    3 * (k : ℝ) ^ 2 * Currency.L_short k ≤ nInvPow k 1 - nInvPow k 5001 - 2 * nInvPow k 1001 ∧
    5 * Currency.L_long k ≤ nInvPow k 1 - nInvPow k 5001 - 2 * nInvPow k 1001 ∧
    Currency.L_long k ≤ nInvPow k 1 - nInvPow k 5001 - 2 * nInvPow k 1001 := by
  have hk1 : 1 ≤ k := by omega
  have hLs : Currency.L_short k = 20 * nInvPow k 9 := by
    rw [Currency.L_short_eq, currencyPow_eq]
  have hLl : Currency.L_long k = nInvPow k 4 := by rw [Currency.L_long_eq, currencyPow_eq]
  have e1 := k_mul_nInvPow hk1 8
  have e2 := k_mul_nInvPow hk1 7
  have s2 := nInvPow_succ_le hk1 1
  have s3 := nInvPow_succ_le hk1 2
  have s4 := nInvPow_succ_le hk1 3
  have s5 := nInvPow_succ_le hk1 4
  have s6 := nInvPow_succ_le hk1 5
  have s7 := nInvPow_succ_le hk1 6
  have a1 : nInvPow k 5001 ≤ nInvPow k 7 := nInvPow_anti hk1 (by norm_num)
  have a2 : nInvPow k 1001 ≤ nInvPow k 7 := nInvPow_anti hk1 (by norm_num)
  have p7 := nInvPow_pos hk1 7
  have p8 := nInvPow_pos hk1 8
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h9 : (k : ℝ) ^ 2 * nInvPow k 9 = nInvPow k 7 / 1000000 := by
    have : (k : ℝ) ^ 2 * nInvPow k 9 = k * (k * nInvPow k (8 + 1)) := by ring
    rw [this, e1, mul_div_assoc', show (8 : ℕ) = 7 + 1 from rfl, e2]; ring
  rw [hLs, hLl]
  simp only [show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) + 1 = 3 from rfl,
    show (3 : ℕ) + 1 = 4 from rfl, show (4 : ℕ) + 1 = 5 from rfl,
    show (5 : ℕ) + 1 = 6 from rfl, show (6 : ℕ) + 1 = 7 from rfl] at s2 s3 s4 s5 s6 s7
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

end Fits

/-! ## The witness cap and the ticket -/

section CapTail

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The operations of the witness cap and what follows it, before the continuation. -/
def capTailOps (k L : ℕ) : ℕ :=
  capCheckOps k 2 (L + 2) (L + 2) + (1 + 2 * (2 * k + 10)) + Section1.C_match * (k + 1) ^ 4 +
    splitPlanOps k ((L + 4) + (N_slots k + 2) * (L + 2)) 0 + (1 + k * 1 + k * 1)

lemma chart_ne_nil_of_pos {regs : List ℝ} {C : Chart n} {v : CakeValuation}
    (h : 0 < v.val (chartSet regs C)) : C ≠ [] := by
  rintro rfl; simp at h

lemma pos_of_far {a b c : ℝ} (hc : 0 ≤ c) (h : c < |a - b|) : 0 < a ∨ 0 < b ∨ a < 0 ∨ b < 0 := by
  by_contra hcon
  push Not at hcon
  have ha : a = 0 := le_antisymm hcon.1 hcon.2.2.1
  have hb : b = 0 := le_antisymm hcon.2.1 hcon.2.2.2
  rw [ha, hb, sub_zero, abs_zero] at h
  linarith

/-- **The witness cap, the split on a far piece, and the ticket for Section 4.4.** -/
theorem capTailM_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regsE : List ℝ}
    (hin : EntryOK regsE V buyer st TR) (hlab : EntryLab regsE V buyer st lab)
    (hElem : Section3.IsElementary k st.G) {f : Front n k}
    {D : StockData k} {regsP regsQ regs : List ℝ} (hEP : regsE <+: regsP)
    (hSP : StockOK regsE V buyer st f.res D regsP)
    {TN c base : Fin k → Fin k → ℝ} {po : PaymentsOut n k}
    (hPP : PaymentsPost regsP V (groupOf buyer) buyer f.r
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) (Section3.openRel st.G) TN c base
      (payC f.res) po regsQ) (hQr : regsQ <+: regs)
    (P : Option (Section3.Trials.Placement k)) (hP : P.isSome → fgLOf f.res = 2)
    (hP0 : P = none → fgLOf f.res = 0)
    (hpaid : ∀ i j, (i, j) ∈ st.G → evalReg regs (po.paidR i j) =
      bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs
        (labelC f.res (d0C f.res) po P j)) / (V (buyer i)).val (chartSet regsE st.bank))
    (W : Fin k → List (WitRec n))
    (hW : ∀ i, ∀ w ∈ W i, WitOK regs V (groupOf buyer) (tmplC hk f.res) (spareC hk f.res) buyer
      f.r (fun i => (V (buyer i)).val (chartSet regsE st.bank)) i w ∧
        PieceLoc po w.p₁ ∧ PieceLoc po w.p₂ ∧ WitShape po w)
    (hWlen : ∀ i, (W i).length ≤ 2)
    (hfin : ∀ Dv : Fin k → ℝ, (∀ i, Currency.discCap ((W i).map (WitRec.toW regs)) ≤ Dv i) →
      (∃ i, ((tQ k f.res.caseTag : ℚ) : ℝ) * ((V (buyer i)).val (chartSet regs f.res.bChart) /
        (V (buyer i)).val (chartSet regsE st.bank)) < Dv i) →
      Finance.FinHyp k ((tQ k f.res.caseTag : ℚ) : ℝ) (eOfCase k f.res.caseTag)
        (sigmaOf k f.res.caseTag)
        (fun i => (V (buyer i)).val (chartSet regs f.res.bChart) /
          (V (buyer i)).val (chartSet regsE st.bank)) Dv
        (fun i => Section1.shortfall (fun i j => (i, j) ∈ st.G)
          (fun i j => evalReg regs (po.paidR i j)) po.M i))
    {cont : CapOk n k → ProgM n (PreOutcome n k)} {qc opc : ℕ}
    (hcont : ∀ cap regsK regs', regs <+: regsK → regsK <+: regs' →
      CapOkPost regs V (groupOf buyer) (tmplC hk f.res) (spareC hk f.res) buyer f.r
        (fun i => (V (buyer i)).val (chartSet regsE st.bank)) W
        (fun j => evalReg regs (po.yR j)) po.pay (bkC f.res) cap regsK →
      (∀ i, evalReg regs' (cap.D i) ≤ ((tQ k f.res.caseTag : ℚ) : ℝ) *
        ((V (buyer i)).val (chartSet regs f.res.bChart) /
          (V (buyer i)).val (chartSet regsE st.bank))) →
      ProgSpec (cont cap) V regs' qc opc (PreOutcome.Post hk regsE V buyer tId st lab)) :
    ProgSpec (capTailM hk buyer st lab TR f po P W cont) V regs (capCheckQ k + 2 * k + qc)
      (capTailOps k st.bank.length + opc) (PreOutcome.Post hk regsE V buyer tId st lab) := by
  set u : Fin k → ℝ := fun i => (V (buyer i)).val (chartSet regsE st.bank) with hudef
  have hu0 : ∀ i, 0 < u i := hin.U_pos
  have hPQ : regsP <+: regsQ := (hPP.pay_cut ⟨0, by omega⟩).base
  have hPr := hPQ.trans hQr
  have hS := hSP.mono hPr
  have hPt := hS.parts
  have hEr : regsE <+: regs := hEP.trans hPr
  have hu := hS.u_holds
  have hPCP : ∀ j, ChartValid regsP V (groupOf buyer) (payC f.res j) := fun j => hSP.parts.slot_valid _
  have hpcQ := PaymentsPost.payCuts hPP hPCP
  have hpc : PayCuts regs V (groupOf buyer) f.res po :=
    PayCuts.mono hpcQ hQr fun j => (hPCP j).of_isPrefix hPQ
  have hpl : ∀ j, (po.pay j).length + (po.rest j).length ≤ (payC f.res j).length + 1 :=
    fun j => (hPP.pay_cut j).len_sum
  have hlo : ∀ s i, (nInvPow k 1 - nInvPow k 5001 - 2 * nInvPow k 1001) * u i ≤
      (V (buyer i)).val (chartSet regs (f.res.slot s)) := fun s i => by
    have := hS.vals.slot_lo s i
    rwa [le_div_iff₀ (hu0 i)] at this
  obtain ⟨hfit1, -, -⟩ := slot_fits hk
  have hfitS : ∀ s i, 3 * (k : ℝ) ^ 2 * Currency.L_short k * u i ≤
      (V (buyer i)).val (chartSet regs (f.res.slot s)) := fun s i =>
    (mul_le_mul_of_nonneg_right hfit1 (hu0 i).le).trans (hlo s i)
  have hFpos : ∀ s i, 0 < (V (buyer i)).val (chartSet regs (f.res.slot s)) := fun s i =>
    lt_of_lt_of_le (mul_pos (by have := Currency.L_short_pos hk; positivity) (hu0 i)) (hfitS s i)
  -- The registers of the payments.
  have hy : ∀ j, RegHolds regs (po.yR j) (evalReg regs (po.yR j)) := fun j =>
    ⟨lt_length_of_isPrefix hQr (hPP.y_reg j).1, rfl⟩
  have hyv : ∀ j, evalReg regs (po.yR j) = evalReg regsQ (po.yR j) := fun j =>
    evalReg_of_isPrefix hQr (hPP.y_reg j).1
  have hy0 : ∀ j, 0 ≤ evalReg regs (po.yR j) := fun j => by rw [hyv]; exact (hPP.y_bounds j).1
  have hyle : ∀ j, evalReg regs (po.yR j) ≤ 3 * (k : ℝ) ^ 2 * Currency.L_short k := fun j => by
    rw [hyv]; exact (hPP.y_bounds j).2
  have hpaySet : ∀ j, chartSet regs (po.pay j) = chartSet regsQ (po.pay j) := fun j =>
    (hPP.pay_cut j).left_valid.chartSet_of_isPrefix hQr
  have hpayref : ∀ j, (V (buyer f.r)).val (chartSet regs (po.pay j)) =
      evalReg regs (po.yR j) * u f.r := fun j => by rw [hpaySet, hyv]; exact hPP.pay_ref j
  have hpayN : ∀ i j, RegHolds regs (po.payN i j)
      ((V (buyer i)).val (chartSet regs (po.pay j)) / u i) := fun i j => by
    rw [hpaySet]; exact (hPP.payN_reg i j).mono hQr
  have hyfit : ∀ s j, evalReg regs (po.yR j) * u f.r ≤
      (V (buyer f.r)).val (chartSet regs (f.res.slot s)) := fun s j =>
    (mul_le_mul_of_nonneg_right (hyle j) (hu0 _).le).trans (hfitS s _)
  unfold capTailM
  refine ProgSpec.bind_sub (capM_spec hk (hPt.slot_valid _) (hPt.slot_valid _)
      (chart_ne_nil_of_pos (hFpos _ f.r)) (mem_groupOf buyer) (by rw [card_groupOf]) hu hu0
      (fun i w hw => (hW i w hw).1) hWlen hy hy0 (fun j => (hpc j).1) hpayref hpayN
      (fun j => hPt.slot_valid _) (fun j => chart_ne_nil_of_pos (hFpos _ f.r))
      (fun j => hyfit _ j) (fun j => hyfit _ j) (fun j => hPt.slot_len _) (hPt.slot_len _))
    (by omega) (by unfold capTailOps; omega) fun cr regs₁ hp₁ hcr => ?_
  have hBCv : ∀ j, ChartValid regs V (groupOf buyer) (bkC f.res j) := fun j => hPt.slot_valid _
  cases cr with
  | split i p bk =>
    obtain ⟨hws, hprov⟩ := hcr
    have hS₁ := hS.mono hp₁
    have hpc₁ := PayCuts.mono hpc hp₁ (fun j => hPt.slot_valid _)
    have hat : PieceAt hk regs regs₁ V (groupOf buyer) f.res po bk p := by
      have hval := hws.valid
      cases p with
      | tmpl lo hi => exact hval
      | spare lo hi => exact hval
      | chart C =>
        rcases hprov with ⟨w, hw, hpw⟩ | ⟨hcuts, j, hj⟩
        · have hloc := (hW i w hw).2
          rcases hpw with h | h
          · have h' := hloc.1; rw [← h] at h'; exact Or.inl h'
          · have h' := hloc.2.1; rw [← h] at h'; exact Or.inl h'
        · rcases hj with h | h | ⟨pos, h⟩
          · cases h; exact Or.inl ⟨j, rfl⟩
          · cases h; exact Or.inr ⟨⟨j, rfl⟩, hcuts⟩
          · cases h
    have hcap0 : 0 ≤ capR k := by
      rw [capR_eq]
      have := Currency.F_cap_pos hk
      have := Currency.invN_pos (k := k) hk
      positivity
    have hpos : ∃ i', 0 < (V (buyer i')).val (p.set regs₁ (tmplC hk f.res) (spareC hk f.res)) := by
      rcases pos_of_far (by linarith) hws.far with h | h | h | h
      · exact ⟨i, by rw [div_pos_iff_of_pos_right (hu0 i)] at h; exact h⟩
      · exact ⟨f.r, by rw [div_pos_iff_of_pos_right (hu0 f.r)] at h; exact h⟩
      · exact absurd h (not_lt.mpr (div_nonneg ((V _).val_nonneg _) (hu0 i).le))
      · exact absurd h (not_lt.mpr (div_nonneg ((V _).val_nonneg _) (hu0 f.r).le))
    refine ProgSpec.bind_sub (isolatePieceM_spec hk hS₁ hpc₁ hpl hp₁ hBCv hat hpos) (by omega)
      (by unfold capTailOps; omega)
      fun o regs₂ hp₂ ⟨Tc, Rc, ho, hT, hR, hd, hu', hset, hlen, hlen'⟩ => ?_
    subst ho
    -- The values of the far piece have range above `N⁻⁵⁰⁰¹`.
    have hhalf : nInvPow k 5001 < capR k / 2 := by
      have h := half_cap_measured hk
      rwa [currencyF_eq, currencyPow_eq, ← nInvPow_add] at h
    have hset' : chartSet regs₂ Tc = p.set regs₁ (tmplC hk f.res) (spareC hk f.res) := hset
    have hab : ∃ a b, nInvPow k 5001 ≤
        (V (buyer b)).val (chartSet regs₂ Tc) / (V (buyer b)).val (chartSet regsE st.bank) -
        (V (buyer a)).val (chartSet regs₂ Tc) / (V (buyer a)).val (chartSet regsE st.bank) := by
      rw [hset']
      have hf : capR k / 2 < |(V (buyer i)).val (p.set regs₁ (tmplC hk f.res) (spareC hk f.res)) / u i -
          (V (buyer f.r)).val (p.set regs₁ (tmplC hk f.res) (spareC hk f.res)) / u f.r| := hws.far
      rcases le_or_gt 0 ((V (buyer i)).val (p.set regs₁ (tmplC hk f.res) (spareC hk f.res)) / u i -
          (V (buyer f.r)).val (p.set regs₁ (tmplC hk f.res) (spareC hk f.res)) / u f.r) with h | h
      · rw [abs_of_nonneg h] at hf
        exact ⟨f.r, i, by linarith⟩
      · rw [abs_of_neg h] at hf
        exact ⟨i, f.r, by linarith⟩
    have hN : N_slots k = 1000 * k := rfl
    have hsplit := splitOnU_spec hk tId hin hlab (hEr.trans (hp₁.trans hp₂)) hT hR hd hu' hab
      (by omega)
    have h1 := splitPlanOps_mono (k := k) (a := Tc.length) (b := Rc.length)
      (c := (st.bank.length + 4) + (N_slots k + 2) * (st.bank.length + 2)) hlen
    refine ProgSpec.bind_sub hsplit (Nat.zero_le _) (by unfold capTailOps; omega)
      fun plan regs₃ _ h => ProgSpec.pure_le h
  | ok cap =>
    obtain ⟨hcr, hnwShape⟩ := hcr
    have hcap : CapOkPost regs V (groupOf buyer) (tmplC hk f.res) (spareC hk f.res) buyer f.r u W
        (fun j => evalReg regs (po.yR j)) po.pay (bkC f.res) cap regs₁ := hcr
    set t : ℝ := ((tQ k f.res.caseTag : ℚ) : ℝ) with ht
    have hb₁ : ∀ i, RegHolds regs₁ (f.res.bReg i)
        ((V (buyer i)).val (chartSet regs f.res.bChart) / u i) := fun i => (hS.b_holds i).mono hp₁
    refine ProgSpec.bind_sub (emitConst_spec (tQ k f.res.caseTag)) (Nat.zero_le _)
      (by unfold capTailOps; omega) fun tR regs₂ hp₂ htR => ?_
    refine ProgSpec.bind_sub (tabulateM_spec (op := 1)
        (fun i r regs' => RegHolds regs' r (t * ((V (buyer i)).val (chartSet regs f.res.bChart) / u i)))
        (fun _ _ _ _ hp h => h.mono hp) fun i regsX hpX => ?_) (Nat.zero_le _)
      (by unfold capTailOps; omega) fun tb regs₃ hp₃ htb => ?_
    · have hbX := ((hb₁ i).mono hp₂).mono hpX
      refine (emitMul_spec (lt_length_of_isPrefix hpX htR.1) hbX.1).weaken
        fun out regs' _ ho => ⟨ho.1, by rw [ho.2, evalReg_of_isPrefix hpX htR.1, htR.2, hbX.2]⟩
    have hp₁₃ := hp₂.trans hp₃
    have hD₃ : ∀ i, RegHolds regs₃ (cap.D i)
        (Currency.discCap ((W i ++ [cap.newWit i]).map (WitRec.toW regs₁))) := fun i =>
      (hcap.D_reg i).mono hp₁₃
    refine ProgSpec.bind_sub (findFirstM_spec (c := 1) (P := fun i =>
        t * ((V (buyer i)).val (chartSet regs f.res.bChart) / u i) <
          Currency.discCap ((W i ++ [cap.newWit i]).map (WitRec.toW regs₁)))
        (List.finRange k) fun i _ => (emitLt_spec (htb i).1 (hD₃ i).1).weaken
          fun b regs' _ ⟨hr, hbt, _⟩ => ⟨hr, by rw [hbt, (htb i).2, (hD₃ i).2]⟩) (Nat.zero_le _)
      (by rw [List.length_finRange]; unfold capTailOps; omega)
      fun fin regs₄ _ ⟨hr₄, hnone, hsome⟩ => ?_
    subst regs₄
    rw [List.length_finRange]
    have hp₃ : regs <+: regs₃ := hp₁.trans hp₁₃
    cases fin with
    | none =>
      refine (hcont cap regs₁ regs₃ hp₁ hp₁₃ hcap fun i => ?_).mono (by omega)
        (by unfold capTailOps; omega) fun _ _ _ h => h
      rw [(hD₃ i).2]
      exact not_lt.mp (hnone rfl i (List.mem_finRange i))
    | some i₀ =>
      refine ProgSpec.pure_le ?_
      have hS₃ := hS.mono hp₃
      have hPt₃ := hS₃.parts
      have hpc₃ := PayCuts.mono hpc hp₃ (fun j => hPt.slot_valid _)
      have hd0 : ∀ ℓ, ChartValid regs₃ V (groupOf buyer) (d0C f.res ℓ) ∧
          chartSet regs₃ (d0C f.res ℓ) ⊆ chartSet regs₃ (f.res.layer (layIdx (fgLOf f.res)) (id ℓ)) :=
        fun ℓ => ⟨hPt₃.slot_valid _, le_rfl⟩
      have hlabC := fun j => labelC_facts hk hPt₃ hS₃.link hd0 hpc₃ P hP j
      have hd0' : ∀ ℓ, ChartValid regs V (groupOf buyer) (d0C f.res ℓ) ∧
          chartSet regs (d0C f.res ℓ) ⊆ chartSet regs (f.res.layer (layIdx (fgLOf f.res)) (id ℓ)) :=
        fun ℓ => ⟨hPt.slot_valid _, le_rfl⟩
      have hlabR := fun j => labelC_facts hk hPt hS.link hd0' hpc P hP j
      have hMopen : ∀ i, (i, po.M i) ∈ st.G := fun i =>
        Section3.openRel_eq_true.mp (hPP.facts.isOpen i)
      have hBsub : chartSet regs₃ f.res.bChart ⊆ chartSet regsE st.bank := by
        rw [← hPt₃.cover]
        exact Set.subset_union_left.trans Set.subset_union_left
      have hEr₃ : regsE <+: regs₃ := hEr.trans hp₃
      have hut : ∀ i j, (i, j) ∈ st.G → evalReg regs (po.paidR i j) =
          unitTable regs₃ V buyer u
            (stateOf st f.res.bChart (labelC f.res (d0C f.res) po P) po.M) i j := fun i j hij => by
        rw [hpaid i j hij, unitTable, val_stateOf hin hEr₃ (hlabC j).1 (hlabC j).2.2.1,
          (hlabR j).1.chartSet_of_isPrefix hp₃]
      have hts := stateOfC_toStageState hlab f.res.bChart (labelC f.res (d0C f.res) po P) po.M
      refine ⟨rfl, ?_, (chartOK_labelC hk hin hlab hEr₃ hS₃ hpc₃ hpl P hP hP0 po.M).1,
        ⟨hpc₃, hpl⟩, ⟨hP, hP0⟩, fun i => ⟨hWlen i, fun w hw => (hW i w hw).2.2.2⟩,
        ⟨D, hS₃.link, hS₃.link.case_eq.symm, hS₃.parts, hS₃.vals, hS₃.parents, hS₃.diam⟩,
        ⟨regs, regs₁, hEr, hp₁, hp₁₃, fun s => hPt.slot_valid s, hpc, hcap⟩, ?_,
        fun i j hij => ⟨lt_length_of_isPrefix hp₃
          (lt_length_of_isPrefix hQr (hPP.paid_reg i j).1), ?_⟩, hS₃.b_holds, hnwShape, hElem⟩
      · dsimp only
        rw [hts]
        exact stateOK_stateOf hin hEr₃ hPt₃.B_valid hBsub (fun j => (hlabC j).1)
          (fun j => (hlabC j).2.2.1) (fun j => (hlabC j).2.2.2) hMopen
      · have hbound : ∀ i, Currency.discCap ((W i).map (WitRec.toW regs)) ≤
            evalReg regs₃ (cap.D i) := fun i => by
          rw [(hD₃ i).2, List.map_append]
          have : (W i).map (WitRec.toW regs₁) = (W i).map (WitRec.toW regs) :=
            List.map_congr_left fun w hw => WitOK.toW_of_isPrefix (hW i w hw).1 hp₁
          rw [this]
          exact discCap_le_append _ _
        have hmark : ∃ i, t * ((V (buyer i)).val (chartSet regs f.res.bChart) / u i) <
            evalReg regs₃ (cap.D i) := ⟨i₀, by rw [(hD₃ i₀).2]; exact (hsome i₀ rfl).2⟩
        have hF := hfin _ hbound hmark
        have hbEq : (fun i => (V (buyer i)).val (chartSet regs f.res.bChart) / u i) =
            (fun i => (V (buyer i)).val (chartSet regs₃ f.res.bChart) / u i) := by
          funext i; rw [hPt.B_valid.chartSet_of_isPrefix hp₃]
        have hsfEq : (fun i => Section1.shortfall (fun i j => (i, j) ∈ st.G)
            (fun i j => evalReg regs (po.paidR i j)) po.M i) =
            (fun i => Section1.shortfall (fun i j => (i, j) ∈ st.G)
              (unitTable regs₃ V buyer u
                (stateOf st f.res.bChart (labelC f.res (d0C f.res) po P) po.M)) po.M i) := by
          funext i; exact shortfall_congr hMopen (fun i j hij => hut i j hij) i
        rw [hbEq, hsfEq] at hF
        dsimp only
        rw [hts]
        exact hF
      · dsimp only
        rw [hts, evalReg_of_isPrefix hp₃ (lt_length_of_isPrefix hQr (hPP.paid_reg i j).1)]
        exact hut i j hij

end CapTail

/-! ## All the rows, their witnesses, and the parameters of Section 4.4 -/

section RowsAll

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- What the test of row `i` establishes. -/
def RowRes (regs : List ℝ) (V : Fin n → CakeValuation) (grp : Finset (Fin n)) (CT CS : Chart n)
    (buyer : Fin k ↪ Fin n) (r : Fin k) (u : Fin k → ℝ) (po : PaymentsOut n k)
    (TN : Fin k → Fin k → ℝ) (G marks : Finset (Fin k × Fin k)) (aR : Reg) (bR thR : Fin k → Reg)
    (i : Fin k) (out : Reg × Option (Fin k × AlignOut n k)) (regs' : List ℝ) : Prop :=
  ∃ jm : Fin k, (i, jm) ∈ G ∧
    RegHolds regs' out.1 (edgeVal regs marks aR bR po.gapR i jm) ∧
    edgeVal regs marks aR bR po.gapR i (po.M i) ≤ edgeVal regs marks aR bR po.gapR i jm ∧
    (∀ j, (i, j) ∈ G → edgeVal regs marks aR bR po.gapR i j ≤
      edgeVal regs marks aR bR po.gapR i jm) ∧
    (out.2 = none → edgeVal regs marks aR bR po.gapR i jm ≤ evalReg regs (thR i)) ∧
    ∀ j al, out.2 = some (j, al) → j = jm ∧
      evalReg regs (thR i) < edgeVal regs marks aR bR po.gapR i jm ∧
      ∃ regsC, regs <+: regsC ∧ regsC <+: regs' ∧
        AlignFacts regsC V grp CT CS buyer r i u (evalReg regs (po.gapR i j))
          (TN i (po.M i) + evalReg regs (po.pR (po.M i)) - evalReg regs (po.pR j) - TN i j) po al

lemma RowRes.mono {regs : List ℝ} {grp : Finset (Fin n)} {CT CS : Chart n}
    {buyer : Fin k ↪ Fin n} {r : Fin k} {u : Fin k → ℝ} {po : PaymentsOut n k}
    {TN : Fin k → Fin k → ℝ} {G marks : Finset (Fin k × Fin k)} {aR : Reg} {bR thR : Fin k → Reg}
    {i : Fin k} {out : Reg × Option (Fin k × AlignOut n k)} {regs₁ regs₂ : List ℝ}
    (h : RowRes regs V grp CT CS buyer r u po TN G marks aR bR thR i out regs₁)
    (hp : regs₁ <+: regs₂) : RowRes regs V grp CT CS buyer r u po TN G marks aR bR thR i out regs₂ := by
  obtain ⟨jm, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨jm, h1, h2.mono hp, h3, h4, h5, fun j al hj => ?_⟩
  obtain ⟨e1, e2, regsC, p1, p2, hA⟩ := h6 j al hj
  exact ⟨e1, e2, regsC, p1, p2.trans hp, hA⟩

/-- **The row tests of all rows.** -/
theorem testRowsM_spec (hk : 2 ≤ k) {regs₀ regsA regs₁ regsB regs : List ℝ}
    {buyer : Fin k ↪ Fin n} {st : StageState n k} {f : Front n k}
    (hCT : ChartValid regs₀ V (groupOf buyer) (tmplC hk f.res))
    (hCS : ChartValid regs V (groupOf buyer) (spareC hk f.res)) (hneS : spareC hk f.res ≠ [])
    {u : Fin k → ℝ} (hu : ∀ j, RegHolds regs (f.res.uReg j) (u j)) (hu0 : ∀ j, 0 < u j)
    {x : Fin k → Fin (3 * k) → ℝ}
    (hTP : TemplatePost regs₀ V (tmplC hk f.res) buyer f.r u x f.tm regsA) (hAz : regsA <+: regs)
    {TN c base : Fin k → Fin k → ℝ} {po : PaymentsOut n k}
    (hPP : PaymentsPost regs₁ V (groupOf buyer) buyer f.r u (Section3.openRel st.G) TN c base
      (payC f.res) po regsB)
    (hBz : regsB <+: regs) {terms : Fin k → Fin k → List (Fin (3 * k))}
    (hterms : ∀ i ℓ, (terms i ℓ).length ≤ 3) (hTN : ∀ i ℓ, TN i ℓ = -c i ℓ)
    (hcost : ∀ i ℓ, c i ℓ = ((terms i ℓ).map fun t => evalReg regsA (f.tm.nom i t)).sum)
    {C : Fin k → ℝ} (hbase : ∀ i ℓ, base i ℓ = C i - ((terms i ℓ).map (x i)).sum) {m : ℕ}
    (hmT : (tmplC hk f.res).length ≤ m) (hmS : (spareC hk f.res).length ≤ m)
    (hmP : ∀ ℓ, (po.pay ℓ).length ≤ m)
    (hSfit : 5 * Currency.L_long k * u f.r ≤ (V (buyer f.r)).val (chartSet regs (spareC hk f.res)))
    (marks : Finset (Fin k × Fin k)) {aR : Reg} (hz : RegHolds regs f.zeroR 0)
    (ha : aR < regs.length) (hb : ∀ i, f.res.bReg i < regs.length) {thR : Fin k → Reg}
    (hth : ∀ i, thR i < regs.length) :
    ProgSpec (testRowsM hk buyer st f po terms marks aR thR) V regs (k * alignQ k)
      (k * (2 * k + 3 + k + alignOps k m)) fun rows regs' => ∀ i,
        RowRes regs V (groupOf buyer) (tmplC hk f.res) (spareC hk f.res) buyer f.r u po TN st.G
          marks aR f.res.bReg thR i (rows i) regs' := by
  unfold testRowsM
  refine tabulateM_specQ (fun i out regs' => RowRes regs V (groupOf buyer) (tmplC hk f.res)
      (spareC hk f.res) buyer f.r u po TN st.G marks aR f.res.bReg thR i out regs')
    (fun i out _ _ hp h => RowRes.mono h hp) fun i regsX hpX => ?_
  have h := testRowM_spec hk hCT (hCS.of_isPrefix hpX)
    (by simpa using hneS) (mem_groupOf buyer) (fun j => (hu j).mono hpX) hu0 hTP
    (hAz.trans hpX) hPP (hBz.trans hpX) hterms hTN hcost hbase hmT hmS hmP
    (by rw [hCS.chartSet_of_isPrefix hpX]; exact hSfit) marks (lt_length_of_isPrefix hpX ha)
    (hz.mono hpX) (fun i => lt_length_of_isPrefix hpX (hb i))
    (fun i => lt_length_of_isPrefix hpX (hth i)) i
  refine h.weaken fun out regs' hp' ⟨jm, h1, h2, h3, h4, h5, h6⟩ => ?_
  -- Move the values to the register file of the row tests.
  have hev : ∀ j, edgeVal regsX marks aR f.res.bReg po.gapR i j =
      edgeVal regs marks aR f.res.bReg po.gapR i j := fun j => by
    unfold edgeVal
    rw [evalReg_of_isPrefix hpX ha, evalReg_of_isPrefix hpX (hb i),
      evalReg_of_isPrefix hpX (lt_length_of_isPrefix hBz (hPP.gap_reg i j).1)]
  refine ⟨jm, h1, by rw [← hev]; exact h2, by rw [← hev, ← hev]; exact h3,
    fun j hj => by rw [← hev, ← hev]; exact h4 j hj,
    fun hn => by rw [← hev, ← evalReg_of_isPrefix hpX (hth i)]; exact h5 hn, fun j al hj => ?_⟩
  obtain ⟨e1, e2, regsC, p1, p2, hA⟩ := h6 j al hj
  have hpv : ∀ ℓ, evalReg regsX (po.pR ℓ) = evalReg regs (po.pR ℓ) := fun ℓ =>
    evalReg_of_isPrefix hpX (lt_length_of_isPrefix hBz (hPP.p_lt ℓ))
  refine ⟨e1, by rw [← hev, ← evalReg_of_isPrefix hpX (hth i)]; exact e2, regsC, hpX.trans p1, p2,
    ?_⟩
  rw [evalReg_of_isPrefix hpX (lt_length_of_isPrefix hBz (hPP.gap_reg i j).1), hpv, hpv] at hA
  exact hA

end RowsAll

/-! ## Witnesses of the rows, and the hypotheses of Section 4.4 -/

section Witnesses

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma discCap_le_append_left (l l' : List Currency.Witness) :
    Currency.discCap l' ≤ Currency.discCap (l ++ l') := by
  induction l with
  | nil => exact le_rfl
  | cons Z l ih =>
    simp only [Currency.discCap, List.cons_append, List.map_cons, List.foldr_cons] at ih ⊢
    exact ih.trans (le_max_right _ _)

/-- The witnesses of a tested row: at most one, valid, with locatable pieces. -/
lemma rowWits_ok {regs regs' : List ℝ} {grp : Finset (Fin n)} {CT CS : Chart n}
    {buyer : Fin k ↪ Fin n} {r : Fin k} {u : Fin k → ℝ} {po : PaymentsOut n k}
    {TN : Fin k → Fin k → ℝ} {G marks : Finset (Fin k × Fin k)} {aR : Reg} {bR thR : Fin k → Reg}
    {i : Fin k} {out : Reg × Option (Fin k × AlignOut n k)}
    (h : RowRes regs V grp CT CS buyer r u po TN G marks aR bR thR i out regs')
    (hCT : ChartValid regs V grp CT) (hCS : ChartValid regs V grp CS) :
    (rowWits r i out.2).length ≤ 1 ∧ ∀ w ∈ rowWits r i out.2,
      WitOK regs' V grp CT CS buyer r u i w ∧ PieceLoc po w.p₁ ∧ PieceLoc po w.p₂ ∧
        WitShape po w := by
  obtain ⟨jm, -, -, -, -, -, h6⟩ := h
  rcases hout : out.2 with _ | ⟨j, al⟩
  · simp [rowWits]
  · obtain ⟨-, -, regsC, p1, p2, hA⟩ := h6 j al hout
    rcases hw : al.wit with _ | W
    · simp [rowWits, hw]
    · obtain ⟨hok, -, hloc, lo, hi, hmate⟩ := hA.wit W hw
      simp only [rowWits, hw, List.length_singleton, le_refl, List.mem_singleton, forall_eq,
        true_and]
      refine ⟨hok.mono (hCT.of_isPrefix p1) (hCS.of_isPrefix p1) p2, hloc.loc, ?_,
        hloc, lo, hi, hmate⟩
      show PieceLoc po W.mate
      rw [hmate]; trivial

/-- The witness of a failing row bounds its excess. -/
lemma rowWits_disc {regs regs' : List ℝ} {grp : Finset (Fin n)} {CT CS : Chart n}
    {buyer : Fin k ↪ Fin n} {r : Fin k} {u : Fin k → ℝ} {po : PaymentsOut n k}
    {TN : Fin k → Fin k → ℝ} {G marks : Finset (Fin k × Fin k)} {aR : Reg} {bR thR : Fin k → Reg}
    {i : Fin k} {out : Reg × Option (Fin k × AlignOut n k)}
    (h : RowRes regs V grp CT CS buyer r u po TN G marks aR bR thR i out regs') {j : Fin k}
    {al : AlignOut n k} (hj : out.2 = some (j, al)) :
    ∃ regsC, regs <+: regsC ∧ regsC <+: regs' ∧
      AlignFacts regsC V grp CT CS buyer r i u (evalReg regs (po.gapR i j))
        (TN i (po.M i) + evalReg regs (po.pR (po.M i)) - evalReg regs (po.pR j) - TN i j) po al ∧
      (0 < evalReg regsC al.excessR → evalReg regsC al.excessR / (8 * (Currency.N_slots k : ℝ)) ≤
        Currency.discCap ((rowWits r i out.2).map (WitRec.toW regs'))) := by
  obtain ⟨jm, -, -, -, -, -, h6⟩ := h
  obtain ⟨-, -, regsC, p1, p2, hA⟩ := h6 j al hj
  refine ⟨regsC, p1, p2, hA, fun hpos => ?_⟩
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp (hA.wit_some hpos)
  obtain ⟨hok, hdisc, -⟩ := hA.wit W hW
  have hmem : witOfAlign r i W ∈ rowWits r i out.2 := by simp [rowWits, hj, hW]
  refine hdisc.trans ?_
  rw [← hok.toW_of_isPrefix p2]
  exact Currency.le_discCap (List.mem_map.mpr ⟨_, hmem, rfl⟩)

/-- **The hypotheses of Section 4.4** from the parameter inequalities of Section 4.5. -/
theorem finHyp_of (hk : 2 ≤ k) {t e σ : ℝ} (hpar : Cases.FinanceParams k t e σ) (he0 : 0 ≤ e)
    {b D sf : Fin k → ℝ} (hb : ∀ i, 0 ≤ b i) (hD : ∀ i, 0 ≤ D i) (hmark : ∃ i, t * b i < D i)
    (hsf : ∀ i, sf i ≤ 16 * (Finance.N_slots k : ℝ) * D i + σ * b i)
    (hnull : ∀ i, D i = 0 → b i = 0 → sf i = 0) : Finance.FinHyp k t e σ b D sf := by
  obtain ⟨ht0, ht1, he1, hσ0, hσ1⟩ := hpar
  rw [casesPow_eq, ← NinvPow_eq_nInvPow] at ht1 hσ1
  rw [casesPow_eq, ← NinvPow_eq_nInvPow] at he1
  exact ⟨hk, ht0, ht1, he0, he1, hσ0, hσ1, hb, hD, hmark, hsf, hnull⟩

lemma tQ_identical (k : ℕ) : ((tQ k .identical : ℚ) : ℝ) = Cases.t_identical k := by
  rw [tQ, invPowQ_cast', Cases.t_identical_eq, xp_eq_nInvPow]

lemma tQ_comparable (hk : 1 ≤ k) : ((tQ k .comparable : ℚ) : ℝ) = Cases.t_comparable k := by
  rw [tQ, invPowQ_cast', Cases.t_comparable_eq hk, xp_eq_nInvPow]

lemma tQ_fine (k : ℕ) : ((tQ k .fine : ℚ) : ℝ) = Cases.t_fine k := by
  rw [tQ, invPowQ_cast', Cases.t_fine_eq, xp_eq_nInvPow]

lemma q_stock_cases (k : ℕ) : Stock.q_stock k = Cases.q_stock k := by
  rw [Stock.q_stock_eq, Cases.q_stock_eq, invPow_eq_nInvPow, xp_eq_nInvPow]

lemma eta0_stock_cases (k : ℕ) : Stock.eta0_stock k = Cases.eta0_stock k := by
  rw [Stock.eta0_stock_eq, Cases.eta0_stock_eq, Stock.q_stock_eq, invPow_eq_nInvPow,
    invPow_eq_nInvPow, xp_eq_nInvPow, ← nInvPow_add]

lemma sigma_comparable_eq' (k : ℕ) : sigmaOf k .comparable = Cases.sigma_comparable k := by
  rw [sigmaOf, Cases.sigma_comparable_eq, xp_eq_nInvPow]

lemma sigma_fine_eq (k : ℕ) : sigmaOf k .fine = 2 * Cases.a_fine k := by
  rw [sigmaOf, Cases.a_fine_eq, xp_eq_nInvPow]

lemma eOf_identical (k : ℕ) : eOfCase k .identical = 0 := rfl
lemma eOf_comparable (k : ℕ) : eOfCase k .comparable = 2 * Cases.q_stock k := by
  rw [eOfCase, q_stock_cases]
lemma eOf_fine (k : ℕ) : eOfCase k .fine = Cases.eta0_stock k := by
  rw [eOfCase, eta0_stock_cases]

lemma thQ_cast (k : ℕ) (c : StockData.StockCase) : ((thQ k c : ℚ) : ℝ) = match c with
    | .identical => 0
    | .comparable => nInvPow k 520
    | .fine => nInvPow k 3054 := by
  cases c <;> simp [thQ, invPowQ_cast']

end Witnesses

/-! ## Pricing a placement and testing the rows -/

section PriceRows

variable {k : ℕ} {V : Fin n → CakeValuation}

theorem thresholdsM_spec (res : StockResult n k) (th : ℚ) {regs : List ℝ}
    (hb : ∀ i, res.bReg i < regs.length) :
    ProgSpec (thresholdsM res th) V regs 0 (1 + k * 1) fun thR regs' =>
      ∀ i, RegHolds regs' (thR i) ((th : ℝ) * evalReg regs (res.bReg i)) := by
  unfold thresholdsM
  refine ProgSpec.bind_sub (emitConst_spec th) (Nat.zero_le _) (by omega) fun tR regs₁ hp₁ htR => ?_
  refine (tabulateM_spec (op := 1) (fun i r regs' => RegHolds regs' r ((th : ℝ) * evalReg regs (res.bReg i)))
    (fun _ _ _ _ hp h => h.mono hp) fun i regsX hpX => ?_).mono le_rfl (by omega) fun _ _ _ h => h
  have hbX := lt_length_of_isPrefix (hp₁.trans hpX) (hb i)
  refine (emitMul_spec (lt_length_of_isPrefix hpX htR.1) hbX).weaken fun out regs' _ ho =>
    ⟨ho.1, by rw [ho.2, evalReg_of_isPrefix hpX htR.1, htR.2, evalReg_of_isPrefix (hp₁.trans hpX) (hb i)]⟩

/-- The query budget of pricing and testing the rows. -/
def priceRowsQ (k : ℕ) : ℕ := paymentsQ k + k * alignQ k

/-- The operation budget of pricing and testing the rows, for a bank chart of length `L`. -/
def priceRowsOps (k L : ℕ) : ℕ :=
  (k * (k * 3) + k * (k * 3)) + paymentsOps k (L + 2) + (1 + k * 1) + 1 +
    k * (2 * k + 3 + k + alignOps k (L + 3))

/-- **Pricing a placement and testing the rows.** -/
theorem priceRowsM_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) {st : StageState n k}
    {TR : Fin k → Fin k → Reg} {regsE : List ℝ} (hin : EntryOK regsE V buyer st TR)
    {f : Front n k} {D : StockData k} {regsF regsX regs₀ : List ℝ}
    (hS : StockOK regsE V buyer st f.res D regsF)
    (hF : FrontOK hk regsF V buyer st (bankTable regsE V buyer st)
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) f.res f regsX)
    (hX0 : regsX <+: regs₀) (terms : Fin k → Fin k → List (Fin (3 * k)))
    (hterms : ∀ i ℓ, (terms i ℓ).length ≤ 3) (C : Fin k → Reg) (hC : ∀ i, C i < regs₀.length)
    (TNo : Option (Fin k → Fin k → Reg))
    (hTNo : ∀ TNR, TNo = some TNR → ∀ i ℓ, RegHolds regs₀ (TNR i ℓ)
      (-((terms i ℓ).map fun a => evalReg regs₀ (f.tm.nom i a)).sum))
    (hsmall : ∀ i, ∀ a ∈ terms i (st.M i), evalReg regs₀ (tgtF f i a) < Currency.L_short k / 2)
    (P : Option (Section3.Trials.Placement k)) (hP : P.isSome → fgLOf f.res = 2)
    (hbaseId : ∀ i ℓ, (i, ℓ) ∈ st.G → evalReg regs₀ (C i) -
        ((terms i ℓ).map fun a => evalReg regs₀ (tgtF f i a)).sum =
      bankTable regsE V buyer st i ℓ + (bodyVal regsF (V (buyer i)) f.res ℓ +
        (V (buyer i)).val (chartSet regsF (d0C f.res ℓ)) +
        (V (buyer i)).val (chartSet regsF (payC f.res ℓ)) +
        fgListVal regsF (V (buyer i)) f.res P ℓ) / (V (buyer i)).val (chartSet regsE st.bank))
    (marks : Finset (Fin k × Fin k)) (th aQ : ℚ) :
    ProgSpec (priceRowsM hk buyer st f terms C TNo marks th aQ) V regs₀ (priceRowsQ k)
      (priceRowsOps k st.bank.length) fun out regs' =>
      ∃ regs₁ regsQ regsR, regs₀ <+: regs₁ ∧ regs₁ <+: regsQ ∧ regsQ <+: regsR ∧ regsR <+: regs' ∧
        (∃ c base, PaymentsPost regs₁ V (groupOf buyer) buyer f.r
          (fun i => (V (buyer i)).val (chartSet regsE st.bank)) (Section3.openRel st.G)
          (fun i ℓ => -((terms i ℓ).map fun a => evalReg regs₀ (f.tm.nom i a)).sum) c base
          (payC f.res) out.1 regsQ) ∧
        (∀ i j, (i, j) ∈ st.G → evalReg regsR (out.1.paidR i j) = bankTable regsE V buyer st i j +
          (V (buyer i)).val (chartSet regsR (labelC f.res (d0C f.res) out.1 P j)) /
            (V (buyer i)).val (chartSet regsE st.bank)) ∧
        RegHolds regsR out.2.1 (aQ : ℝ) ∧
        ∃ thR : Fin k → Reg, (∀ i, RegHolds regsR (thR i) ((th : ℝ) * evalReg regs₀ (f.res.bReg i))) ∧
          ∀ i, RowRes regsR V (groupOf buyer) (tmplC hk f.res) (spareC hk f.res) buyer f.r
            (fun i => (V (buyer i)).val (chartSet regsE st.bank)) out.1
            (fun i ℓ => -((terms i ℓ).map fun a => evalReg regs₀ (f.tm.nom i a)).sum) st.G marks
            out.2.1 f.res.bReg thR i (out.2.2 i) regs' := by
  set u : Fin k → ℝ := fun i => (V (buyer i)).val (chartSet regsE st.bank) with hudef
  have hu0 : ∀ i, 0 < u i := hin.U_pos
  obtain ⟨regsT, hFT, hTX, htgtlt, hTP⟩ := hF.tmpl
  have hF0 : regsF <+: regs₀ := hFT.trans (hTX.trans hX0)
  have hS₀ := hS.mono hF0
  have hz₀ := hF.zero.mono hX0
  have hnomX : ∀ i a, f.tm.nom i a < regsX.length := hTP.nom_lt
  have hnom₀ : ∀ i a, f.tm.nom i a < regs₀.length := fun i a =>
    lt_length_of_isPrefix hX0 (hnomX i a)
  have hnomv : ∀ i a, evalReg regs₀ (f.tm.nom i a) = evalReg regsX (f.tm.nom i a) := fun i a =>
    evalReg_of_isPrefix hX0 (hnomX i a)
  have htgtv : ∀ i a, evalReg regs₀ (tgtF f i a) = evalReg regsT (tgtF f i a) := fun i a =>
    evalReg_of_isPrefix (hTX.trans hX0) (htgtlt i a)
  have htgt₀ : ∀ i a, tgtF f i a < regs₀.length := fun i a =>
    lt_length_of_isPrefix (hTX.trans hX0) (htgtlt i a)
  set TNv : Fin k → Fin k → ℝ := fun i ℓ => -((terms i ℓ).map fun a => evalReg regs₀ (f.tm.nom i a)).sum
    with hTNvdef
  have hNom : NominalTableOK (Section3.openRel st.G) TNv
      (fun i ℓ => ((terms i ℓ).map fun a => evalReg regsX (f.tm.nom i a)).sum) st.M := by
    refine nominalOK_terms hk hTP st.G st.M hin.M_open terms hterms (fun i ℓ => ?_)
      (fun i a ha => by rw [← htgtv]; exact hsmall i a ha)
    simp only [hTNvdef, hnomv]
  unfold priceRowsM
  refine ProgSpec.bind_sub (tablesM_spec f terms C hnom₀ hz₀.1 htgt₀ hC hterms) (Nat.zero_le _)
    (by unfold priceRowsOps; omega) fun tabs regs₁ hp₁ ⟨hTN, hTB⟩ => ?_
  have hTNR : ∀ i ℓ, RegHolds regs₁ ((TNo.getD tabs.1) i ℓ) (TNv i ℓ) := by
    cases TNo with
    | none =>
      intro i ℓ
      have h := hTN i ℓ
      rw [hz₀.2, zero_sub] at h
      exact h
    | some TNR => intro i ℓ; exact (hTNo TNR rfl i ℓ).mono hp₁
  have hS₁ := hS₀.mono hp₁
  obtain ⟨hfit1, hfit5, -⟩ := slot_fits hk
  have hPfit : ∀ j, 3 * (k : ℝ) ^ 2 * Currency.L_short k * u f.r ≤
      (V (buyer f.r)).val (chartSet regs₁ (payC f.res j)) := fun j => by
    have := hS₁.vals.slot_lo (dslot f.res 1 j) f.r
    rw [le_div_iff₀ (hu0 f.r)] at this
    exact (mul_le_mul_of_nonneg_right hfit1 (hu0 f.r).le).trans this
  refine ProgSpec.bind_sub (priceM_spec hk buyer st f hS₁.u_holds hu0 hTNR hNom
      (fun i j => (hTB i j).1) (fun j => hS₁.parts.slot_valid _) hPfit
      (fun j => hS₁.parts.slot_len _)) (by unfold priceRowsQ; omega)
    (by unfold priceRowsOps; omega) fun po regsQ hpQ hPP => ?_
  have hS₂ := hS₁.mono hpQ
  refine ProgSpec.bind_sub (thresholdsM_spec f.res th (fun i => (hS₂.b_holds i).1)) (Nat.zero_le _)
    (by unfold priceRowsOps; omega) fun thR regs₃ hp₃ hthR => ?_
  refine ProgSpec.bind_sub (emitConst_spec aQ) (Nat.zero_le _) (by unfold priceRowsOps; omega)
    fun aR regsR hpR haR => ?_
  have hp₀R : regs₀ <+: regsR := hp₁.trans (hpQ.trans (hp₃.trans hpR))
  have hSR := hS₀.mono hp₀R
  have hpayLen : ∀ ℓ, (po.pay ℓ).length ≤ st.bank.length + 3 := fun ℓ => by
    have h1 := (hPP.pay_cut ℓ).length_le
    have h2 := hS₁.parts.slot_len (dslot f.res 1 ℓ)
    simp only [payC] at h1
    omega
  have hCTlen : (tmplC hk f.res).length ≤ st.bank.length + 2 := hS₀.parts.slot_len _
  have hCSlen : (spareC hk f.res).length ≤ st.bank.length + 2 := hS₀.parts.slot_len _
  have hSfit : 5 * Currency.L_long k * u f.r ≤
      (V (buyer f.r)).val (chartSet regsR (spareC hk f.res)) := by
    have := hSR.vals.slot_lo (dslot f.res 0 (lab1 hk)) f.r
    rw [le_div_iff₀ (hu0 f.r)] at this
    exact (mul_le_mul_of_nonneg_right hfit5 (hu0 f.r).le).trans this
  have hFpos : 0 < (V (buyer f.r)).val (chartSet regsR (spareC hk f.res)) :=
    lt_of_lt_of_le (mul_pos (by have := Currency.L_long_pos hk; positivity) (hu0 f.r)) hSfit
  have hbase : ∀ i ℓ, evalReg regs₁ (tabs.2 i ℓ) = evalReg regs₀ (C i) -
      ((terms i ℓ).map (fun a => evalReg regsT (tgtF f i a))).sum := fun i ℓ => by
    rw [(hTB i ℓ).2]
    congr 2
    exact List.map_congr_left fun a _ => htgtv i a
  have hrows := testRowsM_spec hk (regs₀ := regsT) (regsA := regsX) (regs₁ := regs₁)
    (regsB := regsQ) (regs := regsR) (st := st) (f := f)
    ((hS.parts.slot_valid _).of_isPrefix hFT) (hSR.parts.slot_valid _)
    (chart_ne_nil_of_pos hFpos) hSR.u_holds hu0 hTP (hX0.trans hp₀R) hPP
    (hp₃.trans hpR) hterms (fun i ℓ => by simp only [hTNvdef, hnomv]) (fun i ℓ => rfl)
    hbase (m := st.bank.length + 3) (by omega) (by omega) hpayLen hSfit marks
    ((hz₀.mono hp₁).mono (hpQ.trans (hp₃.trans hpR))) haR.1 (fun i => (hSR.b_holds i).1)
    (fun i => lt_length_of_isPrefix hpR (hthR i).1)
  refine ProgSpec.bind_sub hrows (by unfold priceRowsQ; omega) (by unfold priceRowsOps; omega)
    fun rows regs' hp' hR => ProgSpec.pure_le ?_
  -- The paid table.
  have hpaid : ∀ i j, (i, j) ∈ st.G → evalReg regsQ (po.paidR i j) = bankTable regsE V buyer st i j +
      (V (buyer i)).val (chartSet regsQ (labelC f.res (d0C f.res) po P j)) / u i := by
    intro i j hij
    refine paid_eq_actual hk hS.parts (hF0.trans hp₁) hS.link hPP P hP ?_
    show evalReg regs₁ (tabs.2 i j) = _
    rw [(hTB i j).2]
    exact hbaseId i j hij
  have hpcQ := PaymentsPost.payCuts hPP (fun j => hS₁.parts.slot_valid _)
  have hd0 : ∀ ℓ, ChartValid regsQ V (groupOf buyer) (d0C f.res ℓ) ∧
      chartSet regsQ (d0C f.res ℓ) ⊆ chartSet regsQ (f.res.layer (layIdx (fgLOf f.res)) (id ℓ)) :=
    fun ℓ => ⟨(hS₁.mono hpQ).parts.slot_valid _, le_rfl⟩
  refine ⟨regs₁, regsQ, regsR, hp₁, hpQ, hp₃.trans hpR, hp', ⟨_, _, hPP⟩, fun i j hij => ?_,
    haR, thR, fun i => ?_, hR⟩
  · rw [evalReg_of_isPrefix (hp₃.trans hpR) (lt_length_of_isPrefix (List.prefix_refl _)
      (hPP.paid_reg i j).1), hpaid i j hij,
      (labelC_facts hk (hS₁.mono hpQ).parts hS.link hd0 hpcQ P hP j).1.chartSet_of_isPrefix
        (hp₃.trans hpR)]
  · have := ((hthR i).mono hpR)
    rw [evalReg_of_isPrefix (hp₁.trans hpQ) (hS₀.b_holds i).1] at this
    exact this

end PriceRows

/-! ## The rows without marks -/

section RowFacts

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The shortfall of the tested matching is at most the row-test value. -/
lemma sf_le_edgeVal {regsQ regsR : List ℝ} {G marks : Finset (Fin k × Fin k)} {aR : Reg}
    {bR : Fin k → Reg} {po : PaymentsOut n k} {i jm : Fin k} (hQR : regsQ <+: regsR)
    (hgap : ∀ j, RegHolds regsQ (po.gapR i j)
      (evalReg regsQ (po.paidR i (po.M i)) - evalReg regsQ (po.paidR i j)))
    (hbonus : ∀ j, 0 ≤ (if (i, j) ∈ marks then evalReg regsR aR * evalReg regsR (bR i) else 0))
    (hMopen : (i, po.M i) ∈ G)
    (hmax : ∀ j, (i, j) ∈ G → edgeVal regsR marks aR bR po.gapR i j ≤
      edgeVal regsR marks aR bR po.gapR i jm) :
    Section1.shortfall (fun i j => (i, j) ∈ G) (fun i j => evalReg regsQ (po.paidR i j)) po.M i ≤
      edgeVal regsR marks aR bR po.gapR i jm := by
  obtain ⟨j₀, hj₀, heq⟩ := Section1.exists_rowMax_eq (G := fun i j => (i, j) ∈ G)
    (T := fun i j => evalReg regsQ (po.paidR i j)) ⟨po.M i, hMopen⟩
  unfold Section1.shortfall
  rw [heq]
  refine le_trans ?_ (hmax j₀ hj₀)
  unfold edgeVal
  rw [evalReg_of_isPrefix hQR (hgap j₀).1, (hgap j₀).2]
  linarith [hbonus j₀]

/-- **A row without marks.** The tested edge has the largest `-g_{ij}`, and when the row fails, the
excess of its alignment gives a witness with `D_i ≥ -g_{ij} / (8N)`. -/
lemma row_nomarks {regsR regs' : List ℝ} {grp : Finset (Fin n)} {CT CS : Chart n}
    {buyer : Fin k ↪ Fin n} {r : Fin k} {u : Fin k → ℝ} {po : PaymentsOut n k}
    {TN : Fin k → Fin k → ℝ} {G : Finset (Fin k × Fin k)} {aR : Reg} {bR thR : Fin k → Reg}
    {i : Fin k} {out : Reg × Option (Fin k × AlignOut n k)} (hu0 : 0 < u i)
    (h : RowRes regsR V grp CT CS buyer r u po TN G ∅ aR bR thR i out regs') :
    ∃ jm, (i, jm) ∈ G ∧
      (∀ j, (i, j) ∈ G → -evalReg regsR (po.gapR i j) ≤ -evalReg regsR (po.gapR i jm)) ∧
      (out.2 = none → -evalReg regsR (po.gapR i jm) ≤ evalReg regsR (thR i)) ∧
      (out.2.isSome → evalReg regsR (thR i) < -evalReg regsR (po.gapR i jm) ∧
        (0 < -evalReg regsR (po.gapR i jm) → -evalReg regsR (po.gapR i jm) /
          (8 * (Currency.N_slots k : ℝ)) ≤
          Currency.discCap ((rowWits r i out.2).map (WitRec.toW regs')))) := by
  have hev : ∀ j, edgeVal regsR ∅ aR bR po.gapR i j = -evalReg regsR (po.gapR i j) := fun j => by
    simp [edgeVal]
  obtain ⟨jm, hG, -, -, hmax, hnone, hsome⟩ := h
  refine ⟨jm, hG, fun j hj => by rw [← hev, ← hev]; exact hmax j hj,
    fun hn => by rw [← hev]; exact hnone hn, fun hs => ?_⟩
  obtain ⟨⟨j, al⟩, hj⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨rfl, hlt, regsC, p1, p2, hA⟩ := hsome j al hj
  refine ⟨by rw [← hev]; exact hlt, fun hpos => ?_⟩
  -- The excess `v_i(E) - g ≥ -g > 0` gives the witness.
  have hvE : 0 ≤ evalReg regsC al.vER := by
    rw [hA.vE.2]; exact div_nonneg ((V _).val_nonneg _) hu0.le
  have hex : evalReg regsC al.excessR = evalReg regsC al.vER - evalReg regsR (po.gapR i j) :=
    hA.excess.2
  have hexpos : 0 < evalReg regsC al.excessR := by rw [hex]; linarith
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp (hA.wit_some hexpos)
  obtain ⟨hok, hdisc, -⟩ := hA.wit W hW
  have hmem : witOfAlign r i W ∈ rowWits r i out.2 := by simp [rowWits, hj, hW]
  have hN : 0 < 8 * (Currency.N_slots k : ℝ) := by
    have : (0 : ℝ) < Currency.N_slots k := by
      unfold Currency.N_slots; have := i.pos; positivity
    positivity
  calc -evalReg regsR (po.gapR i j) / (8 * (Currency.N_slots k : ℝ))
      ≤ evalReg regsC al.excessR / (8 * (Currency.N_slots k : ℝ)) :=
        div_le_div_of_nonneg_right (by rw [hex]; linarith) hN.le
    _ ≤ ((witOfAlign r i W).toW regsC).disc := hdisc
    _ = ((witOfAlign r i W).toW regs').disc := by rw [hok.toW_of_isPrefix p2]
    _ ≤ Currency.discCap ((rowWits r i out.2).map (WitRec.toW regs')) :=
        Currency.le_discCap (List.mem_map.mpr ⟨_, hmem, rfl⟩)

end RowFacts

section Identical

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The label charts are valid at any later register file. -/
lemma labelC_valid {regsE regs : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {res : StockResult n k} {D : StockData k} (hk : 2 ≤ k)
    (hS : StockOK regsE V buyer st res D regs) {po : PaymentsOut n k}
    (hpc : PayCuts regs V (groupOf buyer) res po) (P : Option (Section3.Trials.Placement k))
    (hP : P.isSome → fgLOf res = 2) (j : Fin k) :
    ChartValid regs V (groupOf buyer) (labelC res (d0C res) po P j) ∧
      chartSet regs (labelC res (d0C res) po P j) ⊆ chartSet regsE st.bank ∧
      Disjoint (chartSet regs res.bChart) (chartSet regs (labelC res (d0C res) po P j)) := by
  have hd0 : ∀ ℓ, ChartValid regs V (groupOf buyer) (d0C res ℓ) ∧
      chartSet regs (d0C res ℓ) ⊆ chartSet regs (res.layer (layIdx (fgLOf res)) (id ℓ)) :=
    fun ℓ => ⟨hS.parts.slot_valid _, le_rfl⟩
  obtain ⟨h1, -, h3, h4⟩ := labelC_facts hk hS.parts hS.link hd0 hpc P hP j
  exact ⟨h1, h3, h4⟩

/-- The paid table at a later register file. -/
lemma paid_mono {regsE regsR regs : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {res : StockResult n k} {D : StockData k} (hk : 2 ≤ k)
    (hS : StockOK regsE V buyer st res D regsR) {po : PaymentsOut n k}
    (hpc : PayCuts regsR V (groupOf buyer) res po) (P : Option (Section3.Trials.Placement k))
    (hP : P.isSome → fgLOf res = 2) (hp : regsR <+: regs) {i j : Fin k}
    (hlt : po.paidR i j < regsR.length) {x : ℝ}
    (h : evalReg regsR (po.paidR i j) = x + (V (buyer i)).val (chartSet regsR (labelC res (d0C res) po P j)) /
      (V (buyer i)).val (chartSet regsE st.bank)) :
    evalReg regs (po.paidR i j) = x + (V (buyer i)).val (chartSet regs (labelC res (d0C res) po P j)) /
      (V (buyer i)).val (chartSet regsE st.bank) := by
  rw [evalReg_of_isPrefix hp hlt, h, (labelC_valid hk hS hpc P hP j).1.chartSet_of_isPrefix hp]

def identQ (k : ℕ) : ℕ := priceRowsQ k + (capCheckQ k + 2 * k + 0)

def identOps (k L : ℕ) : ℕ := priceRowsOps k L + (capTailOps k L + 0)

/-- **Identical stock** (lines 721–726). -/
theorem identicalM_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regsE : List ℝ}
    (hin : EntryOK regsE V buyer st TR) (hlab : EntryLab regsE V buyer st lab)
    (hElem : Section3.IsElementary k st.G) {f : Front n k}
    {D : StockData k}
    {regsF regsX : List ℝ} (hEF : regsE <+: regsF) (hS : StockOK regsE V buyer st f.res D regsF)
    (hF : FrontOK hk regsF V buyer st (bankTable regsE V buyer st)
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) f.res f regsX)
    (hcase : f.res.caseTag = .identical) :
    ProgSpec (identicalM hk buyer st lab TR f) V regsX (identQ k) (identOps k st.bank.length)
      (PreOutcome.Post hk regsE V buyer tId st lab) := by
  set u : Fin k → ℝ := fun i => (V (buyer i)).val (chartSet regsE st.bank) with hudef
  have hu0 : ∀ i, 0 < u i := hin.U_pos
  have hk1 : 1 ≤ k := by omega
  obtain ⟨regsT, hFT, hTX, htgtlt, hTP⟩ := hF.tmpl
  have hFX : regsF <+: regsX := hFT.trans hTX
  have hwF : decide (f.res.caseTag = .comparable) = false := by rw [hcase]; rfl
  have hw : decide (f.res.caseTag = .comparable) = true → fgLOf f.res = 2 := fun h => by
    rw [hwF] at h; cases h
  have hbaseId : ∀ i ℓ, (i, ℓ) ∈ st.G → evalReg regsX (f.Cmax i) -
      ((terms1 i ℓ).map fun a => evalReg regsX (tgtF f i a)).sum =
      bankTable regsE V buyer st i ℓ + (bodyVal regsF (V (buyer i)) f.res ℓ +
        (V (buyer i)).val (chartSet regsF (d0C f.res ℓ)) +
        (V (buyer i)).val (chartSet regsF (payC f.res ℓ)) +
        fgListVal regsF (V (buyer i)) f.res none ℓ) / u i := by
    intro i ℓ hℓ
    rw [base_terms1 hk hF (List.prefix_refl _) hℓ,
      fixVal_expand hS.parts hS.link _ hw i ℓ, hwF, fgListVal_none]
    simp
  have hsmall : ∀ i, ∀ a ∈ terms1 i (st.M i), evalReg regsX (tgtF f i a) <
      Currency.L_short k / 2 := by
    intro i a ha
    simp only [terms1, List.mem_singleton] at ha
    subst ha
    rw [tgtF_bg, (hF.x i (st.M i)).2]
    have h1 := entry_debit_le hu0 hS.parts hS.link hS.vals _ hw (hin.entry) i
    have h2 := tau_fixVar_lt hk
    have h3 := Currency.L_short_pos hk
    exact max_lt (by linarith) (by linarith)
  unfold identicalM
  refine ProgSpec.bind_sub (priceRowsM_spec hk buyer hin hS hF (List.prefix_refl _) terms1
      (fun i ℓ => by simp [terms1]) f.Cmax (fun i => (hF.Cmax i).1) none (fun _ h => by cases h)
      hsmall none (fun h => by cases h) hbaseId ∅ (thQ k .identical) 0) (by unfold identQ; omega)
    (by unfold identOps; omega) fun out regs₁ hp₁ hpr => ?_
  obtain ⟨regsP, regsQ, regsR, hp0P, hPQ, hQR, hR1, ⟨c, base, hPP⟩, hpaid, -, thR, hthR, hrows⟩ := hpr
  have hXR : regsX <+: regsR := hp0P.trans (hPQ.trans hQR)
  have hSR := hS.mono (hFX.trans hXR)
  have hS₁ := hSR.mono hR1
  have hpcR : PayCuts regsR V (groupOf buyer) f.res out.1 :=
    PayCuts.mono (PaymentsPost.payCuts hPP fun j => (hS.mono (hFX.trans hp0P)).parts.slot_valid _)
      hQR fun j => (hS.mono (hFX.trans (hp0P.trans hPQ))).parts.slot_valid _
  have hpc₁ := PayCuts.mono hpcR hR1 fun j => hSR.parts.slot_valid _
  have hth0 : ∀ i, evalReg regsR (thR i) = 0 := fun i => by
    rw [(hthR i).2]; simp [thQ]
  have hgapQ : ∀ i j, RegHolds regsQ (out.1.gapR i j)
      (evalReg regsQ (out.1.paidR i (out.1.M i)) - evalReg regsQ (out.1.paidR i j)) :=
    fun i j => hPP.gap_reg i j
  have hMopen : ∀ i, (i, out.1.M i) ∈ st.G := fun i =>
    Section3.openRel_eq_true.mp (hPP.facts.isOpen i)
  have hBempty : chartSet regs₁ f.res.bChart = ∅ := hS₁.link.empty_B hcase
  have hrow := fun i => row_nomarks (hu0 i) (hrows i)
  have hpaidR : ∀ i j, out.1.paidR i j < regsR.length := fun i j =>
    lt_length_of_isPrefix hQR (hPP.paid_reg i j).1
  have hpaid₁ : ∀ i j, (i, j) ∈ st.G → evalReg regs₁ (out.1.paidR i j) =
      bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs₁
        (labelC f.res (d0C f.res) out.1 none j)) / u i := fun i j hij =>
    paid_mono hk hSR hpcR none (fun h => by cases h) hR1 (hpaidR i j) (hpaid i j hij)
  have hpaidQ : (fun i j => evalReg regs₁ (out.1.paidR i j)) =
      (fun i j => evalReg regsQ (out.1.paidR i j)) := by
    funext i j
    rw [evalReg_of_isPrefix (hQR.trans hR1) (hPP.paid_reg i j).1]
  have hbonus : ∀ i j, 0 ≤ (if (i, j) ∈ (∅ : Finset (Fin k × Fin k)) then
      evalReg regsR out.2.1 * evalReg regsR (f.res.bReg i) else 0) := fun i j => by simp
  have hev : ∀ i j, edgeVal regsR ∅ out.2.1 f.res.bReg out.1.gapR i j =
      -evalReg regsR (out.1.gapR i j) := fun i j => by simp [edgeVal]
  -- The shortfall of a row is at most its tested value.
  have hsfle : ∀ i, ∃ jm, Section1.shortfall (fun i j => (i, j) ∈ st.G)
      (fun i j => evalReg regs₁ (out.1.paidR i j)) out.1.M i ≤ -evalReg regsR (out.1.gapR i jm) ∧
      ((out.2.2 i).2 = none → -evalReg regsR (out.1.gapR i jm) ≤ 0) ∧
      ((out.2.2 i).2.isSome → 0 < -evalReg regsR (out.1.gapR i jm) ∧
        -evalReg regsR (out.1.gapR i jm) / (8 * (Currency.N_slots k : ℝ)) ≤
          Currency.discCap ((rowWits f.r i (out.2.2 i).2).map (WitRec.toW regs₁))) := by
    intro i
    obtain ⟨jm, hjm, hmax, hnone, hsome⟩ := hrow i
    refine ⟨jm, ?_, fun h => (hth0 i) ▸ hnone h, fun h => ?_⟩
    · rw [hpaidQ, ← hev]
      exact sf_le_edgeVal hQR (hgapQ i) (hbonus i) (hMopen i) fun j hj => by
        rw [hev, hev]; exact hmax j hj
    · obtain ⟨h1, h2⟩ := hsome h
      rw [hth0 i] at h1
      exact ⟨h1, h2 h1⟩
  have hN : 0 < 8 * (Currency.N_slots k : ℝ) := by
    have : (0 : ℝ) < Currency.N_slots k := by unfold Currency.N_slots; positivity
    positivity
  have hb0 : ∀ i, (V (buyer i)).val (chartSet regs₁ f.res.bChart) / u i = 0 := fun i => by
    rw [hBempty, (V _).val_empty, zero_div]
  have hCTR : ChartValid regsR V (groupOf buyer) (tmplC hk f.res) := hSR.parts.slot_valid _
  have hCSR : ChartValid regsR V (groupOf buyer) (spareC hk f.res) := hSR.parts.slot_valid _
  have hW := fun i => rowWits_ok (hrows i) hCTR hCSR
  refine ProgSpec.ite' (fun hfail => ?_) (fun hfail => ?_)
  · -- Some row fails: finance.
    obtain ⟨i₁, -, hi₁⟩ := List.any_eq_true.mp hfail
    refine (capTailM_spec hk buyer tId hin hlab hElem (D := D) (qc := 0) (opc := 0)
      (hEF.trans (hFX.trans hp0P)) (hS.mono (hFX.trans hp0P)) hPP (hQR.trans hR1) none
      (fun h => by cases h) (fun _ => fgLOf_of_identical hS.link hcase) hpaid₁ _
      (fun i w hw => (hW i).2 w hw) (fun i => (hW i).1.trans (by norm_num)) ?_ ?_).mono
      (by unfold identQ; omega) (by unfold identOps; omega) fun _ _ _ h => h
    · intro Dv hDv hmark
      rw [hcase, tQ_identical]
      have hD0 : ∀ i, 0 ≤ Dv i := fun i => (Currency.discCap_nonneg _).trans (hDv i)
      refine finHyp_of hk (Cases.identical_params hk) le_rfl (fun i => by rw [hb0]) hD0
        (by rw [← tQ_identical, ← hcase]; exact hmark) (fun i => ?_) (fun i hDi _ => ?_)
      · obtain ⟨jm, hsf, hnone, hsome⟩ := hsfle i
        rw [hb0, mul_zero, add_zero]
        rcases hrs : (out.2.2 i).2 with _ | x
        · have := hnone hrs
          have : (16 : ℝ) * (Finance.N_slots k : ℝ) * Dv i ≥ 0 := by
            have : (0 : ℝ) ≤ Finance.N_slots k := Nat.cast_nonneg _
            have := hD0 i; positivity
          linarith
        · obtain ⟨hpos, hdisc⟩ := hsome (by rw [hrs]; rfl)
          have h1 := hdisc.trans (hDv i)
          rw [div_le_iff₀ hN] at h1
          have hNN : (Finance.N_slots k : ℝ) = Currency.N_slots k := rfl
          rw [hNN]
          nlinarith [hD0 i]
      · obtain ⟨jm, hsf, hnone, hsome⟩ := hsfle i
        have hsf0 := Section1.shortfall_nonneg (G := fun i j => (i, j) ∈ st.G)
          (T := fun i j => evalReg regs₁ (out.1.paidR i j)) hMopen i
        rcases hrs : (out.2.2 i).2 with _ | x
        · exact le_antisymm (hsf.trans (hnone hrs)) hsf0
        · exfalso
          obtain ⟨hpos, hdisc⟩ := hsome (by rw [hrs]; rfl)
          have h1 := hdisc.trans (hDv i)
          rw [hDi] at h1
          have : 0 < -evalReg regsR (out.1.gapR i jm) / (8 * (Currency.N_slots k : ℝ)) :=
            div_pos hpos hN
          linarith
    · intro cap regsK regs' hpK hpK' hcap hD
      exfalso
      obtain ⟨jm, -, -, hsome⟩ := hsfle i₁
      obtain ⟨hpos, hdisc⟩ := hsome hi₁
      have hDreg := (hcap.D_reg i₁).mono hpK'
      have h1 := hD i₁
      rw [hDreg.2, hb0, mul_zero] at h1
      have hmap : (rowWits f.r i₁ (out.2.2 i₁).2).map (WitRec.toW regsK) =
          (rowWits f.r i₁ (out.2.2 i₁).2).map (WitRec.toW regs₁) :=
        List.map_congr_left fun w hw => WitOK.toW_of_isPrefix ((hW i₁).2 w hw).1 hpK
      have h2 : Currency.discCap ((rowWits f.r i₁ (out.2.2 i₁).2).map (WitRec.toW regsK)) ≤
          Currency.discCap ((rowWits f.r i₁ (out.2.2 i₁).2 ++ [cap.newWit i₁]).map
            (WitRec.toW regsK)) := by
        rw [List.map_append]; exact discCap_le_append _ _
      rw [hmap] at h2
      have : 0 < -evalReg regsR (out.1.gapR i₁ jm) / (8 * (Currency.N_slots k : ℝ)) :=
        div_pos hpos hN
      linarith
  · -- Every row passes: the stage is done.
    refine ProgSpec.pure_le ?_
    have hnone : ∀ i, (out.2.2 i).2 = none := fun i => by
      by_contra h
      exact hfail (List.any_eq_true.mpr ⟨i, List.mem_finRange i, Option.isSome_iff_ne_none.mpr h⟩)
    have hlabE := hlab
    have hlab := fun j => labelC_valid hk hS₁ hpc₁ none (fun h => by cases h) j
    have hEr₁ : regsE <+: regs₁ := hEF.trans (hFX.trans (hXR.trans hR1))
    have hBsub : chartSet regs₁ f.res.bChart ⊆ chartSet regsE st.bank := by
      rw [hBempty]; exact Set.empty_subset _
    have hpl₁ : ∀ j, (out.1.pay j).length + (out.1.rest j).length ≤ (payC f.res j).length + 1 :=
      fun j => (hPP.pay_cut j).len_sum
    refine ⟨?_, (chartOK_labelC hk hin hlabE hEr₁ hS₁ hpc₁ hpl₁ none (fun h => by cases h)
      (fun _ => fgLOf_of_identical hS₁.link hcase) out.1.M).1⟩
    rw [stateOfC_toStageState hlabE]
    refine ⟨stateOK_stateOf hin hEr₁ hS₁.parts.B_valid hBsub (fun j => (hlab j).1)
      (fun j => (hlab j).2.1) (fun j => (hlab j).2.2) hMopen, hBempty, fun i j hij => ?_⟩
    have hv : ∀ ℓ, (i, ℓ) ∈ st.G → (V (buyer i)).val (evalBundle regs₁
        ((stateOf st f.res.bChart (labelC f.res (d0C f.res) out.1 none) out.1.M).bundles ℓ)) / u i =
        evalReg regs₁ (out.1.paidR i ℓ) := fun ℓ hℓ => by
      rw [val_stateOf hin hEr₁ (hlab ℓ).1 (hlab ℓ).2.1, hpaid₁ i ℓ hℓ]
    have h1 := hv j hij
    have h2 := hv (out.1.M i) (hMopen i)
    obtain ⟨jm, hjm, hmax, hnn, -⟩ := hrow i
    have hg := (hmax j hij).trans (hnn (hnone i))
    rw [hth0] at hg
    have hgv : evalReg regsR (out.1.gapR i j) =
        evalReg regs₁ (out.1.paidR i (out.1.M i)) - evalReg regs₁ (out.1.paidR i j) := by
      rw [evalReg_of_isPrefix hQR (hgapQ i j).1, (hgapQ i j).2,
        evalReg_of_isPrefix (hQR.trans hR1) (hPP.paid_reg i _).1,
        evalReg_of_isPrefix (hQR.trans hR1) (hPP.paid_reg i j).1]
    rw [hgv] at hg
    have h3 : (V (buyer i)).val (evalBundle regs₁
        ((stateOf st f.res.bChart (labelC f.res (d0C f.res) out.1 none) out.1.M).bundles j)) / u i ≤
        (V (buyer i)).val (evalBundle regs₁ ((stateOf st f.res.bChart
          (labelC f.res (d0C f.res) out.1 none) out.1.M).bundles (out.1.M i))) / u i := by
      rw [h1, h2]; linarith
    exact (div_le_div_iff_of_pos_right (hu0 i)).mp h3

end Identical

/-! ## Separating the null buyers on `B` -/

section NullSep

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The bank table of a state, in units of `U` divided by `b_i`. -/
lemma bankTable_stateOf {regsE regs : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {TR : Fin k → Fin k → Reg} (hin : EntryOK regsE V buyer st TR) (hp : regsE <+: regs)
    {bank : Chart n} {Lc : Fin k → Chart n} {M : Equiv.Perm (Fin k)} {j : Fin k}
    (hLv : ChartValid regs V (groupOf buyer) (Lc j))
    (hLsub : chartSet regs (Lc j) ⊆ chartSet regsE st.bank) (i : Fin k) :
    bankTable regs V buyer (stateOf st bank Lc M) i j =
      (bankTable regsE V buyer st i j +
        (V (buyer i)).val (chartSet regs (Lc j)) / (V (buyer i)).val (chartSet regsE st.bank)) /
      ((V (buyer i)).val (chartSet regs bank) / (V (buyer i)).val (chartSet regsE st.bank)) := by
  have h := val_stateOf hin hp (bank := bank) (M := M) hLv hLsub i
  have hu := hin.U_pos i
  rw [← h, bankTable, unitVal, div_div_div_cancel_right₀ hu.ne']
  rfl

/-- The value of a label chart of a state built from label charts, in units of `U`. -/
lemma val_stateOfC {regsE regs : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} (hin : EntryOK regsE V buyer st TR)
    (hlab : EntryLab regsE V buyer st lab) (hp : regsE <+: regs) {bank : Chart n}
    {Lc : Fin k → Chart n} {M : Equiv.Perm (Fin k)} {j : Fin k}
    (hLv : ChartValid regs V (groupOf buyer) (Lc j))
    (hLsub : chartSet regs (Lc j) ⊆ chartSet regsE st.bank) (i : Fin k) :
    (V (buyer i)).val (chartSet regs ((stateOfC lab st bank Lc M).labCh j)) /
        (V (buyer i)).val (chartSet regsE st.bank) =
      bankTable regsE V buyer st i j +
        (V (buyer i)).val (chartSet regs (Lc j)) / (V (buyer i)).val (chartSet regsE st.bank) := by
  rw [← val_stateOf hin hp (bank := bank) (M := M) hLv hLsub i,
    ← ChartStageState.evalBundle_toStageState, stateOfC_toStageState hlab]

theorem bPosM_spec (f : Front n k) {regs : List ℝ} (hz : RegHolds regs f.zeroR 0)
    (hb : ∀ i, f.res.bReg i < regs.length) :
    ProgSpec (bPosM f) V regs 0 (k * 1) fun bPos _ =>
      ∀ i, bPos i = true ↔ 0 < evalReg regs (f.res.bReg i) := by
  unfold bPosM
  refine tabulateM_spec (fun i (b : Bool) _ => b = true ↔ 0 < evalReg regs (f.res.bReg i))
    (fun _ _ _ _ _ h => h) fun i regsX hpX => ?_
  refine (emitLt_spec (lt_length_of_isPrefix hpX hz.1) (lt_length_of_isPrefix hpX (hb i))).weaken
    fun b regs' _ ⟨_, ht, _⟩ => ?_
  rw [ht, evalReg_of_isPrefix hpX hz.1, hz.2, evalReg_of_isPrefix hpX (hb i)]

/-- **Separating the null buyers on `B`** with zero credits. -/
theorem nullSepM_spec (hk : 2 ≤ k) {buyer : Fin k ↪ Fin n} (tId : Fin k → ℕ)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regsE regs : List ℝ}
    (hin : EntryOK regsE V buyer st TR) (hlab : EntryLab regsE V buyer st lab)
    (hEr : regsE <+: regs) {f : Front n k} {D : StockData k}
    (hS : StockOK regsE V buyer st f.res D regs) {po : PaymentsOut n k}
    (hpc : PayCuts regs V (groupOf buyer) f.res po)
    (hpl : ∀ j, (po.pay j).length + (po.rest j).length ≤ (payC f.res j).length + 1)
    (P : Option (Section3.Trials.Placement k))
    (hP : P.isSome → fgLOf f.res = 2) (hP0 : P = none → fgLOf f.res = 0)
    (hMopen : ∀ i, (i, po.M i) ∈ st.G)
    (hpaid : ∀ i j, (i, j) ∈ st.G → evalReg regs (po.paidR i j) =
      bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs
        (labelC f.res (d0C f.res) po P j)) / (V (buyer i)).val (chartSet regsE st.bank))
    (hz : RegHolds regs f.zeroR 0) (bPos : Fin k → Bool)
    (hbPos : ∀ i, bPos i = true ↔ 0 < evalReg regs (f.res.bReg i))
    (hsome : ∃ i, bPos i = true) (hnot : ¬ (List.finRange k).all bPos = true) {E : ℝ}
    (hEτ : E ≤ Section4.tau k / 2)
    (hsf : ∀ i j, (i, j) ∈ st.G →
      evalReg regs (po.paidR i j) - evalReg regs (po.paidR i (po.M i)) ≤
        E * evalReg regs (f.res.bReg i)) :
    ProgSpec (nullSepM st lab f po P bPos) V regs 0 (k + 3)
      (PreOutcome.Post hk regsE V buyer tId st lab) := by
  set u : Fin k → ℝ := fun i => (V (buyer i)).val (chartSet regsE st.bank) with hudef
  have hu0 : ∀ i, 0 < u i := hin.U_pos
  set posB := Finset.univ.filter fun i => bPos i = true with hposB
  set st' := stateOf st f.res.bChart (labelC f.res (d0C f.res) po P) po.M with hst'
  have hlabC := fun j => labelC_valid hk hS hpc P hP j
  have hbv : ∀ i, evalReg regs (f.res.bReg i) = (V (buyer i)).val (chartSet regs f.res.bChart) / u i :=
    fun i => (hS.b_holds i).2
  have hpre : ∀ i j, (i, j) ∈ st.G → bankTable regs V buyer st' i j =
      evalReg regs (po.paidR i j) / evalReg regs (f.res.bReg i) := fun i j hij => by
    rw [bankTable_stateOf hin hEr (hlabC j).1 (hlabC j).2.1, hpaid i j hij, hbv]
  have hcard : 0 < posB.card ∧ posB.card < k := by
    obtain ⟨i, hi⟩ := hsome
    refine ⟨Finset.card_pos.mpr ⟨i, by simp [hposB, hi]⟩, ?_⟩
    rw [List.all_eq_true] at hnot
    push Not at hnot
    obtain ⟨j, -, hj⟩ := hnot
    have : posB ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
      fun h => hj (by have := Finset.mem_univ j; rw [← h] at this; simpa [hposB] using this)⟩
    simpa using Finset.card_lt_card this
  have hposv : ∀ i ∈ posB, 0 < (V (buyer i)).val (chartSet regs f.res.bChart) := by
    intro i hi
    have h := (hbPos i).mp (by simpa [hposB] using hi)
    rw [hbv] at h
    exact (div_pos_iff_of_pos_right (hu0 i)).mp h
  have hgrp := grpSet_eq_groupOf buyer
  have hspec := buildNullSeparationPlanM_cells_len (V := V) (k := k) buyer
    (hgrp ▸ hS.parts.B_valid)
    hcard hposv po.M (fun i j => (i, j) ∈ st.G) (bankTable regs V buyer st')
    (fun i hi j _ => ?_) (pR := fun _ => f.zeroR) (fun _ => hz.1) (fun _ => by rw [hz.2])
    (by simp [hz.2]) (E := E) (fun i hi j hij => ?_) (by simp [hz.2]; linarith)
  · unfold nullSepM
    refine ProgSpec.bind_sub hspec le_rfl le_rfl fun plan regs' hp' ⟨_, hcl, hpos', hM', hval⟩ =>
      ProgSpec.pure_le ?_
    have hS' := hS.mono hp'
    have hpc' := PayCuts.mono hpc hp' fun j => hS.parts.slot_valid _
    have hts := stateOfC_toStageState hlab f.res.bChart (labelC f.res (d0C f.res) po P) po.M
    have hchR := (chartOK_labelC hk hin hlab hEr hS hpc hpl P hP hP0 po.M).1
    refine ⟨?_, (chartOK_labelC hk hin hlab (hEr.trans hp') hS' hpc' hpl P hP hP0 po.M).1,
      ⟨?_, fun a => by rw [hM']; exact hMopen a, fun a => ?_, fun a ha b hab => ?_⟩⟩
    rotate_left
    · rw [hcl]; have := hS.parts.B_len; omega
    · show a ∈ plan.pos ↔ 0 < (V (buyer a)).val (chartSet regs' f.res.bChart)
      rw [hpos', hS.parts.B_valid.chartSet_of_isPrefix hp']
      simp only [hposB, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hbPos a, hbv a]
      exact div_pos_iff_of_pos_right (hu0 a)
    · -- A null buyer holds an actual open favorite.
      have hb0 : ¬ 0 < evalReg regs (f.res.bReg a) := fun h =>
        ha (by rw [hpos']; simp [hposB, (hbPos a).mpr h])
      have hbz : evalReg regs (f.res.bReg a) = 0 := by
        have : 0 ≤ evalReg regs (f.res.bReg a) := by
          rw [hbv]; exact div_nonneg ((V _).val_nonneg _) (hu0 a).le
        linarith [not_lt.mp hb0]
      have hd := hsf a b hab
      rw [hbz, mul_zero] at hd
      have hv : ∀ ℓ, (a, ℓ) ∈ st.G → (V (buyer a)).val (chartSet regs'
          ((stateOfC lab st f.res.bChart (labelC f.res (d0C f.res) po P) po.M).labCh ℓ)) / u a =
          evalReg regs (po.paidR a ℓ) := fun ℓ hℓ => by
        rw [(hchR.lab_valid ℓ).chartSet_of_isPrefix hp',
          val_stateOfC hin hlab hEr (hlabC ℓ).1 (hlabC ℓ).2.1, hpaid a ℓ hℓ]
      rw [hM']
      have h3 : (V (buyer a)).val (chartSet regs'
          ((stateOfC lab st f.res.bChart (labelC f.res (d0C f.res) po P) po.M).labCh b)) / u a ≤
          (V (buyer a)).val (chartSet regs'
          ((stateOfC lab st f.res.bChart (labelC f.res (d0C f.res) po P) po.M).labCh
            (po.M a))) / u a := by
        rw [hv b hab, hv _ (hMopen a)]; linarith
      exact (div_le_div_iff_of_pos_right (hu0 a)).mp h3
    rw [hts]
    refine ⟨stateOK_stateOf hin (hEr.trans hp') hS'.parts.B_valid (by
      rw [← hS'.parts.cover]; exact Set.subset_union_left.trans Set.subset_union_left)
      (fun j => (hlabC j).1.of_isPrefix hp') (fun j => by
        rw [(hlabC j).1.chartSet_of_isPrefix hp']; exact (hlabC j).2.1)
      (fun j => by
        rw [(hlabC j).1.chartSet_of_isPrefix hp', hS.parts.B_valid.chartSet_of_isPrefix hp']
        exact (hlabC j).2.2) hMopen, 1 - ∑ _j : Fin k, evalReg regs f.zeroR,
      (1 - ∑ _j : Fin k, evalReg regs f.zeroR) / 2, ?_, ?_⟩
    · simp only [hz.2, Finset.sum_const_zero, sub_zero]
      rw [nInvPow_def]
      have : ((N_scale k : ℝ))⁻¹ ≤ 1 / 1000 := N_scale_inv_le (by omega)
      have h0 : 0 ≤ ((N_scale k : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      calc ((N_scale k : ℝ))⁻¹ ^ 5100 ≤ ((N_scale k : ℝ))⁻¹ ^ 1 :=
            pow_le_pow_of_le_one h0 (this.trans (by norm_num)) (by norm_num)
        _ ≤ 1 / 2 := by rw [pow_one]; linarith
    · have hbank : chartSet regs' st'.bank = chartSet regs f.res.bChart :=
        hS.parts.B_valid.chartSet_of_isPrefix hp'
      have hbt : bankTable regs' V buyer st' = bankTable regs V buyer st' := by
        funext i j
        exact bankTable_of_isPrefix (st := st') hp' hS.parts.B_valid (fun j I hI => by
          rcases List.mem_append.mp hI with hI | hI
          · exact (hin.bundles_valid j I hI).of_isPrefix hEr
          · exact evalBundle_chartSegs_valid (hlabC j).1 I hI) i j
      rw [hbank, hbt]
      exact hval
  · -- A null buyer has value zero for the bank.
    have hb0 : ¬ 0 < evalReg regs (f.res.bReg i) := fun h => hi (by simp [hposB, (hbPos i).mpr h])
    have hbz : (V (buyer i)).val (chartSet regs f.res.bChart) = 0 := by
      have h1 : 0 ≤ (V (buyer i)).val (chartSet regs f.res.bChart) := (V _).val_nonneg _
      rcases h1.lt_or_eq with h | h
      · exact absurd (by rw [hbv]; exact div_pos h (hu0 i)) hb0
      · exact h.symm
    have : ∀ j, bankTable regs V buyer st' i j = 0 := fun j => by
      unfold bankTable unitVal; rw [show (stateOf st f.res.bChart _ po.M).bank = f.res.bChart from rfl,
        hbz, div_zero]
    rw [this, this]
  · have hbpos := (hbPos i).mp (by simpa [hposB] using hi)
    have hMG := hMopen i
    rw [hpre i j hij, hpre i _ hMG, hz.2, add_zero, add_zero, ← sub_div, div_le_iff₀ hbpos]
    exact hsf i j hij

end NullSep

/-! ## The comparable case: rearranging the foreground -/

section Rearrange

variable {k : ℕ} {V : Fin n → CakeValuation}

theorem fgValsM_spec (res : StockResult n k) {regs : List ℝ}
    (hc : ∀ i s, res.costReg i s < regs.length) :
    ProgSpec (fgValsM res) V regs 0 (1 + k * (k * 1) + k * (k * 1)) fun v regs' =>
      (∀ i s, RegHolds regs' (v.1 i s) (nInvPow k 1 - evalReg regs (costA res i s))) ∧
      (∀ i s, RegHolds regs' (v.2 i s) (nInvPow k 1 - evalReg regs (costB res i s))) := by
  unfold fgValsM
  refine ProgSpec.bind_sub (emitConst_spec (FQ k)) (Nat.zero_le _) (by omega)
    fun FR regs₁ hp₁ hF => ?_
  have hFv : RegHolds regs₁ FR (nInvPow k 1) := ⟨hF.1, by rw [hF.2, FQ_cast']⟩
  have hsub : ∀ (c : Fin k → Fin k → Reg), (∀ i s, c i s < regs.length) → ∀ regsC,
      regs₁ <+: regsC →
      ProgSpec (tabulateM k fun i => tabulateM k fun s => emitSub FR (c i s)) V regsC 0 (k * (k * 1))
        fun g regs' => ∀ i s, RegHolds regs' (g i s) (nInvPow k 1 - evalReg regs (c i s)) := by
    intro c hc' regsC hpC
    refine tabulateM_spec (fun i (g : Fin k → Reg) regs' => ∀ s, RegHolds regs' (g s)
      (nInvPow k 1 - evalReg regs (c i s))) (fun _ _ _ _ hp h s => (h s).mono hp)
      fun i regsX hpX => ?_
    refine tabulateM_spec (fun s r regs' => RegHolds regs' r (nInvPow k 1 - evalReg regs (c i s)))
      (fun _ _ _ _ hp h => h.mono hp) fun s regsY hpY => ?_
    have hp := hpC.trans (hpX.trans hpY)
    refine (emitSub_spec (lt_length_of_isPrefix hp hFv.1)
      (lt_length_of_isPrefix (hp₁.trans hp) (hc' i s))).weaken fun out regs' _ ho => ⟨ho.1, ?_⟩
    rw [ho.2, evalReg_of_isPrefix hp hFv.1, hFv.2, evalReg_of_isPrefix (hp₁.trans hp) (hc' i s)]
  refine ProgSpec.bind_sub (hsub (costA res) (fun i s => hc _ _) regs₁ (List.prefix_refl _))
    (Nat.zero_le _) (by omega) fun vA regs₂ hp₂ hvA => ?_
  refine ProgSpec.bind_sub (hsub (costB res) (fun i s => hc _ _) regs₂ hp₂) (Nat.zero_le _)
    (by omega) fun vB regs₃ hp₃ hvB => ProgSpec.pure_le ⟨fun i s => (hvA i s).mono hp₃, hvB⟩

end Rearrange

section Rearrange2

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The costs of the foreground slots of the comparable and fine cases are the costs of the
foreground pairs of the stock. -/
lemma fg_costs {regsE regs : List ℝ} {buyer : Fin k ↪ Fin n} {st : StageState n k}
    {res : StockResult n k} {D : StockData k} (hS : StockOK regsE V buyer st res D regs)
    (hlen : D.foreground.length = k) (i s : Fin k) :
    evalReg regs (costA res i s) = D.c i (D.foreground[s.val]'(by rw [hlen]; exact s.isLt)).1 ∧
    evalReg regs (costB res i s) = D.c i (D.foreground[s.val]'(by rw [hlen]; exact s.isLt)).2 := by
  have hpk := D.layerParking_spec.1 hlen s
  have h0 : layIdx 0 = (0 : Fin 1000) := rfl
  have h1 : layIdx 1 = (1 : Fin 1000) := rfl
  refine ⟨?_, ?_⟩
  · rw [costA, hS.link.park_eq, h0, hpk.1, ← hS.link.c_eq]
  · rw [costB, hS.link.park_eq, h1, hpk.2, ← hS.link.c_eq]

lemma comparable_fg_near {D : StockData k} (h : D.stockCase = .comparable) (hlen : D.foreground.length = k)
    (s : Fin k) :
    (D.foreground[s.val]'(by rw [hlen]; exact s.isLt)).1 ∈ D.nearStock ∧
    (D.foreground[s.val]'(by rw [hlen]; exact s.isLt)).2 ∈ D.nearStock :=
  let hm := List.getElem_mem (l := D.foreground) (by rw [hlen]; exact s.isLt)
  ⟨((D.comparable_spec h).2.2.2 _ hm).1, ((D.comparable_spec h).2.2.2 _ hm).2.1⟩

/-- The operations of the rearrangement. -/
def rearrOps (k L : ℕ) : ℕ :=
  (1 + k * (k * 1) + k * (k * 1)) + k * (k * 3) + k * (k * 1) + k * (k * 1) + 1 +
    Section3.C_manyPairs * (k + 1) ^ 7 + payOps k (L + 2)

/-- **The bank table of a rearranged foreground.** In units of `B`, label `j` loses the two
slots of its initial pair and receives the two pieces of the placement. -/
lemma bankTable_placement (hk : 2 ≤ k) {regsE regs : List ℝ} {buyer : Fin k ↪ Fin n}
    {st : StageState n k} {TR : Fin k → Fin k → Reg} (hin : EntryOK regsE V buyer st TR)
    (hEr : regsE <+: regs) {res : StockResult n k} {D : StockData k}
    (hS : StockOK regsE V buyer st res D regs) {po : PaymentsOut n k}
    (hpc : PayCuts regs V (groupOf buyer) res po) (hfg2 : fgLOf res = 2)
    (P : Section3.Trials.Placement k) (M : Equiv.Perm (Fin k)) {i j : Fin k} {pv : ℝ}
    (hpaid : pv = bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs
      (labelC res (d0C res) po (some (initPlacement k)) j)) / (V (buyer i)).val (chartSet regsE st.bank)) :
    bankTable regs V buyer (stateOf st res.bChart (labelC res (d0C res) po (some P)) M) i j =
      (pv - (nInvPow k 1 - evalReg regs (costA res i j)) - (nInvPow k 1 - evalReg regs (costB res i j)) +
        (if P.orient (P.π₁.symm j) then nInvPow k 1 - evalReg regs (costA res i (P.π₁.symm j))
          else nInvPow k 1 - evalReg regs (costB res i (P.π₁.symm j))) +
        (if P.orient (P.π₂.symm j) then nInvPow k 1 - evalReg regs (costB res i (P.π₂.symm j))
          else nInvPow k 1 - evalReg regs (costA res i (P.π₂.symm j)))) /
      evalReg regs (res.bReg i) := by
  have hu0 : 0 < (V (buyer i)).val (chartSet regsE st.bank) := hin.U_pos i
  have hP2 : ∀ Q : Option (Section3.Trials.Placement k), Q.isSome → fgLOf res = 2 := fun _ _ => hfg2
  have hd0 : ∀ ℓ, ChartValid regs V (groupOf buyer) (d0C res ℓ) ∧
      chartSet regs (d0C res ℓ) ⊆ chartSet regs (res.layer (layIdx (fgLOf res)) (id ℓ)) :=
    fun ℓ => ⟨hS.parts.slot_valid _, le_rfl⟩
  obtain ⟨hLP, hdP, hsubP, -⟩ := labelC_facts hk hS.parts hS.link hd0 hpc (some P) (hP2 _) j
  obtain ⟨hLI, hdI, -, -⟩ := labelC_facts hk hS.parts hS.link hd0 hpc (some (initPlacement k)) (hP2 _) j
  have hcA : ∀ s, nInvPow k 1 - evalReg regs (costA res i s) =
      (V (buyer i)).val (chartSet regs (fgAC res s)) / (V (buyer i)).val (chartSet regsE st.bank) :=
    fun s => by
    rw [costA, (cost_fg hS.vals hS.link (d := 0) (by norm_num) i s).1, sub_sub_cancel]; rfl
  have hcB : ∀ s, nInvPow k 1 - evalReg regs (costB res i s) =
      (V (buyer i)).val (chartSet regs (fgBC res s)) / (V (buyer i)).val (chartSet regsE st.bank) :=
    fun s => by
    rw [costB, (cost_fg hS.vals hS.link (d := 1) (by norm_num) i s).1, sub_sub_cancel]; rfl
  have hb := (hS.b_holds i).2
  rw [bankTable_stateOf hin hEr hLP hsubP, hb, hpaid, val_labelC (cv_flatten_parts hLP).1 hdP,
    val_labelC (cv_flatten_parts hLI).1 hdI]
  simp only [fgList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    pieceOne_init, pieceTwo_init]
  rw [hcA, hcB]
  unfold pieceOne pieceTwo
  split_ifs <;> simp only [hcA, hcB] <;> congr 1 <;> field_simp <;> ring

end Rearrange2

section Rearrange3

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- A foreground pair of the comparable case has range at least `η₀` in units of `B`. -/
lemma comparable_pair_hz {D : StockData k} {res : StockResult n k} {regs : List ℝ}
    (hl : StockLink D res regs) (hcmp : D.stockCase = .comparable)
    (hlen : D.foreground.length = k) {b : Fin k → ℝ} (hb : ∀ i, 0 < b i)
    (hbD : ∀ i, D.b i = b i) (s : Fin k) :
    ∃ i₁ i₂, Stock.eta0_stock k ≤
      (D.c i₁ (D.foreground[s.val]'(by rw [hlen]; exact s.isLt)).2 -
        D.c i₁ (D.foreground[s.val]'(by rw [hlen]; exact s.isLt)).1) / b i₁ -
      (D.c i₂ (D.foreground[s.val]'(by rw [hlen]; exact s.isLt)).2 -
        D.c i₂ (D.foreground[s.val]'(by rw [hlen]; exact s.isLt)).1) / b i₂ := by
  set p := D.foreground[s.val]'(by rw [hlen]; exact s.isLt) with hp
  have hk := D.two_le
  have hmem : p ∈ D.foreground := List.getElem_mem _
  obtain ⟨i₀, -, hi₀⟩ := ((D.comparable_spec hcmp).2.2.2 p hmem).2.2
  set z : Fin k → ℝ := fun i => D.c i p.2 - D.c i p.1 with hz
  have hneg : ∃ i, z i ≤ 0 := by
    obtain ⟨j, hj⟩ := hl.col_zero (otherToSlot p.2)
    refine ⟨j, ?_⟩
    have h0 : D.c j p.2 = 0 := by rw [hl.c_eq]; exact hj
    simp only [hz, h0, zero_sub, neg_nonpos]; exact (hl.costs_small j p.1).1
  have hpos : ∃ i, 0 ≤ z i := by
    obtain ⟨j, hj⟩ := hl.col_zero (otherToSlot p.1)
    refine ⟨j, ?_⟩
    have h0 : D.c j p.1 = 0 := by rw [hl.c_eq]; exact hj
    simp only [hz, h0, sub_zero]; exact (hl.costs_small j p.2).1
  have hne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hi₀' : Cases.eta0_stock k * b i₀ ≤ |z i₀| := by
    rw [← eta0_stock_cases, ← hbD, abs_sub_comm]; exact hi₀
  have hr := Cases.comparable_pair_range (k := k) z b hb hneg hpos i₀ hi₀'
  obtain ⟨i₁, -, h₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => z i / b i)
  obtain ⟨i₂, -, h₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => z i / b i)
  refine ⟨i₁, i₂, ?_⟩
  rw [eta0_stock_cases]
  rw [h₁, h₂] at hr
  exact hr

/-- **The credits of the rearranged table** total less than `1/4`. -/
lemma comparable_credits (hk : 2 ≤ k) {G : Finset (Fin k × Fin k)}
    (hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, (i, M₀ i) ∈ G) {T T₀ : Fin k → Fin k → ℝ}
    {b : Fin k → ℝ} (hb : ∀ i, 0 < b i) {M₀ : Equiv.Perm (Fin k)} (hM₀ : ∀ i, (i, M₀ i) ∈ G)
    (hchg : ∀ i j, (i, j) ∈ G → |T i j * b i - T₀ i j| ≤ 4 * Cases.q_stock k * b i)
    (hsf : ∀ i j, (i, j) ∈ G → T₀ i j - T₀ i (M₀ i) ≤ Cases.sigma_comparable k * b i) :
    ∑ j, Section3.trialCredits G T j ≤ 1 / 4 := by
  have hfacts : Section1.MatchingCreditsFacts (Section3.openRel G) T (Section3.trialMatching G T)
      (Section3.trialCredits G T) (fun i j => T i (Section3.trialMatching G T i) +
        Section3.trialCredits G T (Section3.trialMatching G T i) -
        Section3.trialCredits G T j - T i j) :=
    Section1.MatchingCreditsFacts.of_isMax (Section3.trialMatching_isMax hopen T) (fun _ => rfl)
      (fun _ _ => rfl)
  set E := Cases.sigma_comparable k + 8 * Cases.q_stock k with hE
  have hshort : ∀ i, Section1.shortfall (fun i j => Section3.openRel G i j = true) T M₀ i ≤ E := by
    refine shortfall_le_of_forall (fun i => Section3.openRel_eq_true.mpr (hM₀ i)) fun i j hij => ?_
    have hij' := Section3.openRel_eq_true.mp hij
    have h1 := hchg i j hij'
    have h2 := hchg i (M₀ i) (hM₀ i)
    have h3 := hsf i j hij'
    have hbi := hb i
    rw [abs_le] at h1 h2
    have : (T i j - T i (M₀ i)) * b i ≤ E * b i := by nlinarith
    exact le_of_mul_le_mul_right this hbi
  obtain ⟨-, hpk⟩ := hfacts.amplification M₀ E (fun i => Section3.openRel_eq_true.mpr (hM₀ i))
    hshort
  have hsum := Cases.credits_sum_le (k := k) (by simp) (Section3.trialCredits G T) hpk
  have hlt := Cases.comparable_credits_lt hk
  linarith

end Rearrange3

section Rearrange4

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- `k × k` registers of a function of earlier registers, one operation each. -/
lemma tab2_spec {regs : List ℝ} {g : Fin k → Fin k → ProgM n Reg} {val : Fin k → Fin k → ℝ} {c : ℕ}
    (hg : ∀ i ℓ regsC, regs <+: regsC → ProgSpec (g i ℓ) V regsC 0 c fun r regs' =>
      RegHolds regs' r (val i ℓ)) :
    ProgSpec (tabulateM k fun i => tabulateM k fun ℓ => g i ℓ) V regs 0 (k * (k * c))
      fun T regs' => ∀ i ℓ, RegHolds regs' (T i ℓ) (val i ℓ) := by
  refine tabulateM_spec (fun i (h : Fin k → Reg) regs' => ∀ ℓ, RegHolds regs' (h ℓ) (val i ℓ))
    (fun _ _ _ _ hp h ℓ => (h ℓ).mono hp) fun i regsX hpX => ?_
  exact tabulateM_spec (fun ℓ r regs' => RegHolds regs' r (val i ℓ))
    (fun _ _ _ _ hp h => h.mono hp) fun ℓ regsY hpY => hg i ℓ regsY (hpX.trans hpY)

lemma payOps_mono (k : ℕ) {m m' : ℕ} (h : m ≤ m') : payOps k m ≤ payOps k m' := by
  unfold payOps
  have h1 : k * (m + 1) ≤ k * (m' + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 := cutOps_mono h k k
  have h3 : (k + 1) * (k * (m + k + 6)) ≤ (k + 1) * (k * (m' + k + 6)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h4 : splitPlanOps k (m + k) 0 ≤ splitPlanOps k (m' + k) 0 := by
    unfold splitPlanOps
    have : k * (m + k + 0 + 4) ≤ k * (m' + k + 0 + 4) := Nat.mul_le_mul_left _ (by omega)
    omega
  omega

theorem rearrangeM_spec (hk : 2 ≤ k) (hkn : k ≤ n) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ)
    (ht_inj : Function.Injective tId) (ht_range : ∀ ℓ, 1 ≤ tId ℓ ∧ tId ℓ ≤ n)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regsE regs : List ℝ}
    (hin : EntryOK regsE V buyer st TR) (hlab : EntryLab regsE V buyer st lab)
    (hEr : regsE <+: regs)
    (hElem : Section3.IsElementary k st.G) {f : Front n k} {D : StockData k}
    (hS : StockOK regsE V buyer st f.res D regs) (hcase : f.res.caseTag = .comparable)
    {po : PaymentsOut n k} (hpc : PayCuts regs V (groupOf buyer) f.res po)
    (hpl : ∀ j, (po.pay j).length + (po.rest j).length ≤ (payC f.res j).length + 1)
    (hMopen : ∀ i, (i, po.M i) ∈ st.G) (hpaidlt : ∀ i j, po.paidR i j < regs.length)
    (hpaid : ∀ i j, (i, j) ∈ st.G → evalReg regs (po.paidR i j) =
      bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs
        (labelC f.res (d0C f.res) po (some (initPlacement k)) j)) /
          (V (buyer i)).val (chartSet regsE st.bank))
    (hbpos : ∀ i, 0 < evalReg regs (f.res.bReg i))
    (hsf : ∀ i j, (i, j) ∈ st.G → evalReg regs (po.paidR i j) - evalReg regs (po.paidR i (po.M i)) ≤
      Cases.sigma_comparable k * evalReg regs (f.res.bReg i)) :
    ProgSpec (rearrangeM hk buyer tId st lab f po) V regs (k * (k + 1)) (rearrOps k st.bank.length)
      (PreOutcome.Post hk regsE V buyer tId st lab) := by
  have hk1 : 1 ≤ k := by omega
  have hcmp : D.stockCase = .comparable := by rw [← hS.link.case_eq, hcase]
  have hlen : D.foreground.length = k := (D.comparable_spec hcmp).2.1
  have hfg2 : fgLOf f.res = 2 := fgLOf_of_ne_identical hS.link (by rw [hcase]; decide)
  set b : Fin k → ℝ := fun i => evalReg regs (f.res.bReg i) with hbdef
  have hbD : ∀ i, D.b i = b i := fun i => hS.link.b_eq i
  set vA : Fin k → Fin k → ℝ := fun i s => nInvPow k 1 - evalReg regs (costA f.res i s) with hvAdef
  set vB : Fin k → Fin k → ℝ := fun i s => nInvPow k 1 - evalReg regs (costB f.res i s) with hvBdef
  set pv : Fin k → Fin k → ℝ := fun i j => evalReg regs (po.paidR i j) with hpvdef
  have hbR : ∀ i, f.res.bReg i < regs.length := fun i => (hS.b_holds i).1
  unfold rearrangeM
  refine ProgSpec.bind_sub (fgValsM_spec f.res hS.cost_lt) (Nat.zero_le _)
    (by unfold rearrOps; omega) fun v regs₁ hp₁ ⟨hvA, hvB⟩ => ?_
  -- The background without the foreground, and the two slots of every pair, in units of `B`.
  refine ProgSpec.bind_sub (tab2_spec (c := 3)
      (val := fun i ℓ => (pv i ℓ - vA i ℓ - vB i ℓ) / b i) fun i ℓ regsC hpC => ?_)
    (Nat.zero_le _) (by unfold rearrOps; omega) fun bg regs₂ hp₂ hbg => ?_
  · have hpC' := hp₁.trans hpC
    refine ProgSpec.bind_sub (emitSub_spec (lt_length_of_isPrefix hpC' (hpaidlt i ℓ))
      ((hvA i ℓ).mono hpC).1) (Nat.zero_le _) (by omega) fun a regsa hpa ⟨ha, hav⟩ => ?_
    refine ProgSpec.bind_sub (emitSub_spec ha ((hvB i ℓ).mono (hpC.trans hpa)).1) (Nat.zero_le _)
      (by omega) fun c regsc hpc' ⟨hc, hcv⟩ => ?_
    have hpall := hpC'.trans (hpa.trans hpc')
    refine (emitDiv_spec hc (lt_length_of_isPrefix hpall (hbR i)) (by
      rw [evalReg_of_isPrefix hpall (hbR i)]; exact (hbpos i).ne')).weaken
      fun r regs' _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, hcv, hav, evalReg_of_isPrefix hpC' (hpaidlt i ℓ), ((hvA i ℓ).mono hpC).2,
      ((hvB i ℓ).mono (hpC.trans hpa)).2, evalReg_of_isPrefix hpall (hbR i)]
  have hp₁₂ := hp₁.trans hp₂
  refine ProgSpec.bind_sub (tab2_spec (c := 1) (val := fun s i => vA i s / b i)
      fun s i regsC hpC => ?_) (Nat.zero_le _) (by unfold rearrOps; omega)
    fun vAB regs₃ hp₃ hvAB => ?_
  · have hpC' := hp₁₂.trans hpC
    refine (emitDiv_spec ((hvA i s).mono (hp₂.trans hpC)).1 (lt_length_of_isPrefix hpC' (hbR i))
      (by rw [evalReg_of_isPrefix hpC' (hbR i)]; exact (hbpos i).ne')).weaken
      fun r regs' _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, ((hvA i s).mono (hp₂.trans hpC)).2, evalReg_of_isPrefix hpC' (hbR i)]
  have hp₁₃ := hp₁₂.trans hp₃
  refine ProgSpec.bind_sub (tab2_spec (c := 1) (val := fun s i => vB i s / b i)
      fun s i regsC hpC => ?_) (Nat.zero_le _) (by unfold rearrOps; omega)
    fun vBB regs₄ hp₄ hvBB => ?_
  · have hpC' := hp₁₃.trans hpC
    refine (emitDiv_spec ((hvB i s).mono (hp₂.trans (hp₃.trans hpC))).1
      (lt_length_of_isPrefix hpC' (hbR i))
      (by rw [evalReg_of_isPrefix hpC' (hbR i)]; exact (hbpos i).ne')).weaken
      fun r regs' _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, ((hvB i s).mono (hp₂.trans (hp₃.trans hpC))).2, evalReg_of_isPrefix hpC' (hbR i)]
  have hp₁₄ := hp₁₃.trans hp₄
  refine ProgSpec.bind_sub (emitConst_spec (invPowQ k 3160 / (128 * (k : ℚ) ^ 3))) (Nat.zero_le _)
    (by unfold rearrOps; omega) fun uR regs₅ hp₅ huR => ?_
  have hp₁₅ := hp₁₄.trans hp₅
  have huv : evalReg regs₅ uR = Stock.eta0_stock k / (128 * (k : ℝ) ^ 3) := by
    rw [huR.2]; push_cast
    rw [invPowQ_cast', eta0_stock_cases, Cases.eta0_stock_eq, xp_eq_nInvPow]
  -- The ranges of the foreground pairs.
  have hbpos' : ∀ i, 0 < b i := hbpos
  have hzz : ∀ s, ∃ i₁ i₂, Stock.eta0_stock k ≤
      (evalReg regs₅ (vAB s i₁) - evalReg regs₅ (vBB s i₁)) -
        (evalReg regs₅ (vAB s i₂) - evalReg regs₅ (vBB s i₂)) := by
    intro s
    obtain ⟨i₁, i₂, h⟩ := comparable_pair_hz hS.link hcmp hlen hbpos' hbD s
    refine ⟨i₁, i₂, ?_⟩
    have e : ∀ i, evalReg regs₅ (vAB s i) - evalReg regs₅ (vBB s i) =
        (D.c i (D.foreground[s.val]'(by rw [hlen]; exact s.isLt)).2 -
          D.c i (D.foreground[s.val]'(by rw [hlen]; exact s.isLt)).1) / b i := fun i => by
      rw [((hvAB s i).mono (hp₄.trans hp₅)).2, ((hvBB s i).mono hp₅).2, ← sub_div]
      congr 1
      simp only [hvAdef, hvBdef, (fg_costs hS hlen i s).1, (fg_costs hS hlen i s).2]
      ring
    rw [e, e]; exact h
  have hη0 : 0 < Stock.eta0_stock k := Stock.eta0_stock_pos hk1
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < 128 * (k : ℝ) ^ 3 := by positivity
  refine ProgSpec.bind_sub (Section3.findManyPairsPlacementM_spec' (V := V) hk hkn ht_inj ht_range
      hElem huR.1 (fun i ℓ => ((hbg i ℓ).mono (hp₃.trans (hp₄.trans hp₅))).1)
      (fun s i => ((hvAB s i).mono (hp₄.trans hp₅)).1) (fun s i => ((hvBB s i).mono hp₅).1)
      hη0 hzz (by rw [huv]; positivity) (by rw [huv])) (Nat.zero_le _) (by unfold rearrOps; omega)
    fun sr regs₆ hp₆ ⟨P, out, hsr, hPmem, hTS⟩ => ?_
  subst hsr
  have hp₁₆ := hp₁₅.trans hp₆
  have hS₆ := hS.mono hp₁₆
  have hpc₆ := PayCuts.mono hpc hp₁₆ fun j => hS.parts.slot_valid _
  have hEr₆ : regsE <+: regs₆ := hEr.trans hp₁₆
  have hu0 : ∀ i, 0 < (V (buyer i)).val (chartSet regsE st.bank) := hin.U_pos
  have hPsome : ∀ Q : Option (Section3.Trials.Placement k), Q.isSome → fgLOf f.res = 2 :=
    fun _ _ => hfg2
  -- Values at the register file of the trial.
  have hbg5 : ∀ i ℓ, evalReg regs₅ (bg i ℓ) = (pv i ℓ - vA i ℓ - vB i ℓ) / b i := fun i ℓ =>
    ((hbg i ℓ).mono (hp₃.trans (hp₄.trans hp₅))).2
  have hvA5 : ∀ s i, evalReg regs₅ (vAB s i) = vA i s / b i := fun s i =>
    ((hvAB s i).mono (hp₄.trans hp₅)).2
  have hvB5 : ∀ s i, evalReg regs₅ (vBB s i) = vB i s / b i := fun s i => ((hvBB s i).mono hp₅).2
  set T := Section3.Trials.pairTable (fun i ℓ => evalReg regs₅ (bg i ℓ))
    (fun s i => evalReg regs₅ (vAB s i)) (fun s i => evalReg regs₅ (vBB s i)) P with hTdef
  set st' := stateOf st f.res.bChart (labelC f.res (d0C f.res) po (some P)) out.M with hst'
  have hcost6 : ∀ i s, evalReg regs₆ (costA f.res i s) = evalReg regs (costA f.res i s) ∧
      evalReg regs₆ (costB f.res i s) = evalReg regs (costB f.res i s) := fun i s =>
    ⟨evalReg_of_isPrefix hp₁₆ (hS.cost_lt _ _), evalReg_of_isPrefix hp₁₆ (hS.cost_lt _ _)⟩
  -- The rearranged bank table is the table of the trial.
  have hident : ∀ i j, (i, j) ∈ st.G → bankTable regs₆ V buyer st' i j = T i j := by
    intro i j hij
    have hpv : evalReg regs₆ (po.paidR i j) = bankTable regsE V buyer st i j +
        (V (buyer i)).val (chartSet regs₆ (labelC f.res (d0C f.res) po (some (initPlacement k)) j)) /
          (V (buyer i)).val (chartSet regsE st.bank) := by
      rw [evalReg_of_isPrefix hp₁₆ (hpaidlt i j), hpaid i j hij,
        (labelC_valid hk hS hpc _ (hPsome _) j).1.chartSet_of_isPrefix hp₁₆]
    rw [bankTable_placement hk hin hEr₆ hS₆ hpc₆ hfg2 P out.M hpv, hTdef,
      Section3.pairTable_eq, hbg5, hvA5, hvA5, hvB5, hvB5,
      evalReg_of_isPrefix hp₁₆ (hpaidlt i j), evalReg_of_isPrefix hp₁₆ (hbR i)]
    simp only [(hcost6 _ _).1, (hcost6 _ _).2]
    have hbi := (hbpos i).ne'
    simp only [hpvdef, hvAdef, hvBdef, hbdef]
    split_ifs <;> field_simp
  -- The state of the rearranged stage.
  have hlab6 := fun j => labelC_valid hk hS₆ hpc₆ (some P) (hPsome _) j
  have hMopen' : ∀ i, (i, out.M i) ∈ st.G := hTS.isOpen
  have hBsub : chartSet regs₆ f.res.bChart ⊆ chartSet regsE st.bank := by
    rw [← hS₆.parts.cover]; exact Set.subset_union_left.trans Set.subset_union_left
  have hstOK : StateOK regsE V buyer st st' regs₆ :=
    stateOK_stateOf hin hEr₆ hS₆.parts.B_valid hBsub (fun j => (hlab6 j).1)
      (fun j => (hlab6 j).2.1) (fun j => (hlab6 j).2.2) hMopen'
  have hBpos : ∀ i, 0 < (V (buyer i)).val (chartSet regs₆ f.res.bChart) := fun i => by
    have h := (hS₆.b_holds i).2
    have h' : evalReg regs₆ (f.res.bReg i) = evalReg regs (f.res.bReg i) :=
      evalReg_of_isPrefix hp₁₆ (hbR i)
    have h0 : 0 < evalReg regs₆ (f.res.bReg i) := by rw [h']; exact hbpos i
    rw [h] at h0
    exact (div_pos_iff_of_pos_right (hu0 i)).mp h0
  -- The credits of the trial total at most `1/4`.
  have hcred : ∀ j, evalReg regs₆ (out.pReg j) = Section3.trialCredits st.G T j := fun j =>
    (hTS.post.credits j).2
  have hfgv : ∀ i (s s' : Fin k) (x y : Bool),
      |(if x then vA i s else vB i s) - (if y then vA i s' else vB i s')| ≤
        2 * Cases.q_stock k * b i := by
    intro i s s' x y
    have hns := comparable_fg_near hcmp hlen s
    have hns' := comparable_fg_near hcmp hlen s'
    have key : ∀ (t t' : OtherSlot k), t ∈ D.nearStock → t' ∈ D.nearStock →
        |(nInvPow k 1 - D.c i t) - (nInvPow k 1 - D.c i t')| ≤ 2 * Cases.q_stock k * b i := by
      intro t t' ht ht'
      rw [show (nInvPow k 1 - D.c i t) - (nInvPow k 1 - D.c i t') = D.c i t' - D.c i t by ring,
        ← q_stock_cases, ← hbD]
      exact D.near_diam ht' ht i
    simp only [hvAdef, hvBdef, (fg_costs hS hlen i s).1, (fg_costs hS hlen i s).2,
      (fg_costs hS hlen i s').1, (fg_costs hS hlen i s').2]
    cases x <;> cases y <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
      first
      | exact key _ _ hns.1 hns'.1 | exact key _ _ hns.1 hns'.2
      | exact key _ _ hns.2 hns'.1 | exact key _ _ hns.2 hns'.2
  have hchg : ∀ i j, (i, j) ∈ st.G → |T i j * b i - pv i j| ≤ 4 * Cases.q_stock k * b i := by
    intro i j hij
    have hbi := (hbpos i).ne'
    have hTv : T i j * b i - pv i j =
        ((if P.orient (P.π₁.symm j) then vA i (P.π₁.symm j) else vB i (P.π₁.symm j)) - vA i j) +
        ((if P.orient (P.π₂.symm j) then vB i (P.π₂.symm j) else vA i (P.π₂.symm j)) - vB i j) := by
      rw [hTdef, Section3.pairTable_eq, hbg5, hvA5, hvA5, hvB5, hvB5]
      simp only [hpvdef, hvAdef, hvBdef, hbdef]
      split_ifs <;> field_simp <;> ring
    rw [hTv]
    have h1 := hfgv i (P.π₁.symm j) j (P.orient (P.π₁.symm j)) true
    have h2 := hfgv i (P.π₂.symm j) j (!P.orient (P.π₂.symm j)) false
    simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
    have h2' : |(if P.orient (P.π₂.symm j) then vB i (P.π₂.symm j) else vA i (P.π₂.symm j)) -
        vB i j| ≤ 2 * Cases.q_stock k * b i := by
      cases hc : P.orient (P.π₂.symm j) <;> simp only [hc, Bool.not_false, Bool.not_true,
        ite_true, ite_false, Bool.false_eq_true] at h2 ⊢ <;> exact h2
    exact (abs_add_le _ _).trans (by linarith)
  have hpsum : ∑ j, evalReg regs₆ (out.pReg j) ≤ 1 / 4 := by
    simp only [hcred]
    exact comparable_credits hk ⟨po.M, hMopen⟩ hbpos' hMopen hchg hsf
  -- Paying the slacks of the marks of the trial.
  have hu6 : evalReg regs₆ uR = Stock.eta0_stock k / (128 * (k : ℝ) ^ 3) := by
    rw [evalReg_of_isPrefix hp₆ huR.1, huv]
  have hslack : nInvPow k 3163 ≤ evalReg regs₆ uR ∧ evalReg regs₆ uR ≤ 1 := by
    rw [hu6, eta0_stock_cases]
    have h := Cases.slack_div_bounds hk (g := Cases.eta0_stock k)
      (by rw [Cases.eta0_stock_eq]) (by rw [Cases.eta0_stock_eq]; exact Cases.xp_le_one hk1 _)
    rw [xp_eq_nInvPow] at h
    exact h
  have hT6 : ∀ i j, (i, j) ∈ st.G → bankTable regs₆ V buyer st' i j = T i j := hident
  have hM' : st'.M = out.M := rfl
  have hG' : st'.G = st.G := rfl
  have hsupp : ∀ i j, (i, j) ∈ st'.G → bankTable regs₆ V buyer st' i j +
      evalReg regs₆ (out.pReg j) ≤ bankTable regs₆ V buyer st' i (st'.M i) +
        evalReg regs₆ (out.pReg (st'.M i)) := fun i j hij => by
    rw [hM', hT6 i j hij, hT6 i _ (hMopen' i)]
    exact hTS.supports i j hij
  have hmarks : ∀ e ∈ out.marks, evalReg regs₆ uR ≤ supportedSlack (bankTable regs₆ V buyer st')
      st'.M (fun j => evalReg regs₆ (out.pReg j)) e.1 e.2 := fun e he => by
    have he' := hTS.marks_subset he
    have h := hTS.marks_slack e he
    rw [evalReg_of_isPrefix hp₆ huR.1]
    unfold supportedSlack Section1.supportedSlack at *
    rw [hM', hT6 _ _ he', hT6 _ _ (hMopen' e.1)]
    exact h
  have hmne : out.marks.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h := hTS.succeeds
    rw [h0, Finset.sdiff_empty] at h
    have := Section3.Z_val_pos n tId st.G
    linarith
  have hgrp := grpSet_eq_groupOf buyer
  -- The state with the label charts.
  set stC := stateOfC lab st f.res.bChart (labelC f.res (d0C f.res) po (some P)) out.M with hstCdef
  have hstC : stC.toStageState = st' := stateOfC_toStageState hlab _ _ _
  have hP0 : (some P : Option (Section3.Trials.Placement k)) = none → fgLOf f.res = 0 :=
    fun h => by cases h
  obtain ⟨hch₆, hlenL⟩ := chartOK_labelC hk hin hlab hEr₆ hS₆ hpc₆ hpl (some P) (hPsome _) hP0 out.M
  refine ProgSpec.bind_sub (payTheSlacksChartM_spec hk buyer f.r stC (hgrp ▸ hS₆.parts.B_valid)
    (fun j => hgrp ▸ hch₆.lab_valid j) hch₆.lab_disj hch₆.lab_bank hBpos hMopen'
    (fun j => (hTS.post.credits j).1) hTS.credits_nonneg hpsum (by rw [hstC]; exact hsupp)
    (lt_length_of_isPrefix hp₆ huR.1) hslack.1 hslack.2
    out.marks hTS.marks_subset hmne (by rw [hstC]; exact hmarks) n tId hTS.succeeds) (by omega)
    (by
      have hpo : payOps k stC.bank.length ≤ payOps k (st.bank.length + 2) :=
        payOps_mono k hS₆.parts.B_len
      unfold rearrOps; omega)
    fun pr regs₇ hp₇ hpost => ?_
  have hstOK₇ : StateOK regsE V buyer st st' regs₇ := by
    refine stateOK_stateOf hin (hEr₆.trans hp₇) (hS₆.parts.B_valid.of_isPrefix hp₇) ?_
      (fun j => (hlab6 j).1.of_isPrefix hp₇) (fun j => ?_) (fun j => ?_) hMopen'
    · rw [hS₆.parts.B_valid.chartSet_of_isPrefix hp₇]; exact hBsub
    · rw [(hlab6 j).1.chartSet_of_isPrefix hp₇]; exact (hlab6 j).2.1
    · rw [(hlab6 j).1.chartSet_of_isPrefix hp₇, hS₆.parts.B_valid.chartSet_of_isPrefix hp₇]
      exact (hlab6 j).2.2
  have hN : N_slots k = 1000 * k := rfl
  have hBl := hS₆.parts.B_len
  cases pr with
  | split plan =>
    obtain ⟨hpay, hcl⟩ := hpost
    rw [hstC] at hpay
    obtain ⟨hMp, hposp, s', D', -, -, -, hβ, hval⟩ := hpay
    have hS₇ := hS₆.mono hp₇
    have hpc₇ := PayCuts.mono hpc₆ hp₇ fun j => hS₆.parts.slot_valid _
    refine ProgSpec.pure_le ⟨?_, (chartOK_labelC hk hin hlab (hEr₆.trans hp₇) hS₇ hpc₇ hpl
      (some P) (hPsome _) hP0 out.M).1, ⟨?_, fun a => ?_, fun a => ?_, fun a ha => ?_⟩⟩
    · rw [hstC]
      refine ⟨hstOK₇, 3 * s' / 4, _, hβ, ?_⟩
      have hbank : chartSet regs₇ st'.bank = chartSet regs₆ st'.bank :=
        hS₆.parts.B_valid.chartSet_of_isPrefix hp₇
      have hbt : bankTable regs₇ V buyer st' = bankTable regs₆ V buyer st' := by
        funext i j
        exact bankTable_of_isPrefix hp₇ hS₆.parts.B_valid hstOK.bundles_valid i j
      rw [hbank, hbt]
      exact hval
    · have : stC.bank.length = f.res.bChart.length := rfl
      omega
    · rw [hMp]; exact hMopen' a
    · show a ∈ plan.pos ↔ 0 < (V (buyer a)).val (chartSet regs₇ f.res.bChart)
      rw [hposp, hS₆.parts.B_valid.chartSet_of_isPrefix hp₇]
      exact ⟨fun _ => hBpos a, fun _ => Finset.mem_univ a⟩
    · exact absurd (hposp ▸ Finset.mem_univ a) ha
  | retired st'' =>
    obtain ⟨hpay, hret⟩ := hpost
    have hpay' := hpay
    obtain ⟨-, -, -, -, hbv, hbsub, -⟩ := hpay'
    refine ProgSpec.pure_le ⟨⟨regs₆, stC.toStageState, out.marks, out.pReg, hEr₆, hp₇,
      by rw [hstC]; exact hstOK, hpay⟩, chartOK_retire hch₆ hret (hgrp ▸ hbv) hbsub
      (fun j => ?_) (by show f.res.bChart.length + 2 * k ≤ _; omega)⟩
    show (lab j ++ labelC f.res (d0C f.res) po (some P) j).length + f.res.bChart.length + 2 * k ≤ _
    rw [List.length_append]
    have := hlenL j
    omega

end Rearrange4

section ComparableCase

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma sigma_comparable_nInvPow (k : ℕ) : Cases.sigma_comparable k = nInvPow k 520 := by
  rw [← sigma_comparable_eq']; rfl

lemma nInvPow520_le_tau (hk : 2 ≤ k) : nInvPow k 520 ≤ Section4.tau k / 2 := by
  have htau : Section4.tau k = nInvPow k 12 := by rw [nInvPow_def, tau_eq]
  have h1 := nInvPow_le_of_le (k := k) (by omega) (show 13 ≤ 520 by norm_num)
  have h2 := nInvPow_succ_le (k := k) (by omega) 12
  have h3 := nInvPow_nonneg k 12
  rw [htau]; linarith

def compQ (k : ℕ) : ℕ := priceRowsQ k + (capCheckQ k + 2 * k + k * (k + 1))

def compOps (k L : ℕ) : ℕ :=
  priceRowsOps k L + (capTailOps k L + (k * 1 + (rearrOps k L + (k + 3))))

/-- **Comparable stock** (lines 727–738). -/
theorem comparableM_spec (hk : 2 ≤ k) (hkn : k ≤ n) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ)
    (ht_inj : Function.Injective tId) (ht_range : ∀ ℓ, 1 ≤ tId ℓ ∧ tId ℓ ≤ n)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regsE : List ℝ}
    (hin : EntryOK regsE V buyer st TR) (hlab : EntryLab regsE V buyer st lab)
    (hElem : Section3.IsElementary k st.G) {f : Front n k} {D : StockData k}
    {regsF regsX : List ℝ} (hEF : regsE <+: regsF) (hS : StockOK regsE V buyer st f.res D regsF)
    (hF : FrontOK hk regsF V buyer st (bankTable regsE V buyer st)
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) f.res f regsX)
    (hcase : f.res.caseTag = .comparable) :
    ProgSpec (comparableM hk buyer tId st lab TR f) V regsX (compQ k) (compOps k st.bank.length)
      (PreOutcome.Post hk regsE V buyer tId st lab) := by
  set u : Fin k → ℝ := fun i => (V (buyer i)).val (chartSet regsE st.bank) with hudef
  have hu0 : ∀ i, 0 < u i := hin.U_pos
  have hk1 : 1 ≤ k := by omega
  obtain ⟨regsT, hFT, hTX, htgtlt, hTP⟩ := hF.tmpl
  have hFX : regsF <+: regsX := hFT.trans hTX
  have hfg2 : fgLOf f.res = 2 := fgLOf_of_ne_identical hS.link (by rw [hcase]; decide)
  have hwF : decide (f.res.caseTag = .comparable) = true := by rw [hcase]; rfl
  have hw : decide (f.res.caseTag = .comparable) = true → fgLOf f.res = 2 := fun _ => hfg2
  have hP : (some (initPlacement k)).isSome → fgLOf f.res = 2 := fun _ => hfg2
  have hbaseId : ∀ i ℓ, (i, ℓ) ∈ st.G → evalReg regsX (f.Cmax i) -
      ((terms1 i ℓ).map fun a => evalReg regsX (tgtF f i a)).sum =
      bankTable regsE V buyer st i ℓ + (bodyVal regsF (V (buyer i)) f.res ℓ +
        (V (buyer i)).val (chartSet regsF (d0C f.res ℓ)) +
        (V (buyer i)).val (chartSet regsF (payC f.res ℓ)) +
        fgListVal regsF (V (buyer i)) f.res (some (initPlacement k)) ℓ) / u i := by
    intro i ℓ hℓ
    rw [base_terms1 hk hF (List.prefix_refl _) hℓ,
      fixVal_expand hS.parts hS.link _ hw i ℓ, hwF, fgListVal_some, pieceOne_init, pieceTwo_init]
    simp
  have hsmall : ∀ i, ∀ a ∈ terms1 i (st.M i), evalReg regsX (tgtF f i a) <
      Currency.L_short k / 2 := by
    intro i a ha
    simp only [terms1, List.mem_singleton] at ha
    subst ha
    rw [tgtF_bg, (hF.x i (st.M i)).2]
    have h1 := entry_debit_le hu0 hS.parts hS.link hS.vals _ hw (hin.entry) i
    have h2 := tau_fixVar_lt hk
    have h3 := Currency.L_short_pos hk
    exact max_lt (by linarith) (by linarith)
  unfold comparableM
  refine ProgSpec.bind_sub (priceRowsM_spec hk buyer hin hS hF (List.prefix_refl _) terms1
      (fun i ℓ => by simp [terms1]) f.Cmax (fun i => (hF.Cmax i).1) none (fun _ h => by cases h)
      hsmall (some (initPlacement k)) hP hbaseId ∅ (thQ k .comparable) 0)
    (by unfold compQ; omega) (by unfold compOps; omega) fun out regs₁ hp₁ hpr => ?_
  obtain ⟨regsP, regsQ, regsR, hp0P, hPQ, hQR, hR1, ⟨c, base, hPP⟩, hpaid, -, thR, hthR, hrows⟩ := hpr
  have hXR : regsX <+: regsR := hp0P.trans (hPQ.trans hQR)
  have hSR := hS.mono (hFX.trans hXR)
  have hS₁ := hSR.mono hR1
  have hpcR : PayCuts regsR V (groupOf buyer) f.res out.1 :=
    PayCuts.mono (PaymentsPost.payCuts hPP fun j => (hS.mono (hFX.trans hp0P)).parts.slot_valid _)
      hQR fun j => (hS.mono (hFX.trans (hp0P.trans hPQ))).parts.slot_valid _
  have hpc₁ := PayCuts.mono hpcR hR1 fun j => hSR.parts.slot_valid _
  have hbX : ∀ i, f.res.bReg i < regsX.length := fun i =>
    lt_length_of_isPrefix hFX (hS.b_holds i).1
  have hbv₁ : ∀ i, evalReg regs₁ (f.res.bReg i) =
      (V (buyer i)).val (chartSet regs₁ f.res.bChart) / u i := fun i => (hS₁.b_holds i).2
  have hbX1 : ∀ i, evalReg regsX (f.res.bReg i) = evalReg regs₁ (f.res.bReg i) := fun i =>
    (evalReg_of_isPrefix (hXR.trans hR1) (hbX i)).symm
  have hbn : ∀ i, 0 ≤ evalReg regs₁ (f.res.bReg i) := fun i => by
    rw [hbv₁]; exact div_nonneg ((V _).val_nonneg _) (hu0 i).le
  have h520 := nInvPow_nonneg k 520
  have hthv : ∀ i, evalReg regsR (thR i) = nInvPow k 520 * evalReg regs₁ (f.res.bReg i) :=
    fun i => by rw [(hthR i).2, thQ_cast, hbX1]
  have hgapQ : ∀ i j, RegHolds regsQ (out.1.gapR i j)
      (evalReg regsQ (out.1.paidR i (out.1.M i)) - evalReg regsQ (out.1.paidR i j)) :=
    fun i j => hPP.gap_reg i j
  have hMopen : ∀ i, (i, out.1.M i) ∈ st.G := fun i =>
    Section3.openRel_eq_true.mp (hPP.facts.isOpen i)
  have hrow := fun i => row_nomarks (hu0 i) (hrows i)
  have hpaidR : ∀ i j, out.1.paidR i j < regsR.length := fun i j =>
    lt_length_of_isPrefix hQR (hPP.paid_reg i j).1
  have hpaid₁ : ∀ i j, (i, j) ∈ st.G → evalReg regs₁ (out.1.paidR i j) =
      bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs₁
        (labelC f.res (d0C f.res) out.1 (some (initPlacement k)) j)) / u i := fun i j hij =>
    paid_mono hk hSR hpcR _ hP hR1 (hpaidR i j) (hpaid i j hij)
  have hpaidQ : (fun i j => evalReg regs₁ (out.1.paidR i j)) =
      (fun i j => evalReg regsQ (out.1.paidR i j)) := by
    funext i j
    rw [evalReg_of_isPrefix (hQR.trans hR1) (hPP.paid_reg i j).1]
  have hbonus : ∀ i j, 0 ≤ (if (i, j) ∈ (∅ : Finset (Fin k × Fin k)) then
      evalReg regsR out.2.1 * evalReg regsR (f.res.bReg i) else 0) := fun i j => by simp
  have hev : ∀ i j, edgeVal regsR ∅ out.2.1 f.res.bReg out.1.gapR i j =
      -evalReg regsR (out.1.gapR i j) := fun i j => by simp [edgeVal]
  have hgv : ∀ i j, evalReg regsR (out.1.gapR i j) =
      evalReg regs₁ (out.1.paidR i (out.1.M i)) - evalReg regs₁ (out.1.paidR i j) := fun i j => by
    rw [evalReg_of_isPrefix hQR (hgapQ i j).1, (hgapQ i j).2,
      evalReg_of_isPrefix (hQR.trans hR1) (hPP.paid_reg i _).1,
      evalReg_of_isPrefix (hQR.trans hR1) (hPP.paid_reg i j).1]
  have hN : 0 < 8 * (Currency.N_slots k : ℝ) := by
    have : (0 : ℝ) < Currency.N_slots k := by unfold Currency.N_slots; positivity
    positivity
  -- The shortfall of a row, and its differences, are at most its tested value.
  have hsfle : ∀ i, ∃ jm, Section1.shortfall (fun i j => (i, j) ∈ st.G)
      (fun i j => evalReg regs₁ (out.1.paidR i j)) out.1.M i ≤ -evalReg regsR (out.1.gapR i jm) ∧
      (∀ j, (i, j) ∈ st.G → evalReg regs₁ (out.1.paidR i j) -
        evalReg regs₁ (out.1.paidR i (out.1.M i)) ≤ -evalReg regsR (out.1.gapR i jm)) ∧
      ((out.2.2 i).2 = none →
        -evalReg regsR (out.1.gapR i jm) ≤ nInvPow k 520 * evalReg regs₁ (f.res.bReg i)) ∧
      ((out.2.2 i).2.isSome →
        nInvPow k 520 * evalReg regs₁ (f.res.bReg i) < -evalReg regsR (out.1.gapR i jm) ∧
        -evalReg regsR (out.1.gapR i jm) / (8 * (Currency.N_slots k : ℝ)) ≤
          Currency.discCap ((rowWits f.r i (out.2.2 i).2).map (WitRec.toW regs₁))) := by
    intro i
    obtain ⟨jm, hjm, hmax, hnone, hsome⟩ := hrow i
    refine ⟨jm, ?_, fun j hj => ?_, fun h => (hthv i) ▸ hnone h, fun h => ?_⟩
    · rw [hpaidQ, ← hev]
      exact sf_le_edgeVal hQR (hgapQ i) (hbonus i) (hMopen i) fun j hj => by
        rw [hev, hev]; exact hmax j hj
    · have := hmax j hj
      rw [hgv] at this
      linarith
    · obtain ⟨h1, h2⟩ := hsome h
      rw [hthv i] at h1
      have : 0 ≤ nInvPow k 520 * evalReg regs₁ (f.res.bReg i) := mul_nonneg h520 (hbn i)
      exact ⟨h1, h2 (by linarith)⟩
  have hCTR : ChartValid regsR V (groupOf buyer) (tmplC hk f.res) := hSR.parts.slot_valid _
  have hCSR : ChartValid regsR V (groupOf buyer) (spareC hk f.res) := hSR.parts.slot_valid _
  have hW := fun i => rowWits_ok (hrows i) hCTR hCSR
  have hNC : (Cases.N_slots k : ℝ) = Currency.N_slots k := rfl
  have hNF : (Finance.N_slots k : ℝ) = Currency.N_slots k := rfl
  refine ProgSpec.ite' (fun hfail => ?_) (fun hfail => ?_)
  · -- Some row fails: finance.
    obtain ⟨i₁, -, hi₁⟩ := List.any_eq_true.mp hfail
    refine (capTailM_spec hk buyer tId hin hlab hElem (D := D) (qc := 0) (opc := 0)
      (hEF.trans (hFX.trans hp0P)) (hS.mono (hFX.trans hp0P)) hPP (hQR.trans hR1) _ hP
      (fun h => by cases h) hpaid₁ _
      (fun i w hw => (hW i).2 w hw) (fun i => (hW i).1.trans (by norm_num)) ?_ ?_).mono
      (by unfold compQ; omega) (by unfold compOps; omega) fun _ _ _ h => h
    · intro Dv hDv hmark
      rw [hcase, tQ_comparable hk1, eOf_comparable, sigma_comparable_eq']
      have hD0 : ∀ i, 0 ≤ Dv i := fun i => (Currency.discCap_nonneg _).trans (hDv i)
      have hq0 : 0 ≤ 2 * Cases.q_stock k := by
        have := Stock.q_stock_pos (k := k) hk1
        rw [q_stock_cases] at this; linarith
      refine finHyp_of hk (Cases.comparable_params hk) hq0
        (fun i => div_nonneg ((V _).val_nonneg _) (hu0 i).le) hD0
        (by rw [← tQ_comparable hk1, ← hcase]; exact hmark) (fun i => ?_) (fun i hDi hbi => ?_)
      · obtain ⟨jm, hsf, -, hnone, hsome⟩ := hsfle i
        rw [sigma_comparable_nInvPow, ← hbv₁, hNF]
        have hNp : (0 : ℝ) ≤ Currency.N_slots k := Nat.cast_nonneg _
        have hND : 0 ≤ (Currency.N_slots k : ℝ) * Dv i := mul_nonneg hNp (hD0 i)
        have hσb : 0 ≤ nInvPow k 520 * evalReg regs₁ (f.res.bReg i) := mul_nonneg h520 (hbn i)
        rcases hrs : (out.2.2 i).2 with _ | x
        · have := hnone hrs
          nlinarith
        · obtain ⟨hlt, hdisc⟩ := hsome (by rw [hrs]; rfl)
          have h1 := hdisc.trans (hDv i)
          rw [div_le_iff₀ hN] at h1
          nlinarith
      · obtain ⟨jm, hsf, -, hnone, hsome⟩ := hsfle i
        have hsf0 := Section1.shortfall_nonneg (G := fun i j => (i, j) ∈ st.G)
          (T := fun i j => evalReg regs₁ (out.1.paidR i j)) hMopen i
        have hbi' : evalReg regs₁ (f.res.bReg i) = 0 := by rw [hbv₁]; exact hbi
        rcases hrs : (out.2.2 i).2 with _ | x
        · have h1 := hnone hrs
          rw [hbi', mul_zero] at h1
          exact le_antisymm (hsf.trans h1) hsf0
        · exfalso
          obtain ⟨hlt, hdisc⟩ := hsome (by rw [hrs]; rfl)
          have h1 := hdisc.trans (hDv i)
          rw [hDi] at h1
          rw [hbi', mul_zero] at hlt
          have : 0 < -evalReg regsR (out.1.gapR i jm) / (8 * (Currency.N_slots k : ℝ)) :=
            div_pos hlt hN
          linarith
    · intro cap regsK regs' hpK hpK' hcap hD
      exfalso
      obtain ⟨jm, -, -, -, hsome⟩ := hsfle i₁
      obtain ⟨hlt, hdisc⟩ := hsome hi₁
      have hDreg := (hcap.D_reg i₁).mono hpK'
      have h1 := hD i₁
      rw [hDreg.2, ← hbv₁, hcase, tQ_comparable hk1] at h1
      have hmap : (rowWits f.r i₁ (out.2.2 i₁).2).map (WitRec.toW regsK) =
          (rowWits f.r i₁ (out.2.2 i₁).2).map (WitRec.toW regs₁) :=
        List.map_congr_left fun w hw => WitOK.toW_of_isPrefix ((hW i₁).2 w hw).1 hpK
      have h2 : Currency.discCap ((rowWits f.r i₁ (out.2.2 i₁).2).map (WitRec.toW regsK)) ≤
          Currency.discCap ((rowWits f.r i₁ (out.2.2 i₁).2 ++ [cap.newWit i₁]).map
            (WitRec.toW regsK)) := by
        rw [List.map_append]; exact discCap_le_append _ _
      rw [hmap] at h2
      have hfl : Cases.sigma_comparable k * evalReg regs₁ (f.res.bReg i₁) <
          -evalReg regsR (out.1.gapR i₁ jm) := by
        rw [sigma_comparable_nInvPow]; exact hlt
      obtain ⟨-, -, -, h3, -⟩ := Cases.comparable_row hk (hbn i₁) hfl rfl (le_refl (0 : ℝ))
        (vE := 0) (g := evalReg regsR (out.1.gapR i₁ jm))
        (D := Currency.discCap ((rowWits f.r i₁ (out.2.2 i₁).2).map (WitRec.toW regs₁)))
        fun _ => by rw [hNC, zero_sub]; exact hdisc
      linarith
  · -- Every row passes.
    have hnone : ∀ i, (out.2.2 i).2 = none := fun i => by
      by_contra h
      exact hfail (List.any_eq_true.mpr ⟨i, List.mem_finRange i, Option.isSome_iff_ne_none.mpr h⟩)
    have hz₁ : RegHolds regs₁ f.zeroR 0 := hF.zero.mono (hXR.trans hR1)
    have hb₁ : ∀ i, f.res.bReg i < regs₁.length := fun i => (hS₁.b_holds i).1
    have hEr₁ : regsE <+: regs₁ := hEF.trans (hFX.trans (hXR.trans hR1))
    have hdiff : ∀ i j, (i, j) ∈ st.G → evalReg regs₁ (out.1.paidR i j) -
        evalReg regs₁ (out.1.paidR i (out.1.M i)) ≤ nInvPow k 520 * evalReg regs₁ (f.res.bReg i) :=
      fun i j hij => by
        obtain ⟨jm, -, hd, hn, -⟩ := hsfle i
        exact (hd j hij).trans (hn (hnone i))
    have hpaidlt₁ : ∀ i j, out.1.paidR i j < regs₁.length := fun i j =>
      lt_length_of_isPrefix hR1 (hpaidR i j)
    refine ProgSpec.bind_sub (bPosM_spec f hz₁ hb₁) (Nat.zero_le _) (by unfold compOps; omega)
      fun bPos regs₂ hp₂ hbPos => ?_
    have hS₂ := hS₁.mono hp₂
    have hpc₂ := PayCuts.mono hpc₁ hp₂ fun j => hS₁.parts.slot_valid _
    have hbe : ∀ i, evalReg regs₂ (f.res.bReg i) = evalReg regs₁ (f.res.bReg i) := fun i =>
      evalReg_of_isPrefix hp₂ (hb₁ i)
    have hpe : ∀ i j, evalReg regs₂ (out.1.paidR i j) = evalReg regs₁ (out.1.paidR i j) :=
      fun i j => evalReg_of_isPrefix hp₂ (hpaidlt₁ i j)
    have hpaid₂ : ∀ i j, (i, j) ∈ st.G → evalReg regs₂ (out.1.paidR i j) =
        bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs₂
          (labelC f.res (d0C f.res) out.1 (some (initPlacement k)) j)) / u i := fun i j hij =>
      paid_mono hk hS₁ hpc₁ _ hP hp₂ (hpaidlt₁ i j) (hpaid₁ i j hij)
    have hbPos₂ : ∀ i, bPos i = true ↔ 0 < evalReg regs₂ (f.res.bReg i) := fun i => by
      rw [hbe]; exact hbPos i
    have hdiff₂ : ∀ i j, (i, j) ∈ st.G → evalReg regs₂ (out.1.paidR i j) -
        evalReg regs₂ (out.1.paidR i (out.1.M i)) ≤ nInvPow k 520 * evalReg regs₂ (f.res.bReg i) :=
      fun i j hij => by rw [hpe, hpe, hbe]; exact hdiff i j hij
    refine ProgSpec.ite' (fun hall => ?_) (fun hall => ?_)
    · have hbpos : ∀ i, 0 < evalReg regs₂ (f.res.bReg i) := fun i =>
        (hbPos₂ i).mp (List.all_eq_true.mp hall i (List.mem_finRange i))
      refine (rearrangeM_spec hk hkn buyer tId ht_inj ht_range hin hlab (hEr₁.trans hp₂) hElem
        (D := D) hS₂ hcase hpc₂ (fun j => (hPP.pay_cut j).len_sum) hMopen
        (fun i j => lt_length_of_isPrefix hp₂ (hpaidlt₁ i j)) hpaid₂ hbpos
        (fun i j hij => by rw [sigma_comparable_nInvPow]; exact hdiff₂ i j hij)).mono
        (by unfold compQ; omega) (by unfold compOps; omega) fun _ _ _ h => h
    · have hsome : ∃ i, bPos i = true := by
        have hcmp : D.stockCase = .comparable := by rw [← hS.link.case_eq, hcase]
        obtain ⟨i, -, -, -, hbpos⟩ := D.exists_pos_b (D.comparable_spec hcmp).1
        refine ⟨i, (hbPos₂ i).mpr ?_⟩
        rw [← hS₂.link.b_eq]; exact hbpos
      refine (nullSepM_spec hk tId hin hlab (hEr₁.trans hp₂) hS₂ hpc₂
        (fun j => (hPP.pay_cut j).len_sum) _ hP (fun h => by cases h) hMopen hpaid₂
        (hz₁.mono hp₂) bPos hbPos₂ hsome hall (nInvPow520_le_tau hk)
        (fun i j hij => hdiff₂ i j hij)).mono
        (by unfold compQ; omega) (by unfold compOps; omega) fun _ _ _ h => h

end ComparableCase

/-! ## The fine case: moving a spare parent -/

section SpareMove

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma forall₂_mem_left {α β : Type*} {R : α → β → Prop} {Q : α → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      (∀ a b, b ∈ l₂ → R a b → Q a) → ∀ a ∈ l₁, Q a
  | [], [], .nil, _, _, h => absurd h List.not_mem_nil
  | _ :: _, b :: _, .cons hab h, hq, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hq _ b List.mem_cons_self hab
    · exact forall₂_mem_left h (fun a b hb hr => hq a b (List.mem_cons_of_mem _ hb) hr) x hx

/-- **A label chart avoids a cell of the first dedicated layer**, except through its own parent
`d0 ℓ`. -/
lemma labelC_disj_cell {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (hPt : StockParts regs V grp Uset res L) {D : StockData k}
    {regsL : List ℝ} (hl : StockLink D res regsL) {d0 : Fin k → Chart n} {σ : Fin k → Fin k}
    (hd0 : ∀ ℓ, ChartValid regs V grp (d0 ℓ) ∧
      chartSet regs (d0 ℓ) ⊆ chartSet regs (res.layer (layIdx (fgLOf res)) (σ ℓ)))
    {po : PaymentsOut n k} (hpc : PayCuts regs V grp res po)
    (P : Option (Section3.Trials.Placement k)) (hP : P.isSome → fgLOf res = 2) (c : Fin k)
    {X : Set ℝ} (hX : X ⊆ chartSet regs (res.layer (layIdx (fgLOf res)) c)) (ℓ : Fin k)
    (hd : σ ℓ = c → Disjoint (chartSet regs (d0 ℓ)) X) :
    Disjoint (chartSet regs (labelC res d0 po P ℓ)) X := by
  have hfg := fgLOf_le res
  have hcell : ∀ o, o ≠ some (layIdx (fgLOf res), c) → Disjoint (cellR regs res o) X :=
    fun o ho => (cellR_disj hPt hl o _ ho).mono_right hX
  have hlay : ∀ o, ownerLayer o ≠ fgLOf res → o ≠ some (layIdx (fgLOf res), c) := fun o ho h => by
    subst h; exact ho (ownerLayer_layIdx (by omega) c)
  rw [labelC, chartSet_flatten]
  refine Set.disjoint_iUnion₂_left.mpr fun C hC => ?_
  rcases List.mem_append.mp hC with hC | hC
  · rcases List.mem_append.mp hC with hC | hC
    · refine forall₂_mem_left (bodyOwners_forall₂ hPt ℓ)
        (Q := fun C => Disjoint (chartSet regs C) X) (fun a b hb hr => ?_) C hC
      have := ownerLayer_body hb
      exact (hcell b (hlay b (by omega))).mono_left hr.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · by_cases h : σ ℓ = c
        · exact hd h
        · refine (hcell (some (layIdx (fgLOf res), σ ℓ)) fun e => h ?_).mono_left (hd0 ℓ).2
          simp only [Option.some.injEq, Prod.mk.injEq] at e; exact e.2
      · refine (hcell (some (layIdx (fgLOf res + 1), ℓ)) (hlay _ ?_)).mono_left ?_
        · rw [ownerLayer_layIdx (by omega)]; omega
        · show chartSet regs (po.rest ℓ) ⊆ chartSet regs (res.layer (layIdx (fgLOf res + 1)) ℓ)
          rw [← payC_eq_layer, ← (hpc ℓ).2.2.2]; exact Set.subset_union_right
      · refine (hcell (some (layIdx (fgLOf res + 1), Currency.prevL ℓ)) (hlay _ ?_)).mono_left ?_
        · rw [ownerLayer_layIdx (by omega)]; omega
        · show chartSet regs (po.pay (Currency.prevL ℓ)) ⊆
            chartSet regs (res.layer (layIdx (fgLOf res + 1)) (Currency.prevL ℓ))
          rw [← payC_eq_layer, ← (hpc _).2.2.2]; exact Set.subset_union_left
  · cases P with
    | none => exact absurd hC List.not_mem_nil
    | some P =>
      have h2 : fgLOf res = 2 := hP rfl
      have hAB : ∀ (d : ℕ) (s : Fin k), d < 2 →
          Disjoint (chartSet regs (res.layer (layIdx d) s)) X := fun d s hd' =>
        hcell (some (layIdx d, s)) (hlay _ (by rw [ownerLayer_layIdx (by omega)]; omega))
      simp only [fgList, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · unfold pieceOne fgAC fgBC; split_ifs
        · exact hAB 0 _ (by norm_num)
        · exact hAB 1 _ (by norm_num)
      · unfold pieceTwo fgAC fgBC; split_ifs
        · exact hAB 1 _ (by norm_num)
        · exact hAB 0 _ (by norm_num)

/-- **Changing the first dedicated parent of a label** changes its value by the difference of
the two parents. -/
lemma val_labelC_d0 (hk : 2 ≤ k) {regs : List ℝ} {grp : Finset (Fin n)} {Uset : Set ℝ}
    {res : StockResult n k} {L : ℕ} (hPt : StockParts regs V grp Uset res L) {D : StockData k}
    {regsL : List ℝ} (hl : StockLink D res regsL) {d0 d0' : Fin k → Chart n}
    {σ σ' : Fin k → Fin k}
    (hd0 : ∀ ℓ, ChartValid regs V grp (d0 ℓ) ∧
      chartSet regs (d0 ℓ) ⊆ chartSet regs (res.layer (layIdx (fgLOf res)) (σ ℓ)))
    (hd0' : ∀ ℓ, ChartValid regs V grp (d0' ℓ) ∧
      chartSet regs (d0' ℓ) ⊆ chartSet regs (res.layer (layIdx (fgLOf res)) (σ' ℓ)))
    {po : PaymentsOut n k} (hpc : PayCuts regs V grp res po)
    (P : Option (Section3.Trials.Placement k)) (hP : P.isSome → fgLOf res = 2) (ℓ : Fin k)
    (v : CakeValuation) :
    v.val (chartSet regs (labelC res d0' po P ℓ)) = v.val (chartSet regs (labelC res d0 po P ℓ)) -
      v.val (chartSet regs (d0 ℓ)) + v.val (chartSet regs (d0' ℓ)) := by
  obtain ⟨h1, h2, -, -⟩ := labelC_facts hk hPt hl hd0 hpc P hP ℓ
  obtain ⟨h1', h2', -, -⟩ := labelC_facts hk hPt hl hd0' hpc P hP ℓ
  rw [val_labelC (cv_flatten_parts h1').1 h2' v, val_labelC (cv_flatten_parts h1).1 h2 v]
  ring

end SpareMove

/-! ## The fine case: the split on a retained spare part -/

section SpareSplit

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- **A retained spare part**: an interval of the spare whose values in units of `U` are read
for all rows, worth (in units of `B`) as in `SpareA` or `SpareB` to some row and the reference
row. -/
def SpareOK (hk : 2 ≤ k) (regs : List ℝ) (V : Fin n → CakeValuation) (buyer : Fin k ↪ Fin n)
    (u : Fin k → ℝ) (f : Front n k) (sp : SparePart k) : Prop :=
  IntervalValid regs (spareC hk f.res) sp.1.1 sp.1.2 ∧
    (∀ m, RegHolds regs (sp.2 m)
      ((V (buyer m)).val (intervalSet regs (spareC hk f.res) sp.1.1 sp.1.2) / u m)) ∧
    ∃ i, Cases.SpareA k (evalReg regs (sp.2 i) / evalReg regs (f.res.bReg i))
        (evalReg regs (sp.2 f.r) / evalReg regs (f.res.bReg f.r)) ∨
      Cases.SpareB k (evalReg regs (sp.2 i) / evalReg regs (f.res.bReg i))
        (evalReg regs (sp.2 f.r) / evalReg regs (f.res.bReg f.r))

lemma card_groupOf (buyer : Fin k ↪ Fin n) : (groupOf buyer).card = k := by
  simp [groupOf]

lemma tau_cases (k : ℕ) : Cases.tau k = Section4.tau k := by
  rw [Cases.tau_eq, xp_eq_nInvPow, nInvPow_def, tau_eq]

lemma a_fine_nInvPow (k : ℕ) : Cases.a_fine k = nInvPow k 3050 := by
  rw [Cases.a_fine_eq, xp_eq_nInvPow]

lemma splitPlanOps_mono (k : ℕ) {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    splitPlanOps k a b ≤ splitPlanOps k a' b' := by
  unfold splitPlanOps
  have : k * (a + b + 4) ≤ k * (a' + b' + 4) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The operations of the split on a retained spare part. -/
def spareOps (k L : ℕ) : ℕ :=
  k * 2 + k + (1 + 2 * (2 * k + 10)) + splitPlanOps k (L + 4) (L + 2)

/-- **Moving the spare parent, from above.** The label of the least proportion loses the part
and gains at most its credit; the label of the spare gains at most `|ε|`. -/
lemma move_upper {j mI l1 : Fin k} {Δ p w ε ρ xm η b : ℝ}
    (hΔ : Δ = if j = mI then ε - ρ else if j = l1 then -ε else 0)
    (hp : p = if j = mI then xm else 0) (hxm : xm * w ≤ ρ) (hε : |ε| ≤ η * b) :
    Δ + p * w ≤ η * b := by
  have h0 : 0 ≤ η * b := (abs_nonneg _).trans hε
  have h1 := le_abs_self ε
  have h2 := neg_abs_le ε
  subst hΔ hp
  split_ifs <;> linarith

/-- **Moving the spare parent, from below**, at the matched label: the buyer of least proportion
gets back exactly its part as credit. -/
lemma move_lower {j mI l1 : Fin k} {Δ p w ε ρ xm η b : ℝ}
    (hΔ : Δ = if j = mI then ε - ρ else if j = l1 then -ε else 0)
    (hp : p = if j = mI then xm else 0) (hxm : j = mI → xm * w = ρ) (hε : |ε| ≤ η * b) :
    -(η * b) ≤ Δ + p * w := by
  have h0 : 0 ≤ η * b := (abs_nonneg _).trans hε
  have h1 := le_abs_self ε
  have h2 := neg_abs_le ε
  subst hΔ hp
  split_ifs with h
  · have := hxm h; linarith
  · linarith
  · linarith

/-- The supported shortfall after moving the spare parent, in units of the enlarged bank. -/
lemma move_total {πj πM Δj ΔM pj pM w b a η : ℝ} (hb : 0 < b) (hbw : b ≤ w)
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hπ : πj - πM ≤ 2 * a * b) (hj : Δj + pj * w ≤ η * b)
    (hM : -(η * b) ≤ ΔM + pM * w) :
    ((πj + Δj) / w + pj) - ((πM + ΔM) / w + pM) ≤ 2 * a + 10 * η := by
  have hw : 0 < w := lt_of_lt_of_le hb hbw
  have e : ((πj + Δj) / w + pj) - ((πM + ΔM) / w + pM) =
      ((πj - πM) + (Δj + pj * w) - (ΔM + pM * w)) / w := by
    field_simp; ring
  rw [e, div_le_iff₀ hw]
  have h1 : (2 * a + 2 * η) * b ≤ (2 * a + 10 * η) * w := by
    have : 0 ≤ 2 * a + 2 * η := by positivity
    nlinarith
  nlinarith

end SpareSplit

section SpareSplit2

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- **The split on a retained spare part** (lines 773–780). -/
theorem spareSplitM_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regsE regs : List ℝ}
    (hin : EntryOK regsE V buyer st TR) (hlab : EntryLab regsE V buyer st lab)
    (hEr : regsE <+: regs) {f : Front n k} {D : StockData k}
    (hS : StockOK regsE V buyer st f.res D regs) (hcase : f.res.caseTag = .fine)
    {po : PaymentsOut n k} (hpc : PayCuts regs V (groupOf buyer) f.res po)
    (hpl : ∀ j, (po.pay j).length + (po.rest j).length ≤ (payC f.res j).length + 1)
    (P : Section3.Trials.Placement k) (hMopen : ∀ i, (i, po.M i) ∈ st.G)
    (hpaid : ∀ i j, (i, j) ∈ st.G → evalReg regs (po.paidR i j) =
      bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs
        (labelC f.res (d0C f.res) po (some P) j)) / (V (buyer i)).val (chartSet regsE st.bank))
    (hbpos : ∀ i, 0 < evalReg regs (f.res.bReg i)) (hz : RegHolds regs f.zeroR 0)
    (hsf : ∀ i j, (i, j) ∈ st.G → evalReg regs (po.paidR i j) -
      evalReg regs (po.paidR i (po.M i)) ≤ 2 * nInvPow k 3050 * evalReg regs (f.res.bReg i))
    {sp : SparePart k}
    (hsp : SpareOK hk regs V buyer (fun i => (V (buyer i)).val (chartSet regsE st.bank)) f sp) :
    ProgSpec (spareSplitM hk buyer st lab f po (some P) sp) V regs (2 * k)
      (spareOps k st.bank.length) (PreOutcome.Post hk regsE V buyer tId st lab) := by
  have hu0 : ∀ i, 0 < (V (buyer i)).val (chartSet regsE st.bank) := hin.U_pos
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hI, hvals, i₀, hkind⟩ := hsp
  have hbR : ∀ m, f.res.bReg m < regs.length := fun m => (hS.b_holds m).1
  have hspR : ∀ m, sp.2 m < regs.length := fun m => (hvals m).1
  have hfg2 : fgLOf f.res = 2 := fgLOf_of_ne_identical hS.link (by rw [hcase]; decide)
  have hP : (some P).isSome → fgLOf f.res = 2 := fun _ => hfg2
  have hCS : ChartValid regs V (groupOf buyer) (spareC hk f.res) := hS.parts.slot_valid _
  have hρ0 : ∀ m, 0 ≤ evalReg regs (sp.2 m) := fun m => by
    rw [(hvals m).2]; exact div_nonneg ((V _).val_nonneg _) (hu0 m).le
  have hbw : ∀ m, 0 < evalReg regs (f.res.bReg m) + evalReg regs (sp.2 m) := fun m => by
    have := hbpos m; have := hρ0 m; linarith
  have hgrp := grpSet_eq_groupOf buyer
  unfold spareSplitM
  -- The proportions `x_m` of the part in the enlarged bank.
  refine ProgSpec.bind_sub (tabulateM_spec (op := 2)
      (fun m r regs' => RegHolds regs' r (evalReg regs (sp.2 m) /
        (evalReg regs (f.res.bReg m) + evalReg regs (sp.2 m))))
      (fun _ _ _ _ hp h => h.mono hp) fun m regsX hpX => ?_) (Nat.zero_le _)
    (by unfold spareOps; omega) fun xR regs₁ hp₁ hxR => ?_
  · refine ProgSpec.bind_sub (emitAdd_spec (lt_length_of_isPrefix hpX (hbR m))
      (lt_length_of_isPrefix hpX (hspR m))) le_rfl (by norm_num) fun s regsY hpY ⟨hs, hsv⟩ => ?_
    have hpXY := hpX.trans hpY
    refine (emitDiv_spec (lt_length_of_isPrefix hpXY (hspR m)) hs ?_).weaken
      fun r regs' _ hr => ⟨hr.1, ?_⟩
    · rw [hsv, evalReg_of_isPrefix hpX (hbR m), evalReg_of_isPrefix hpX (hspR m)]
      exact (hbw m).ne'
    · rw [hr.2, hsv, evalReg_of_isPrefix hpXY (hspR m), evalReg_of_isPrefix hpX (hbR m),
        evalReg_of_isPrefix hpX (hspR m)]
  have hxlt : ∀ m, xR m < regs₁.length := fun m => (hxR m).1
  -- A row of least proportion.
  refine ProgSpec.bind_sub ((argminM_spec ((List.finRange k).map fun m => (m, xR m))
      (lab0 hk, xR (lab0 hk)) (hxlt _) (fun e he => by
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp he; exact hxlt m)).mono (le_refl 0)
      (show ((List.finRange k).map fun m => (m, xR m)).length ≤ k by simp) fun _ _ _ h => h)
    (Nat.zero_le _) (by unfold spareOps; omega) fun im regs₂ hp₂ ⟨hr₂, hmem, _, hle⟩ => ?_
  subst regs₂
  have him2 : im.2 = xR im.1 := by
    rcases hmem with rfl | h
    · rfl
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp h; rfl
  have hxmin : ∀ m, evalReg regs₁ (xR im.1) ≤ evalReg regs₁ (xR m) := fun m => by
    rw [← him2]; exact hle (m, xR m) (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
  -- Isolating the part.
  have hCS₁ := hCS.of_isPrefix hp₁
  have hI₁ : IntervalValid regs₁ (spareC hk f.res) sp.1.1 sp.1.2 := IntervalValid.mono hCS hI hp₁
  have hIset₁ : intervalSet regs₁ (spareC hk f.res) sp.1.1 sp.1.2 =
      intervalSet regs (spareC hk f.res) sp.1.1 sp.1.2 := intervalSet_of_isPrefix hCS hI hp₁
  refine ProgSpec.bind_sub (isolateIntervalM_spec hCS₁ hI₁) (by rw [card_groupOf]; omega)
    (by rw [card_groupOf]; unfold spareOps; omega) fun o regs₃ hp₃ ⟨hnone, hsome⟩ => ?_
  have hq : 0 < Cases.q_stock k := by rw [Cases.q_stock_eq]; exact Cases.xp_pos hk1 _
  have hN := Cases.N_pos hk1
  rcases o with _ | ⟨Pc, CSrest⟩
  · exfalso
    have h0 := hnone rfl
    rw [hIset₁] at h0
    have hρz : ∀ m, evalReg regs (sp.2 m) = 0 := fun m => by
      rw [(hvals m).2, h0, (V _).val_empty, zero_div]
    rcases hkind with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hρz, zero_div] at h1; linarith
    · rw [hρz, zero_div] at h1
      have : 0 < Cases.q_stock k / (Cases.N_slots k : ℝ) ^ 20 := by positivity
      linarith
  obtain ⟨hPv, hRv, hdPR, huPR, hPset, hlenPR⟩ := hsome Pc CSrest rfl
  have hp13 := hp₁.trans hp₃
  have hS₃ := hS.mono hp13
  have hpc₃ := PayCuts.mono hpc hp13 fun j => hS.parts.slot_valid _
  have hEr₃ : regsE <+: regs₃ := hEr.trans hp13
  have hsp₃ : chartSet regs₃ (spareC hk f.res) = chartSet regs₁ (spareC hk f.res) :=
    hCS₁.chartSet_of_isPrefix hp₃
  have hPsub : chartSet regs₃ Pc ⊆ chartSet regs₃ (spareC hk f.res) := by
    rw [hsp₃, ← huPR]; exact Set.subset_union_left
  have hRsub : chartSet regs₃ CSrest ⊆ chartSet regs₃ (spareC hk f.res) := by
    rw [hsp₃, ← huPR]; exact Set.subset_union_right
  have hvalP : ∀ m, (V (buyer m)).val (chartSet regs₃ Pc) =
      evalReg regs (sp.2 m) * (V (buyer m)).val (chartSet regsE st.bank) := fun m => by
    rw [hPset, hIset₁, (hvals m).2, div_mul_cancel₀ _ (hu0 m).ne']
  have hvalR : ∀ m, (V (buyer m)).val (chartSet regs₃ CSrest) =
      (V (buyer m)).val (chartSet regs₃ (spareC hk f.res)) - (V (buyer m)).val (chartSet regs₃ Pc) :=
    fun m => by
    rw [hsp₃, ← huPR, (V _).val_union_disjoint hdPR hRv.measurableSet]; ring
  have hB₃ : ChartValid regs₃ V (groupOf buyer) f.res.bChart := hS₃.parts.B_valid
  have hdPB : Disjoint (chartSet regs₃ Pc) (chartSet regs₃ f.res.bChart) :=
    (hS₃.parts.B_slot (dslot f.res 0 (lab1 hk))).symm.mono_left hPsub
  have hBval : ∀ i, (V (buyer i)).val (chartSet regs₃ f.res.bChart) =
      evalReg regs (f.res.bReg i) * (V (buyer i)).val (chartSet regsE st.bank) := fun i => by
    rw [hS.parts.B_valid.chartSet_of_isPrefix hp13, (hS.b_holds i).2,
      div_mul_cancel₀ _ (hu0 i).ne']
  have hbank : ∀ i, (V (buyer i)).val (chartSet regs₃ Pc ∪ chartSet regs₃ f.res.bChart) =
      (evalReg regs (f.res.bReg i) + evalReg regs (sp.2 i)) *
        (V (buyer i)).val (chartSet regsE st.bank) := fun i => by
    rw [(V _).val_union_disjoint hdPB hB₃.measurableSet, hvalP, hBval]; ring
  -- The moved parents.
  set mI := po.M im.1 with hmIdef
  set σ : Fin k → Fin k := fun ℓ => if ℓ = mI then lab1 hk else if ℓ = lab1 hk then mI else ℓ
    with hσdef
  set d0' : Fin k → Chart n := fun ℓ => if ℓ = mI then CSrest else
    if ℓ = lab1 hk then d0C f.res mI else d0C f.res ℓ with hd0'def
  have hd0' : ∀ ℓ, ChartValid regs₃ V (groupOf buyer) (d0' ℓ) ∧
      chartSet regs₃ (d0' ℓ) ⊆ chartSet regs₃ (f.res.layer (layIdx (fgLOf f.res)) (σ ℓ)) := by
    intro ℓ
    simp only [hd0'def, hσdef]
    split_ifs
    · exact ⟨hRv, hRsub⟩
    · exact ⟨hS₃.parts.slot_valid _, le_rfl⟩
    · exact ⟨hS₃.parts.slot_valid _, le_rfl⟩
  have hd0 : ∀ ℓ, ChartValid regs₃ V (groupOf buyer) (d0C f.res ℓ) ∧
      chartSet regs₃ (d0C f.res ℓ) ⊆ chartSet regs₃ (f.res.layer (layIdx (fgLOf f.res)) (id ℓ)) :=
    fun ℓ => ⟨hS₃.parts.slot_valid _, le_rfl⟩
  have hσ : ∀ ℓ, σ ℓ = lab1 hk → ℓ = mI := fun ℓ h => by
    simp only [hσdef] at h
    split_ifs at h with h1 h2
    · exact h1
    · exact absurd (h2.trans h.symm) h1
    · exact absurd h h2
  have hhne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  -- The proportions, and the least one.
  have hxv : ∀ m, evalReg regs₁ (xR m) =
      evalReg regs (sp.2 m) / (evalReg regs (f.res.bReg m) + evalReg regs (sp.2 m)) :=
    fun m => (hxR m).2
  have hxm0 : 0 ≤ evalReg regs₁ (xR im.1) := by rw [hxv]; exact div_nonneg (hρ0 _) (hbw _).le
  have hxmw : ∀ i, evalReg regs₁ (xR im.1) * (evalReg regs (f.res.bReg i) + evalReg regs (sp.2 i)) ≤
      evalReg regs (sp.2 i) := fun i => by
    have h := hxmin i; rw [hxv i] at h; rwa [le_div_iff₀ (hbw i)] at h
  have hxmeq : evalReg regs₁ (xR im.1) *
      (evalReg regs (f.res.bReg im.1) + evalReg regs (sp.2 im.1)) = evalReg regs (sp.2 im.1) := by
    rw [hxv, div_mul_cancel₀ _ (hbw _).ne']
  obtain ⟨-, hs12, hrange⟩ := Cases.spare_one_crop hk (fun m => evalReg regs (sp.2 m))
    (fun m => evalReg regs (f.res.bReg m)) hbpos hρ0 i₀ f.r hkind
  have hcrop : ∀ m, Cases.cropProp (fun m => evalReg regs (sp.2 m))
      (fun m => evalReg regs (f.res.bReg m)) m = evalReg regs₁ (xR m) := fun m => by
    rw [hxv]; rfl
  have hxm_inf : evalReg regs₁ (xR im.1) = Finset.univ.inf' Finset.univ_nonempty
      (Cases.cropProp (fun m => evalReg regs (sp.2 m)) (fun m => evalReg regs (f.res.bReg m))) := by
    apply le_antisymm
    · exact Finset.le_inf' _ _ fun m _ => by rw [hcrop]; exact hxmin m
    · rw [← hcrop]; exact Finset.inf'_le _ (Finset.mem_univ _)
  -- The credits.
  have hpRv : ∀ j, evalReg regs₃ (if j = mI then xR im.1 else f.zeroR) =
      if j = mI then evalReg regs₁ (xR im.1) else 0 := fun j => by
    split_ifs
    · exact evalReg_of_isPrefix hp₃ (hxlt _)
    · rw [evalReg_of_isPrefix hp13 hz.1, hz.2]
  have hsum : ∑ j, evalReg regs₃ (if j = mI then xR im.1 else f.zeroR) = evalReg regs₁ (xR im.1) := by
    simp only [hpRv]; simp
  -- The moved parents change each comparison by at most `ε`.
  obtain ⟨ε, hε⟩ : ∃ ε : Fin k → ℝ, ∀ i, ε i =
      ((V (buyer i)).val (chartSet regs₃ (spareC hk f.res)) -
        (V (buyer i)).val (chartSet regs₃ (d0C f.res mI))) / (V (buyer i)).val (chartSet regsE st.bank) :=
    ⟨_, fun _ => rfl⟩
  have hΔ : ∀ i j, ((V (buyer i)).val (chartSet regs₃ (d0' j)) -
      (V (buyer i)).val (chartSet regs₃ (d0C f.res j))) / (V (buyer i)).val (chartSet regsE st.bank) =
      if j = mI then ε i - evalReg regs (sp.2 i) else if j = lab1 hk then -ε i else 0 := by
    intro i j
    have hu := (hu0 i).ne'
    simp only [hd0'def]
    split_ifs with h1 h2
    · rw [h1, hvalR, hε, hvalP]; field_simp; ring
    · rw [h2, hε]
      show ((V (buyer i)).val (chartSet regs₃ (d0C f.res mI)) -
        (V (buyer i)).val (chartSet regs₃ (spareC hk f.res))) / _ = _
      ring
    · simp
  have hcmpF : D.stockCase = .fine := by rw [← hS.link.case_eq, hcase]
  have hεb : ∀ i, |ε i| ≤ Cases.eta0_stock k * evalReg regs (f.res.bReg i) := fun i => by
    have hfgL : D.fgLayers = fgLOf f.res := (fgLOf_eq hS.link).symm
    have hl : (layIdx (fgLOf f.res)).val = fgLOf f.res :=
      layIdx_val (by have := fgLOf_le f.res; omega)
    have h := hS₃.diam (layIdx (fgLOf f.res)) (layIdx (fgLOf f.res)) (lab1 hk) mI (by omega)
      (by omega) (by omega) (by omega) i
    rw [(D.fine_spec hcmpF).2.2.1, hS₃.link.b_eq, eta0_stock_cases,
      evalReg_of_isPrefix hp13 (hbR i)] at h
    rw [hε, sub_div]; exact h
  -- The table of the new state in units of the enlarged bank.
  have hlab' := fun j => labelC_facts hk hS₃.parts hS₃.link hd0' hpc₃ (some P) hP j
  have hpre : ∀ i j, (i, j) ∈ st.G → bankTable regs₃ V buyer
      (stateOf st (Pc ++ f.res.bChart) (labelC f.res d0' po (some P)) po.M) i j =
      (evalReg regs (po.paidR i j) + ((V (buyer i)).val (chartSet regs₃ (d0' j)) -
        (V (buyer i)).val (chartSet regs₃ (d0C f.res j))) / (V (buyer i)).val (chartSet regsE st.bank)) /
        (evalReg regs (f.res.bReg i) + evalReg regs (sp.2 i)) := fun i j hij => by
    have hu := (hu0 i).ne'
    have hw := (hbw i).ne'
    rw [bankTable_stateOf hin hEr₃ (hlab' j).1 (hlab' j).2.2.1 i, chartSet_append, hbank i,
      val_labelC_d0 hk hS₃.parts hS₃.link hd0 hd0' hpc₃ (some P) hP j, hpaid i j hij,
      (labelC_valid hk hS hpc (some P) hP j).1.chartSet_of_isPrefix hp13]
    field_simp
    ring
  have hη : 0 ≤ Cases.eta0_stock k := by rw [Cases.eta0_stock_eq]; exact (Cases.xp_pos hk1 _).le
  have ha : 0 ≤ Cases.a_fine k := (Cases.a_fine_pos hk1).le
  have hE : ∀ i j, (i, j) ∈ st.G →
      (bankTable regs₃ V buyer (stateOf st (Pc ++ f.res.bChart) (labelC f.res d0' po (some P)) po.M) i j +
        evalReg regs₃ (if j = mI then xR im.1 else f.zeroR)) -
      (bankTable regs₃ V buyer (stateOf st (Pc ++ f.res.bChart) (labelC f.res d0' po (some P)) po.M) i
        (po.M i) + evalReg regs₃ (if po.M i = mI then xR im.1 else f.zeroR)) ≤
      2 * Cases.a_fine k + 10 * Cases.eta0_stock k := by
    intro i j hij
    rw [hpre i j hij, hpre i _ (hMopen i), hpRv, hpRv]
    refine move_total (hbpos i) (by linarith [hρ0 i]) ha hη
      (by rw [a_fine_nInvPow]; exact hsf i j hij) (move_upper (hΔ i j) rfl (hxmw i) (hεb i))
      (move_lower (hΔ i (po.M i)) rfl (fun h => ?_) (hεb i))
    have : i = im.1 := po.M.injective h
    subst this; exact hxmeq
  have hd₀ : 0 < Cases.q_stock k / (4 * (Cases.N_slots k : ℝ) ^ 20) := by positivity
  have hab : ∃ a b, Cases.q_stock k / (4 * (Cases.N_slots k : ℝ) ^ 20) ≤
      unitVal V buyer (chartSet regs₃ Pc ∪ chartSet regs₃ f.res.bChart) (chartSet regs₃ Pc) b -
      unitVal V buyer (chartSet regs₃ Pc ∪ chartSet regs₃ f.res.bChart) (chartSet regs₃ Pc) a := by
    obtain ⟨a₁, -, ha₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (Cases.cropProp (fun m => evalReg regs (sp.2 m)) (fun m => evalReg regs (f.res.bReg m)))
    obtain ⟨a₂, -, ha₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (Cases.cropProp (fun m => evalReg regs (sp.2 m)) (fun m => evalReg regs (f.res.bReg m)))
    refine ⟨a₁, a₂, ?_⟩
    have hu : ∀ m, unitVal V buyer (chartSet regs₃ Pc ∪ chartSet regs₃ f.res.bChart)
        (chartSet regs₃ Pc) m = Cases.cropProp (fun m => evalReg regs (sp.2 m))
          (fun m => evalReg regs (f.res.bReg m)) m := fun m => by
      have hu := (hu0 m).ne'
      have hw := (hbw m).ne'
      unfold unitVal Cases.cropProp
      rw [hvalP, hbank]
      field_simp
    rw [hu, hu, ← ha₁, ← ha₂]; exact hrange
  have hEτ : 2 * Cases.a_fine k + 10 * Cases.eta0_stock k ≤ Section4.tau k *
      ((1 - ∑ j, evalReg regs₃ (if j = mI then xR im.1 else f.zeroR)) *
        (Cases.q_stock k / (4 * (Cases.N_slots k : ℝ) ^ 20)) / (1000 * (k : ℝ) ^ 2)) := by
    rw [hsum, ← tau_cases]
    have h1 := Cases.spare_error_lt hk
    rw [← Cases.spare_target_eq hk1] at h1
    have htau : 0 < Cases.tau k := by rw [Cases.tau_eq]; exact Cases.xp_pos hk1 _
    have hkk : 0 < 1000 * (k : ℝ) ^ 2 := by have := Cases.k_pos hk1; positivity
    have h2 : (1 / 2) * (Cases.q_stock k / (4 * (Cases.N_slots k : ℝ) ^ 20)) ≤
        (1 - evalReg regs₁ (xR im.1)) * (Cases.q_stock k / (4 * (Cases.N_slots k : ℝ) ^ 20)) :=
      mul_le_mul_of_nonneg_right (by rw [hxm_inf]; linarith) hd₀.le
    have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hkk.le) htau.le
    linarith
  have hPlen : Pc.length ≤ st.bank.length + 4 := by
    have := hS.parts.slot_len (dslot f.res 0 (lab1 hk))
    have : Pc.length + CSrest.length ≤ (spareC hk f.res).length + 2 := hlenPR
    unfold spareC at this; omega
  have hBlen : f.res.bChart.length ≤ st.bank.length + 2 := hS.parts.B_len
  refine ProgSpec.bind_sub (buildMeasuredSplitPlanM_cells_len hk buyer (V := V) (regs := regs₃)
      (Tc := Pc) (Rc := f.res.bChart) (bank := chartSet regs₃ Pc ∪ chartSet regs₃ f.res.bChart)
      (hgrp ▸ hPv) (hgrp ▸ hB₃) hdPB rfl
      (fun i => by rw [hbank]; exact mul_pos (hbw i) (hu0 i)) po.M
      (pR := fun ℓ => if ℓ = mI then xR im.1 else f.zeroR)
      (fun j => by
        split_ifs
        · exact lt_length_of_isPrefix hp₃ (hxlt _)
        · exact lt_length_of_isPrefix hp13 hz.1)
      (fun j => by
        rw [hpRv]; split_ifs
        · exact hxm0
        · exact le_rfl)
      (by rw [hsum, hxm_inf]; linarith) (fun i j => (i, j) ∈ st.G)
      (bankTable regs₃ V buyer (stateOf st (Pc ++ f.res.bChart) (labelC f.res d0' po (some P)) po.M))
      hE hd₀ hab hEτ) (Nat.zero_le _)
    (by
      have := splitPlanOps_mono k hPlen hBlen
      rw [card_groupOf]; unfold spareOps; omega)
    fun plan regs₄ hp₄ ⟨hsumc, _, hMp, hposp, Dd, hDd, _, hval⟩ => ?_
  have hβ : nInvPow k 5100 ≤ (1 - ∑ j, evalReg regs₃ (if j = mI then xR im.1 else f.zeroR)) * Dd /
      (1000 * (k : ℝ) ^ 2) := by
    rw [hsum]
    have h1 : Cases.xp k 1 ≤ 1 - evalReg regs₁ (xR im.1) := by
      have := Cases.xp_one_le hk; rw [hxm_inf]; linarith
    have h2 : Cases.xp k 3021 ≤ Dd := by
      have := Cases.mul_xp_le hk (c := 4) (by norm_num) (by norm_num) (show 3020 < 3021 by norm_num)
      have e := Cases.q_div_four_N20 k
      linarith
    have h3 := Cases.measured_beta_ge hk h1 h2
    rw [xp_eq_nInvPow] at h3
    exact (nInvPow_le_of_le hk1 (by norm_num)).trans h3
  have hbankv : ChartValid regs₃ V (groupOf buyer) (Pc ++ f.res.bChart) := hPv.append hB₃ hdPB
  have hbank4 : chartSet regs₄ (Pc ++ f.res.bChart) =
      chartSet regs₃ Pc ∪ chartSet regs₃ f.res.bChart := by
    rw [hbankv.chartSet_of_isPrefix hp₄, chartSet_append]
  have hbt : bankTable regs₄ V buyer
      (stateOf st (Pc ++ f.res.bChart) (labelC f.res d0' po (some P)) po.M) =
      bankTable regs₃ V buyer (stateOf st (Pc ++ f.res.bChart) (labelC f.res d0' po (some P)) po.M) := by
    funext i j
    exact bankTable_of_isPrefix hp₄ hbankv (fun j I hI => by
      rcases List.mem_append.mp hI with hI | hI
      · exact (hin.bundles_valid j I hI).of_isPrefix hEr₃
      · exact evalBundle_chartSegs_valid (hlab' j).1 I hI) i j
  have hdisjL : ∀ j, Disjoint (chartSet regs₃ (Pc ++ f.res.bChart))
      (chartSet regs₃ (labelC f.res d0' po (some P) j)) := fun j => by
    rw [chartSet_append]
    refine Disjoint.union_left ?_ (hlab' j).2.2.2
    refine (labelC_disj_cell hS₃.parts hS₃.link hd0' hpc₃ (some P) hP (lab1 hk) hPsub j
      fun h => ?_).symm
    have e := hσ j h
    have e' : d0' j = CSrest := by simp [hd0'def, e]
    rw [e']; exact hdPR.symm
  have hst : StateOK regsE V buyer st
      (stateOf st (Pc ++ f.res.bChart) (labelC f.res d0' po (some P)) po.M) regs₄ := by
    refine stateOK_stateOf hin (hEr₃.trans hp₄) (hbankv.of_isPrefix hp₄) ?_
      (fun j => (hlab' j).1.of_isPrefix hp₄) (fun j => ?_) (fun j => ?_) hMopen
    · rw [hbankv.chartSet_of_isPrefix hp₄, chartSet_append]
      refine Set.union_subset ?_ ?_
      · exact hPsub.trans (cellR_sub hS₃.parts (some (layIdx (fgLOf f.res), lab1 hk))).1
      · rw [← hS₃.parts.cover]; exact Set.subset_union_left.trans Set.subset_union_left
    · rw [(hlab' j).1.chartSet_of_isPrefix hp₄]; exact (hlab' j).2.2.1
    · rw [(hlab' j).1.chartSet_of_isPrefix hp₄, hbankv.chartSet_of_isPrefix hp₄]; exact hdisjL j
  rw [← hbank4, ← hbt] at hval
  -- The charts of the new state.
  set σE : Equiv.Perm (Fin k) := Equiv.swap mI (lab1 hk) with hσE
  have hσσ : ∀ ℓ, σ ℓ = σE ℓ := fun ℓ => by rw [hσE, Equiv.swap_apply_def]
  have hd0E : ∀ ℓ, chartSet regs₃ (d0' ℓ) ⊆
      chartSet regs₃ (f.res.layer (layIdx (fgLOf f.res)) (σE ℓ)) := fun ℓ => by
    rw [← hσσ]; exact (hd0' ℓ).2
  have hd0mI : d0' mI = CSrest := by simp [hd0'def]
  have hd0l1 : mI ≠ lab1 hk → d0' (lab1 hk) = d0C f.res mI := fun h => by
    simp [hd0'def, Ne.symm h]
  have hd0o : ∀ j, j ≠ mI → j ≠ lab1 hk → d0' j = d0C f.res j := fun j h1 h2 => by
    simp [hd0'def, h1, h2]
  have hN : N_slots k = 1000 * k := rfl
  have hspl : Pc.length + CSrest.length ≤ (spareC hk f.res).length + 2 := hlenPR
  have hsum3 := hS₃.parts.len_sum
  have hspS : (spareC hk f.res).length ≤ ∑ t, (f.res.slot t).length :=
    Finset.single_le_sum (f := fun t => (f.res.slot t).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (dslot f.res 0 (lab1 hk)))
  have hd0len : ∀ ℓ, (d0' ℓ).length ≤
      (f.res.layer (layIdx (fgLOf f.res)) (σE ℓ)).length + 2 := by
    intro ℓ
    by_cases h1 : ℓ = mI
    · rw [h1, hd0mI, ← hσσ]
      have e : σ mI = lab1 hk := by simp [hσdef]
      rw [e]
      show CSrest.length ≤ (spareC hk f.res).length + 2
      omega
    · by_cases h2 : ℓ = lab1 hk
      · rw [h2, hd0l1 (fun e => h1 (h2.trans e.symm)), ← hσσ]
        have e : σ (lab1 hk) = mI := by simp [hσdef, Ne.symm (fun e => h1 (h2.trans e.symm))]
        rw [e]
        show (d0C f.res mI).length ≤ (d0C f.res mI).length + 2
        omega
      · rw [hd0o ℓ h1 h2, ← hσσ]
        have e : σ ℓ = ℓ := by simp [hσdef, h1, h2]
        rw [e]
        show (d0C f.res ℓ).length ≤ (d0C f.res ℓ).length + 2
        omega
  have hd0cov : ∀ j, chartSet regs₃ (f.res.layer (layIdx (fgLOf f.res)) j) ⊆
      (⋃ ℓ, chartSet regs₃ (d0' ℓ)) ∪ chartSet regs₃ Pc := by
    have hin' : ∀ ℓ, chartSet regs₃ (d0' ℓ) ⊆ (⋃ ℓ, chartSet regs₃ (d0' ℓ)) ∪ chartSet regs₃ Pc :=
      fun ℓ => (Set.subset_iUnion (fun ℓ => chartSet regs₃ (d0' ℓ)) ℓ).trans Set.subset_union_left
    intro j
    by_cases hj1 : j = lab1 hk
    · subst hj1
      show chartSet regs₃ (spareC hk f.res) ⊆ _
      rw [hsp₃, ← huPR]
      refine Set.union_subset Set.subset_union_right ?_
      rw [← hd0mI]; exact hin' mI
    · by_cases hjm : j = mI
      · rw [hjm]
        have e := hd0l1 (fun e => hj1 (hjm.trans e))
        refine (show chartSet regs₃ (f.res.layer (layIdx (fgLOf f.res)) mI) ⊆
          chartSet regs₃ (d0' (lab1 hk)) by rw [e]; exact le_rfl).trans (hin' _)
      · refine (show chartSet regs₃ (f.res.layer (layIdx (fgLOf f.res)) j) ⊆
          chartSet regs₃ (d0' j) by rw [hd0o j hjm hj1]; exact le_rfl).trans (hin' _)
  have hcov := labelC_cover hk hS₃.parts hS₃.link (d0 := d0') (X := chartSet regs₃ Pc) hd0cov hpc₃
    (some P) hP (fun h => by cases h)
  have hch3 : ChartOK regsE V buyer st lab
      (stateOfC lab st (Pc ++ f.res.bChart) (labelC f.res d0' po (some P)) po.M) regs₃ := by
    refine chartOK_stateOf hin hlab hEr₃ po.M hbankv ?_ (fun j => (hlab' j).1)
      (fun j => (hlab' j).2.2.1) (fun j => (hdisjL j).symm)
      (fun j j' hjj => labelC_disj hk hS₃.parts hS₃.link hd0E hpc₃ (some P) hP hjj) ?_ ?_
      (fun j => ?_)
    · rw [chartSet_append]
      refine Set.union_subset ?_ ?_
      · exact hPsub.trans (cellR_sub hS₃.parts (some (layIdx (fgLOf f.res), lab1 hk))).1
      · rw [← hS₃.parts.cover]; exact Set.subset_union_left.trans Set.subset_union_left
    · intro x hx
      rcases hcov hx with (hx | hx) | hx
      · exact Or.inl hx
      · exact Or.inr (by rw [chartSet_append]; exact Or.inl hx)
      · exact Or.inr (by rw [chartSet_append]; exact Or.inr hx)
    · rw [List.length_append]; omega
    · have := labelC_len hk hS₃.parts hS₃.link hd0len hpl (some P) hP j
      omega
  have hts := stateOfC_toStageState hlab (Pc ++ f.res.bChart) (labelC f.res d0' po (some P)) po.M
  refine ProgSpec.pure_le ⟨by rw [hts]; exact ⟨hst, _, _, hβ, hval⟩, hch3.mono hp₄,
    ⟨?_, fun a => by rw [hMp]; exact hMopen a, fun a => ?_,
      fun a ha => absurd (hposp ▸ Finset.mem_univ a) ha⟩⟩
  · rw [hsumc]; omega
  · show a ∈ plan.pos ↔ 0 < (V (buyer a)).val (chartSet regs₄ (Pc ++ f.res.bChart))
    rw [hposp, hbank4, hbank]
    exact ⟨fun _ => mul_pos (hbw a) (hu0 a), fun _ => Finset.mem_univ a⟩

end SpareSplit2

/-! ## The fine case: retiring the nominal marks -/

section Retire

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The operations of the retirement. -/
def retireOps (k L : ℕ) : ℕ :=
  k * (k * 1) + Section1.C_match * (k + 1) ^ 4 + 1 + payOps k (L + 2)

/-- `(k + 1) a / N⁴ ≤ a / 4`. -/
lemma fine_kplus_le (hk : 2 ≤ k) : ((k : ℝ) + 1) * nInvPow k 3054 ≤ nInvPow k 3050 / 4 := by
  have hk1 : 1 ≤ k := by omega
  have h1 : (k : ℝ) ^ 1 * Cases.xp k (3053 + 1) ≤ Cases.xp k 3053 := Cases.kpow_mul_xp_le hk1 1 3053
  rw [pow_one] at h1
  have h2 : Cases.xp k 3054 ≤ Cases.xp k 3053 := Cases.xp_anti hk1 (by norm_num)
  have h3 : 8 * Cases.xp k 3053 ≤ Cases.xp k 3050 :=
    Cases.mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)
  rw [← xp_eq_nInvPow, ← xp_eq_nInvPow]
  have e : (3053 + 1 : ℕ) = 3054 := rfl
  rw [e] at h1
  nlinarith

/-- **The nominal placement succeeded** (lines 781–788): solve the actual matching in units of
`B` and pay the slacks of the nominal marks with `h = a / 2`. -/
theorem retireM_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regsE regs : List ℝ}
    (hin : EntryOK regsE V buyer st TR) (hlabE : EntryLab regsE V buyer st lab)
    (hEr : regsE <+: regs) {f : Front n k} {D : StockData k}
    (hS : StockOK regsE V buyer st f.res D regs) (hcase : f.res.caseTag = .fine)
    {po : PaymentsOut n k} (hpc : PayCuts regs V (groupOf buyer) f.res po)
    (hplen : ∀ j, (po.pay j).length + (po.rest j).length ≤ (payC f.res j).length + 1)
    (P : Section3.Trials.Placement k) (hMopen : ∀ i, (i, po.M i) ∈ st.G)
    (hpaidlt : ∀ i j, po.paidR i j < regs.length)
    (hpaid : ∀ i j, (i, j) ∈ st.G → evalReg regs (po.paidR i j) =
      bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs
        (labelC f.res (d0C f.res) po (some P) j)) / (V (buyer i)).val (chartSet regsE st.bank))
    (hbpos : ∀ i, 0 < evalReg regs (f.res.bReg i))
    (hpass : ∀ i j, (i, j) ∈ st.G → evalReg regs (po.paidR i j) -
      evalReg regs (po.paidR i (po.M i)) ≤ nInvPow k 3054 * evalReg regs (f.res.bReg i))
    {marks : Finset (Fin k × Fin k)} (hmsub : marks ⊆ st.G) (hmne : marks.Nonempty)
    (hgap : ∀ e ∈ marks, (nInvPow k 3050 - nInvPow k 3054) * evalReg regs (f.res.bReg e.1) ≤
      evalReg regs (po.paidR e.1 (po.M e.1)) - evalReg regs (po.paidR e.1 e.2))
    (hZ : Section3.Z_val n tId (st.G \ marks) ≤ (63 / 64 : ℝ) * Section3.Z_val n tId st.G) :
    ProgSpec (retireM buyer st lab f po P marks) V regs (k * (k + 1)) (retireOps k st.bank.length)
      (PreOutcome.Post hk regsE V buyer tId st lab) := by
  have hu0 : ∀ i, 0 < (V (buyer i)).val (chartSet regsE st.bank) := hin.U_pos
  have hk1 : 1 ≤ k := by omega
  have hbR : ∀ i, f.res.bReg i < regs.length := fun i => (hS.b_holds i).1
  have hfg2 : fgLOf f.res = 2 := fgLOf_of_ne_identical hS.link (by rw [hcase]; decide)
  have hP : (some P).isSome → fgLOf f.res = 2 := fun _ => hfg2
  unfold retireM
  -- The paid table in units of `B`.
  refine ProgSpec.bind_sub (tab2_spec (c := 1)
      (val := fun i j => evalReg regs (po.paidR i j) / evalReg regs (f.res.bReg i))
      fun i j regsC hpC => ?_) (Nat.zero_le _) (by unfold retireOps; omega)
    fun TBk regs₁ hp₁ hTBk => ?_
  · refine (emitDiv_spec (lt_length_of_isPrefix hpC (hpaidlt i j))
      (lt_length_of_isPrefix hpC (hbR i))
      (by rw [evalReg_of_isPrefix hpC (hbR i)]; exact (hbpos i).ne')).weaken
      fun r regs' _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, evalReg_of_isPrefix hpC (hpaidlt i j), evalReg_of_isPrefix hpC (hbR i)]
  have hTv : ∀ i j, evalReg regs₁ (TBk i j) =
      evalReg regs (po.paidR i j) / evalReg regs (f.res.bReg i) := fun i j => (hTBk i j).2
  -- The actual matching with least credits.
  refine ProgSpec.bind_sub (solveMaxMatchingCreditsM_spec' (V := V) (Section3.openRel st.G) TBk
      (fun i j => (hTBk i j).1) ⟨po.M, fun i => Section3.openRel_eq_true.mpr (hMopen i)⟩)
    (Nat.zero_le _) (by unfold retireOps; omega) fun sol regs₂ hp₂ ⟨hpl, _, _, hfacts⟩ => ?_
  refine ProgSpec.bind_sub (emitConst_spec (invPowQ k 3050 / 2)) (Nat.zero_le _)
    (by unfold retireOps; omega) fun hR regs₃ hp₃ hhR => ?_
  have hp13 := hp₁.trans (hp₂.trans hp₃)
  have hS₃ := hS.mono hp13
  have hpc₃ := PayCuts.mono hpc hp13 fun j => hS.parts.slot_valid _
  have hEr₃ : regsE <+: regs₃ := hEr.trans hp13
  have hhv : evalReg regs₃ hR = nInvPow k 3050 / 2 := by
    rw [hhR.2]; push_cast; rw [invPowQ_cast']
  set p : Fin k → ℝ := fun j => evalReg regs₃ (sol.2.1 j) with hpdef
  have hpv : ∀ j, evalReg regs₂ (sol.2.1 j) = p j := fun j =>
    (evalReg_of_isPrefix hp₃ (hpl j)).symm
  set T : Fin k → Fin k → ℝ := fun i j => evalReg regs₁ (TBk i j) with hTdef
  -- The table of the new state is the paid table in units of `B`.
  have hlab := fun j => labelC_valid hk hS₃ hpc₃ (some P) hP j
  have hbt : ∀ i j, (i, j) ∈ st.G → bankTable regs₃ V buyer
      (stateOf st f.res.bChart (labelC f.res (d0C f.res) po (some P)) sol.1) i j = T i j :=
    fun i j hij => by
    rw [bankTable_stateOf hin hEr₃ (hlab j).1 (hlab j).2.1, hTdef]
    simp only
    rw [hTv, hpaid i j hij, (labelC_valid hk hS hpc (some P) hP j).1.chartSet_of_isPrefix hp13,
      hS.parts.B_valid.chartSet_of_isPrefix hp13, (hS.b_holds i).2]
  have hfacts' : ∀ i j, Section3.openRel st.G i j = true ↔ (i, j) ∈ st.G := fun i j =>
    Section3.openRel_eq_true
  have hMopen' : ∀ i, (i, sol.1 i) ∈ st.G := fun i => (hfacts' _ _).mp (hfacts.isOpen i)
  have hp0 : ∀ j, 0 ≤ p j := fun j => by rw [← hpv]; exact hfacts.credits_nonneg j
  -- The credits are small, since the tested matching has small shortfalls.
  have hE : ∀ i, Section1.shortfall (fun i j => Section3.openRel st.G i j = true) T po.M i ≤
      nInvPow k 3054 := by
    refine shortfall_le_of_forall (fun i => (hfacts' _ _).mpr (hMopen i)) fun i j hij => ?_
    have hb := hbpos i
    simp only [hTdef, hTv]
    rw [← sub_div, div_le_iff₀ hb]
    exact hpass i j ((hfacts' _ _).mp hij)
  obtain ⟨-, hpk⟩ := hfacts.amplification po.M (nInvPow k 3054)
    (fun i => (hfacts' _ _).mpr (hMopen i)) hE
  have hpk' : ∀ j, p j ≤ k * nInvPow k 3054 := fun j => by rw [← hpv]; exact hpk j
  have hpsum : ∑ j, p j ≤ 1 / 4 := by
    have h1 := Cases.credits_sum_le (k := k) (by simp) p hpk'
    have h2 := fine_kplus_le hk
    have h3 : nInvPow k 3050 ≤ 1 := by rw [← xp_eq_nInvPow]; exact Cases.xp_le_one hk1 _
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h4 : 0 ≤ nInvPow k 3054 := nInvPow_nonneg k 3054
    have h5 : (k : ℝ) ^ 2 * nInvPow k 3054 ≤ ((k : ℝ) + 1) * nInvPow k 3054 * k := by nlinarith
    have h6 : ((k : ℝ) + 1) * nInvPow k 3054 * k ≤ nInvPow k 3050 / 4 * k :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    -- `k a / 4 ≤ 1 / 4` needs `k a ≤ 1`.
    have h7 : (k : ℝ) * nInvPow k 3050 ≤ 1 := by
      rw [← xp_eq_nInvPow]
      have h9 := Cases.kpow_mul_xp_le hk1 1 3049
      have h8 : Cases.xp k 3049 ≤ 1 := Cases.xp_le_one hk1 _
      simp only [pow_one] at h9
      exact h9.trans h8
    nlinarith
  have hsupp : ∀ i j, (i, j) ∈ st.G → T i j + p j ≤ T i (sol.1 i) + p (sol.1 i) := fun i j hij => by
    have := hfacts.supported i j ((hfacts' _ _).mpr hij)
    simp only [hpv] at this
    exact this
  -- Every original mark keeps supported slack at least `a / 2`.
  have hmarks : ∀ e ∈ marks, nInvPow k 3050 / 2 ≤ T e.1 (sol.1 e.1) + p (sol.1 e.1) - p e.2 - T e.1 e.2 :=
    fun e he => by
    have hb := hbpos e.1
    have h1 := hsupp e.1 (po.M e.1) (hMopen e.1)
    have h2 := hp0 (po.M e.1)
    have h3 := hpk' e.2
    have h4 : nInvPow k 3050 - nInvPow k 3054 ≤ T e.1 (po.M e.1) - T e.1 e.2 := by
      simp only [hTdef, hTv]
      rw [← sub_div, le_div_iff₀ hb]
      exact hgap e he
    have h5 := fine_kplus_le hk
    have h6 := nInvPow_nonneg k 3050
    nlinarith
  set st' := stateOf st f.res.bChart (labelC f.res (d0C f.res) po (some P)) sol.1 with hst'
  have hBsub : chartSet regs₃ f.res.bChart ⊆ chartSet regsE st.bank := by
    rw [← hS₃.parts.cover]; exact Set.subset_union_left.trans Set.subset_union_left
  have hstOK : StateOK regsE V buyer st st' regs₃ :=
    stateOK_stateOf hin hEr₃ hS₃.parts.B_valid hBsub (fun j => (hlab j).1)
      (fun j => (hlab j).2.1) (fun j => (hlab j).2.2) hMopen'
  have hBpos : ∀ i, 0 < (V (buyer i)).val (chartSet regs₃ f.res.bChart) := fun i => by
    have h := (hS₃.b_holds i).2
    have h' : evalReg regs₃ (f.res.bReg i) = evalReg regs (f.res.bReg i) :=
      evalReg_of_isPrefix hp13 (hbR i)
    have h0 : 0 < evalReg regs₃ (f.res.bReg i) := by rw [h']; exact hbpos i
    rw [h] at h0
    exact (div_pos_iff_of_pos_right (hu0 i)).mp h0
  have hT3 : ∀ i j, (i, j) ∈ st.G → bankTable regs₃ V buyer st' i j = T i j := hbt
  have hM' : st'.M = sol.1 := rfl
  have hsupp' : ∀ i j, (i, j) ∈ st'.G → bankTable regs₃ V buyer st' i j +
      evalReg regs₃ (sol.2.1 j) ≤ bankTable regs₃ V buyer st' i (st'.M i) +
        evalReg regs₃ (sol.2.1 (st'.M i)) := fun i j hij => by
    rw [hM', hT3 i j hij, hT3 i _ (hMopen' i)]
    exact hsupp i j hij
  have hmarks' : ∀ e ∈ marks, evalReg regs₃ hR ≤ supportedSlack (bankTable regs₃ V buyer st')
      st'.M (fun j => evalReg regs₃ (sol.2.1 j)) e.1 e.2 := fun e he => by
    have he' := hmsub he
    rw [hhv]
    unfold supportedSlack
    rw [hM', hT3 _ _ he', hT3 _ _ (hMopen' e.1)]
    exact hmarks e he
  have hh0 : nInvPow k 3163 ≤ evalReg regs₃ hR := by
    rw [hhv]
    have := Cases.mul_xp_le hk (c := 2) (by norm_num) (by norm_num) (show 3050 < 3163 by norm_num)
    rw [xp_eq_nInvPow, xp_eq_nInvPow] at this
    linarith
  have hh1 : evalReg regs₃ hR ≤ 1 := by
    rw [hhv]
    have : nInvPow k 3050 ≤ 1 := by rw [← xp_eq_nInvPow]; exact Cases.xp_le_one hk1 _
    have := nInvPow_nonneg k 3050
    linarith
  have hgrp := grpSet_eq_groupOf buyer
  -- The state with the label charts.
  set stC := stateOfC lab st f.res.bChart (labelC f.res (d0C f.res) po (some P)) sol.1
    with hstCdef
  have hstC : stC.toStageState = st' := stateOfC_toStageState hlabE _ _ _
  have hP0 : (some P : Option (Section3.Trials.Placement k)) = none → fgLOf f.res = 0 :=
    fun h => by cases h
  obtain ⟨hch₃, hlenL⟩ := chartOK_labelC hk hin hlabE hEr₃ hS₃ hpc₃ hplen (some P) hP hP0 sol.1
  refine ProgSpec.bind_sub (payTheSlacksChartM_spec hk buyer f.r stC (hgrp ▸ hS₃.parts.B_valid)
    (fun j => hgrp ▸ hch₃.lab_valid j) hch₃.lab_disj hch₃.lab_bank hBpos hMopen'
    (fun j => lt_length_of_isPrefix hp₃ (hpl j)) hp0 hpsum (by rw [hstC]; exact hsupp') hhR.1
    hh0 hh1 marks hmsub hmne (by rw [hstC]; exact hmarks') n tId hZ) (by omega)
    (by
      have hpo : payOps k stC.bank.length ≤ payOps k (st.bank.length + 2) :=
        payOps_mono k hS₃.parts.B_len
      unfold retireOps; omega)
    fun pr regs₄ hp₄ hpost => ?_
  have hlab4 := fun j => (hlab j).1
  have hstOK₄ : StateOK regsE V buyer st st' regs₄ := by
    refine stateOK_stateOf hin (hEr₃.trans hp₄) (hS₃.parts.B_valid.of_isPrefix hp₄) ?_
      (fun j => (hlab4 j).of_isPrefix hp₄) (fun j => ?_) (fun j => ?_) hMopen'
    · rw [hS₃.parts.B_valid.chartSet_of_isPrefix hp₄]; exact hBsub
    · rw [(hlab4 j).chartSet_of_isPrefix hp₄]; exact (hlab j).2.1
    · rw [(hlab4 j).chartSet_of_isPrefix hp₄, hS₃.parts.B_valid.chartSet_of_isPrefix hp₄]
      exact (hlab j).2.2
  have hN : N_slots k = 1000 * k := rfl
  have hBl := hS₃.parts.B_len
  cases pr with
  | split plan =>
    obtain ⟨hpay, hcl⟩ := hpost
    rw [hstC] at hpay
    obtain ⟨hMp, hposp, s', D', -, -, -, hβ, hval⟩ := hpay
    have hS₄ := hS₃.mono hp₄
    have hpc₄ := PayCuts.mono hpc₃ hp₄ fun j => hS₃.parts.slot_valid _
    refine ProgSpec.pure_le ⟨?_, (chartOK_labelC hk hin hlabE (hEr₃.trans hp₄) hS₄ hpc₄ hplen
      (some P) hP hP0 sol.1).1, ⟨?_, fun a => ?_, fun a => ?_, fun a ha => ?_⟩⟩
    · rw [hstC]
      refine ⟨hstOK₄, 3 * s' / 4, _, hβ, ?_⟩
      have hbank : chartSet regs₄ st'.bank = chartSet regs₃ st'.bank :=
        hS₃.parts.B_valid.chartSet_of_isPrefix hp₄
      have hbt4 : bankTable regs₄ V buyer st' = bankTable regs₃ V buyer st' := by
        funext i j
        exact bankTable_of_isPrefix hp₄ hS₃.parts.B_valid hstOK.bundles_valid i j
      rw [hbank, hbt4]
      exact hval
    · have : stC.bank.length = f.res.bChart.length := rfl
      omega
    · rw [hMp]; exact hMopen' a
    · show a ∈ plan.pos ↔ 0 < (V (buyer a)).val (chartSet regs₄ f.res.bChart)
      rw [hposp, hS₃.parts.B_valid.chartSet_of_isPrefix hp₄]
      exact ⟨fun _ => hBpos a, fun _ => Finset.mem_univ a⟩
    · exact absurd (hposp ▸ Finset.mem_univ a) ha
  | retired st'' =>
    obtain ⟨hpay, hret⟩ := hpost
    have hpay' := hpay
    obtain ⟨-, -, -, -, hbv, hbsub, -⟩ := hpay'
    refine ProgSpec.pure_le ⟨⟨regs₃, stC.toStageState, marks, sol.2.1, hEr₃, hp₄,
      by rw [hstC]; exact hstOK, hpay⟩, chartOK_retire hch₃ hret (hgrp ▸ hbv) hbsub
      (fun j => ?_) (by show f.res.bChart.length + 2 * k ≤ _; omega)⟩
    show (lab j ++ labelC f.res (d0C f.res) po (some P) j).length + f.res.bChart.length + 2 * k ≤ _
    rw [List.length_append]
    have := hlenL j
    omega

end Retire

/-! ## The fine case: the row tests with marks -/

section FineRows

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- **Least credits do not depend on the maximum-weight matching**, and neither do the supported
utilities. -/
lemma credits_unique {G : Fin k → Fin k → Bool} {T : Fin k → Fin k → ℝ}
    {M M' : Equiv.Perm (Fin k)} {p p' : Fin k → ℝ} {s s' : Fin k → Fin k → ℝ}
    (h : Section1.MatchingCreditsFacts G T M p s) (h' : Section1.MatchingCreditsFacts G T M' p' s') :
    p = p' ∧ ∀ i, T i (M i) + p (M i) = T i (M' i) + p' (M' i) := by
  have key : ∀ {M M' : Equiv.Perm (Fin k)} {p p' : Fin k → ℝ} {s s' : Fin k → Fin k → ℝ},
      Section1.MatchingCreditsFacts G T M p s → Section1.MatchingCreditsFacts G T M' p' s' →
      ∀ i, T i (M' i) + p (M' i) = T i (M i) + p (M i) := by
    intro M M' p p' s s' h h'
    have hle : ∀ i, T i (M' i) + p (M' i) ≤ T i (M i) + p (M i) := fun i =>
      h.supported i (M' i) (h'.isOpen i)
    have hsum : ∑ i, (T i (M i) + p (M i)) ≤ ∑ i, (T i (M' i) + p (M' i)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp M p, Equiv.sum_comp M' p]
      have := h'.maximizes M h.isOpen
      linarith
    have := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp
      (le_antisymm (Finset.sum_le_sum fun i _ => hle i) hsum)
    exact fun i => this i (Finset.mem_univ i)
  have heq := key h h'
  have heq' := key h' h
  have h1 : ∀ j, p' j ≤ p j := h'.credits_least p h.credits_nonneg fun i j hij => by
    rw [heq i]; exact h.supported i j hij
  have h2 : ∀ j, p j ≤ p' j := h.credits_least p' h'.credits_nonneg fun i j hij => by
    rw [heq' i]; exact h'.supported i j hij
  have hp : p = p' := funext fun j => le_antisymm (h2 j) (h1 j)
  refine ⟨hp, fun i => ?_⟩
  rw [← hp]; exact (heq i).symm

/-- **A row of the fine case.** The tested edge attains the row test `r_i`. If the row fails,
either the alignment gives a witness with `r_i ≤ 16 N D_i`, or the tested edge is marked, its
interval `E_{ij}` is worth less than `a b_i` to the row and at least `H` to the reference row,
and `r_i ≤ 2 a b_i`. -/
lemma row_fine {regsR regs' : List ℝ} {grp : Finset (Fin n)} {CT CS : Chart n}
    {buyer : Fin k ↪ Fin n} {r : Fin k} {u : Fin k → ℝ} {po : PaymentsOut n k}
    {TN : Fin k → Fin k → ℝ} {G marks : Finset (Fin k × Fin k)} {aR : Reg} {bR thR : Fin k → Reg}
    {i : Fin k} {out : Reg × Option (Fin k × AlignOut n k)} {a b H : ℝ} (hu0 : 0 < u i)
    (ha : evalReg regsR aR = a) (hbR : evalReg regsR (bR i) = b)
    (hth0 : 0 ≤ evalReg regsR (thR i))
    (hmarkH : ∀ j, (i, j) ∈ marks → H ≤ TN i (po.M i) + evalReg regsR (po.pR (po.M i)) -
      evalReg regsR (po.pR j) - TN i j)
    (h : RowRes regsR V grp CT CS buyer r u po TN G marks aR bR thR i out regs') :
    ∃ jm, (i, jm) ∈ G ∧
      (∀ j, (i, j) ∈ G → (if (i, j) ∈ marks then a * b else 0) - evalReg regsR (po.gapR i j) ≤
        edgeVal regsR marks aR bR po.gapR i jm) ∧
      (out.2 = none → edgeVal regsR marks aR bR po.gapR i jm ≤ evalReg regsR (thR i)) ∧
      ∀ j al, out.2 = some (j, al) →
        evalReg regsR (thR i) < edgeVal regsR marks aR bR po.gapR i jm ∧
        (¬((i, j) ∈ marks ∧ evalReg regs' al.vER < a * b) →
          edgeVal regsR marks aR bR po.gapR i jm ≤ 16 * (Currency.N_slots k : ℝ) *
            Currency.discCap ((rowWits r i out.2).map (WitRec.toW regs'))) ∧
        ((i, j) ∈ marks → evalReg regs' al.vER < a * b →
          (edgeVal regsR marks aR bR po.gapR i jm ≤ 16 * (Currency.N_slots k : ℝ) *
            Currency.discCap ((rowWits r i out.2).map (WitRec.toW regs')) ∨
            edgeVal regsR marks aR bR po.gapR i jm ≤ 2 * a * b) ∧
          ∃ regsC, regsR <+: regsC ∧ regsC <+: regs' ∧ IntervalValid regsC CS al.end2.1 al.end1.1 ∧
            RegHolds regsC al.vER ((V (buyer i)).val (intervalSet regsC CS al.end2.1 al.end1.1) / u i) ∧
            H ≤ (V (buyer r)).val (intervalSet regsC CS al.end2.1 al.end1.1) / u r) := by
  have hev : ∀ j, edgeVal regsR marks aR bR po.gapR i j =
      (if (i, j) ∈ marks then a * b else 0) - evalReg regsR (po.gapR i j) := fun j => by
    unfold edgeVal; rw [ha, hbR]
  obtain ⟨jm, hG, -, -, hmax, hnone, hsome⟩ := h
  refine ⟨jm, hG, fun j hj => by rw [← hev]; exact hmax j hj, hnone, fun j al hj => ?_⟩
  obtain ⟨rfl, hlt, regsC, p1, p2, hA⟩ := hsome j al hj
  have hvE0 : 0 ≤ evalReg regsC al.vER := by
    rw [hA.vE.2]; exact div_nonneg ((V _).val_nonneg _) hu0.le
  have hexv : evalReg regsC al.excessR = evalReg regsC al.vER - evalReg regsR (po.gapR i j) :=
    hA.excess.2
  have hvE' : evalReg regs' al.vER = evalReg regsC al.vER := evalReg_of_isPrefix p2 hA.vE.1
  have hrpos : 0 < edgeVal regsR marks aR bR po.gapR i j := lt_of_le_of_lt hth0 hlt
  have hN : 0 < 8 * (Currency.N_slots k : ℝ) := by
    have : (0 : ℝ) < Currency.N_slots k := by
      unfold Currency.N_slots; have := i.pos; positivity
    positivity
  -- An excess of at least `r_i / 2` gives a witness with `r_i ≤ 16 N D_i`.
  have hwit : edgeVal regsR marks aR bR po.gapR i j / 2 ≤ evalReg regsC al.excessR →
      edgeVal regsR marks aR bR po.gapR i j ≤ 16 * (Currency.N_slots k : ℝ) *
        Currency.discCap ((rowWits r i out.2).map (WitRec.toW regs')) := fun hge => by
    have hexpos : 0 < evalReg regsC al.excessR := by linarith
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp (hA.wit_some hexpos)
    obtain ⟨hok, hdisc, -⟩ := hA.wit W hW
    have hmem : witOfAlign r i W ∈ rowWits r i out.2 := by rw [hj]; simp [rowWits, hW]
    have h1 : evalReg regsC al.excessR / (8 * (Currency.N_slots k : ℝ)) ≤
        ((witOfAlign r i W).toW regs').disc := by rw [hok.toW_of_isPrefix p2]; exact hdisc
    have h2 : ((witOfAlign r i W).toW regs').disc ≤
        Currency.discCap ((rowWits r i out.2).map (WitRec.toW regs')) :=
      Currency.le_discCap (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    rw [div_le_iff₀ hN] at h1
    nlinarith
  have hrpos' := hrpos
  rw [hev] at hrpos'
  refine ⟨hlt, fun hn => hwit ?_, fun hm hv => ⟨?_, regsC, p1, p2, hA.interval, hA.vE, ?_⟩⟩
  · rw [hexv, hev]
    by_cases hm : (i, j) ∈ marks
    · have hv : a * b ≤ evalReg regs' al.vER := not_lt.mp fun hv => hn ⟨hm, hv⟩
      rw [hvE'] at hv
      simp only [hm, ↓reduceIte] at hrpos' ⊢
      linarith
    · simp only [hm, ↓reduceIte] at hrpos' ⊢
      linarith
  · by_cases hg : -(a * b) ≤ evalReg regsR (po.gapR i j)
    · right; rw [hev]; simp only [hm, ↓reduceIte]; linarith
    · left
      refine hwit ?_
      rw [hexv, hev]; simp only [hm, ↓reduceIte]
      linarith
  · rw [hA.ref]; exact hmarkH j hm

end FineRows

section RowSpare

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- **The spare part of the row tests**: the first failing row whose tested edge is marked and
whose interval is worth less than `a b_i`, read for all rows. -/
theorem rowSpareM_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (f : Front n k)
    (rows : Fin k → Reg × Option (Fin k × AlignOut n k)) (marks : Finset (Fin k × Fin k))
    (abR : Fin k → Reg) {regs : List ℝ} {u : Fin k → ℝ}
    (hCT : ChartValid regs V (groupOf buyer) (tmplC hk f.res))
    (hCS : ChartValid regs V (groupOf buyer) (spareC hk f.res))
    (hu : ∀ j, RegHolds regs (f.res.uReg j) (u j)) (hu0 : ∀ j, 0 < u j)
    (habR : ∀ i, abR i < regs.length)
    (hrows : ∀ i j al, (rows i).2 = some (j, al) → al.vER < regs.length ∧
      ((i, j) ∈ marks → evalReg regs al.vER < evalReg regs (abR i) →
        IntervalValid regs (spareC hk f.res) al.end2.1 al.end1.1))
    {m : ℕ} (hm : (spareC hk f.res).length ≤ m) :
    ProgSpec (rowSpareM hk buyer f rows marks abR) V regs (k * 2) (k * 1 + k * (2 * m + 6))
      fun sp1 regs' =>
      (sp1 = none → ∀ i j al, (rows i).2 = some (j, al) → (i, j) ∈ marks →
        evalReg regs (abR i) ≤ evalReg regs al.vER) ∧
      ∀ sp, sp1 = some sp → ∃ i j al, (rows i).2 = some (j, al) ∧ (i, j) ∈ marks ∧
        evalReg regs al.vER < evalReg regs (abR i) ∧ sp.1 = (al.end2.1, al.end1.1) ∧
        ∀ m', RegHolds regs' (sp.2 m') ((V (buyer m')).val
          (intervalSet regs (spareC hk f.res) al.end2.1 al.end1.1) / u m') := by
  unfold rowSpareM
  refine ProgSpec.bind_sub ((findFirstM_spec (c := 1)
      (P := fun i => ∃ j al, (rows i).2 = some (j, al) ∧ (i, j) ∈ marks ∧
        evalReg regs al.vER < evalReg regs (abR i)) (List.finRange k) fun i _ => ?_).mono
      (le_refl 0) (show (List.finRange k).length * 1 ≤ k * 1 by simp) fun _ _ _ h => h)
    (Nat.zero_le _) (by omega) fun o regs₁ hp₁ ⟨hr₁, hnone, hsome⟩ => ?_
  · rcases hri : (rows i).2 with _ | ⟨j, al⟩
    · exact ProgSpec.pure_le ⟨rfl, by simp⟩
    · refine ProgSpec.ite' (fun hmk => ?_) (fun hmk => ?_)
      · refine (emitLt_spec (hrows i j al hri).1 (habR i)).weaken fun b regs' _ ⟨hr, ht, _⟩ =>
          ⟨hr, ?_⟩
        constructor
        · intro hb; exact ⟨j, al, rfl, hmk, ht.mp hb⟩
        · rintro ⟨j', al', he, -, hlt⟩
          cases he
          exact ht.mpr hlt
      · refine ProgSpec.pure_le ⟨rfl, ?_⟩
        constructor
        · intro hb; cases hb
        · rintro ⟨j', al', he, hm', -⟩
          cases he
          exact absurd hm' hmk
  subst regs₁
  rcases o with _ | i
  · exact ProgSpec.pure_le ⟨(fun _ i j al hri hmk => not_lt.mp fun hlt =>
      hnone rfl i (List.mem_finRange i) ⟨j, al, hri, hmk, hlt⟩), (fun sp h => by cases h)⟩
  · obtain ⟨-, j, al, hri, hmk, hlt⟩ := hsome i rfl
    have hIV := (hrows i j al hri).2 hmk hlt
    simp only [hri]
    refine ProgSpec.bind_sub (readPieceAllM_spec hCT hCS (z := .spare al.end2.1 al.end1.1) hIV hm
      (fun j => mem_groupOf buyer j) hu hu0) le_rfl (by omega) fun z regs₂ hp₂ hz =>
      ProgSpec.pure_le ⟨(fun h => by cases h), (fun sp h => ?_)⟩
    cases h
    exact ⟨i, j, al, hri, hmk, hlt, rfl, hz⟩

end RowSpare

/-! ## The fine case: pricing a placement and the tail -/

section FineTailFacts

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- A witness of a failing row, `r_i ≤ 16 N D_i` with `r_i > a b_i / N⁴`, gives `D_i > t b_i`. -/
lemma fine_wit_gt (hk : 2 ≤ k) {b r D : ℝ} (hb : 0 < b) (hr : nInvPow k 3054 * b < r)
    (hD : r ≤ 16 * (Currency.N_slots k : ℝ) * D) : Cases.t_fine k * b < D := by
  have hk1 : 1 ≤ k := by omega
  rw [Cases.t_fine_eq, xp_eq_nInvPow]
  have h1 : (N_slots k : ℝ) * nInvPow k (3055 + 1) = nInvPow k 3055 := N_mul_nInvPow hk1 3055
  have h2 := nInvPow_succ_le hk1 3054
  have h3 := nInvPow_nonneg k 3054
  have hNN : (Currency.N_slots k : ℝ) = (N_slots k : ℝ) := rfl
  rw [hNN] at hD
  have hN : (0 : ℝ) < N_slots k := by
    have : (0 : ℝ) < Currency.N_slots k := by unfold Currency.N_slots; positivity
    rwa [hNN] at this
  have e : (3055 + 1 : ℕ) = 3056 := rfl
  rw [e] at h1
  have h4 : 16 * (N_slots k : ℝ) * nInvPow k 3056 ≤ nInvPow k 3054 := by
    have : (3054 + 1 : ℕ) = 3055 := rfl
    rw [this] at h2
    nlinarith
  have h5 : 16 * (N_slots k : ℝ) * (nInvPow k 3056 * b) < 16 * (N_slots k : ℝ) * D := by
    nlinarith
  exact lt_of_mul_lt_mul_left h5 (by positivity)

/-- The targets of a placement at the entry matching are small. -/
lemma fine_hsmallP (hk : 2 ≤ k) {regsE regsF regsX regs₀ : List ℝ} {buyer : Fin k ↪ Fin n}
    {st : StageState n k} {TR : Fin k → Fin k → Reg} (hin : EntryOK regsE V buyer st TR)
    {f : Front n k} {D : StockData k} (hS : StockOK regsE V buyer st f.res D regsF)
    (hF : FrontOK hk regsF V buyer st (bankTable regsE V buyer st)
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) f.res f regsX)
    (hX0 : regsX <+: regs₀) (hcase : f.res.caseTag = .fine) (P : Section3.Trials.Placement k) :
    ∀ i, ∀ a ∈ termsP P i (st.M i), evalReg regs₀ (tgtF f i a) < Currency.L_short k / 2 := by
  have hu0 : ∀ i, 0 < (V (buyer i)).val (chartSet regsE st.bank) := hin.U_pos
  obtain ⟨regsT, hFT, hTX, -, -⟩ := hF.tmpl
  have hF0 : regsF <+: regs₀ := hFT.trans (hTX.trans hX0)
  have hw : decide (f.res.caseTag = .comparable) = true → fgLOf f.res = 2 := fun h => by
    rw [hcase] at h; cases h
  have hτf := tau_fixVar_lt hk
  have hτ := tau_nonneg k
  have hcost : ∀ d, d < 10 → ∀ i s,
      evalReg regs₀ (f.res.costReg i (f.res.park (layIdx d, s))) < Currency.L_short k / 2 := by
    intro d hd i s
    rw [evalReg_of_isPrefix hF0 (hS.cost_lt _ _)]
    have h := (cost_fg hS.vals hS.link hd i s).2.2
    have h1 : nInvPow k 5001 ≤ nInvPow k 5000 := nInvPow_le_of_le (by omega) (by norm_num)
    have h2 : 0 ≤ slotVar k := by
      unfold slotVar; have := nInvPow_nonneg k 5001; have := nInvPow_nonneg k 1001; linarith
    unfold fixVar at hτf
    linarith
  intro i a ha
  simp only [termsP, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · rw [tgtF_bg, (hF.x i (st.M i)).mono hX0 |>.2]
    have h1 := entry_debit_le hu0 hS.parts hS.link hS.vals _ hw (hin.entry) i
    have h3 := Currency.L_short_pos hk
    exact max_lt (by linarith) (by linarith)
  · split_ifs
    · rw [tgtF_fgA]; exact hcost 0 (by norm_num) i _
    · rw [tgtF_fgB]; exact hcost 1 (by norm_num) i _
  · split_ifs
    · rw [tgtF_fgB]; exact hcost 1 (by norm_num) i _
    · rw [tgtF_fgA]; exact hcost 0 (by norm_num) i _

/-- The table of a placement before the payments, at an open edge. -/
lemma fine_hbaseP (hk : 2 ≤ k) {regsE regsF regsX regs₀ : List ℝ} {buyer : Fin k ↪ Fin n}
    {st : StageState n k} {f : Front n k} {D : StockData k}
    (hS : StockOK regsE V buyer st f.res D regsF)
    (hF : FrontOK hk regsF V buyer st (bankTable regsE V buyer st)
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) f.res f regsX)
    (hX0 : regsX <+: regs₀) (hcase : f.res.caseTag = .fine) (P : Section3.Trials.Placement k)
    {C2 : Fin k → Reg}
    (hC2 : ∀ i, RegHolds regs₀ (C2 i)
      (cmaxVal regsF V buyer (fun i => (V (buyer i)).val (chartSet regsE st.bank))
        (bankTable regsE V buyer st) f.res (decide (f.res.caseTag = .comparable)) st.G st.M i +
        2 * nInvPow k 1)) :
    ∀ i ℓ, (i, ℓ) ∈ st.G → evalReg regs₀ (C2 i) -
        ((termsP P i ℓ).map fun a => evalReg regs₀ (tgtF f i a)).sum =
      bankTable regsE V buyer st i ℓ + (bodyVal regsF (V (buyer i)) f.res ℓ +
        (V (buyer i)).val (chartSet regsF (d0C f.res ℓ)) +
        (V (buyer i)).val (chartSet regsF (payC f.res ℓ)) +
        fgListVal regsF (V (buyer i)) f.res (some P) ℓ) /
          (V (buyer i)).val (chartSet regsE st.bank) := by
  obtain ⟨regsT, hFT, hTX, -, -⟩ := hF.tmpl
  have hFX : regsF <+: regsX := hFT.trans hTX
  have hwF : decide (f.res.caseTag = .comparable) = false := by rw [hcase]; rfl
  have hw : decide (f.res.caseTag = .comparable) = true → fgLOf f.res = 2 := fun h => by
    rw [hwF] at h; cases h
  intro i ℓ hℓ
  rw [base_termsP hk hF hX0 hS.vals hS.link hS.cost_lt hFX P hC2 hℓ,
    fixVal_expand hS.parts hS.link _ hw i ℓ, hwF, fgListVal_some]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  ring

end FineTailFacts

section FineTail

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma SpareOK.mono' {hk : 2 ≤ k} {regs regs' : List ℝ} {buyer : Fin k ↪ Fin n} {u : Fin k → ℝ}
    {f : Front n k} {sp : SparePart k} (h : SpareOK hk regs V buyer u f sp) (hp : regs <+: regs')
    (hCS : ChartValid regs V (groupOf buyer) (spareC hk f.res))
    (hb : ∀ i, f.res.bReg i < regs.length) : SpareOK hk regs' V buyer u f sp := by
  obtain ⟨hI, hv, i, hkind⟩ := h
  have hset := intervalSet_of_isPrefix hCS hI hp
  have hρ : ∀ m, evalReg regs' (sp.2 m) = evalReg regs (sp.2 m) := fun m =>
    evalReg_of_isPrefix hp (hv m).1
  have hb' : ∀ m, evalReg regs' (f.res.bReg m) = evalReg regs (f.res.bReg m) := fun m =>
    evalReg_of_isPrefix hp (hb m)
  refine ⟨IntervalValid.mono hCS hI hp, fun m => ?_, i, ?_⟩
  · rw [hset]; exact (hv m).mono hp
  · rw [hρ, hρ, hb', hb']; exact hkind

lemma shortfall_le_row {G : Fin k → Fin k → Prop} [DecidableRel G]
    {T : Fin k → Fin k → ℝ} {M : Equiv.Perm (Fin k)} {E : ℝ} {i : Fin k} (hM : G i (M i))
    (h : ∀ j, G i j → T i j - T i (M i) ≤ E) : Section1.shortfall G T M i ≤ E := by
  obtain ⟨j, hj, heq⟩ := Section1.exists_rowMax_eq (T := T) ⟨M i, hM⟩
  unfold Section1.shortfall
  rw [heq]
  exact h j hj

/-- The queries of a placement in the fine case and its tail. -/
def fineTailQ (k : ℕ) : ℕ := priceRowsQ k + (k * 2 + (capCheckQ k + 2 * k + (k * (k + 1) + 2 * k)))

/-- The operations of a placement in the fine case and its tail. -/
def fineTailOps (k L : ℕ) : ℕ :=
  priceRowsOps k L + (k * 1 + (k * 1 + k * (2 * (L + 2) + 6) +
    (capTailOps k L + (spareOps k L + retireOps k L))))

set_option maxHeartbeats 1000000 in
/-- **Pricing a placement in the fine case, and the tail** (lines 758–788). -/
theorem finePriceTailM_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regsE : List ℝ}
    (hin : EntryOK regsE V buyer st TR) (hlab : EntryLab regsE V buyer st lab)
    (hElem : Section3.IsElementary k st.G) {f : Front n k}
    {D : StockData k}
    {regsF regsX regs₀ : List ℝ} (hEF : regsE <+: regsF) (hS : StockOK regsE V buyer st f.res D regsF)
    (hF : FrontOK hk regsF V buyer st (bankTable regsE V buyer st)
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) f.res f regsX)
    (hX0 : regsX <+: regs₀) (hcase : f.res.caseTag = .fine)
    (hbpos : ∀ i, 0 < evalReg regsF (f.res.bReg i)) {C2 : Fin k → Reg}
    (hC2 : ∀ i, RegHolds regs₀ (C2 i)
      (cmaxVal regsF V buyer (fun i => (V (buyer i)).val (chartSet regsE st.bank))
        (bankTable regsE V buyer st) f.res (decide (f.res.caseTag = .comparable)) st.G st.M i +
        2 * nInvPow k 1))
    (P : Section3.Trials.Placement k) (TNo : Option (Fin k → Fin k → Reg))
    (hTNo : ∀ TNR, TNo = some TNR → ∀ i ℓ, RegHolds regs₀ (TNR i ℓ)
      (-((termsP P i ℓ).map fun a => evalReg regs₀ (f.tm.nom i a)).sum))
    {marks : Finset (Fin k × Fin k)} (hmsub : marks ⊆ st.G)
    (hmarkH : ∀ (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (s : Fin k → Fin k → ℝ),
      Section1.MatchingCreditsFacts (Section3.openRel st.G)
        (fun i ℓ => -((termsP P i ℓ).map fun a => evalReg regs₀ (f.tm.nom i a)).sum) M p s →
      ∀ e ∈ marks, nInvPow k 3020 * evalReg regsF (f.res.bReg f.r) ≤
        Section1.supportedSlack
          (fun i ℓ => -((termsP P i ℓ).map fun a => evalReg regs₀ (f.tm.nom i a)).sum) M p e.1 e.2)
    (extra : Fin k → List (WitRec n))
    (hextra : ∀ i, (extra i).length ≤ 1 ∧ ∀ w ∈ extra i, WitOK regs₀ V (groupOf buyer)
      (tmplC hk f.res) (spareC hk f.res) buyer f.r
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) i w ∧
      ∀ po : PaymentsOut n k, PieceLoc po w.p₁ ∧ PieceLoc po w.p₂ ∧ WitShape po w)
    (sp0 : Option (SparePart k))
    (hsp0 : ∀ sp, sp0 = some sp →
      SpareOK hk regs₀ V buyer (fun i => (V (buyer i)).val (chartSet regsE st.bank)) f sp)
    (hret : sp0 = none → (marks.Nonempty ∧
      Section3.Z_val n tId (st.G \ marks) ≤ (63 / 64 : ℝ) * Section3.Z_val n tId st.G) ∨
      ∃ i, Cases.t_fine k * evalReg regsF (f.res.bReg i) <
        Currency.discCap ((extra i).map (WitRec.toW regs₀))) :
    ProgSpec (priceRowsM hk buyer st f (termsP P) C2 TNo marks (thQ k .fine) (invPowQ k 3050) >>=
      fun pr => fineTailM hk buyer st lab TR f pr.1 P marks pr.2.1 extra sp0 pr.2.2) V regs₀
      (fineTailQ k) (fineTailOps k st.bank.length) (PreOutcome.Post hk regsE V buyer tId st lab) := by
  have hu0 : ∀ i, 0 < (V (buyer i)).val (chartSet regsE st.bank) := hin.U_pos
  have hk1 : 1 ≤ k := by omega
  obtain ⟨regsT, hFT, hTX, -, -⟩ := hF.tmpl
  have hFX : regsF <+: regsX := hFT.trans hTX
  have hF₀ : regsF <+: regs₀ := hFX.trans hX0
  have hfg2 : fgLOf f.res = 2 := fgLOf_of_ne_identical hS.link (by rw [hcase]; decide)
  have hP : (some P).isSome → fgLOf f.res = 2 := fun _ => hfg2
  have hbR : ∀ i, f.res.bReg i < regsF.length := fun i => (hS.b_holds i).1
  have hbF : ∀ regs', regsF <+: regs' → ∀ i,
      evalReg regs' (f.res.bReg i) = evalReg regsF (f.res.bReg i) := fun regs' hp i =>
    evalReg_of_isPrefix hp (hbR i)
  refine ProgSpec.bind_sub (priceRowsM_spec hk buyer hin hS hF hX0 (termsP P)
      (fun i ℓ => by simp [termsP]) C2 (fun i => (hC2 i).1) TNo hTNo
      (fine_hsmallP hk hin hS hF hX0 hcase P) (some P) hP
      (fine_hbaseP hk hS hF hX0 hcase P hC2) marks (thQ k .fine) (invPowQ k 3050))
    (by unfold fineTailQ; omega) (by unfold fineTailOps; omega) fun out regs₁ hp₁ hpr => ?_
  obtain ⟨regsP, regsQ, regsR, hp0P, hPQ, hQR, hR1, ⟨c, base, hPP⟩, hpaid, haR, thR, hthR,
    hrows⟩ := hpr
  have hXR : regsX <+: regsR := hX0.trans (hp0P.trans (hPQ.trans hQR))
  have hFR : regsF <+: regsR := hFX.trans hXR
  have hSR := hS.mono hFR
  have hS₁ := hSR.mono hR1
  have hpcR : PayCuts regsR V (groupOf buyer) f.res out.1 :=
    PayCuts.mono (PaymentsPost.payCuts hPP fun j => (hS.mono (hF₀.trans hp0P)).parts.slot_valid _)
      hQR fun j => (hS.mono (hF₀.trans (hp0P.trans hPQ))).parts.slot_valid _
  have hpc₁ := PayCuts.mono hpcR hR1 fun j => hSR.parts.slot_valid _
  have haV : evalReg regsR out.2.1 = nInvPow k 3050 := by rw [haR.2, invPowQ_cast']
  have hthV : ∀ i, evalReg regsR (thR i) = nInvPow k 3054 * evalReg regsF (f.res.bReg i) :=
    fun i => by rw [(hthR i).2, thQ_cast, hbF regs₀ hF₀]
  have hgapQ : ∀ i j, RegHolds regsQ (out.1.gapR i j)
      (evalReg regsQ (out.1.paidR i (out.1.M i)) - evalReg regsQ (out.1.paidR i j)) :=
    fun i j => hPP.gap_reg i j
  have hMopen : ∀ i, (i, out.1.M i) ∈ st.G := fun i =>
    Section3.openRel_eq_true.mp (hPP.facts.isOpen i)
  have hpaidR : ∀ i j, out.1.paidR i j < regsR.length := fun i j =>
    lt_length_of_isPrefix hQR (hPP.paid_reg i j).1
  have hpaid₁ : ∀ i j, (i, j) ∈ st.G → evalReg regs₁ (out.1.paidR i j) =
      bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs₁
        (labelC f.res (d0C f.res) out.1 (some P) j)) /
          (V (buyer i)).val (chartSet regsE st.bank) := fun i j hij =>
    paid_mono hk hSR hpcR _ hP hR1 (hpaidR i j) (hpaid i j hij)
  have hgv : ∀ i j, evalReg regsR (out.1.gapR i j) =
      evalReg regs₁ (out.1.paidR i (out.1.M i)) - evalReg regs₁ (out.1.paidR i j) := fun i j => by
    rw [evalReg_of_isPrefix hQR (hgapQ i j).1, (hgapQ i j).2,
      evalReg_of_isPrefix (hQR.trans hR1) (hPP.paid_reg i _).1,
      evalReg_of_isPrefix (hQR.trans hR1) (hPP.paid_reg i j).1]
  -- The marks keep reference slack at least `H` at the priced matching.
  have hmarkPo : ∀ i j, (i, j) ∈ marks → nInvPow k 3020 * evalReg regsF (f.res.bReg f.r) ≤
      -((termsP P i (out.1.M i)).map fun a => evalReg regs₀ (f.tm.nom i a)).sum +
        evalReg regsR (out.1.pR (out.1.M i)) - evalReg regsR (out.1.pR j) -
        -((termsP P i j).map fun a => evalReg regs₀ (f.tm.nom i a)).sum := fun i j hm => by
    have h := hmarkH _ _ _ hPP.facts (i, j) hm
    unfold Section1.supportedSlack at h
    rw [evalReg_of_isPrefix hQR (hPP.p_lt _), evalReg_of_isPrefix hQR (hPP.p_lt _)]
    exact h
  have hrow := fun i => row_fine (hu0 i) haV (hbF regsR hFR i)
    (by rw [hthV]; exact mul_nonneg (nInvPow_nonneg _ _) (hbpos i).le) (hmarkPo i) (hrows i)
  choose jm hjG hjmax hjnone hjsome using hrow
  have hab0 : ∀ i, 0 ≤ nInvPow k 3050 * evalReg regsF (f.res.bReg i) := fun i =>
    mul_nonneg (nInvPow_nonneg _ _) (hbpos i).le
  -- Every difference of a row is at most its row test.
  have hdiff : ∀ i j, (i, j) ∈ st.G → evalReg regs₁ (out.1.paidR i j) -
      evalReg regs₁ (out.1.paidR i (out.1.M i)) ≤
      edgeVal regsR marks out.2.1 f.res.bReg out.1.gapR i (jm i) := fun i j hij => by
    have h := hjmax i j hij
    rw [hgv] at h
    have : 0 ≤ (if (i, j) ∈ marks then nInvPow k 3050 * evalReg regsF (f.res.bReg i) else 0) := by
      split_ifs
      · exact hab0 i
      · exact le_rfl
    linarith
  have hCS₀ : ChartValid regsF V (groupOf buyer) (spareC hk f.res) := hS.parts.slot_valid _
  have hCT₀ : ChartValid regsF V (groupOf buyer) (tmplC hk f.res) := hS.parts.slot_valid _
  unfold fineTailM
  refine ProgSpec.bind_sub (tabulateM_spec (op := 1)
      (fun i r regs' => RegHolds regs' r (nInvPow k 3050 * evalReg regsF (f.res.bReg i)))
      (fun _ _ _ _ hp h => h.mono hp) fun i regsY hpY => ?_) (Nat.zero_le _)
    (by unfold fineTailOps; omega) fun abR regs₂ hp₂ habR => ?_
  · have hpRY := hR1.trans hpY
    refine (emitMul_spec (lt_length_of_isPrefix hpRY haR.1)
      (lt_length_of_isPrefix (hFR.trans hpRY) (hbR i))).weaken fun r regs' _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, evalReg_of_isPrefix hpRY haR.1, haV, hbF regsY (hFR.trans hpRY)]
  have hF₂ : regsF <+: regs₂ := hFR.trans (hR1.trans hp₂)
  have hrows₂ : ∀ i j al, (out.2.2 i).2 = some (j, al) → al.vER < regs₂.length ∧
      ((i, j) ∈ marks → evalReg regs₂ al.vER < evalReg regs₂ (abR i) →
        IntervalValid regs₂ (spareC hk f.res) al.end2.1 al.end1.1) := fun i j al hj => by
    obtain ⟨_, _, _, _, _, _, h6⟩ := hrows i
    obtain ⟨_, _, regsC, p1, p2, hA⟩ := h6 j al hj
    have hvlt : al.vER < regs₁.length := lt_length_of_isPrefix p2 hA.vE.1
    refine ⟨lt_length_of_isPrefix hp₂ hvlt, fun hm hlt => ?_⟩
    obtain ⟨-, -, hsp⟩ := hjsome i j al hj
    have hlt' : evalReg regs₁ al.vER < nInvPow k 3050 * evalReg regsF (f.res.bReg i) := by
      rw [← evalReg_of_isPrefix hp₂ hvlt, ← (habR i).2]; exact hlt
    obtain ⟨-, regsC', q1, q2, hIV, -, -⟩ := hsp hm hlt'
    exact IntervalValid.mono (hCS₀.of_isPrefix (hFR.trans q1)) hIV (q2.trans hp₂)
  have hspl : (spareC hk f.res).length ≤ st.bank.length + 2 := hS.parts.slot_len _
  refine ProgSpec.bind_sub (rowSpareM_spec hk buyer f out.2.2 marks abR (regs := regs₂)
      (u := fun i => (V (buyer i)).val (chartSet regsE st.bank)) (hCT₀.of_isPrefix hF₂)
      (hCS₀.of_isPrefix hF₂) (fun j => (hS.u_holds j).mono hF₂) hu0 (fun i => (habR i).1) hrows₂
      hspl) (by unfold fineTailQ; omega) (by unfold fineTailOps; omega)
    fun sp1 regs₃ hp₃ ⟨hsp1none, hsp1some⟩ => ?_
  have hp13 : regs₁ <+: regs₃ := hp₂.trans hp₃
  have hF₃ : regsF <+: regs₃ := hF₂.trans hp₃
  have hS₃ := hS.mono hF₃
  have hpc₃ := PayCuts.mono hpc₁ hp13 fun j => hS₁.parts.slot_valid _
  have hpaidlt₁ : ∀ i j, out.1.paidR i j < regs₁.length := fun i j =>
    lt_length_of_isPrefix hR1 (hpaidR i j)
  have hpe : ∀ regs', regs₁ <+: regs' → ∀ i j,
      evalReg regs' (out.1.paidR i j) = evalReg regs₁ (out.1.paidR i j) := fun _ hp i j =>
    evalReg_of_isPrefix hp (hpaidlt₁ i j)
  have hpaid₃ : ∀ i j, (i, j) ∈ st.G → evalReg regs₃ (out.1.paidR i j) =
      bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs₃
        (labelC f.res (d0C f.res) out.1 (some P) j)) /
          (V (buyer i)).val (chartSet regsE st.bank) := fun i j hij =>
    paid_mono hk hS₁ hpc₁ _ hP hp13 (hpaidlt₁ i j) (hpaid₁ i j hij)
  have hCTR : ChartValid regsR V (groupOf buyer) (tmplC hk f.res) := hSR.parts.slot_valid _
  have hCSR : ChartValid regsR V (groupOf buyer) (spareC hk f.res) := hSR.parts.slot_valid _
  have hWr := fun i => rowWits_ok (hrows i) hCTR hCSR
  have hW : ∀ i, ∀ w ∈ extra i ++ rowWits f.r i (out.2.2 i).2, WitOK regs₃ V (groupOf buyer)
      (tmplC hk f.res) (spareC hk f.res) buyer f.r
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) i w ∧
      PieceLoc out.1 w.p₁ ∧ PieceLoc out.1 w.p₂ ∧ WitShape out.1 w := fun i w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨hok, hloc⟩ := (hextra i).2 w hw
      exact ⟨hok.mono (hCT₀.of_isPrefix hF₀) (hCS₀.of_isPrefix hF₀) (hp₁.trans hp13), hloc out.1⟩
    · obtain ⟨hok, h1, h2, h3⟩ := (hWr i).2 w hw
      exact ⟨hok.mono (hCT₀.of_isPrefix (hFR.trans hR1)) (hCS₀.of_isPrefix (hFR.trans hR1)) hp13,
        h1, h2, h3⟩
  have hWlen : ∀ i, (extra i ++ rowWits f.r i (out.2.2 i).2).length ≤ 2 := fun i => by
    rw [List.length_append]; have := (hextra i).1; have := (hWr i).1; omega
  have hrw : ∀ regs', regs₁ <+: regs' → ∀ i, (rowWits f.r i (out.2.2 i).2).map (WitRec.toW regs') =
      (rowWits f.r i (out.2.2 i).2).map (WitRec.toW regs₁) := fun regs' hp i =>
    List.map_congr_left fun w hw => ((hWr i).2 w hw).1.toW_of_isPrefix hp
  have hxw : ∀ regs', regs₀ <+: regs' → ∀ i, (extra i).map (WitRec.toW regs') =
      (extra i).map (WitRec.toW regs₀) := fun regs' hp i =>
    List.map_congr_left fun w hw => ((hextra i).2 w hw).1.toW_of_isPrefix hp
  have hcapW : ∀ regs', regs₁ <+: regs' → ∀ i,
      Currency.discCap ((rowWits f.r i (out.2.2 i).2).map (WitRec.toW regs₁)) ≤
      Currency.discCap ((extra i ++ rowWits f.r i (out.2.2 i).2).map (WitRec.toW regs')) :=
    fun regs' hp i => by
    rw [List.map_append, hrw regs' hp i]; exact discCap_le_append_left _ _
  have hcapX : ∀ regs', regs₁ <+: regs' → ∀ i,
      Currency.discCap ((extra i).map (WitRec.toW regs₀)) ≤
      Currency.discCap ((extra i ++ rowWits f.r i (out.2.2 i).2).map (WitRec.toW regs')) :=
    fun regs' hp i => by
    rw [List.map_append, hxw regs' (hp₁.trans hp) i]; exact discCap_le_append _ _
  have hbv₃ : ∀ i, (V (buyer i)).val (chartSet regs₃ f.res.bChart) /
      (V (buyer i)).val (chartSet regsE st.bank) = evalReg regsF (f.res.bReg i) := fun i => by
    rw [← (hS₃.b_holds i).2, hbF regs₃ hF₃]
  have hsf₃ : ∀ i, Section1.shortfall (fun i j => (i, j) ∈ st.G)
      (fun i j => evalReg regs₃ (out.1.paidR i j)) out.1.M i ≤
      edgeVal regsR marks out.2.1 f.res.bReg out.1.gapR i (jm i) := fun i =>
    shortfall_le_row (hMopen i) fun j hij => by
      rw [hpe regs₃ hp13 i j, hpe regs₃ hp13 i (out.1.M i)]; exact hdiff i j hij
  have h3054 : ∀ i, nInvPow k 3054 * evalReg regsF (f.res.bReg i) ≤
      2 * nInvPow k 3050 * evalReg regsF (f.res.bReg i) := fun i => by
    have h1 : nInvPow k 3054 ≤ nInvPow k 3050 := nInvPow_le_of_le hk1 (by norm_num)
    have h2 := nInvPow_nonneg k 3050
    have h3 := (hbpos i).le
    nlinarith
  refine (capTailM_spec hk buyer tId hin hlab hElem (D := D) (qc := k * (k + 1) + 2 * k)
      (opc := spareOps k st.bank.length + retireOps k st.bank.length)
      (hEF.trans (hF₀.trans hp0P)) (hS.mono (hF₀.trans hp0P)) hPP (hQR.trans (hR1.trans hp13))
      (some P) hP (fun h => by cases h) hpaid₃ (fun i => extra i ++ rowWits f.r i (out.2.2 i).2) hW hWlen ?_ ?_).mono
    (by unfold fineTailQ; omega) (by unfold fineTailOps; omega) fun _ _ _ h => h
  · intro Dv hDv hmark
    rw [hcase, tQ_fine, eOf_fine, sigma_fine_eq]
    have hD0 : ∀ i, 0 ≤ Dv i := fun i => (Currency.discCap_nonneg _).trans (hDv i)
    have hη0 : 0 ≤ Cases.eta0_stock k := by
      rw [Cases.eta0_stock_eq]; exact (Cases.xp_pos hk1 _).le
    refine finHyp_of hk (Cases.fine_params hk) hη0
      (fun i => div_nonneg ((V _).val_nonneg _) (hu0 i).le) hD0
      (by rw [← tQ_fine, ← hcase]; exact hmark) (fun i => ?_) (fun i _ hbi => ?_)
    · have hb := hbv₃ i
      rw [hb, a_fine_nInvPow]
      have hNF : (Finance.N_slots k : ℝ) = Currency.N_slots k := rfl
      rw [hNF]
      have h16 : (0 : ℝ) ≤ 16 * (Currency.N_slots k : ℝ) := by positivity
      have hND : 0 ≤ 16 * (Currency.N_slots k : ℝ) * Dv i := mul_nonneg h16 (hD0 i)
      have hcap := mul_le_mul_of_nonneg_left ((hcapW regs₃ hp13 i).trans (hDv i)) h16
      have hsf := hsf₃ i
      have hab2 : 0 ≤ 2 * nInvPow k 3050 * evalReg regsF (f.res.bReg i) :=
        mul_nonneg (mul_nonneg (by norm_num) (nInvPow_nonneg _ _)) (hbpos i).le
      rcases hrs : (out.2.2 i).2 with _ | ⟨j, al⟩
      · have h1 := hjnone i hrs
        rw [hthV] at h1
        linarith [h3054 i]
      · obtain ⟨-, hnot, hsp⟩ := hjsome i j al hrs
        by_cases hc : (i, j) ∈ marks ∧
            evalReg regs₁ al.vER < nInvPow k 3050 * evalReg regsF (f.res.bReg i)
        · rcases (hsp hc.1 hc.2).1 with h | h
          · linarith
          · linarith
        · have h := hnot hc
          linarith
    · exfalso
      have hb := hbv₃ i
      rw [hb] at hbi
      exact (hbpos i).ne' hbi
  · intro cap regsK regs' hpK hpK' hcap hD
    have hp3' : regs₃ <+: regs' := hpK.trans hpK'
    have hp1' : regs₁ <+: regs' := hp13.trans hp3'
    have hF' : regsF <+: regs' := hF₃.trans hp3'
    have hDv : ∀ i, evalReg regs' (cap.D i) ≤ Cases.t_fine k * evalReg regsF (f.res.bReg i) :=
      fun i => by have := hD i; rw [hcase, tQ_fine, hbv₃] at this; exact this
    have hDcap : ∀ i, Currency.discCap ((rowWits f.r i (out.2.2 i).2).map (WitRec.toW regs₁)) ≤
        evalReg regs' (cap.D i) ∧
        Currency.discCap ((extra i).map (WitRec.toW regs₀)) ≤ evalReg regs' (cap.D i) := fun i => by
      have hDreg := (hcap.D_reg i).mono hpK'
      rw [hDreg.2, List.map_append]
      exact ⟨(hcapW regsK (hp13.trans hpK) i).trans (discCap_le_append _ _),
        (hcapX regsK (hp13.trans hpK) i).trans (discCap_le_append _ _)⟩
    -- In the continuation, no row has a witness: a failing row is marked with a cheap interval.
    have hno12 : ∀ i j al, (out.2.2 i).2 = some (j, al) → (i, j) ∈ marks ∧
        evalReg regs₁ al.vER < nInvPow k 3050 * evalReg regsF (f.res.bReg i) ∧
        edgeVal regsR marks out.2.1 f.res.bReg out.1.gapR i (jm i) ≤
          2 * nInvPow k 3050 * evalReg regsF (f.res.bReg i) := fun i j al hj => by
      obtain ⟨hlt, hnot, hsp⟩ := hjsome i j al hj
      rw [hthV] at hlt
      have hcontra : ¬ (edgeVal regsR marks out.2.1 f.res.bReg out.1.gapR i (jm i) ≤
          16 * (Currency.N_slots k : ℝ) *
            Currency.discCap ((rowWits f.r i (out.2.2 i).2).map (WitRec.toW regs₁))) := fun h =>
        absurd (hDv i) (not_le.mpr ((fine_wit_gt hk (hbpos i) hlt h).trans_le (hDcap i).1))
      by_cases hc : (i, j) ∈ marks ∧
          evalReg regs₁ al.vER < nInvPow k 3050 * evalReg regsF (f.res.bReg i)
      · refine ⟨hc.1, hc.2, ?_⟩
        rcases (hsp hc.1 hc.2).1 with h | h
        · exact absurd h hcontra
        · exact h
      · exact absurd (hnot hc) hcontra
    have hextraC : ∀ i, ¬ (Cases.t_fine k * evalReg regsF (f.res.bReg i) <
        Currency.discCap ((extra i).map (WitRec.toW regs₀))) := fun i h =>
      absurd (hDv i) (not_le.mpr (h.trans_le (hDcap i).2))
    have hS' := hS.mono hF'
    have hpc' := PayCuts.mono hpc₃ hp3' fun j => hS₃.parts.slot_valid _
    have hEr' : regsE <+: regs' := hEF.trans hF'
    have hbe : ∀ i, evalReg regs' (f.res.bReg i) = evalReg regsF (f.res.bReg i) := hbF regs' hF'
    have hpaid' : ∀ i j, (i, j) ∈ st.G → evalReg regs' (out.1.paidR i j) =
        bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs'
          (labelC f.res (d0C f.res) out.1 (some P) j)) /
            (V (buyer i)).val (chartSet regsE st.bank) := fun i j hij =>
      paid_mono hk hS₁ hpc₁ _ hP hp1' (hpaidlt₁ i j) (hpaid₁ i j hij)
    have hbpos' : ∀ i, 0 < evalReg regs' (f.res.bReg i) := fun i => by rw [hbe]; exact hbpos i
    have hz' : RegHolds regs' f.zeroR 0 := hF.zero.mono (hX0.trans (hp₁.trans hp1'))
    have hsf2 : ∀ i j, (i, j) ∈ st.G → evalReg regs' (out.1.paidR i j) -
        evalReg regs' (out.1.paidR i (out.1.M i)) ≤
          2 * nInvPow k 3050 * evalReg regs' (f.res.bReg i) := fun i j hij => by
      rw [hpe regs' hp1', hpe regs' hp1', hbe]
      refine (hdiff i j hij).trans ?_
      rcases hrs : (out.2.2 i).2 with _ | ⟨j', al⟩
      · have h1 := hjnone i hrs
        rw [hthV] at h1
        exact h1.trans (h3054 i)
      · exact (hno12 i j' al hrs).2.2
    rcases hs0 : sp0 with _ | sp
    · rcases hs1 : sp1 with _ | sp
      · -- Neither a witness nor a retained part: the nominal placement succeeded.
        have hpassAll : ∀ i, (out.2.2 i).2 = none := fun i => by
          rcases hrs : (out.2.2 i).2 with _ | ⟨j, al⟩
          · rfl
          · exfalso
            obtain ⟨hm, hv, -⟩ := hno12 i j al hrs
            have h := hsp1none hs1 i j al hrs hm
            obtain ⟨_, _, _, _, _, _, h6⟩ := hrows i
            obtain ⟨_, _, regsC, p1, p2, hA⟩ := h6 j al hrs
            have hvlt : al.vER < regs₁.length := lt_length_of_isPrefix p2 hA.vE.1
            rw [(habR i).2, evalReg_of_isPrefix hp₂ hvlt] at h
            linarith
        obtain ⟨hmne, hZ⟩ := (hret hs0).resolve_right fun ⟨i, hi⟩ => hextraC i hi
        refine (retireM_spec hk buyer tId hin hlab hEr' hS' hcase hpc'
          (fun j => (hPP.pay_cut j).len_sum) P hMopen
          (fun i j => lt_length_of_isPrefix hp1' (hpaidlt₁ i j)) hpaid' hbpos' (fun i j hij => ?_)
          hmsub hmne (fun e he => ?_) hZ).mono (by omega) (by omega) fun _ _ _ h => h
        · rw [hpe regs' hp1', hpe regs' hp1', hbe]
          refine (hdiff i j hij).trans ?_
          have h1 := hjnone i (hpassAll i)
          rwa [hthV] at h1
        · rw [hpe regs' hp1', hpe regs' hp1', hbe]
          have h1 := hjmax e.1 e.2 (hmsub he)
          have h2 := hjnone e.1 (hpassAll e.1)
          rw [hthV] at h2
          rw [hgv] at h1
          simp only [show (e.1, e.2) ∈ marks from he, ↓reduceIte] at h1
          linarith
      · -- A spare part retained by the row tests.
        obtain ⟨i, j, al, hj, hm, hlt, hsp1, hvals⟩ := hsp1some sp hs1
        obtain ⟨_, _, _, _, _, _, h6⟩ := hrows i
        obtain ⟨_, _, regsC₀, _, p2, hA⟩ := h6 j al hj
        have hvlt : al.vER < regs₁.length := lt_length_of_isPrefix p2 hA.vE.1
        have hlt₁ : evalReg regs₁ al.vER < nInvPow k 3050 * evalReg regsF (f.res.bReg i) := by
          rw [(habR i).2, evalReg_of_isPrefix hp₂ hvlt] at hlt; exact hlt
        obtain ⟨-, -, hsp⟩ := hjsome i j al hj
        obtain ⟨-, regsC, q1, q2, hIV, hvE, hH⟩ := hsp hm hlt₁
        have hCSC : ChartValid regsC V (groupOf buyer) (spareC hk f.res) :=
          hCS₀.of_isPrefix (hFR.trans q1)
        have hset' : intervalSet regs₂ (spareC hk f.res) al.end2.1 al.end1.1 =
            intervalSet regsC (spareC hk f.res) al.end2.1 al.end1.1 :=
          intervalSet_of_isPrefix hCSC hIV (q2.trans hp₂)
        obtain ⟨⟨lo, hi⟩, z⟩ := sp
        simp only [Prod.mk.injEq] at hsp1
        obtain ⟨rfl, rfl⟩ := hsp1
        have hz3 : ∀ m, RegHolds regs₃ (z m) ((V (buyer m)).val
            (intervalSet regsC (spareC hk f.res) al.end2.1 al.end1.1) /
              (V (buyer m)).val (chartSet regsE st.bank)) := fun m => by
          rw [← hset']; exact hvals m
        have hspok : SpareOK hk regs₃ V buyer (fun i => (V (buyer i)).val (chartSet regsE st.bank))
            f ((al.end2.1, al.end1.1), z) := by
          refine ⟨IntervalValid.mono hCSC hIV (q2.trans hp13), fun m => ?_, i, Or.inr ⟨?_, ?_⟩⟩
          · rw [intervalSet_of_isPrefix hCSC hIV (q2.trans hp13)]; exact hz3 m
          · show Cases.q_stock k / (Cases.N_slots k : ℝ) ^ 20 ≤
              evalReg regs₃ (z f.r) / evalReg regs₃ (f.res.bReg f.r)
            rw [(hz3 f.r).2, hbF regs₃ hF₃, Cases.q_stock_eq, Cases.xp_div_Npow, xp_eq_nInvPow,
              le_div_iff₀ (hbpos f.r)]
            linarith
          · show evalReg regs₃ (z i) / evalReg regs₃ (f.res.bReg i) < Cases.a_fine k
            rw [(hz3 i).2, hbF regs₃ hF₃, a_fine_nInvPow, div_lt_iff₀ (hbpos i), ← hvE.2,
              ← evalReg_of_isPrefix q2 hvE.1]
            linarith
        refine (spareSplitM_spec hk buyer tId hin hlab hEr' hS' hcase hpc'
          (fun j => (hPP.pay_cut j).len_sum) P hMopen hpaid' hbpos' hz' hsf2 (hspok.mono' hp3' (hCS₀.of_isPrefix hF₃) fun i => lt_length_of_isPrefix hF₃ (hbR i))).mono
          (by omega) (by omega) fun _ _ _ h => h
    · -- The spare part retained by the template-interval test.
      refine (spareSplitM_spec hk buyer tId hin hlab hEr' hS' hcase hpc'
        (fun j => (hPP.pay_cut j).len_sum) P hMopen hpaid' hbpos' hz' hsf2 (((hsp0 sp hs0).mono' (hp₁.trans hp1') (hCS₀.of_isPrefix hF₀)
          fun i => lt_length_of_isPrefix hF₀ (hbR i)))).mono
        (by omega) (by omega) fun _ _ _ h => h

end FineTail

/-! ## The fine case: the template-interval test -/

section FineIntervalFacts

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The long template prefix is worth at least the short one to every row. -/
lemma nval_short_le_long (hk : 2 ≤ k) {T : ℕ} {regsT regsX : List ℝ} {B : Finset (Fin n)}
    {CT : Chart n} {buyer : Fin k ↪ Fin n} {r : Fin k} {u : Fin k → ℝ} {x : Fin k → Fin T → ℝ}
    {tm : TemplateMarks k T} (hTP : TemplatePost regsT V CT buyer r u x tm regsX)
    (hCT : ChartValid regsX V B CT) (hu0 : ∀ i, 0 < u i) (i : Fin k) :
    nval regsX V CT buyer u i tm.posShort ≤ nval regsX V CT buyer u i tm.posLong := by
  have h : (V (buyer r)).val (prefixSet regsX CT tm.posShort) <
      (V (buyer r)).val (prefixSet regsX CT tm.posLong) := by
    rw [hTP.short_ref, hTP.long_ref]
    exact mul_lt_mul_of_pos_right (Currency.L_short_lt_L_long hk) (hu0 r)
  have := hCT.val_prefixSet_mono hTP.short_valid (atOrBefore_of_val_lt hCT hTP.long_valid h) (buyer i)
  unfold nval; exact div_le_div_of_nonneg_right this (hu0 i).le

/-- **The values of a template interval** between two marks of one row whose targets are below
the long clip. -/
lemma interval_vals {T : ℕ} {regsT regsX regs : List ℝ} {B : Finset (Fin n)} {CT : Chart n}
    {buyer : Fin k ↪ Fin n} {r : Fin k} {u : Fin k → ℝ} {x : Fin k → Fin T → ℝ}
    {tm : TemplateMarks k T} (hTP : TemplatePost regsT V CT buyer r u x tm regsX)
    (hCT : ChartValid regsX V B CT) (hp : regsX <+: regs) (hu0 : ∀ i, 0 < u i) (i : Fin k)
    {a₁ a₂ : Fin T} (hord : AtOrBefore regs (tm.pos i a₁) (tm.pos i a₂))
    (hx₁ : x i a₁ ≤ nval regsX V CT buyer u i tm.posLong)
    (hx₂ : x i a₂ ≤ nval regsX V CT buyer u i tm.posLong) :
    IntervalValid regs CT (tm.pos i a₁) (tm.pos i a₂) ∧
      (V (buyer i)).val (intervalSet regs CT (tm.pos i a₁) (tm.pos i a₂)) / u i =
        x i a₂ - x i a₁ ∧
      (V (buyer r)).val (intervalSet regs CT (tm.pos i a₁) (tm.pos i a₂)) / u r =
        evalReg regsX (tm.nom i a₂) - evalReg regsX (tm.nom i a₁) := by
  have hm₁ := (hTP.mark i a₁).mono hCT hp
  have hm₂ := (hTP.mark i a₂).mono hCT hp
  have hIV : IntervalValid regs CT (tm.pos i a₁) (tm.pos i a₂) := ⟨hm₁.1, hm₂.1, hord⟩
  have hCT' := hCT.of_isPrefix hp
  have hu := (hu0 i).ne'
  have hur := (hu0 r).ne'
  refine ⟨hIV, ?_, ?_⟩
  · rw [val_intervalSet hCT' hIV, hm₁.2.1, hm₂.2.1, min_eq_left hx₁, min_eq_left hx₂]
    field_simp
  · rw [val_intervalSet hCT' hIV, hm₁.2.2, hm₂.2.2]
    field_simp

/-- `N⁻³⁰⁰⁶ + N⁻⁵⁰⁰¹ + 2 N⁻¹⁰⁰¹ ≤ N⁻¹`. -/
lemma small_slot_room (hk : 2 ≤ k) :
    nInvPow k 3006 + nInvPow k 5001 + 2 * nInvPow k 1001 ≤ nInvPow k 1 := by
  have hk1 : 1 ≤ k := by omega
  have h2 := nInvPow_succ_le hk1 1
  have a1 : nInvPow k 3006 ≤ nInvPow k (1 + 1) := nInvPow_le_of_le hk1 (by norm_num)
  have a2 : nInvPow k 5001 ≤ nInvPow k (1 + 1) := nInvPow_le_of_le hk1 (by norm_num)
  have a3 : nInvPow k 1001 ≤ nInvPow k (1 + 1) := nInvPow_le_of_le hk1 (by norm_num)
  have := nInvPow_nonneg k 1
  linarith

end FineIntervalFacts

section FineInterval

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The queries of the template-interval test. -/
def intervalQ (k : ℕ) : ℕ := (2 + (k * 2 + k * 2)) + fineTailQ k

/-- The operations of the template-interval test. -/
def intervalOps (k L : ℕ) : ℕ :=
  1 + 1 + 1 + (1 + markStepOps 0 (L + 2) + (k * (2 * (L + 2) + 6) + k * (2 * (L + 2) + 6))) +
    1 + 2 + 1 + 1 + 1 + fineTailOps k L

set_option maxHeartbeats 1000000 in
/-- **The template-interval test** (lines 746–753): a far pair whose witnessing row `i` has its
two marks less than `q b_r / N⁶` apart in reference value. -/
theorem fineIntervalM_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regsE : List ℝ}
    (hin : EntryOK regsE V buyer st TR) (hlab : EntryLab regsE V buyer st lab)
    (hElem : Section3.IsElementary k st.G) {f : Front n k} {D : StockData k}
    {regsF regsX regs₀ : List ℝ} (hEF : regsE <+: regsF) (hS : StockOK regsE V buyer st f.res D regsF)
    (hF : FrontOK hk regsF V buyer st (bankTable regsE V buyer st)
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) f.res f regsX)
    (hX0 : regsX <+: regs₀) (hcase : f.res.caseTag = .fine)
    (hbpos : ∀ i, 0 < evalReg regsF (f.res.bReg i)) {C2 : Fin k → Reg}
    (hC2 : ∀ i, RegHolds regs₀ (C2 i)
      (cmaxVal regsF V buyer (fun i => (V (buyer i)).val (chartSet regsE st.bank))
        (bankTable regsE V buyer st) f.res (decide (f.res.caseTag = .comparable)) st.G st.M i +
        2 * nInvPow k 1)) (i s : Fin k)
    (hwit : Cases.q_stock k * evalReg regsF (f.res.bReg i) ≤
      |evalReg regsF (costA f.res i s) - evalReg regsF (costB f.res i s)|)
    (hnd : |evalReg regsX (f.tm.nom i (fgIdxA s)) - evalReg regsX (f.tm.nom i (fgIdxB s))| <
      Cases.q_stock k * evalReg regsF (f.res.bReg f.r) / (Cases.N_slots k : ℝ) ^ 6) :
    ProgSpec (fineIntervalM hk buyer st lab TR f C2 i s) V regs₀ (intervalQ k)
      (intervalOps k st.bank.length) (PreOutcome.Post hk regsE V buyer tId st lab) := by
  have hu0 : ∀ i, 0 < (V (buyer i)).val (chartSet regsE st.bank) := hin.U_pos
  have hk1 : 1 ≤ k := by omega
  obtain ⟨regsT, hFT, hTX, htgtlt, hTP⟩ := hF.tmpl
  have hFX : regsF <+: regsX := hFT.trans hTX
  have hF₀ : regsF <+: regs₀ := hFX.trans hX0
  have hCT : ChartValid regsF V (groupOf buyer) (tmplC hk f.res) := hS.parts.slot_valid _
  have hCS : ChartValid regsF V (groupOf buyer) (spareC hk f.res) := hS.parts.slot_valid _
  have hCTX := hCT.of_isPrefix hFX
  -- The targets of the pair are below the long clip.
  have hx : ∀ a, (a = fgIdxA s ∨ a = fgIdxB s) → evalReg regsT (tgtF f i a) ≤
      nval regsX V (tmplC hk f.res) buyer (fun i => (V (buyer i)).val (chartSet regsE st.bank)) i
        f.tm.posLong := fun a ha => by
    have hsl := nval_short_le_long hk hTP hCTX hu0 i
    have hok := hTP.short_ok i
    have hτf := tau_fixVar_lt hk
    have hτ := tau_nonneg k
    have h1 : nInvPow k 5001 ≤ nInvPow k 5000 := nInvPow_le_of_le hk1 (by norm_num)
    have h2 : 0 ≤ slotVar k := by
      unfold slotVar; have := nInvPow_nonneg k 5001; have := nInvPow_nonneg k 1001; linarith
    unfold fixVar at hτf
    have hc : ∀ d, d < 10 → evalReg regsT (f.res.costReg i (f.res.park (layIdx d, s))) ≤
        nInvPow k 5001 := fun d hd => by
      rw [evalReg_of_isPrefix hFT (hS.cost_lt _ _)]
      exact (cost_fg hS.vals hS.link hd i s).2.2
    rcases ha with rfl | rfl
    · rw [tgtF_fgA]; have := hc 0 (by norm_num); unfold costA; linarith
    · rw [tgtF_fgB]; have := hc 1 (by norm_num); unfold costB; linarith
  have hxA : evalReg regsT (tgtF f i (fgIdxA s)) = evalReg regsF (costA f.res i s) := by
    rw [tgtF_fgA]; exact evalReg_of_isPrefix hFT (hS.cost_lt _ _)
  have hxB : evalReg regsT (tgtF f i (fgIdxB s)) = evalReg regsF (costB f.res i s) := by
    rw [tgtF_fgB]; exact evalReg_of_isPrefix hFT (hS.cost_lt _ _)
  have hposA := ((hTP.mark i (fgIdxA s)).mono hCTX hX0).1
  have hposB := ((hTP.mark i (fgIdxB s)).mono hCTX hX0).1
  unfold fineIntervalM
  refine ProgSpec.bind_sub (cmpChartPosM_spec hposA.2.1 hposB.2.1) (Nat.zero_le _)
    (by unfold intervalOps; omega) fun ab regs₁ hp₁ ⟨hr₁, ht, hf⟩ => ?_
  subst regs₁
  have hlohi : ((if ab = true then fgIdxA s else fgIdxB s) = fgIdxA s ∧
      (if ab = true then fgIdxB s else fgIdxA s) = fgIdxB s ∧
      AtOrBefore regs₀ (f.tm.pos i (fgIdxA s)) (f.tm.pos i (fgIdxB s))) ∨
      ((if ab = true then fgIdxA s else fgIdxB s) = fgIdxB s ∧
      (if ab = true then fgIdxB s else fgIdxA s) = fgIdxA s ∧
      AtOrBefore regs₀ (f.tm.pos i (fgIdxB s)) (f.tm.pos i (fgIdxA s))) := by
    cases ab
    · right; exact ⟨rfl, rfl, (hf.mp rfl).atOrBefore⟩
    · left; exact ⟨rfl, rfl, ht.mp rfl⟩
  dsimp only
  rw [show (if ab = true then f.tm.pos i (fgIdxA s) else f.tm.pos i (fgIdxB s)) =
      f.tm.pos i (if ab = true then fgIdxA s else fgIdxB s) by split <;> rfl,
    show (if ab = true then f.tm.pos i (fgIdxB s) else f.tm.pos i (fgIdxA s)) =
      f.tm.pos i (if ab = true then fgIdxB s else fgIdxA s) by split <;> rfl]
  generalize (if ab = true then fgIdxA s else fgIdxB s) = iLo at hlohi ⊢
  generalize (if ab = true then fgIdxB s else fgIdxA s) = iHi at hlohi ⊢
  have hord : AtOrBefore regs₀ (f.tm.pos i iLo) (f.tm.pos i iHi) := by
    rcases hlohi with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;> exact h
  have hxlo : iLo = fgIdxA s ∨ iLo = fgIdxB s := by
    rcases hlohi with ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hxhi : iHi = fgIdxA s ∨ iHi = fgIdxB s := by
    rcases hlohi with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨hIV, hvI, hvrI⟩ := interval_vals hTP hCTX hX0 hu0 i hord (hx iLo hxlo) (hx iHi hxhi)
  have hvI0 : 0 ≤ evalReg regsT (tgtF f i iHi) - evalReg regsT (tgtF f i iLo) := by
    rw [← hvI]; exact div_nonneg ((V _).val_nonneg _) (hu0 i).le
  have hvIabs : evalReg regsT (tgtF f i iHi) - evalReg regsT (tgtF f i iLo) =
      |evalReg regsF (costA f.res i s) - evalReg regsF (costB f.res i s)| := by
    rcases hlohi with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · rw [hxA, hxB] at hvI0 ⊢; rw [abs_sub_comm, abs_of_nonneg hvI0]
    · rw [hxA, hxB] at hvI0 ⊢; rw [abs_of_nonneg hvI0]
  have hvrI0 : 0 ≤ evalReg regsX (f.tm.nom i iHi) - evalReg regsX (f.tm.nom i iLo) := by
    rw [← hvrI]; exact div_nonneg ((V _).val_nonneg _) (hu0 _).le
  have hvrIlt : evalReg regsX (f.tm.nom i iHi) - evalReg regsX (f.tm.nom i iLo) <
      Cases.q_stock k * evalReg regsF (f.res.bReg f.r) / (Cases.N_slots k : ℝ) ^ 6 := by
    rcases hlohi with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · rw [abs_sub_comm, abs_of_nonneg hvrI0] at hnd; exact hnd
    · rw [abs_of_nonneg hvrI0] at hnd; exact hnd
  have hnomlt : ∀ a, f.tm.nom i a < regs₀.length := fun a =>
    lt_length_of_isPrefix hX0 (hTP.nom_lt i a)
  have hcliplt : ∀ a, f.tm.clip i a < regs₀.length := fun a =>
    lt_length_of_isPrefix hX0 (hTP.clip_reg i a).1
  refine ProgSpec.bind_sub (emitSub_spec (hnomlt iHi) (hnomlt iLo)) (Nat.zero_le _)
    (by unfold intervalOps; omega) fun refR regs₂ hp₂ ⟨hrefl, hrefv⟩ => ?_
  refine ProgSpec.bind_sub (emitSub_spec (lt_length_of_isPrefix hp₂ (hcliplt iHi))
      (lt_length_of_isPrefix hp₂ (hcliplt iLo))) (Nat.zero_le _)
    (by unfold intervalOps; omega) fun valR regs₃ hp₃ ⟨hvall, hvalv⟩ => ?_
  have hp03 := hp₂.trans hp₃
  have hF₃ : regsF <+: regs₃ := hF₀.trans hp03
  have hCT₀ := hCT.of_isPrefix hF₀
  have hIV₃ : IntervalValid regs₃ (tmplC hk f.res) (f.tm.pos i iLo) (f.tm.pos i iHi) :=
    IntervalValid.mono hCT₀ hIV hp03
  have hset₃ : intervalSet regs₃ (tmplC hk f.res) (f.tm.pos i iLo) (f.tm.pos i iHi) =
      intervalSet regs₀ (tmplC hk f.res) (f.tm.pos i iLo) (f.tm.pos i iHi) :=
    intervalSet_of_isPrefix hCT₀ hIV hp03
  have href : RegHolds regs₃ refR ((V (buyer f.r)).val
      (intervalSet regs₃ (tmplC hk f.res) (f.tm.pos i iLo) (f.tm.pos i iHi)) /
        (V (buyer f.r)).val (chartSet regsE st.bank)) :=
    ⟨lt_length_of_isPrefix hp₃ hrefl, by
      rw [evalReg_of_isPrefix hp₃ hrefl, hrefv, hset₃, hvrI,
        evalReg_of_isPrefix hX0 (hTP.nom_lt i _), evalReg_of_isPrefix hX0 (hTP.nom_lt i _)]⟩
  have hval : RegHolds regs₃ valR ((V (buyer i)).val
      (intervalSet regs₃ (tmplC hk f.res) (f.tm.pos i iLo) (f.tm.pos i iHi)) /
        (V (buyer i)).val (chartSet regsE st.bank)) :=
    ⟨hvall, by
      rw [hvalv, hset₃, hvI, evalReg_of_isPrefix (hX0.trans hp₂) (hTP.clip_reg i _).1,
        evalReg_of_isPrefix (hX0.trans hp₂) (hTP.clip_reg i _).1, (hTP.clip_reg i _).2,
        (hTP.clip_reg i _).2, min_eq_left (hx iHi hxhi), min_eq_left (hx iLo hxlo)]⟩
  -- The interval fits in the spare.
  have hbr1 : evalReg regsF (f.res.bReg f.r) ≤ 1 := by
    have h1001 : F_cap k * invPow k 1000 = nInvPow k 1001 := by
      rw [stockF_eq k, invPow_eq_nInvPow, ← nInvPow_add]
    have h := hS.link.b_small f.r
    rw [h1001, hS.link.b_eq] at h
    have := nInvPow_le_of_le (k := k) hk1 (show 0 ≤ 1001 by norm_num)
    have h0 : nInvPow k 0 = 1 := by rw [nInvPow_def]; simp
    have := small_slot_room hk
    have := nInvPow_nonneg k 3006
    have := nInvPow_nonneg k 5001
    have h1 : nInvPow k 1 ≤ nInvPow k 0 := nInvPow_le_of_le hk1 (by norm_num)
    linarith
  have hfit : (V (buyer f.r)).val (intervalSet regs₃ (tmplC hk f.res) (f.tm.pos i iLo)
      (f.tm.pos i iHi)) ≤ (V (buyer f.r)).val (chartSet regs₃ (spareC hk f.res)) := by
    have hur := hu0 f.r
    have h1 : (V (buyer f.r)).val (intervalSet regs₃ (tmplC hk f.res) (f.tm.pos i iLo)
        (f.tm.pos i iHi)) / (V (buyer f.r)).val (chartSet regsE st.bank) <
        nInvPow k 3006 := by
      rw [hset₃, hvrI]
      refine hvrIlt.trans_le ?_
      rw [Cases.q_stock_eq, mul_div_right_comm, Cases.xp_div_Npow, xp_eq_nInvPow]
      have := nInvPow_nonneg k 3006
      nlinarith [hbpos f.r]
    have h2 : nInvPow k 1 - nInvPow k 5001 - 2 * nInvPow k 1001 ≤
        (V (buyer f.r)).val (chartSet regs₃ (spareC hk f.res)) /
          (V (buyer f.r)).val (chartSet regsE st.bank) := by
      rw [hCS.chartSet_of_isPrefix hF₃]; exact hS.vals.slot_lo (dslot f.res 0 (lab1 hk)) f.r
    have h3 := small_slot_room hk
    have h4 : (V (buyer f.r)).val (intervalSet regs₃ (tmplC hk f.res) (f.tm.pos i iLo)
        (f.tm.pos i iHi)) / (V (buyer f.r)).val (chartSet regsE st.bank) ≤
        (V (buyer f.r)).val (chartSet regs₃ (spareC hk f.res)) /
          (V (buyer f.r)).val (chartSet regsE st.bank) := by
      linarith
    exact (div_le_div_iff_of_pos_right hur).mp h4
  have hspl : (spareC hk f.res).length ≤ st.bank.length + 2 := hS.parts.slot_len _
  have html : (tmplC hk f.res).length ≤ st.bank.length + 2 := hS.parts.slot_len _
  have hspos : 0 < (V (buyer f.r)).val (chartSet regsF (spareC hk f.res)) := by
    have h2 := hS.vals.slot_lo (dslot f.res 0 (lab1 hk)) f.r
    have h3 := small_slot_room hk
    have h4 : 0 < nInvPow k 3006 := nInvPow_pos hk1 _
    have h5 : 0 < (V (buyer f.r)).val (chartSet regsF (spareC hk f.res)) /
        (V (buyer f.r)).val (chartSet regsE st.bank) := by
      show 0 < (V (buyer f.r)).val (chartSet regsF (f.res.slot (dslot f.res 0 (lab1 hk)))) / _
      linarith
    exact (div_pos_iff_of_pos_right (hu0 _)).mp h5
  have hneS : spareC hk f.res ≠ [] := chart_ne_nil_of_pos hspos
  refine ProgSpec.bind_sub (alignTemplateIntervalOnSpareM_spec (hCT.of_isPrefix hF₃)
      (hCS.of_isPrefix hF₃) hneS (fun j => mem_groupOf buyer j) (fun j => (hS.u_holds j).mono hF₃)
      hu0 hIV₃ href hval hfit true (m := st.bank.length + 2) ⟨html, hspl⟩)
    (by unfold intervalQ; omega) (by unfold intervalOps markStepOps; omega)
    fun ia regs₄ hp₄ hpost => ?_
  obtain ⟨hweq, hwok, hrsome, hreads⟩ := hpost
  have hp04 : regs₀ <+: regs₄ := hp03.trans hp₄
  have hF₄ : regsF <+: regs₄ := hF₃.trans hp₄
  have hvS : RegHolds regs₄ ia.spare.2 ((V (buyer i)).val (intervalSet regs₄ (spareC hk f.res)
      (startPos (spareC hk f.res)) ia.spare.1) / (V (buyer i)).val (chartSet regsE st.bank)) := by
    have := hwok.v₂_reg; rw [hweq] at this; exact this
  have hvalv₄ : evalReg regs₄ valR = |evalReg regsF (costA f.res i s) -
      evalReg regsF (costB f.res i s)| := by
    rw [evalReg_of_isPrefix hp₄ hvall, hval.2, hset₃, hvI, hvIabs]
  refine ProgSpec.bind_sub (emitSub_spec (lt_length_of_isPrefix hp₄ hvall) hvS.1) (Nat.zero_le _)
    (by unfold intervalOps markStepOps; omega) fun dR regs₅ hp₅ ⟨hdl, hdv⟩ => ?_
  have hz₅ : RegHolds regs₅ f.zeroR 0 := hF.zero.mono (hX0.trans (hp04.trans hp₅))
  refine ProgSpec.bind_sub (emitAbs_spec hdl hz₅.1 hz₅.2) (Nat.zero_le _)
    (by unfold intervalOps markStepOps; omega) fun dA regs₆ hp₆ ⟨hal, hav⟩ => ?_
  refine ProgSpec.bind_sub (emitConst_spec (invPowQ k 3000 / 2)) (Nat.zero_le _)
    (by unfold intervalOps markStepOps; omega) fun hq regs₇ hp₇ hqv => ?_
  have hbR₇ : f.res.bReg i < regs₇.length :=
    lt_length_of_isPrefix (hF₄.trans (hp₅.trans (hp₆.trans hp₇))) (hS.b_holds i).1
  refine ProgSpec.bind_sub (emitMul_spec hqv.1 hbR₇) (Nat.zero_le _)
    (by unfold intervalOps markStepOps; omega) fun hbq regs₈ hp₈ ⟨hbl, hbv⟩ => ?_
  refine ProgSpec.bind_sub (emitLe_spec hbl (lt_length_of_isPrefix (hp₇.trans hp₈) hal))
    (Nat.zero_le _) (by unfold intervalOps markStepOps; omega)
    fun isWit regs₉ hp₉ ⟨hr₉, hwt, hwf⟩ => ?_
  subst regs₉
  have hp48 : regs₄ <+: regs₈ := hp₅.trans (hp₆.trans (hp₇.trans hp₈))
  have hX8 : regsX <+: regs₈ := hX0.trans (hp04.trans hp48)
  -- The test values.
  have hqval : Cases.q_stock k = nInvPow k 3000 := by rw [Cases.q_stock_eq, xp_eq_nInvPow]
  have hdAv : evalReg regs₈ dA = abs (|evalReg regsF (costA f.res i s) -
      evalReg regsF (costB f.res i s)| - evalReg regs₄ ia.spare.2) := by
    rw [evalReg_of_isPrefix (hp₇.trans hp₈) hal, hav, hdv, hvalv₄]
  have hbqv : evalReg regs₈ hbq = nInvPow k 3000 / 2 * evalReg regsF (f.res.bReg i) := by
    rw [hbv, hqv.2, evalReg_of_isPrefix (hF₄.trans (hp₅.trans (hp₆.trans hp₇))) (hS.b_holds i).1]
    push_cast; rw [invPowQ_cast']
  have htq : Cases.t_fine k * evalReg regsF (f.res.bReg i) <
      nInvPow k 3000 / 2 * evalReg regsF (f.res.bReg i) := by
    refine mul_lt_mul_of_pos_right ?_ (hbpos i)
    rw [Cases.t_fine_eq]
    have h1 := Cases.mul_xp_le hk (c := 4) (by norm_num) (by norm_num) (show 3000 < 3056 by norm_num)
    have h2 := Cases.xp_pos hk1 3056
    simp only [xp_eq_nInvPow] at h1 h2 ⊢
    linarith
  refine (finePriceTailM_spec hk buyer tId hin hlab hElem hEF hS hF hX8 hcase hbpos
    (fun j => (hC2 j).mono (hp04.trans hp48)) (initPlacement k) none (fun _ h => by cases h)
    (marks := ∅) (Finset.empty_subset _) (fun _ _ _ _ e he => by simp at he)
    _ ?_ _ ?_ ?_).mono
    (by unfold intervalQ; omega) (by unfold intervalOps markStepOps; omega) fun _ _ _ h => h
  · intro j
    split_ifs with hc
    · obtain ⟨-, rfl⟩ := hc
      refine ⟨by simp, fun w hw => ?_⟩
      simp only [List.mem_singleton] at hw
      subst hw
      refine ⟨hwok.mono (hCT.of_isPrefix hF₄) (hCS.of_isPrefix hF₄) hp48, fun po => ?_⟩
      rw [hweq]; exact ⟨trivial, trivial, Or.inl ⟨_, _, rfl⟩, _, _, rfl⟩
    · exact ⟨by simp, fun w hw => by simp at hw⟩
  · intro sp hsp
    split_ifs at hsp with hw
    obtain ⟨zs, hzs, rfl⟩ := Option.map_eq_some_iff.mp hsp
    have hwf' := hwf.mp (by simpa using hw)
    rw [hdAv, hbqv] at hwf'
    obtain ⟨-, hz2⟩ := hreads zs hzs
    have hp2set : ia.wit.p₂ = .spare (startPos (spareC hk f.res)) ia.spare.1 := by rw [hweq]
    have hp1set : ia.wit.p₁ = .tmpl (f.tm.pos i iLo) (f.tm.pos i iHi) := by rw [hweq]
    have hIVs : IntervalValid regs₄ (spareC hk f.res) (startPos (spareC hk f.res)) ia.spare.1 := by
      have := hwok.p₂_valid; rw [hp2set] at this; exact this
    have hz2' : ∀ m, RegHolds regs₄ (zs.2 m) ((V (buyer m)).val (intervalSet regs₄ (spareC hk f.res)
        (startPos (spareC hk f.res)) ia.spare.1) / (V (buyer m)).val (chartSet regsE st.bank)) :=
      fun m => by have := hz2 m; rw [hp2set] at this; exact this
    have href2 : (V (buyer f.r)).val (intervalSet regs₄ (spareC hk f.res)
        (startPos (spareC hk f.res)) ia.spare.1) = (V (buyer f.r)).val
          (intervalSet regs₄ (tmplC hk f.res) (f.tm.pos i iLo) (f.tm.pos i iHi)) := by
      have := hwok.ref_eq; rw [hp2set, hp1set] at this; exact this
    have hset₄ : intervalSet regs₄ (tmplC hk f.res) (f.tm.pos i iLo) (f.tm.pos i iHi) =
        intervalSet regs₃ (tmplC hk f.res) (f.tm.pos i iLo) (f.tm.pos i iHi) :=
      intervalSet_of_isPrefix (hCT.of_isPrefix hF₃) hIV₃ hp₄
    have hvSeq : evalReg regs₄ (zs.2 i) = evalReg regs₄ ia.spare.2 := by
      rw [(hz2' i).2, hvS.2]
    refine SpareOK.mono' ⟨hIVs, hz2', i, Or.inl ?_⟩ hp48 (hCS.of_isPrefix hF₄)
      (fun j => lt_length_of_isPrefix hF₄ (hS.b_holds j).1)
    have hb4 : ∀ j, evalReg regs₄ (f.res.bReg j) = evalReg regsF (f.res.bReg j) := fun j =>
      evalReg_of_isPrefix hF₄ (hS.b_holds j).1
    rw [hb4, hb4]
    have hvrIv : (V (buyer f.r)).val (intervalSet regs₃ (tmplC hk f.res) (f.tm.pos i iLo)
        (f.tm.pos i iHi)) / (V (buyer f.r)).val (chartSet regsE st.bank) <
        Cases.q_stock k * evalReg regsF (f.res.bReg f.r) / (Cases.N_slots k : ℝ) ^ 6 := by
      rw [hset₃, hvrI]; exact hvrIlt
    obtain h | h := Cases.fine_template_interval_test hk (hbpos i) (hbpos f.r)
      (vS := evalReg regs₄ (zs.2 i)) (vrS := evalReg regs₄ (zs.2 f.r)) hwit hvrIv
      (by rw [(hz2' f.r).2, href2, hset₄]) (le_refl _)
    · exfalso
      rw [hvSeq, hqval] at h
      have := h.1
      linarith
    · exact ⟨h.2.2.1, h.2.2.2⟩
  · intro hnone
    right
    by_cases hw : isWit = true
    · refine ⟨i, ?_⟩
      have hwt' := hwt.mp hw
      rw [hdAv, hbqv] at hwt'
      have hdisc : (WitRec.toW regs₈ ia.wit).disc = abs (|evalReg regsF (costA f.res i s) -
          evalReg regsF (costB f.res i s)| - evalReg regs₄ ia.spare.2) := by
        rw [hweq]
        simp only [WitRec.toW, Currency.Witness.disc]
        rw [evalReg_of_isPrefix hp48 (lt_length_of_isPrefix hp₄ hvall), hvalv₄,
          evalReg_of_isPrefix hp48 hvS.1]
      simp only [hw, true_and, ↓reduceIte, List.map_cons, List.map_nil]
      calc Cases.t_fine k * evalReg regsF (f.res.bReg i) <
            nInvPow k 3000 / 2 * evalReg regsF (f.res.bReg i) := htq
        _ ≤ (WitRec.toW regs₈ ia.wit).disc := by rw [hdisc]; exact hwt'
        _ ≤ _ := Currency.le_discCap (List.mem_singleton_self _)
    · exfalso
      simp only [hw, Bool.false_eq_true, ↓reduceIte] at hnone
      obtain ⟨zs, hzs⟩ := Option.isSome_iff_exists.mp (hrsome rfl)
      rw [hzs] at hnone; cases hnone

end FineInterval

/-! ## The fine case: the nominal placement -/

section FineNominal

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The operations of the nominal placement. -/
def nominalOps (k L : ℕ) : ℕ :=
  k * (k * 1) + k * (k * 1) + k * (k * 1) + 1 + 1 + Section3.C_manyPairs * (k + 1) ^ 7 +
    fineTailOps k L

/-- `H = N⁻³⁰²⁰ b_r ≤ g / (128 k³)` for `g = N⁻³⁰⁰⁶ b_r`. -/
lemma nominal_H_le (hk : 2 ≤ k) {b : ℝ} (hb : 0 ≤ b) :
    nInvPow k 3020 * b ≤ nInvPow k 3006 * b / (128 * (k : ℝ) ^ 3) := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h1 : (k : ℝ) ^ 3 * Cases.xp k (3017 + 3) ≤ Cases.xp k 3017 := Cases.kpow_mul_xp_le hk1 3 3017
  have h2 : 128 * Cases.xp k 3017 ≤ Cases.xp k 3006 :=
    Cases.mul_xp_le hk (by norm_num) (by norm_num) (by norm_num)
  have e : (3017 + 3 : ℕ) = 3020 := rfl
  rw [e] at h1
  rw [← xp_eq_nInvPow, ← xp_eq_nInvPow, le_div_iff₀ (by positivity)]
  have h3 : 128 * (k : ℝ) ^ 3 * Cases.xp k 3020 ≤ Cases.xp k 3006 := by nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The nominal placement** (lines 754–757): Proposition 2 on the nominal table, with
`g = q b_r / N⁶` and marks at `H = q b_r / N²⁰`. -/
theorem fineNominalM_spec (hk : 2 ≤ k) (hkn : k ≤ n) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ)
    (ht_inj : Function.Injective tId) (ht_range : ∀ ℓ, 1 ≤ tId ℓ ∧ tId ℓ ≤ n)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regsE : List ℝ}
    (hin : EntryOK regsE V buyer st TR) (hlab : EntryLab regsE V buyer st lab) (hElem : Section3.IsElementary k st.G)
    {f : Front n k} {D : StockData k}
    {regsF regsX regs₀ : List ℝ} (hEF : regsE <+: regsF) (hS : StockOK regsE V buyer st f.res D regsF)
    (hF : FrontOK hk regsF V buyer st (bankTable regsE V buyer st)
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) f.res f regsX)
    (hX0 : regsX <+: regs₀) (hcase : f.res.caseTag = .fine)
    (hbpos : ∀ i, 0 < evalReg regsF (f.res.bReg i)) {C2 : Fin k → Reg}
    (hC2 : ∀ i, RegHolds regs₀ (C2 i)
      (cmaxVal regsF V buyer (fun i => (V (buyer i)).val (chartSet regsE st.bank))
        (bankTable regsE V buyer st) f.res (decide (f.res.caseTag = .comparable)) st.G st.M i +
        2 * nInvPow k 1))
    (hpass : ∀ s, ∃ i, nInvPow k 3006 * evalReg regsF (f.res.bReg f.r) ≤
      |evalReg regsX (f.tm.nom i (fgIdxA s)) - evalReg regsX (f.tm.nom i (fgIdxB s))|) :
    ProgSpec (fineNominalM hk buyer tId st lab TR f C2) V regs₀ (fineTailQ k)
      (nominalOps k st.bank.length) (PreOutcome.Post hk regsE V buyer tId st lab) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨regsT, hFT, hTX, -, hTP⟩ := hF.tmpl
  have hFX : regsF <+: regsX := hFT.trans hTX
  have hF₀ : regsF <+: regs₀ := hFX.trans hX0
  have hz₀ : RegHolds regs₀ f.zeroR 0 := hF.zero.mono hX0
  have hnomlt : ∀ i a, f.tm.nom i a < regs₀.length := fun i a =>
    lt_length_of_isPrefix hX0 (hTP.nom_lt i a)
  have hnomv : ∀ regs', regsX <+: regs' → ∀ i a,
      evalReg regs' (f.tm.nom i a) = evalReg regsX (f.tm.nom i a) := fun _ hp i a =>
    evalReg_of_isPrefix hp (hTP.nom_lt i a)
  have hbR : ∀ i, f.res.bReg i < regsF.length := fun i => (hS.b_holds i).1
  have hnegspec : ∀ (a : Fin k → Fin k → Fin (3 * k)),
      ∀ i ℓ regsC, regs₀ <+: regsC → ProgSpec (emitSub f.zeroR (f.tm.nom i (a i ℓ))) V regsC 0 1
        fun r regs' => RegHolds regs' r (-evalReg regsX (f.tm.nom i (a i ℓ))) := by
    intro a i ℓ regsC hpC
    refine (emitSub_spec (lt_length_of_isPrefix hpC hz₀.1)
      (lt_length_of_isPrefix hpC (hnomlt i _))).weaken fun r regs' _ hr => ⟨hr.1, ?_⟩
    rw [hr.2, evalReg_of_isPrefix hpC hz₀.1, hz₀.2, hnomv regsC (hX0.trans hpC)]; ring
  unfold fineNominalM
  refine ProgSpec.bind_sub (tab2_spec (c := 1)
      (val := fun i ℓ => -evalReg regsX (f.tm.nom i (bgIdx ℓ)))
      fun i ℓ regsC hpC => hnegspec (fun _ ℓ => bgIdx ℓ) i ℓ regsC hpC) (Nat.zero_le _)
    (by unfold nominalOps; omega) fun bgN regs₁ hp₁ hbg => ?_
  refine ProgSpec.bind_sub (tab2_spec (c := 1)
      (val := fun s i => -evalReg regsX (f.tm.nom i (fgIdxA s)))
      fun s i regsC hpC => hnegspec (fun _ _ => fgIdxA s) i i regsC (hp₁.trans hpC)) (Nat.zero_le _)
    (by unfold nominalOps; omega) fun AN regs₂ hp₂ hAN => ?_
  refine ProgSpec.bind_sub (tab2_spec (c := 1)
      (val := fun s i => -evalReg regsX (f.tm.nom i (fgIdxB s)))
      fun s i regsC hpC => hnegspec (fun _ _ => fgIdxB s) i i regsC ((hp₁.trans hp₂).trans hpC))
    (Nat.zero_le _) (by unfold nominalOps; omega) fun BN regs₃ hp₃ hBN => ?_
  refine ProgSpec.bind_sub (emitConst_spec (invPowQ k 3020)) (Nat.zero_le _)
    (by unfold nominalOps; omega) fun HQ regs₄ hp₄ hHQ => ?_
  have hp04 : regs₀ <+: regs₄ := hp₁.trans (hp₂.trans (hp₃.trans hp₄))
  refine ProgSpec.bind_sub (emitMul_spec hHQ.1 (lt_length_of_isPrefix (hF₀.trans hp04) (hbR f.r)))
    (Nat.zero_le _) (by unfold nominalOps; omega) fun HR regs₅ hp₅ ⟨hHl, hHv⟩ => ?_
  have hp05 : regs₀ <+: regs₅ := hp04.trans hp₅
  have hHval : evalReg regs₅ HR = nInvPow k 3020 * evalReg regsF (f.res.bReg f.r) := by
    rw [hHv, hHQ.2, invPowQ_cast', evalReg_of_isPrefix (hF₀.trans hp04) (hbR f.r)]
  have hbg5 : ∀ i ℓ, evalReg regs₅ (bgN i ℓ) = -evalReg regsX (f.tm.nom i (bgIdx ℓ)) := fun i ℓ =>
    ((hbg i ℓ).mono (hp₂.trans (hp₃.trans (hp₄.trans hp₅)))).2
  have hA5 : ∀ s i, evalReg regs₅ (AN s i) = -evalReg regsX (f.tm.nom i (fgIdxA s)) := fun s i =>
    ((hAN s i).mono (hp₃.trans (hp₄.trans hp₅))).2
  have hB5 : ∀ s i, evalReg regs₅ (BN s i) = -evalReg regsX (f.tm.nom i (fgIdxB s)) := fun s i =>
    ((hBN s i).mono (hp₄.trans hp₅)).2
  -- Both weak signs of every pair, by the zero columns and the monotone template.
  have hsign : ∀ s, (∃ j, 0 ≤ evalReg regsX (f.tm.nom j (fgIdxB s)) -
      evalReg regsX (f.tm.nom j (fgIdxA s))) ∧ (∃ j, evalReg regsX (f.tm.nom j (fgIdxB s)) -
      evalReg regsX (f.tm.nom j (fgIdxA s)) ≤ 0) := fun s => by
    have hxA : ∀ j, evalReg regsT (tgtF f j (fgIdxA s)) = evalReg regsF (costA f.res j s) :=
      fun j => by rw [tgtF_fgA]; exact evalReg_of_isPrefix hFT (hS.cost_lt _ _)
    have hxB : ∀ j, evalReg regsT (tgtF f j (fgIdxB s)) = evalReg regsF (costB f.res j s) :=
      fun j => by rw [tgtF_fgB]; exact evalReg_of_isPrefix hFT (hS.cost_lt _ _)
    obtain ⟨jA, hjA⟩ := hS.link.col_zero (f.res.park (layIdx 0, s))
    obtain ⟨jB, hjB⟩ := hS.link.col_zero (f.res.park (layIdx 1, s))
    refine ⟨⟨jA, ?_⟩, ⟨jB, ?_⟩⟩
    · have h := hTP.mono jA (fgIdxA s) (fgIdxB s) (by
        rw [hxA, hxB]; unfold costA costB; rw [hjA]; exact hS.cost_nonneg _ _)
      linarith
    · have h := hTP.mono jB (fgIdxB s) (fgIdxA s) (by
        rw [hxA, hxB]; unfold costA costB; rw [hjB]; exact hS.cost_nonneg _ _)
      linarith
  have hbr := hbpos f.r
  have hg : 0 < nInvPow k 3006 * evalReg regsF (f.res.bReg f.r) :=
    mul_pos (nInvPow_pos hk1 _) hbr
  have hz : ∀ s, ∃ i₁ i₂, nInvPow k 3006 * evalReg regsF (f.res.bReg f.r) ≤
      (evalReg regs₅ (AN s i₁) - evalReg regs₅ (BN s i₁)) -
        (evalReg regs₅ (AN s i₂) - evalReg regs₅ (BN s i₂)) := fun s => by
    obtain ⟨w, hw⟩ := hpass s
    obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := hsign s
    simp only [hA5, hB5]
    rcases le_or_gt 0 (evalReg regsX (f.tm.nom w (fgIdxB s)) -
        evalReg regsX (f.tm.nom w (fgIdxA s))) with h | h
    · refine ⟨w, j', ?_⟩
      rw [abs_sub_comm, abs_of_nonneg h] at hw
      linarith
    · refine ⟨j, w, ?_⟩
      rw [abs_of_pos (by linarith)] at hw
      linarith
  have hu : 0 < evalReg regs₅ HR := by rw [hHval]; exact mul_pos (nInvPow_pos hk1 _) hbr
  have hug : evalReg regs₅ HR ≤ nInvPow k 3006 * evalReg regsF (f.res.bReg f.r) /
      (128 * (k : ℝ) ^ 3) := by
    rw [hHval]; exact nominal_H_le hk hbr.le
  refine ProgSpec.bind_sub (Section3.findManyPairsPlacementM_spec' (V := V) hk hkn ht_inj ht_range
      hElem hHl (fun i ℓ => ((hbg i ℓ).mono (hp₂.trans (hp₃.trans (hp₄.trans hp₅)))).1)
      (fun s i => ((hAN s i).mono (hp₃.trans (hp₄.trans hp₅))).1)
      (fun s i => ((hBN s i).mono (hp₄.trans hp₅)).1) hg hz hu hug) (Nat.zero_le _)
    (by unfold nominalOps; omega) fun sr regs₆ hp₆ ⟨P, out, hsr, _, hTS⟩ => ?_
  subst hsr
  have hp06 : regs₀ <+: regs₆ := hp05.trans hp₆
  have hX6 : regsX <+: regs₆ := hX0.trans hp06
  have hTeq : ∀ i ℓ, Section3.Trials.pairTable (fun i ℓ => evalReg regs₅ (bgN i ℓ))
      (fun s i => evalReg regs₅ (AN s i)) (fun s i => evalReg regs₅ (BN s i)) P i ℓ =
      -((termsP P i ℓ).map fun a => evalReg regs₆ (f.tm.nom i a)).sum := fun i ℓ => by
    rw [Section3.pairTable_eq]
    simp only [termsP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbg5, hA5, hB5,
      hnomv regs₆ hX6]
    split_ifs <;> ring
  have hTNo : ∀ TNR, some out.table = some TNR → ∀ i ℓ, RegHolds regs₆ (TNR i ℓ)
      (-((termsP P i ℓ).map fun a => evalReg regs₆ (f.tm.nom i a)).sum) := fun TNR h i ℓ => by
    obtain rfl := Option.some.inj h
    exact ⟨(hTS.post.table i ℓ).1, by rw [(hTS.post.table i ℓ).2, hTeq]⟩
  have hopen : ∃ M₀ : Equiv.Perm (Fin k), ∀ i, (i, M₀ i) ∈ st.G := ⟨st.M, hin.M_open⟩
  have hTT : (fun i ℓ => -((termsP P i ℓ).map fun a => evalReg regs₆ (f.tm.nom i a)).sum) =
      Section3.Trials.pairTable (fun i ℓ => evalReg regs₅ (bgN i ℓ))
        (fun s i => evalReg regs₅ (AN s i)) (fun s i => evalReg regs₅ (BN s i)) P :=
    funext fun i => funext fun ℓ => (hTeq i ℓ).symm
  have hcred : ∀ j, evalReg regs₆ (out.pReg j) = Section3.trialCredits st.G
      (Section3.Trials.pairTable (fun i ℓ => evalReg regs₅ (bgN i ℓ))
        (fun s i => evalReg regs₅ (AN s i)) (fun s i => evalReg regs₅ (BN s i)) P) j :=
    fun j => (hTS.post.credits j).2
  have hmarkH : ∀ (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) (s' : Fin k → Fin k → ℝ),
      Section1.MatchingCreditsFacts (Section3.openRel st.G)
        (fun i ℓ => -((termsP P i ℓ).map fun a => evalReg regs₆ (f.tm.nom i a)).sum) M p s' →
      ∀ e ∈ out.marks, nInvPow k 3020 * evalReg regsF (f.res.bReg f.r) ≤
        Section1.supportedSlack
          (fun i ℓ => -((termsP P i ℓ).map fun a => evalReg regs₆ (f.tm.nom i a)).sum) M p e.1 e.2 := by
    intro M p s' hf e he
    rw [hTT] at hf ⊢
    have hfT := Section1.MatchingCreditsFacts.of_isMax (Section3.trialMatching_isMax hopen
      (Section3.Trials.pairTable (fun i ℓ => evalReg regs₅ (bgN i ℓ))
        (fun s i => evalReg regs₅ (AN s i)) (fun s i => evalReg regs₅ (BN s i)) P))
      (fun _ => rfl) (fun _ _ => rfl)
    obtain ⟨hpeq, hut⟩ := credits_unique hf hfT
    have h := hTS.marks_slack e he
    rw [← hHval]
    unfold Section1.supportedSlack at h ⊢
    simp only [hcred, hTS.post.matching_eq] at h
    rw [hut e.1, hpeq]
    exact h
  have hmne : out.marks.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h := hTS.succeeds
    rw [h0, Finset.sdiff_empty] at h
    have := Section3.Z_val_pos n tId st.G
    linarith
  refine (finePriceTailM_spec hk buyer tId hin hlab hElem hEF hS hF hX6 hcase hbpos
    (fun j => (hC2 j).mono hp06) P (some out.table) hTNo hTS.marks_subset hmarkH
    _ ?_ _ ?_ ?_).mono (by omega) (by unfold nominalOps; omega) fun _ _ _ h => h
  · intro j; exact ⟨by simp, fun w hw => by simp at hw⟩
  · intro sp h; cases h
  · intro _; exact Or.inl ⟨hmne, hTS.succeeds⟩

end FineNominal

/-! ## The fine case: a buyer null on `B` -/

section FineNull

variable {k : ℕ} {V : Fin n → CakeValuation}

lemma nInvPow3054_le_tau (hk : 2 ≤ k) : nInvPow k 3054 ≤ Section4.tau k / 2 :=
  (nInvPow_le_of_le (by omega) (by norm_num)).trans (nInvPow520_le_tau hk)

/-- The queries of the fine case with a null buyer. -/
def fineNullQ (k : ℕ) : ℕ := priceRowsQ k + (capCheckQ k + 2 * k + 0)

/-- The operations of the fine case with a null buyer. -/
def fineNullOps (k L : ℕ) : ℕ := priceRowsOps k L + (capTailOps k L + 0 + (k + 3))

set_option maxHeartbeats 1000000 in
/-- **Fine stock with a buyer null on `B`** (lines 741–744). -/
theorem fineNullM_spec (hk : 2 ≤ k) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regsE : List ℝ}
    (hin : EntryOK regsE V buyer st TR) (hlab : EntryLab regsE V buyer st lab)
    (hElem : Section3.IsElementary k st.G) {f : Front n k} {D : StockData k}
    {regsF regsX regs₀ : List ℝ} (hEF : regsE <+: regsF) (hS : StockOK regsE V buyer st f.res D regsF)
    (hF : FrontOK hk regsF V buyer st (bankTable regsE V buyer st)
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) f.res f regsX)
    (hX0 : regsX <+: regs₀) (hcase : f.res.caseTag = .fine) {C2 : Fin k → Reg}
    (hC2 : ∀ i, RegHolds regs₀ (C2 i)
      (cmaxVal regsF V buyer (fun i => (V (buyer i)).val (chartSet regsE st.bank))
        (bankTable regsE V buyer st) f.res (decide (f.res.caseTag = .comparable)) st.G st.M i +
        2 * nInvPow k 1))
    {bPos : Fin k → Bool} (hbPos : ∀ i, bPos i = true ↔ 0 < evalReg regsF (f.res.bReg i))
    (hsome : ∃ i, bPos i = true) (hnot : ¬ (List.finRange k).all bPos = true) :
    ProgSpec (priceRowsM hk buyer st f (termsP (initPlacement k)) C2 none ∅ (thQ k .fine)
        (invPowQ k 3050) >>= fun pr =>
      if anyFailed pr.2.2 then
        capTailM hk buyer st lab TR f pr.1 (some (initPlacement k))
          (fun i => rowWits f.r i (pr.2.2 i).2) fun _ => pure (.terminalDone (entryC lab st))
      else nullSepM st lab f pr.1 (some (initPlacement k)) bPos) V regs₀ (fineNullQ k)
      (fineNullOps k st.bank.length) (PreOutcome.Post hk regsE V buyer tId st lab) := by
  set u : Fin k → ℝ := fun i => (V (buyer i)).val (chartSet regsE st.bank) with hudef
  have hu0 : ∀ i, 0 < u i := hin.U_pos
  have hk1 : 1 ≤ k := by omega
  obtain ⟨regsT, hFT, hTX, -, -⟩ := hF.tmpl
  have hFX : regsF <+: regsX := hFT.trans hTX
  have hF₀ : regsF <+: regs₀ := hFX.trans hX0
  have hfg2 : fgLOf f.res = 2 := fgLOf_of_ne_identical hS.link (by rw [hcase]; decide)
  have hP : (some (initPlacement k)).isSome → fgLOf f.res = 2 := fun _ => hfg2
  have hbR : ∀ i, f.res.bReg i < regsF.length := fun i => (hS.b_holds i).1
  refine ProgSpec.bind_sub (priceRowsM_spec hk buyer hin hS hF hX0 (termsP (initPlacement k))
      (fun i ℓ => by simp [termsP]) C2 (fun i => (hC2 i).1) none (fun _ h => by cases h)
      (fine_hsmallP hk hin hS hF hX0 hcase _) (some (initPlacement k)) hP
      (fine_hbaseP hk hS hF hX0 hcase _ hC2) ∅ (thQ k .fine) (invPowQ k 3050))
    (by unfold fineNullQ; omega) (by unfold fineNullOps; omega) fun out regs₁ hp₁ hpr => ?_
  obtain ⟨regsP, regsQ, regsR, hp0P, hPQ, hQR, hR1, ⟨c, base, hPP⟩, hpaid, -, thR, hthR, hrows⟩ := hpr
  have hXR : regsX <+: regsR := hX0.trans (hp0P.trans (hPQ.trans hQR))
  have hFR : regsF <+: regsR := hFX.trans hXR
  have hSR := hS.mono hFR
  have hS₁ := hSR.mono hR1
  have hpcR : PayCuts regsR V (groupOf buyer) f.res out.1 :=
    PayCuts.mono (PaymentsPost.payCuts hPP fun j => (hS.mono (hF₀.trans hp0P)).parts.slot_valid _)
      hQR fun j => (hS.mono (hF₀.trans (hp0P.trans hPQ))).parts.slot_valid _
  have hpc₁ := PayCuts.mono hpcR hR1 fun j => hSR.parts.slot_valid _
  have hbv₁ : ∀ i, evalReg regs₁ (f.res.bReg i) =
      (V (buyer i)).val (chartSet regs₁ f.res.bChart) / u i := fun i => (hS₁.b_holds i).2
  have hb1F : ∀ i, evalReg regs₁ (f.res.bReg i) = evalReg regsF (f.res.bReg i) := fun i =>
    evalReg_of_isPrefix (hFR.trans hR1) (hbR i)
  have hbn : ∀ i, 0 ≤ evalReg regs₁ (f.res.bReg i) := fun i => by
    rw [hbv₁]; exact div_nonneg ((V _).val_nonneg _) (hu0 i).le
  have h3054 := nInvPow_nonneg k 3054
  have hthv : ∀ i, evalReg regsR (thR i) = nInvPow k 3054 * evalReg regs₁ (f.res.bReg i) :=
    fun i => by rw [(hthR i).2, thQ_cast, hb1F, evalReg_of_isPrefix hF₀ (hbR i)]
  have hgapQ : ∀ i j, RegHolds regsQ (out.1.gapR i j)
      (evalReg regsQ (out.1.paidR i (out.1.M i)) - evalReg regsQ (out.1.paidR i j)) :=
    fun i j => hPP.gap_reg i j
  have hMopen : ∀ i, (i, out.1.M i) ∈ st.G := fun i =>
    Section3.openRel_eq_true.mp (hPP.facts.isOpen i)
  have hrow := fun i => row_nomarks (hu0 i) (hrows i)
  have hpaidR : ∀ i j, out.1.paidR i j < regsR.length := fun i j =>
    lt_length_of_isPrefix hQR (hPP.paid_reg i j).1
  have hpaid₁ : ∀ i j, (i, j) ∈ st.G → evalReg regs₁ (out.1.paidR i j) =
      bankTable regsE V buyer st i j + (V (buyer i)).val (chartSet regs₁
        (labelC f.res (d0C f.res) out.1 (some (initPlacement k)) j)) / u i := fun i j hij =>
    paid_mono hk hSR hpcR _ hP hR1 (hpaidR i j) (hpaid i j hij)
  have hpaidQ : (fun i j => evalReg regs₁ (out.1.paidR i j)) =
      (fun i j => evalReg regsQ (out.1.paidR i j)) := by
    funext i j
    rw [evalReg_of_isPrefix (hQR.trans hR1) (hPP.paid_reg i j).1]
  have hbonus : ∀ i j, 0 ≤ (if (i, j) ∈ (∅ : Finset (Fin k × Fin k)) then
      evalReg regsR out.2.1 * evalReg regsR (f.res.bReg i) else 0) := fun i j => by simp
  have hev : ∀ i j, edgeVal regsR ∅ out.2.1 f.res.bReg out.1.gapR i j =
      -evalReg regsR (out.1.gapR i j) := fun i j => by simp [edgeVal]
  have hgv : ∀ i j, evalReg regsR (out.1.gapR i j) =
      evalReg regs₁ (out.1.paidR i (out.1.M i)) - evalReg regs₁ (out.1.paidR i j) := fun i j => by
    rw [evalReg_of_isPrefix hQR (hgapQ i j).1, (hgapQ i j).2,
      evalReg_of_isPrefix (hQR.trans hR1) (hPP.paid_reg i _).1,
      evalReg_of_isPrefix (hQR.trans hR1) (hPP.paid_reg i j).1]
  have hN : 0 < 8 * (Currency.N_slots k : ℝ) := by
    have : (0 : ℝ) < Currency.N_slots k := by unfold Currency.N_slots; positivity
    positivity
  have hsfle : ∀ i, ∃ jm, Section1.shortfall (fun i j => (i, j) ∈ st.G)
      (fun i j => evalReg regs₁ (out.1.paidR i j)) out.1.M i ≤ -evalReg regsR (out.1.gapR i jm) ∧
      (∀ j, (i, j) ∈ st.G → evalReg regs₁ (out.1.paidR i j) -
        evalReg regs₁ (out.1.paidR i (out.1.M i)) ≤ -evalReg regsR (out.1.gapR i jm)) ∧
      ((out.2.2 i).2 = none →
        -evalReg regsR (out.1.gapR i jm) ≤ nInvPow k 3054 * evalReg regs₁ (f.res.bReg i)) ∧
      ((out.2.2 i).2.isSome →
        nInvPow k 3054 * evalReg regs₁ (f.res.bReg i) < -evalReg regsR (out.1.gapR i jm) ∧
        -evalReg regsR (out.1.gapR i jm) / (8 * (Currency.N_slots k : ℝ)) ≤
          Currency.discCap ((rowWits f.r i (out.2.2 i).2).map (WitRec.toW regs₁))) := by
    intro i
    obtain ⟨jm, hjm, hmax, hnone, hsome⟩ := hrow i
    refine ⟨jm, ?_, fun j hj => ?_, fun h => (hthv i) ▸ hnone h, fun h => ?_⟩
    · rw [hpaidQ, ← hev]
      exact sf_le_edgeVal hQR (hgapQ i) (hbonus i) (hMopen i) fun j hj => by
        rw [hev, hev]; exact hmax j hj
    · have := hmax j hj
      rw [hgv] at this
      linarith
    · obtain ⟨h1, h2⟩ := hsome h
      rw [hthv i] at h1
      have : 0 ≤ nInvPow k 3054 * evalReg regs₁ (f.res.bReg i) := mul_nonneg h3054 (hbn i)
      exact ⟨h1, h2 (by linarith)⟩
  have hCTR : ChartValid regsR V (groupOf buyer) (tmplC hk f.res) := hSR.parts.slot_valid _
  have hCSR : ChartValid regsR V (groupOf buyer) (spareC hk f.res) := hSR.parts.slot_valid _
  have hW := fun i => rowWits_ok (hrows i) hCTR hCSR
  have hNC : (Cases.N_slots k : ℝ) = Currency.N_slots k := rfl
  have hNF : (Finance.N_slots k : ℝ) = Currency.N_slots k := rfl
  have ha4 : Cases.a_fine k * (1 : ℝ) / (Cases.N_slots k : ℝ) ^ 4 = nInvPow k 3054 := by
    rw [mul_one, Cases.a_fine_eq, Cases.xp_div_Npow, xp_eq_nInvPow]
  refine ProgSpec.ite' (fun hfail => ?_) (fun hfail => ?_)
  · -- Some row fails: finance.
    obtain ⟨i₁, -, hi₁⟩ := List.any_eq_true.mp hfail
    refine (capTailM_spec hk buyer tId hin hlab hElem (D := D) (qc := 0) (opc := 0)
      (hEF.trans (hF₀.trans hp0P)) (hS.mono (hF₀.trans hp0P)) hPP (hQR.trans hR1) _ hP
      (fun h => by cases h) hpaid₁ _
      (fun i w hw => (hW i).2 w hw) (fun i => (hW i).1.trans (by norm_num)) ?_ ?_).mono
      (by unfold fineNullQ; omega) (by unfold fineNullOps; omega) fun _ _ _ h => h
    · intro Dv hDv hmark
      rw [hcase, tQ_fine, eOf_fine, sigma_fine_eq]
      have hD0 : ∀ i, 0 ≤ Dv i := fun i => (Currency.discCap_nonneg _).trans (hDv i)
      have hη0 : 0 ≤ Cases.eta0_stock k := by
        rw [Cases.eta0_stock_eq]; exact (Cases.xp_pos hk1 _).le
      refine finHyp_of hk (Cases.fine_params hk) hη0
        (fun i => div_nonneg ((V _).val_nonneg _) (hu0 i).le) hD0
        (by rw [← tQ_fine, ← hcase]; exact hmark) (fun i => ?_) (fun i hDi hbi => ?_)
      · obtain ⟨jm, hsf, -, hnone, hsome⟩ := hsfle i
        rw [a_fine_nInvPow, ← hbv₁, hNF]
        have h16 : (0 : ℝ) ≤ 16 * (Currency.N_slots k : ℝ) := by positivity
        have hND : 0 ≤ 16 * (Currency.N_slots k : ℝ) * Dv i := mul_nonneg h16 (hD0 i)
        have hab : nInvPow k 3054 * evalReg regs₁ (f.res.bReg i) ≤
            2 * nInvPow k 3050 * evalReg regs₁ (f.res.bReg i) := by
          have h1 : nInvPow k 3054 ≤ nInvPow k 3050 := nInvPow_le_of_le hk1 (by norm_num)
          have h2 := nInvPow_nonneg k 3050
          have h3 := hbn i
          nlinarith
        have hab0 : 0 ≤ 2 * nInvPow k 3050 * evalReg regs₁ (f.res.bReg i) :=
          mul_nonneg (mul_nonneg (by norm_num) (nInvPow_nonneg _ _)) (hbn i)
        rcases hrs : (out.2.2 i).2 with _ | x
        · have := hnone hrs
          linarith
        · obtain ⟨hlt, hdisc⟩ := hsome (by rw [hrs]; rfl)
          have h1 := hdisc.trans (hDv i)
          rw [div_le_iff₀ hN] at h1
          have h2 : Dv i * (8 * (Currency.N_slots k : ℝ)) ≤ 16 * (Currency.N_slots k : ℝ) * Dv i := by
            have := hD0 i
            have : (0 : ℝ) ≤ Currency.N_slots k := Nat.cast_nonneg _
            nlinarith
          linarith
      · obtain ⟨jm, hsf, -, hnone, hsome⟩ := hsfle i
        have hsf0 := Section1.shortfall_nonneg (G := fun i j => (i, j) ∈ st.G)
          (T := fun i j => evalReg regs₁ (out.1.paidR i j)) hMopen i
        have hbi' : evalReg regs₁ (f.res.bReg i) = 0 := by rw [hbv₁]; exact hbi
        rcases hrs : (out.2.2 i).2 with _ | x
        · have h1 := hnone hrs
          rw [hbi', mul_zero] at h1
          exact le_antisymm (hsf.trans h1) hsf0
        · exfalso
          obtain ⟨hlt, hdisc⟩ := hsome (by rw [hrs]; rfl)
          have h1 := hdisc.trans (hDv i)
          rw [hDi] at h1
          rw [hbi', mul_zero] at hlt
          have : 0 < -evalReg regsR (out.1.gapR i jm) / (8 * (Currency.N_slots k : ℝ)) :=
            div_pos hlt hN
          linarith
    · intro cap regsK regs' hpK hpK' hcap hD
      exfalso
      obtain ⟨jm, -, -, -, hsome⟩ := hsfle i₁
      obtain ⟨hlt, hdisc⟩ := hsome hi₁
      have hDreg := (hcap.D_reg i₁).mono hpK'
      have h1 := hD i₁
      rw [hDreg.2, ← hbv₁, hcase, tQ_fine] at h1
      have hmap : (rowWits f.r i₁ (out.2.2 i₁).2).map (WitRec.toW regsK) =
          (rowWits f.r i₁ (out.2.2 i₁).2).map (WitRec.toW regs₁) :=
        List.map_congr_left fun w hw => WitOK.toW_of_isPrefix ((hW i₁).2 w hw).1 hpK
      have h2 : Currency.discCap ((rowWits f.r i₁ (out.2.2 i₁).2).map (WitRec.toW regsK)) ≤
          Currency.discCap ((rowWits f.r i₁ (out.2.2 i₁).2 ++ [cap.newWit i₁]).map
            (WitRec.toW regsK)) := by
        rw [List.map_append]; exact discCap_le_append _ _
      rw [hmap] at h2
      have hfl : Cases.a_fine k * evalReg regs₁ (f.res.bReg i₁) / (Cases.N_slots k : ℝ) ^ 4 <
          -evalReg regsR (out.1.gapR i₁ jm) := by
        rw [mul_div_right_comm, Cases.a_fine_eq, Cases.xp_div_Npow, xp_eq_nInvPow]; exact hlt
      obtain ⟨-, -, -, h3, -⟩ := Cases.fine_null_row hk (hbn i₁) hfl rfl (le_refl (0 : ℝ))
        (vE := 0) (g := evalReg regsR (out.1.gapR i₁ jm))
        (D := Currency.discCap ((rowWits f.r i₁ (out.2.2 i₁).2).map (WitRec.toW regs₁)))
        fun _ => by rw [hNC, zero_sub]; exact hdisc
      linarith
  · -- Every row passes: separate the null buyers.
    have hnone : ∀ i, (out.2.2 i).2 = none := fun i => by
      by_contra h
      exact hfail (List.any_eq_true.mpr ⟨i, List.mem_finRange i, Option.isSome_iff_ne_none.mpr h⟩)
    have hz₁ : RegHolds regs₁ f.zeroR 0 := hF.zero.mono (hXR.trans hR1)
    have hEr₁ : regsE <+: regs₁ := hEF.trans (hFR.trans hR1)
    have hbPos₁ : ∀ i, bPos i = true ↔ 0 < evalReg regs₁ (f.res.bReg i) := fun i => by
      rw [hb1F]; exact hbPos i
    refine (nullSepM_spec hk tId hin hlab hEr₁ hS₁ hpc₁ (fun j => (hPP.pay_cut j).len_sum) _ hP
      (fun h => by cases h) hMopen hpaid₁ hz₁ bPos hbPos₁ hsome hnot
      (nInvPow3054_le_tau hk) (fun i j hij => ?_)).mono
      (by unfold fineNullQ; omega) (by unfold fineNullOps; omega) fun _ _ _ h => h
    obtain ⟨jm, -, hd, hn, -⟩ := hsfle i
    exact (hd j hij).trans (hn (hnone i))

end FineNull

/-! ## The fine case -/

section Fine

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The row constants `C_i + 2F` of the fine case. -/
theorem fineConstM_spec (f : Front n k) {regs : List ℝ} {cv : Fin k → ℝ}
    (hC : ∀ i, RegHolds regs (f.Cmax i) (cv i)) :
    ProgSpec (fineConstM f) V regs 0 (1 + k * 1) fun C2 regs' =>
      ∀ i, RegHolds regs' (C2 i) (cv i + 2 * nInvPow k 1) := by
  unfold fineConstM
  refine ProgSpec.bind_sub (emitConst_spec (2 * FQ k)) (Nat.zero_le _) (by omega)
    fun tw regs₁ hp₁ htw => ?_
  refine (tabulateM_spec (op := 1) (fun i r regs' => RegHolds regs' r (cv i + 2 * nInvPow k 1))
    (fun _ _ _ _ hp h => h.mono hp) fun i regsX hpX => ?_).mono (by omega) (by omega)
      fun _ _ _ h => h
  refine (emitAdd_spec ((hC i).mono (hp₁.trans hpX)).1 (lt_length_of_isPrefix hpX htw.1)).weaken
    fun r regs' _ hr => ⟨hr.1, ?_⟩
  rw [hr.2, ((hC i).mono (hp₁.trans hpX)).2, evalReg_of_isPrefix hpX htw.1, htw.2]
  push_cast; rw [FQ_cast']

/-- The queries of the fine case. -/
def fineQ (k : ℕ) : ℕ := intervalQ k + fineTailQ k + fineNullQ k

/-- The operations of the fine case. -/
def fineOps (k L : ℕ) : ℕ :=
  (1 + k * 1) + k * 1 + (1 + k * 1 + k * (k * 3) + k * (k * 1) + k * 3 + 1 + 1 + k * 1 +
    intervalOps k L + nominalOps k L) + fineNullOps k L

set_option maxHeartbeats 1000000 in
/-- **Fine stock** (lines 739–788). -/
theorem fineM_spec (hk : 2 ≤ k) (hkn : k ≤ n) (buyer : Fin k ↪ Fin n) (tId : Fin k → ℕ)
    (ht_inj : Function.Injective tId) (ht_range : ∀ ℓ, 1 ≤ tId ℓ ∧ tId ℓ ≤ n)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regsE : List ℝ}
    (hin : EntryOK regsE V buyer st TR) (hlab : EntryLab regsE V buyer st lab) (hElem : Section3.IsElementary k st.G)
    {f : Front n k} {D : StockData k}
    {regsF regsX : List ℝ} (hEF : regsE <+: regsF) (hS : StockOK regsE V buyer st f.res D regsF)
    (hF : FrontOK hk regsF V buyer st (bankTable regsE V buyer st)
      (fun i => (V (buyer i)).val (chartSet regsE st.bank)) f.res f regsX)
    (hcase : f.res.caseTag = .fine) :
    ProgSpec (fineM hk buyer tId st lab TR f) V regsX (fineQ k) (fineOps k st.bank.length)
      (PreOutcome.Post hk regsE V buyer tId st lab) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨regsT, hFT, hTX, -, hTP⟩ := hF.tmpl
  have hFX : regsF <+: regsX := hFT.trans hTX
  have hbR : ∀ i, f.res.bReg i < regsF.length := fun i => (hS.b_holds i).1
  have hbF : ∀ regs', regsF <+: regs' → ∀ i,
      evalReg regs' (f.res.bReg i) = evalReg regsF (f.res.bReg i) := fun regs' hp i =>
    evalReg_of_isPrefix hp (hbR i)
  have hcmpF : D.stockCase = .fine := by rw [← hS.link.case_eq, hcase]
  unfold fineM
  refine ProgSpec.bind_sub (fineConstM_spec f fun i => hF.Cmax i) (Nat.zero_le _)
    (by unfold fineOps; omega) fun C2 regs₁ hp₁ hC2 => ?_
  have hz₁ : RegHolds regs₁ f.zeroR 0 := hF.zero.mono hp₁
  have hF₁ : regsF <+: regs₁ := hFX.trans hp₁
  refine ProgSpec.bind_sub (bPosM_spec f hz₁ fun i => lt_length_of_isPrefix hF₁ (hbR i))
    (Nat.zero_le _) (by unfold fineOps; omega) fun bPos regs₂ hp₂ hbPos => ?_
  have hbPosF : ∀ i, bPos i = true ↔ 0 < evalReg regsF (f.res.bReg i) := fun i => by
    rw [← hbF regs₁ hF₁]; exact hbPos i
  have hX2 : regsX <+: regs₂ := hp₁.trans hp₂
  have hC2₂ := fun i => (hC2 i).mono hp₂
  refine ProgSpec.ite' (fun hall => ?_) (fun hall => ?_)
  · have hbpos : ∀ i, 0 < evalReg regsF (f.res.bReg i) := fun i =>
      (hbPosF i).mp (List.all_eq_true.mp hall i (List.mem_finRange i))
    have hF₂ : regsF <+: regs₂ := hF₁.trans hp₂
    have hqval : Cases.q_stock k = nInvPow k 3000 := by rw [Cases.q_stock_eq, xp_eq_nInvPow]
    have hcF : ∀ regs', regsF <+: regs' → ∀ i s,
        evalReg regs' (costA f.res i s) = evalReg regsF (costA f.res i s) ∧
        evalReg regs' (costB f.res i s) = evalReg regsF (costB f.res i s) := fun regs' hp i s =>
      ⟨evalReg_of_isPrefix hp (hS.cost_lt _ _), evalReg_of_isPrefix hp (hS.cost_lt _ _)⟩
    -- Every far pair has a witnessing row.
    have hlen : D.foreground.length = k := (D.fine_spec hcmpF).2.1
    have hex : ∀ s, ∃ i, nInvPow k 3000 * evalReg regsF (f.res.bReg i) ≤
        |evalReg regsF (costA f.res i s) - evalReg regsF (costB f.res i s)| := fun s => by
      obtain ⟨i, -, hi⟩ := (D.fine_spec hcmpF).2.2.2 _
        (List.getElem_mem (l := D.foreground) (by rw [hlen]; exact s.isLt))
      refine ⟨i, ?_⟩
      rw [(fg_costs hS hlen i s).1, (fg_costs hS hlen i s).2, ← hS.link.b_eq, ← hqval,
        ← q_stock_cases]
      exact hi
    refine ProgSpec.bind_sub (emitConst_spec (invPowQ k 3000)) (Nat.zero_le _)
      (by unfold fineOps; omega) fun qR regs₃ hp₃ hqR => ?_
    have hF₃ : regsF <+: regs₃ := hF₂.trans hp₃
    refine ProgSpec.bind_sub (tabulateM_spec (op := 1)
        (fun i r regs' => RegHolds regs' r (nInvPow k 3000 * evalReg regsF (f.res.bReg i)))
        (fun _ _ _ _ hp h => h.mono hp) fun i regsY hpY => ?_) (Nat.zero_le _)
      (by unfold fineOps; omega) fun qb regs₄ hp₄ hqb => ?_
    · refine (emitMul_spec (lt_length_of_isPrefix hpY hqR.1)
        (lt_length_of_isPrefix (hF₃.trans hpY) (hbR i))).weaken fun r regs' _ hr => ⟨hr.1, ?_⟩
      rw [hr.2, evalReg_of_isPrefix hpY hqR.1, hqR.2, invPowQ_cast', hbF regsY (hF₃.trans hpY)]
    have hF₄ : regsF <+: regs₄ := hF₃.trans hp₄
    have hz₄ : RegHolds regs₄ f.zeroR 0 := hz₁.mono (hp₂.trans (hp₃.trans hp₄))
    refine ProgSpec.bind_sub (tab2_spec (c := 3)
        (val := fun i s => |evalReg regsF (costA f.res i s) - evalReg regsF (costB f.res i s)|)
        fun i s regsC hpC => ?_) (Nat.zero_le _) (by unfold fineOps; omega)
      fun dab regs₅ hp₅ hdab => ?_
    · have hFC := hF₄.trans hpC
      refine ProgSpec.bind_sub (emitSub_spec (lt_length_of_isPrefix hFC (hS.cost_lt _ _))
        (lt_length_of_isPrefix hFC (hS.cost_lt _ _))) (Nat.zero_le _) (by omega)
        fun d regsd hpd ⟨hdl, hdv⟩ => ?_
      refine (emitAbs_spec hdl (lt_length_of_isPrefix (hpC.trans hpd) hz₄.1)
        (by rw [evalReg_of_isPrefix (hpC.trans hpd) hz₄.1, hz₄.2])).weaken
        fun r regs' _ hr => ⟨hr.1, ?_⟩
      rw [hr.2, hdv, (hcF regsC hFC i s).1, (hcF regsC hFC i s).2]
    have hF₅ : regsF <+: regs₅ := hF₄.trans hp₅
    -- The witnessing rows.
    refine ProgSpec.bind_sub (tabulateM_spec (op := k * 1)
        (fun s (o : Option (Fin k)) _ => ∃ i, o = some i ∧
          nInvPow k 3000 * evalReg regsF (f.res.bReg i) ≤
            |evalReg regsF (costA f.res i s) - evalReg regsF (costB f.res i s)|)
        (fun _ _ _ _ _ h => h) fun s regsY hpY => ?_) (Nat.zero_le _)
      (by unfold fineOps; omega) fun wr regs₆ hp₆ hwr => ?_
    · refine ((findFirstM_spec (c := 1) (P := fun i => nInvPow k 3000 *
          evalReg regsF (f.res.bReg i) ≤
          |evalReg regsF (costA f.res i s) - evalReg regsF (costB f.res i s)|)
        (List.finRange k) fun i _ => ?_).mono (le_refl 0)
          (show (List.finRange k).length * 1 ≤ k * 1 by simp) fun _ _ _ h => h).weaken
        fun o regs' _ ⟨_, hn, hs⟩ => ?_
      · refine (emitLe_spec ((hqb i).mono (hp₅.trans hpY)).1 ((hdab i s).mono hpY).1).weaken
          fun b regs' _ ⟨hr, ht, _⟩ => ⟨hr, ?_⟩
        rw [ht, ((hqb i).mono (hp₅.trans hpY)).2, ((hdab i s).mono hpY).2]
      · rcases o with _ | i
        · obtain ⟨i, hi⟩ := hex s
          exact absurd hi (hn rfl i (List.mem_finRange i))
        · exact ⟨i, rfl, (hs i rfl).2⟩
    choose w hwsome hwP using hwr
    have hgd : ∀ s, (wr s).getD (lab0 hk) = w s := fun s => by rw [hwsome s]; rfl
    have hF₆ : regsF <+: regs₆ := hF₅.trans hp₆
    have hX6 : regsX <+: regs₆ := hp₁.trans (hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans hp₆))))
    have hnomlt : ∀ i a, f.tm.nom i a < regs₆.length := fun i a =>
      lt_length_of_isPrefix hX6 (hTP.nom_lt i a)
    have hz₆ := hz₄.mono (hp₅.trans hp₆)
    refine ProgSpec.bind_sub (tabulateM_spec (op := 3)
        (fun s r regs' => RegHolds regs' r |evalReg regsX (f.tm.nom (w s) (fgIdxA s)) -
          evalReg regsX (f.tm.nom (w s) (fgIdxB s))|)
        (fun _ _ _ _ hp h => h.mono hp) fun s regsY hpY => ?_) (Nat.zero_le _)
      (by unfold fineOps; omega) fun nd regs₇ hp₇ hnd => ?_
    · rw [hgd s]
      refine ProgSpec.bind_sub (emitSub_spec (lt_length_of_isPrefix hpY (hnomlt _ _))
        (lt_length_of_isPrefix hpY (hnomlt _ _))) (Nat.zero_le _) (by omega)
        fun d regsd hpd ⟨hdl, hdv⟩ => ?_
      refine (emitAbs_spec hdl (lt_length_of_isPrefix (hpY.trans hpd) hz₆.1)
        (by rw [evalReg_of_isPrefix (hpY.trans hpd) hz₆.1, hz₆.2])).weaken
        fun r regs' _ hr => ⟨hr.1, ?_⟩
      rw [hr.2, hdv, evalReg_of_isPrefix (hX6.trans hpY) (hTP.nom_lt _ _),
        evalReg_of_isPrefix (hX6.trans hpY) (hTP.nom_lt _ _)]
    refine ProgSpec.bind_sub (emitConst_spec (invPowQ k 3006)) (Nat.zero_le _)
      (by unfold fineOps; omega) fun gQ regs₈ hp₈ hgQ => ?_
    have hF₈ : regsF <+: regs₈ := hF₆.trans (hp₇.trans hp₈)
    refine ProgSpec.bind_sub (emitMul_spec hgQ.1 (lt_length_of_isPrefix hF₈ (hbR f.r)))
      (Nat.zero_le _) (by unfold fineOps; omega) fun gR regs₉ hp₉ ⟨hgl, hgv⟩ => ?_
    have hgval : evalReg regs₉ gR = nInvPow k 3006 * evalReg regsF (f.res.bReg f.r) := by
      rw [hgv, hgQ.2, invPowQ_cast', hbF regs₈ hF₈]
    refine ProgSpec.bind_sub ((findFirstM_spec (c := 1)
        (P := fun s => |evalReg regsX (f.tm.nom (w s) (fgIdxA s)) -
          evalReg regsX (f.tm.nom (w s) (fgIdxB s))| < nInvPow k 3006 * evalReg regsF (f.res.bReg f.r))
        (List.finRange k) fun s _ => ?_).mono (le_refl 0)
          (show (List.finRange k).length * 1 ≤ k * 1 by simp) fun _ _ _ h => h)
      (Nat.zero_le _) (by unfold fineOps; omega) fun fail regs₁₀ hp₁₀ ⟨hr₁₀, hfn, hfs⟩ => ?_
    · refine (emitLt_spec ((hnd s).mono (hp₈.trans hp₉)).1 hgl).weaken
        fun b regs' _ ⟨hr, ht, _⟩ => ⟨hr, ?_⟩
      rw [ht, ((hnd s).mono (hp₈.trans hp₉)).2, hgval]
    subst regs₁₀
    have hX9 : regsX <+: regs₉ := hX6.trans (hp₇.trans (hp₈.trans hp₉))
    have hC2₉ := fun i => (hC2₂ i).mono (hp₃.trans (hp₄.trans (hp₅.trans (hp₆.trans
      (hp₇.trans (hp₈.trans hp₉))))))
    rcases fail with _ | s
    · -- Every far pair passes the nominal test.
      refine (fineNominalM_spec hk hkn buyer tId ht_inj ht_range hin hlab hElem hEF hS hF hX9 hcase hbpos
        hC2₉ fun s => ⟨w s, not_lt.mp (hfn rfl s (List.mem_finRange s))⟩).mono
        (by unfold fineQ; omega) (by unfold fineOps; omega) fun _ _ _ h => h
    · -- A far pair fails the nominal test.
      obtain ⟨-, hs⟩ := hfs s rfl
      show ProgSpec (fineIntervalM hk buyer st lab TR f C2 ((wr s).getD (lab0 hk)) s) _ _ _ _ _
      rw [hgd s]
      refine (fineIntervalM_spec hk buyer tId hin hlab hElem hEF hS hF hX9 hcase hbpos hC2₉
        (w s) s (by rw [hqval]; exact hwP s) ?_).mono
        (by unfold fineQ; omega) (by unfold fineOps; omega) fun _ _ _ h => h
      rw [Cases.q_stock_eq, mul_div_right_comm, Cases.xp_div_Npow, xp_eq_nInvPow]
      exact hs
  · have hsome : ∃ i, bPos i = true := by
      obtain ⟨i, -, -, -, hbpos⟩ := D.exists_pos_b (D.fine_spec hcmpF).1
      refine ⟨i, (hbPosF i).mpr ?_⟩
      rw [← hS.link.b_eq]; exact hbpos
    exact (fineNullM_spec hk buyer tId hin hlab hElem hEF hS hF hX2 hcase hC2₂ hbPosF hsome
      hall).mono
      (by unfold fineQ; omega) (by unfold fineOps; omega) fun _ _ _ h => h

end Fine

/-! ## The stage before financing -/

section Main

variable {k : ℕ} {V : Fin n → CakeValuation}

/-- The queries of the stage before financing. -/
def preQ (k : ℕ) : ℕ := stockQ k + (templateQ k (3 * k) + (identQ k + compQ k + fineQ k))

/-- The operations of the stage before financing, for a bank chart of length `L`. -/
def preOps (k L : ℕ) : ℕ :=
  (Section1.C_match * (k + 1) ^ 4 + 2 * k + 3) + (stockOps k L +
    ((Section1.C_match * (k + 1) ^ 4 +
      splitPlanOps k ((N_slots k + 2) * (L + 2)) ((N_slots k + 2) * (L + 2))) +
    (frontOps k L + ((Section1.C_match * (k + 1) ^ 4 +
      splitPlanOps k (L + 3) ((L + 3) + (N_slots k + 2) * (L + 2))) +
      identOps k L + compOps k L + fineOps k L))))

set_option maxHeartbeats 1000000 in
/-- **The ordinary stage up to financing** (Section 4.5, lines 712–803), on the entry state `st`
with label charts `lab`. Every outcome is a terminal state, a retirement, a division with
`β ≥ N⁻⁵¹⁰⁰`, or a ticket for Section 4.4, and every outcome that ends the stage carries its
label charts and bank chart (`ChartOK`). -/
theorem stageCoreM_spec (hk : 2 ≤ k) (hkn : k ≤ n) (buyer : Fin k ↪ Fin n)
    (tId : Fin k → ℕ) (ht_inj : Function.Injective tId) (ht_range : ∀ ℓ, 1 ≤ tId ℓ ∧ tId ℓ ≤ n)
    {st : StageState n k} {lab : Fin k → Chart n} {TR : Fin k → Fin k → Reg} {regs : List ℝ}
    (hin : EntryOK regs V buyer st TR) (hlab : EntryLab regs V buyer st lab) :
    ProgSpec (stageCoreM hk buyer tId st lab TR) V regs (preQ k)
      (preOps k st.bank.length) (PreOutcome.Post hk regs V buyer tId st lab) := by
  have hgrp := grpSet_eq_groupOf buyer
  have hk1 : 1 ≤ k := by omega
  have hN : N_slots k = 1000 * k := rfl
  unfold stageCoreM
  refine ProgSpec.bind_sub (checkAndSplitNonElementaryM_cells_len hk buyer (hgrp ▸ hin.U_valid)
      hin.U_pos st.G st.M hin.M_open (fun i j => (hin.TR_holds i j).1) (fun i j hij => by
        rw [(hin.TR_holds i j).2, (hin.TR_holds i _).2]; exact hin.entry i j hij))
    (Nat.zero_le _) (by unfold preOps; omega) fun ec regs₁ hp₁ ⟨hec, hcl⟩ => ?_
  have hU₁ : chartSet regs₁ st.bank = chartSet regs st.bank := hin.U_valid.chartSet_of_isPrefix hp₁
  rcases ec with _ | ⟨plan, S⟩
  swap
  · -- The open graph is not elementary: the sink split.
    obtain ⟨-, -, -, -, hposu, -, hMeq, hβ, Sval, -, hval⟩ := hec
    obtain ⟨-, hsum⟩ := hcl plan S rfl
    refine ProgSpec.pure_le ⟨?_, chartOK_entry hin hlab hp₁, ⟨by rw [hsum]; omega,
      fun a => by rw [hMeq]; exact maxWeightMatching_open hin.M_open _ a, fun a => ?_,
      fun a ha => absurd (hposu ▸ Finset.mem_univ a) ha⟩⟩
    · rw [entryC_toStageState hlab]
      refine ⟨hin.self hp₁, Sval, _, hβ, ?_⟩
      have hT : (fun i j => evalReg regs (TR i j)) = bankTable regs₁ V buyer st := by
        funext i j
        rw [(hin.TR_holds i j).2, bankTable_of_isPrefix hp₁ hin.U_valid hin.bundles_valid]
      rw [hU₁, ← hT]; exact hval
    · show a ∈ plan.pos ↔ 0 < (V (buyer a)).val (chartSet regs₁ st.bank)
      rw [hposu, hU₁]
      exact ⟨fun _ => hin.U_pos a, fun _ => Finset.mem_univ a⟩
  have hElem : Section3.IsElementary k st.G := hec
  refine ProgSpec.bind_sub (buildCommonStockM_spec_len_sum hk buyer (hin.U_valid.of_isPrefix hp₁)
      (fun i => by rw [hU₁]; exact hin.U_pos i)) (by unfold preQ; omega)
    (by unfold preOps; omega) fun so regs₂ hp₂ hso => ?_
  have hEF : regs <+: regs₂ := hp₁.trans hp₂
  rcases so with ⟨piece, rest⟩ | res
  · -- A large range on `U`: an early split.
    have hls := hso.len_sum
    have hlen' : piece.length + rest.length ≤ (N_slots k + 2) * (st.bank.length + 2) := by
      nlinarith
    have hab : ∃ a b, nInvPow k 5001 ≤
        (V (buyer b)).val (chartSet regs₂ piece) / (V (buyer b)).val (chartSet regs st.bank) -
        (V (buyer a)).val (chartSet regs₂ piece) / (V (buyer a)).val (chartSet regs st.bank) := by
      obtain ⟨a, b, h⟩ := hso.range
      refine ⟨b, a, ?_⟩
      unfold normVal at h
      rw [hU₁, invPow_eq_nInvPow] at h
      exact h.le
    have hsp := splitPlanOps_mono k (a := piece.length)
      (a' := (N_slots k + 2) * (st.bank.length + 2)) (b := rest.length)
      (b' := (N_slots k + 2) * (st.bank.length + 2)) (by omega) (by omega)
    refine ProgSpec.bind_sub (splitOnU_spec hk tId hin hlab hEF hso.piece_valid hso.rest_valid
      hso.disjoint (by rw [hso.union_eq, hU₁]) hab (by omega)) (Nat.zero_le _)
      (by unfold preOps; omega) fun plan regs₃ _ hplan => ProgSpec.pure_le hplan
  · -- The common stock.
    have hb := BuiltPostLen.rebase hso hU₁
    obtain ⟨D, hS⟩ := stockOK_of_built hk hb hin.U_pos
    have hfit : ∀ r, Currency.L_long k * (V (buyer r)).val (chartSet regs st.bank) ≤
        (V (buyer r)).val (chartSet regs₂ (tmplC hk res)) := fun r => by
      have h1 := hS.vals.slot_lo (dslot res 0 (lab0 hk)) r
      have h2 := (slot_fits hk).2.2
      have hu := hin.U_pos r
      rw [le_div_iff₀ hu] at h1
      have h3 : Currency.L_long k * (V (buyer r)).val (chartSet regs st.bank) ≤
          (nInvPow k 1 - nInvPow k 5001 - 2 * nInvPow k 1001) *
            (V (buyer r)).val (chartSet regs st.bank) :=
        mul_le_mul_of_nonneg_right h2 hu.le
      exact h3.trans h1
    refine ProgSpec.bind_sub (frontM_spec hk buyer st TR hS.parts hS.link hS.u_holds hin.U_pos
        (fun i => (hS.b_holds i).1) hS.cost_lt hS.cost_nonneg (TRv := bankTable regs V buyer st)
        (fun i j => (hin.TR_holds i j).mono hEF) hfit) (by unfold preQ; omega)
      (by unfold preOps; omega) fun fr regs₃ hp₃ ⟨hnone, hsome⟩ => ?_
    rcases hfr : fr.1 with _ | f
    · -- An early split on the short prefix.
      obtain ⟨⟨r, hss⟩, hlenS⟩ := hnone hfr
      have hS₃ := hS.mono hp₃
      obtain ⟨hRv, hdisj, hunion⟩ := restU_part hS₃.parts (dslot res 0 (lab0 hk)) hss.right_valid
        hss.disjoint (by rw [hss.union_eq]; exact ((hS.parts.slot_valid _).chartSet_of_isPrefix hp₃).symm)
      have hab : ∃ a b, nInvPow k 5001 ≤
          (V (buyer b)).val (chartSet regs₃ fr.2.1) / (V (buyer b)).val (chartSet regs st.bank) -
          (V (buyer a)).val (chartSet regs₃ fr.2.1) / (V (buyer a)).val (chartSet regs st.bank) := by
        obtain ⟨i, -, h1, -, h3⟩ := hss.split
        refine ⟨i, r, ?_⟩
        rw [currencyF_eq, currencyPow_eq, ← nInvPow_add] at h3
        linarith
      have hT : (tmplC hk res).length ≤ st.bank.length + 2 := hS.parts.slot_len _
      have hRl := restU_len hS₃.parts (dslot res 0 (lab0 hk)) fr.2.2
      have hsp := splitPlanOps_mono k (a := fr.2.1.length) (a' := st.bank.length + 3)
        (b := (restU res (dslot res 0 (lab0 hk)) fr.2.2).length)
        (b' := (st.bank.length + 3) + (N_slots k + 2) * (st.bank.length + 2)) (by omega) (by omega)
      have hRs := restU_len_sum hS₃.parts (dslot res 0 (lab0 hk)) fr.2.2
      have hTe : (tmplC hk res).length = (res.slot (dslot res 0 (lab0 hk))).length := rfl
      refine ProgSpec.bind_sub (splitOnU_spec hk tId hin hlab (hEF.trans hp₃) hss.left_valid hRv
        hdisj hunion hab (by omega)) (Nat.zero_le _) (by unfold preOps; omega)
        fun plan regs₄ _ hplan => ProgSpec.pure_le hplan
    · -- The front: branch on the case of the stock.
      have hF := hsome f hfr
      have hres := hF.res_eq
      have hS' : StockOK regs V buyer st f.res D regs₂ := hres ▸ hS
      have hF' : FrontOK hk regs₂ V buyer st (bankTable regs V buyer st)
          (fun i => (V (buyer i)).val (chartSet regs st.bank)) f.res f regs₃ := hres ▸ hF
      rcases hc : res.caseTag
      · exact (identicalM_spec hk buyer tId hin hlab hElem hEF hS' hF' (by rw [hres, hc])).mono
          (by unfold preQ; omega) (by unfold preOps; omega) fun _ _ _ h => h
      · exact (comparableM_spec hk hkn buyer tId ht_inj ht_range hin hlab hElem hEF hS' hF'
          (by rw [hres, hc])).mono (by unfold preQ; omega) (by unfold preOps; omega)
          fun _ _ _ h => h
      · exact (fineM_spec hk hkn buyer tId ht_inj ht_range hin hlab hElem hEF hS' hF'
          (by rw [hres, hc])).mono (by unfold preQ; omega) (by unfold preOps; omega)
          fun _ _ _ h => h

/-- **The ordinary stage up to financing** (Section 4.5, lines 712–803), on an entry state whose
labels are charts. Every outcome is a terminal state, a retirement, a division with
`β ≥ N⁻⁵¹⁰⁰`, or a ticket for Section 4.4, and every outcome that ends the stage carries its
label charts and bank chart (`PreOutcome.PostC`). -/
theorem runOrdinaryStagePreFinanceM_spec (hk : 2 ≤ k) (hkn : k ≤ n) (buyer : Fin k ↪ Fin n)
    (tId : Fin k → ℕ) (ht_inj : Function.Injective tId) (ht_range : ∀ ℓ, 1 ≤ tId ℓ ∧ tId ℓ ≤ n)
    {st : ChartStageState n k} {TR : Fin k → Fin k → Reg} {regs : List ℝ}
    (hin : EntryChartOK regs V buyer st TR) :
    ProgSpec (runOrdinaryStagePreFinanceM hk buyer tId st TR) V regs (preQ k)
      (preOps k st.bank.length) (PreOutcome.PostC hk regs V buyer tId st) :=
  stageCoreM_spec hk hkn buyer tId ht_inj ht_range hin.entry hin.lab

end Main

/-! ## Polynomial budgets -/

section Budget

/-- The constant of the query bound `C_pre_q k²`. -/
def C_pre_q : ℕ := 3200

/-- The constant of the operation bound `C_pre_a (k + L + 1)^d_pre`. -/
def C_pre_a : ℕ := 16000000

/-- The degree of the operation bound. -/
def d_pre : ℕ := 7

/-- `stockQ` with `N - 1` replaced by `N`. -/
def stockQU (k : ℕ) : ℕ := N_slots k * (2 * k) + (N_slots k * (k * 1) + k)

/-- `stockOps` with `N - 1` replaced by `N`. -/
def stockOpsU (k L : ℕ) : ℕ :=
  (1 + k * (L + 1) + k + N_slots k * (7 * (k * L) + 17 * k + 10)) + 1 + N_slots k * (k * 1) +
  (1 + 1 + k * (N_slots k) ^ 2 + (N_slots k) * (k * (6 * L + 22)) +
    (N_slots k) * k + (N_slots k) * (N_slots k) + (2 * k + 10) + k * (L + 4)) +
  1 + k * 1 +
  ((N_slots k) * 1 + (N_slots k) * 1 + 1 + k * 1 + k * 1 +
    (N_slots k) * ((N_slots k) * (k * 5)) +
    (N_slots k) * ((N_slots k) * (k * 8)) + 1)

lemma stockQ_le (k : ℕ) : stockQ k ≤ stockQU k := by
  unfold stockQ stockQU
  have := Nat.sub_le (N_slots k) 1
  gcongr

lemma stockOps_le (k L : ℕ) : stockOps k L ≤ stockOpsU k L := by
  unfold stockOps stockOpsU
  have := Nat.sub_le (N_slots k) 1
  gcongr

/-- **The queries of the stage**: `O(k²)`. -/
theorem preQ_le {k : ℕ} (hk : 1 ≤ k) : preQ k ≤ C_pre_q * k ^ 2 := by
  have h1 := stockQ_le k
  have h2 : preQ k ≤ stockQU k + (templateQ k (3 * k) + (identQ k + compQ k + fineQ k)) := by
    unfold preQ; omega
  refine h2.trans ?_
  unfold stockQU templateQ identQ compQ fineQ intervalQ fineTailQ fineNullQ priceRowsQ paymentsQ
    alignQ capCheckQ Stock.N_slots C_pre_q
  have h3 : k ≤ k ^ 2 := by nlinarith
  have h4 : 1 ≤ k ^ 2 := by nlinarith
  ring_nf
  ring_nf at h3 h4
  omega

/-- `preOps` with `stockOps` replaced by `stockOpsU`. -/
def preOpsU (k L : ℕ) : ℕ :=
  (Section1.C_match * (k + 1) ^ 4 + 2 * k + 3) + (stockOpsU k L +
    ((Section1.C_match * (k + 1) ^ 4 +
      splitPlanOps k ((N_slots k + 2) * (L + 2)) ((N_slots k + 2) * (L + 2))) +
    (frontOps k L + ((Section1.C_match * (k + 1) ^ 4 +
      splitPlanOps k (L + 3) ((L + 3) + (N_slots k + 2) * (L + 2))) +
      identOps k L + compOps k L + fineOps k L))))

lemma preOps_le_U (k L : ℕ) : preOps k L ≤ preOpsU k L := by
  unfold preOps preOpsU; have := stockOps_le k L; omega

lemma preOpsU_mono {k L X : ℕ} (hk : k ≤ X) (hL : L ≤ X) : preOpsU k L ≤ preOpsU X X := by
  simp only [preOpsU, stockOpsU, splitPlanOps, frontOps, templateOps, markStepOps, identOps,
    compOps, fineOps, priceRowsOps, paymentsOps, transfersOps, alignOps, capTailOps, capCheckOps,
    rearrOps, payOps, cutOps, intervalOps, nominalOps, fineTailOps, spareOps, retireOps,
    fineNullOps, Stock.N_slots]
  gcongr

lemma preOpsU_bound {X : ℕ} (hX : 1 ≤ X) : preOpsU X X ≤ C_pre_a * X ^ 7 := by
  simp only [preOpsU, stockOpsU, splitPlanOps, frontOps, templateOps, markStepOps, identOps,
    compOps, fineOps, priceRowsOps, paymentsOps, transfersOps, alignOps, capTailOps, capCheckOps,
    rearrOps, payOps, cutOps, intervalOps, nominalOps, fineTailOps, spareOps, retireOps,
    fineNullOps, Stock.N_slots, C_pre_a, Section1.C_match, Section3.C_manyPairs]
  have h6 : X ^ 6 ≤ X ^ 7 := Nat.pow_le_pow_right hX (by norm_num)
  have h5 : X ^ 5 ≤ X ^ 7 := Nat.pow_le_pow_right hX (by norm_num)
  have h4 : X ^ 4 ≤ X ^ 7 := Nat.pow_le_pow_right hX (by norm_num)
  have h3 : X ^ 3 ≤ X ^ 7 := Nat.pow_le_pow_right hX (by norm_num)
  have h2 : X ^ 2 ≤ X ^ 7 := Nat.pow_le_pow_right hX (by norm_num)
  have h1 : X ≤ X ^ 7 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 7 := Nat.pow_le_pow_right hX (by norm_num)
  have h0 : 1 ≤ X ^ 7 := Nat.one_le_pow _ _ hX
  ring_nf
  omega

/-- **The operations of the stage**: polynomial in `k` and the length of `U`. -/
theorem preOps_le (k L : ℕ) : preOps k L ≤ C_pre_a * (k + L + 1) ^ d_pre :=
  (preOps_le_U k L).trans ((preOpsU_mono (by omega) (by omega)).trans
    (preOpsU_bound (by omega)))

variable {n : ℕ} {k : ℕ} {V : Fin n → CakeValuation}

/-- **The ordinary stage up to financing, within polynomial budgets**: at most `C_pre_q k²`
queries and `C_pre_a (k + |U| + 1)^d_pre` operations. Every outcome is a terminal state, a
retirement, a division with `β ≥ N⁻⁵¹⁰⁰`, or a ticket for Section 4.4 (`PreOutcome.Post`). -/
theorem runOrdinaryStagePreFinanceM_spec' (hk : 2 ≤ k) (hkn : k ≤ n) (buyer : Fin k ↪ Fin n)
    (tId : Fin k → ℕ) (ht_inj : Function.Injective tId) (ht_range : ∀ ℓ, 1 ≤ tId ℓ ∧ tId ℓ ≤ n)
    {st : ChartStageState n k} {TR : Fin k → Fin k → Reg} {regs : List ℝ}
    (hin : EntryChartOK regs V buyer st TR) :
    ProgSpec (runOrdinaryStagePreFinanceM hk buyer tId st TR) V regs (C_pre_q * k ^ 2)
      (C_pre_a * (k + st.bank.length + 1) ^ d_pre) (PreOutcome.PostC hk regs V buyer tId st) :=
  (runOrdinaryStagePreFinanceM_spec hk hkn buyer tId ht_inj ht_range hin).mono
    (preQ_le (by omega)) (preOps_le k _) fun _ _ _ h => h

end Budget

end LeanAlmostCubic.Section4.StagePre
